"""AuditTimestep.java on small functions whose dependence on the frame rate is known, for x86 and x64."""
import os
import re
import struct
import unittest

from harness import Image, Project, Ref, Rel, needs_ghidra

os.environ["WINEPREFIX"] = "/dev/null/no-wine-prefix"  # see test_no_wine.py

# Instructions that take a 32-bit address, the same bytes on x86 and x64 (SSE ones use xmm0)
LOAD, STORE, ADD, SUB, MUL, DIV = 'f30f1005', 'f30f1105', 'f30f5805', 'f30f5c05', 'f30f5905', 'f30f5e05'
TO_INT, ROUND = 'f30f2cc0', 'f30f2dc0'                                  # cvttss2si, cvtss2si eax, xmm0
FLD, FSTP, FADD, FMUL, FDIV, FISTP = 'd905', 'd91d', 'd805', 'd80d', 'd835', 'db1d'
MOV_EAX, MOV_FROM_EAX, ADD_FROM_EAX = '8b05', '8905', '0105'
RET = 'c3'

# What the report has to say, by the function, the kind and the detail
DEFECTS = {
    ('divSse', 'DIV', ''), ('divX87', 'DIV', ''), ('reciprocal', 'DIV', ''), ('divMs', 'DIV', ''),
    ('takesStep', 'DIV', ''), ('truncSse', 'TRUNC', ''), ('truncX87', 'TRUNC', ''), ('truncRound', 'TRUNC', ''),
    ('truncMs', 'TRUNC', ''), ('wholeStep', 'TRUNC', ''), ('leaf', 'TRUNC', ''), ('consumes', 'TRUNC', ''),
    ('nthAnd', 'NTH', '& 0x7'), ('nthTest', 'NTH', '& 0xf'), ('nthModulo', 'NTH', '% 10'),
    ('stepAdd', 'STEP', '[angle] += 0.5'), ('stepDecay', 'STEP', '[speed] *= 0.99'),
    ('stepInt', 'STEP', '[counter] += 5'), ('stepInt', 'STEP', '[lives] -= 1'),
    ('stepOne', 'STEP', '[x1] += 1.0'), ('stepField', 'STEP', 'field+0x8 += 0.5'),
    ('stepIndexed', 'STEP', 'field+0x4 *= 0.99'), ('nearTurn', 'STEP', '[a5] += 6.0'),
    ('stepTimes', 'STEP', '[grow] *= 3'), ('stepTenth', 'STEP', '[shrink] /= 10'),
    ('stepThird', 'STEP', '[third] /= 3'), ('stepRatio', 'STEP', '[ratio] /= 1.5'),
    # Steps written after branches meet, which the decompiler shows as a choice between values
    ('stepGuard', 'STEP', '[cool] -= 1'), ('stepStop', 'STEP', '[coast] *= 0.99'),
    ('stepReset', 'STEP', '[timer] += 1'),
    # Friction applied with the integration in the same write, before and after it
    ('frictionSse', 'STEP', '[vel1] *= 0.99'), ('frictionX87', 'STEP', '[vel2] *= 0.98'),
    ('frictionFirst', 'STEP', '[vel3] *= 0.99'),
    ('countsPerCall', 'STEP', '[calls] += 1'), ('stepParam', 'STEP', 'field+0x4 *= 0.99'),
    # A 16-bit counter computed in 32 bits, and the elements of an array, which the decompiler indexes by their size
    ('stepShort', 'STEP', '[counter16] += 5'), ('stepArray', 'STEP', 'field+0x0 += 1'),
    ('stepArray', 'STEP', 'field+0x4 += 5'), ('stepArray', 'STEP', 'field+0x8 += 1'),
    ('fall', 'FEEDBACK', '[vy]'), ('smooth', 'FEEDBACK', '[cam]'), ('movingAverage', 'FEEDBACK', '[avg]'),
    ('fricVar', 'FEEDBACK', '[vel4]'), ('addVar', 'FEEDBACK', '[pos4]'), ('keptOverCall', 'FEEDBACK', '[vg]'),
    ('mod3', 'NTH', '% 3'), ('umod3', 'NTH', '% 3'), ('mod60', 'NTH', '% 60'), ('sixths', 'NTH', '/ 6'),
    ('umodDiv', 'NTH', '% 10'), ('cooldown', 'NTH', '- [last] > 30'), ('early', 'NTH', '- [start] < 100'),
    ('everySixteen', 'NTH', '& 0xf'), ('phase', 'NTH', '% 10'),
    ('divVector', 'DIV', ''), ('divWide', 'DIV', ''), ('divTwice', 'DIV', '(2 places)'),
    ('truncUnsigned', 'TRUNC', ''), ('truncLround', 'TRUNC', ''), ('longSum', 'TRUNC', ''),
    # lroundf called through its slot of the import table
    ('truncImportedRound', 'TRUNC', ''),
}
# Calls to the conversion routines of 32-bit code, found by their code, or by their name when imported or known to
# Function ID, with the number in ST0 or in XMM0
ROUTINES = {(name, 'TRUNC', '') for name in (
    'truncFtol', 'truncImport', 'truncImportSlot', 'truncVc6', 'truncFtol2', 'truncFtol2Sse', 'truncDelphi',
    'truncSse2Only', 'truncRounding', 'truncByBits', 'truncFtoul2', 'truncFtoul2Legacy', 'truncCorrected',
    'truncFtol3', 'truncFtoui3', 'truncDtol3', 'truncDtoul3Legacy', 'truncFtol3Fast', 'truncNamedDtol3',
)}
# A function of the program named ftol, which takes its argument in the stack and keeps it
ROUTINES |= {('ftol', 'TRUNC', ''), ('ftol', 'STEP', '[ownFtol] += 1')}
# Routines that look like a conversion of ST0 and aren't one
NOT_CONVERSIONS = {
    'addsArgument': ('d9442404', 'dec1', '83ec08', 'df3c24', '58', '5a', 'c3'),
    'returnsDouble': ('83ec08', 'd9c0', 'df3c24', 'df2c24', 'ddd9', '58', '5a', 'c3'),
    'takesRoot': ('83ec08', 'd9c0', 'd9fa', 'df3c24', 'ddd8', '58', '5a', 'c3'),
    'keeps32Bits': ('51', 'db1c24', '58', 'c3'),
    'storesInGlobal': ('6a01', 'df3d', Ref('stored64'), '58', 'c3'),
    'returnsOther': ('df7c24f8', 'a1', Ref('input'), 'c3'),
    'storesForCaller': ('8b442404', 'df7c2408', 'c3'),
    'discards': ('83ec08', 'df3c24', '83c408', 'c3'),
    'logs': ('83ec08', 'df3c24', 'e8', Rel('playSound'), '58', '5a', 'c3'),
    'removesArgument': ('83ec08', 'df3c24', '58', '5a', 'c20400'),
    # The filler alternates, since Ghidra stops disassembling after a run of one byte
    'isLong': ('83ec08', 'df3c24', '9089c9' * 90, '58', '5a', 'c3'),
    'dropsNumber': ('d9c0', 'ddd8', 'ddd8', 'b801000000', 'c3'),
    # One path returns without an integer in EAX
    'setsSometimes': ('85c9', '7509', '83ec08', 'df3c24', '58', '5a', 'c3', 'ddd8', 'c3'),
    # One path returns with the number still there
    'sometimes': ('85c9', '7509', '83ec08', 'df3c24', '58', '5a', 'c3', 'c3'),
    # What EAX returns is not the integer read from the stack
    'sinTable': ('83ec08', 'df3c24', '8b0424', '83e03f', '8b0485', Ref('table'), '83c408', 'c3'),
    'setVolume': ('d915', Ref('volume'), '83ec08', 'df3c24', '8b0424', 'a3', Ref('volumeRaw'), 'b801000000',
                  '83c408', 'c3'),
}
# Routines that look like a conversion of XMM0 and aren't one
NOT_XMM_CONVERSIONS = {
    'usesIndex': ('f30f2cc0', '83e03f', '8b0485', Ref('table'), 'c3'),
    'takesPointer': ('8b01', 'f30f2cc0', 'c3'),
    'takesCount': ('89d0', 'f30f2cc0', 'c3'),
    'takesSecond': ('f30f2cc1', 'c3'),
    'takesArgument': ('8b4c2404', 'f30f2cc0', 'c3'),
    'storesCopy': ('f30f1105', Ref('copied2'), 'f30f2cc0', 'c3'),
    'scalesFirst': ('f30f59c0', 'f30f2cc0', 'c3'),
    'popsArgument': ('f30f2cc0', 'c20400'),
    # One path takes a float and the other a double
    'eitherType': ('833d', Ref('cpu', 1), '00', '7505', 'f30f2cc0', 'c3', 'f20f2cc0', 'c3'),
}
# Reported although nothing is wrong
FALSE_ALARMS = {
    ('showRate', 'DIV', ''), ('showRate', 'TRUNC', ''),     # frames per second, only to be shown
    ('fixedStep', 'TRUNC', ''),                             # the remainder is kept for the next frame
    ('once', 'STEP', '[deaths] += 1'),                      # an event that happens once
    ('loop', 'STEP', '[sum] += 1'),                         # counts the elements of a loop
}
INTEGER_TIME = {('divMs', 'DIV', ''), ('truncMs', 'TRUNC', ''), ('fixedStep', 'TRUNC', ''),
                ('truncUnsigned', 'TRUNC', '')}


def program(x64):
    """One function per pattern. Those not listed above are correct code, or a defect the audit can't see."""
    image = Image(x64=x64)
    for name, value in (('k1000', 1000), ('k001', 0.001), ('half', 0.5), ('decay', 0.99), ('minusOne', -1),
                        ('one', 1), ('two', 2), ('twopi', 6.2831853), ('degrees', 360), ('hundred', 100),
                        ('maxStep', 0.1), ('eps', 0.01), ('pi', 3.14159274), ('halfpi', 1.57079637), ('six', 6),
                        ('k15', 1.5), ('halfDegrees', 180)):
        image.constant(name, struct.pack('<f', value))
    image.constant('unused', bytes(4))
    variables = {'kvar', 'decay64'}
    image.variable('kvar', struct.pack('<f', 0.5) + bytes(4))
    # A double that no code writes, as x87 code keeps its constants
    image.variable('decay64', struct.pack('<d', 0.98))

    def v(name):
        if name not in variables:
            variables.add(name)
            image.variable(name, bytes(64) if name in ('object', 'hits', 'vector', 'vectorOut', 'vectorOut2', 'table')
                           else bytes(8))
        return Ref(name)

    def c(name):
        return Ref(name)

    def imm(name, size):
        v(name)
        return Ref(name, size)

    def f(name, *code):
        image.function(name, *code, RET)

    def uses(name):
        """pos_name += dt, which is correct and makes the function one that uses the timestep."""
        return 'f30f103d', v('dt'), 'f30f583d', v(f'time_{name}'), 'f30f113d', v(f'time_{name}')

    set_flag = 'c705', imm('flag', 4), '01000000'

    # The writers of the timestep, of the frame counter and of a variable that is added every frame
    f('tick', 'f30f2a05', v('elapsed'), MUL, c('k001'), STORE, v('dt'), MOV_EAX, v('elapsed'),
      MOV_FROM_EAX, v('dtMs'), 'ff05', v('frame'))
    f('setGravity', MOV_EAX, v('input'), MOV_FROM_EAX, v('gravity'), MOV_FROM_EAX, v('drag'), MOV_FROM_EAX, v('kvar'),
      MOV_FROM_EAX, v('scale'), MOV_FROM_EAX, v('far'), MOV_FROM_EAX, v('handed'))

    # Divides by the timestep
    f('divSse', LOAD, v('pos'), DIV, v('dt'), STORE, v('velocity'))
    f('divX87', FLD, v('pos'), FDIV, v('dt'), FSTP, v('velocity'))
    f('reciprocal', 'd9e8', FDIV, v('dt'), FSTP, v('rate'))
    f('divMs', MOV_EAX, v('events'), '99', 'f73d', v('dtMs'), MOV_FROM_EAX, v('perMs'))

    # Loses the fraction of the timestep
    f('truncSse', LOAD, v('dt'), MUL, c('k1000'), TO_INT, ADD_FROM_EAX, v('timerSse'))
    f('truncX87', FLD, v('dt'), FMUL, c('k1000'), FISTP, v('whole'), MOV_EAX, v('whole'), ADD_FROM_EAX, v('timerX87'))
    f('truncRound', LOAD, v('dt'), MUL, c('k1000'), ROUND, ADD_FROM_EAX, v('timerRound'))
    f('truncMs', MOV_EAX, v('dtMs'), '99', 'b90a000000', 'f7f9', ADD_FROM_EAX, v('timerCs'))
    # frndint leaves a float, with the fraction already gone
    f('wholeStep', FLD, v('dt'), FMUL, c('k1000'), 'd9fc', FADD, v('timerWhole'), FSTP, v('timerWhole'))

    # A constant per call
    f('stepAdd', LOAD, v('dt'), ADD, v('total'), STORE, v('total'), LOAD, v('angle'), ADD, c('half'), STORE, v('angle'))
    f('stepDecay', FLD, v('speed'), FMUL, c('decay'), FSTP, v('speed'), *uses('decay'))
    f('stepInt', *uses('int'), '8305', imm('counter', 1), '05', '832d', imm('lives', 1), '01')
    f('stepOne', FLD, v('x1'), 'd9e8', 'dec1', FSTP, v('x1'), *uses('x1'))
    load_object = '488b05' if x64 else MOV_EAX
    f('stepField', *uses('field'), load_object, v('object'), 'f30f104008', ADD, c('half'), 'f30f114008')
    f('stepIndexed', *uses('indexed'), load_object, v('object'), 'f30f104004', MUL, c('decay'), 'f30f114004')
    f('nearTurn', *uses('near'), LOAD, v('a5'), ADD, c('six'), STORE, v('a5'))
    # The sum is kept whole for another use, so the counter gets its lower half
    f('stepShort', *uses('short'), '0fb705', v('counter16'), '83c005', '668905', v('counter16'), '8905', v('copy32'))
    if x64:
        f('stepArray', *uses('array'), 'ff4108', 'ff01', '83410405')
    else:
        f('stepArray', *uses('array'), '8b442404', 'ff4008', 'ff00', '83400405')
    # A field reached through a pointer given as a parameter
    if x64:
        f('stepParam', *uses('param'), 'f30f104104', MUL, c('decay'), 'f30f114104')
    else:
        f('stepParam', *uses('param'), '8b442404', 'f30f104004', MUL, c('decay'), 'f30f114004')
    f('stepTimes', *uses('times'), MOV_EAX, v('grow'), '6bc003', MOV_FROM_EAX, v('grow'))
    # Divisions by a constant as compilers make them, with a multiplication
    f('stepTenth', *uses('tenth'), 'b867666666', 'f72d', v('shrink'), 'c1fa02', '8bc2', 'c1e81f', '03d0', '8915',
      v('shrink'))
    f('stepThird', *uses('third'), 'b8abaaaaaa', 'f725', v('third'), 'd1ea', '8915', v('third'))
    f('stepRatio', *uses('ratio'), LOAD, v('ratio'), DIV, c('k15'), STORE, v('ratio'))

    # The new value is computed in a register and written where the branches meet
    f('stepGuard', *uses('guard'), MOV_EAX, v('cool'), '85c0', '7e08', 'ffc8', MOV_FROM_EAX, v('cool'))
    f('stepStop', *uses('stop'), 'f30f100d', v('coast'), 'f30f590d', c('decay'), LOAD, c('eps'), '0f2fc1',
      'f30f110d', v('coast'), '760a', 'c705', imm('coast', 4), '00000000')
    f('stepReset', *uses('reset'), MOV_EAX, v('timer'), 'ffc0', MOV_FROM_EAX, v('timer'), '83f864', '7e0a', 'c705',
      imm('timer', 4), '00000000')

    # Friction and integration in one write
    f('frictionSse', LOAD, v('dt'), MUL, v('acc'), ADD, v('vel1'), MUL, c('decay'), STORE, v('vel1'))
    f('frictionX87', FLD, v('dt'), FMUL, v('acc'), FADD, v('vel2'), 'dc0d', c('decay64'), FSTP, v('vel2'))
    f('frictionFirst', 'f30f100d', v('vel3'), 'f30f590d', c('decay'), LOAD, v('dt'), MUL, v('acc'), 'f30f58c1',
      STORE, v('vel3'))

    # The new value comes from the old one, with something that isn't a constant
    f('smooth', *uses('smooth'), LOAD, v('target'), SUB, v('cam'), MUL, c('eps'), ADD, v('cam'), STORE, v('cam'))
    f('movingAverage', *uses('average2'), 'f30f100d', v('avg'), 'f30f590d', c('decay'), LOAD, v('sample'), MUL,
      c('eps'), 'f30f58c8', 'f30f110d', v('avg'))
    f('fricVar', *uses('drag'), LOAD, v('vel4'), MUL, v('drag'), STORE, v('vel4'))
    f('addVar', *uses('kvar'), LOAD, v('pos4'), ADD, v('kvar'), STORE, v('pos4'))

    # A register that the call keeps on x64, so its value is still known after it
    call = ('e8', Rel('playSound')) if x64 else ()
    f('keptOverCall', *uses('kept'), 'f30f1035', v('gravity'), 'f30f5835', v('kvar'), *call, 'f30f5835', v('vg'),
      'f30f1135', v('vg'))

    # Some frames only
    f('nthAnd', MOV_EAX, v('frame'), '83e007', '750a', *set_flag)
    f('nthTest', 'f605', imm('frame', 1), '0f', '7507', '8305', imm('nthCount', 1), '01')
    f('nthModulo', MOV_EAX, v('frame'), '99', 'b90a000000', 'f7f9', '85d2', '750a', *set_flag)
    # Remainders as optimized code computes them, with a multiplication by a large number
    f('mod3', 'b856555555', 'f72d', v('frame'), '8bc2', 'c1e81f', '03d0', '8d0452', '3905', v('frame'), '750a',
      *set_flag)
    f('umod3', 'b8abaaaaaa', 'f725', v('frame'), 'd1ea', '8d0452', '3905', v('frame'), '750a', *set_flag)
    f('mod60', '8b0d', v('frame'), 'b889888888', 'f7e9', '03d1', 'c1fa05', '8bc2', 'c1e81f', '03d0', '6bc23c',
      '3bc8', '750a', *set_flag)
    f('sixths', 'b8abaaaa2a', 'f72d', v('frame'), '8bc2', 'c1e81f', '03d0', '8915', v('anim'))
    f('umodDiv', MOV_EAX, v('frame'), '31d2', 'b90a000000', 'f7f1', '85d2', '750a', *set_flag)
    # A part of each cycle, whose remainder is a subtraction compared with a constant
    f('phase', '8b0d', v('frame'), 'b867666666', 'f7e9', 'c1fa02', '8bc2', 'c1e81f', '03d0', '8d0492', '03c0',
      '2bc8', '83f905', '7d0a', *set_flag)
    # Frames since a moment
    f('cooldown', '8b0d', v('frame'), '8bc1', '2b05', v('last'), '83f81e', '7e0c', 'ff05', v('shots'), '890d',
      v('last'))
    f('early', MOV_EAX, v('frame'), '2b05', v('start'), '83f864', '7d0a', *set_flag)
    # The counter passed to another function
    if x64:
        f('passesFrame', '8b0d', v('frame'), 'e9', Rel('everySixteen'))
        f('everySixteen', 'f6c10f', '7507', '8305', imm('sixteenths', 1), '01')
    else:
        f('passesFrame', 'ff35', v('frame'), 'e8', Rel('everySixteen'), '83c404')
        f('everySixteen', 'f64424040f', '7507', '8305', imm('sixteenths', 1), '01')

    # Vector divisions, SSE and AVX
    f('divVector', 'f30f100d', v('dt'), '0fc6c900', '0f1005', v('vector'), '0f5ec1', '0f1105', v('vectorOut'))
    f('divWide', 'f30f1015', v('dt'), '0fc6d200', '0f280d', v('vector'), 'c5f05ec2', '0f1105', v('vectorOut2'))
    f('divTwice', LOAD, v('pos'), DIV, v('dt'), STORE, v('q1'), LOAD, v('vel'), DIV, v('dt'), STORE, v('q2'))
    f('truncUnsigned', MOV_EAX, v('dtMs'), '31d2', 'b90a000000', 'f7f1', ADD_FROM_EAX, v('timerU'))
    f('longSum', LOAD, v('dt'), *[part for i in range(40) for part in (ADD, v(f'term{i}'))], TO_INT, ADD_FROM_EAX,
      v('timerLong'))

    # A rounding function of the runtime, seen at the call
    image.function('roundNearest', 'f30f2dc0' if x64 else 'f30f2d442404', RET, export='lroundf')
    if x64:
        f('truncLround', '4883ec28', LOAD, v('dt'), MUL, c('k1000'), 'e8', Rel('roundNearest'), '4883c428',
          ADD_FROM_EAX, v('timerNear'))
    else:
        f('truncLround', FLD, v('dt'), FMUL, c('k1000'), '51', 'd91c24', 'e8', Rel('roundNearest'), '83c404',
          ADD_FROM_EAX, v('timerNear'))
    image.imported('lroundf')
    if x64:
        f('truncImportedRound', '4883ec28', LOAD, v('dt'), MUL, c('k1000'), 'ff15', Ref('__imp_lroundf'), '4883c428',
          ADD_FROM_EAX, v('timerSlotRound'))
    else:
        f('truncImportedRound', FLD, v('dt'), FMUL, c('k1000'), '51', 'd91c24', 'ff15', Ref('__imp_lroundf'), '83c404',
          ADD_FROM_EAX, v('timerSlotRound'))
    # A part of a library that Function ID would know, so the timestep isn't followed into it
    if x64:
        f('passesLibrary', '4883ec28', LOAD, v('dt'), 'e8', Rel('libraryLeaf'), '4883c428')
        f('libraryLeaf', MUL, c('k1000'), TO_INT, ADD_FROM_EAX, v('timerLibrary'))
    else:
        f('passesLibrary', 'ff35', v('dt'), 'e8', Rel('libraryLeaf'), '83c404')
        f('libraryLeaf', 'f30f10442404', MUL, c('k1000'), TO_INT, ADD_FROM_EAX, v('timerLibrary'))

    # A constant per call in a function that gets the timestep and reads no global of it
    if x64:
        f('passesStep', '4883ec28', LOAD, v('dt'), 'e8', Rel('countsPerCall'), '4883c428')
        f('countsPerCall', MUL, v('gain'), ADD, v('clean6'), STORE, v('clean6'), '8305', imm('calls', 1), '01')
    else:
        f('passesStep', 'ff35', v('dt'), 'e8', Rel('countsPerCall'), '83c404')
        f('countsPerCall', 'f30f10442404', MUL, v('gain'), ADD, v('clean6'), STORE, v('clean6'), '8305',
          imm('calls', 1), '01')
    # The first parameter is never used
    if x64:
        f('unusedFirst', LOAD, v('pos'), 'f30f5ec1', STORE, v('quotient2'))
    else:
        f('unusedFirst', LOAD, v('pos'), 'f30f5e442408', STORE, v('quotient2'))

    if not x64:
        # The conversion that x87 code calls, in the file and imported, and one that only the user can name
        image.function('ftolNamed', '83ec04', 'db1c24', '58', '99', RET, export='__ftol2_sse')
        f('ftol', 'f30f2c442404', '8305', imm('ownFtol', 1), '01')
        f('passesOwnFtol', 'ff35', v('dt'), 'e8', Rel('ftol'), '83c404')
        f('truncFtol', FLD, v('dt'), FMUL, c('k1000'), 'e8', Rel('ftolNamed'), ADD_FROM_EAX, v('timerFtol'))
        image.imported('_ftol')
        image.function('ftolThunk', 'ff25', Ref('__imp__ftol'), export=False)
        f('truncImport', FLD, v('dt'), FMUL, c('k1000'), 'e8', Rel('ftolThunk'), ADD_FROM_EAX, v('timerImport'))
        image.imported('_ftol2')
        f('truncImportSlot', FLD, v('dt'), FMUL, c('k1000'), 'ff15', Ref('__imp__ftol2'), ADD_FROM_EAX,
          v('timerSlot'))

        # The routines of compilers, which no name gives away, and others that look like them
        def calls(caller, routine):
            f(caller, FLD, v('dt'), FMUL, c('k1000'), 'e8', Rel(routine), ADD_FROM_EAX, v(f'timer_{caller}'))

        routines = {
            # _ftol of Visual C++ 6
            'truncVc6': ('55', '8bec', '83c4f4', '9b', 'd97dfe', '9b', '668b45fe', '80cc0c', '668945fc', 'd96dfc',
                         'df7df4', 'd96dfe', '8b45f4', '8b55f8', 'c9', 'c3'),
            # __ftol2, which corrects the rounding of FISTP by the difference it made
            'truncFtol2': ('55', '8bec', '83ec20', '83e4f0', 'd9c0', 'd9542418', 'df7c2410', 'df6c2410', '8b542418',
                           '8b442410', '85c0', '743c', 'dee9', '85d2', '791e', 'd91c24', '8b0c24', '81f100000080',
                           '81c1ffffff7f', '83d000', '8b542414', '83d200', 'eb2c', 'd91c24', '8b0c24',
                           '81c1ffffff7f', '83d800', '8b542414', '83da00', 'eb14', '8b542414', 'f7c2ffffff7f',
                           '75b8', 'd95c2418', 'd95c2418', 'c9', 'c3'),
            # __ftol2_sse, which goes to __ftol2 on a processor without SSE2
            'truncFtol2Sse': ('833d', Ref('sse2', 1), '00', '0f84', Rel('rt_truncFtol2'), '55', '8bec', '83ec08',
                              '83e4f8', 'dd1c24', 'f20f2c0424', 'c9', 'c3'),
            # A conversion for a processor that is known to have SSE2
            'truncSse2Only': ('83ec08', 'dd1c24', 'f20f2c0424', '83c408', 'c3'),
            # @TRUNC and @ROUND of Delphi
            'truncDelphi': ('83ec0c', '9bd93c24', '9bd97c2402', '9b', '66814c2402000f', 'd96c2402', 'df7c2404', '9b',
                            'd92c24', '59', '58', '5a', 'c3'),
            'truncRounding': ('83ec08', 'df3c24', '9b', '58', '5a', 'c3'),
            # As the __ftol2_sse of current Visual C++, a jump to a routine that converts 32 bits with FISTTP, or
            # works them out from the bits of the number on an older processor
            'truncByBits': ('e9', Rel('byBits')),
            # __ftoul2 of Visual C++ 2022, which compares with zero before it takes the number, and
            # __ftoul2_legacy, which goes to it or to __ftol2 by the size of the number
            'truncFtoul2': (
                '833d', Ref('isa', 1), '02', '7c45', 'd9ee', 'dfe9', '7a32', '771f', 'd905', Ref('two63'), 'dfe9',
                '7633', '8bcc', '83c4f8', '83e4f8', 'dd0c24', '8b0424', '8b542404', '8be1', 'c3', 'd9e1', 'd9e8',
                'dfe9', '7609', 'db4c24fc', '33c0', '33d2', 'c3', 'd81d', Ref('notNumber'), 'b8ffffffff', '99', 'c3',
                '55', '8bec', '83c4f0', '83e4f0', 'd9c0', 'db3c24', '8b0424', '8b542404', '0fb74c2408', '0fbaf10f',
                '722e', '6681f9ff3f', '722e', '85d2', '7934', '6681f93f40', '732d', '66f7d9', '6681c13e40', 'd9fc',
                'ddd8', '80f920', '7204', '8bc2', '33d2', '0fadd0', 'd3ea', 'c9', 'c3', '6681f9ff3f', '730a', 'd9fc',
                'ddd8', '33c0', '33d2', 'c9', 'c3', 'd81d', Ref('notNumber'), 'c9', 'b8ffffffff', '99', 'c3'),
            'truncFtoul2Legacy': ('50', 'd91424', '9b', '58', '3d0000805f', '0f83', Rel('rt_truncFtol2'), 'e9',
                                  Rel('rt_truncFtoul2')),
            # A conversion whose EAX is corrected with ADC on every path
            'truncCorrected': ('83ec08', 'df3c24', '8b0424', '8b542404', '83d000', '83d200', '83c408', 'c3'),
        }
        # The routines of SSE2 code, with the number in XMM0. Those of Visual C++ 2022 use AVX-512 on a processor
        # that has it, and convert with CVTTSS2SI or from the bits of the number on the others
        xmm = {
            # _ftol3
            'truncFtol3': ('f605', Ref('cpu', 1), '20', '7516', 'c4e27918c0', '62f17d087ac0', 'c5f97ec0',
                           'c4e37916c201', 'c3', '660f7ec0', '99', 'd1e0', '3d0000009e', '7306', 'f30f2cc0', '99',
                           'c3', 'ba00000080', '33c0', 'c3'),
            # _ftoui3, whose result is 32 bits
            'truncFtoui3': ('f605', Ref('cpu', 1), '20', '7507', '62f17e0878c0', 'c3', '660f7ec0', 'd1e0',
                            '3d0000009e', '7305', 'f30f2cc0', 'c3', '33c0', '48', 'c3'),
            # _dtol3 on a processor without AVX-512, which calls a part of itself for a large number
            'truncDtol3': ('8bcc', '83c4f8', '83e4f8', 'f20f110424', '8b0424', '8b542404', '8be1', '0fbaf21f',
                           '81fa0000e041', '7306', 'f20f2cc0', '99', 'c3', 'e8', Rel('getBits'), 'f7d8', 'c3'),
            # _dtoul3_legacy
            'truncDtoul3Legacy': ('83c4f8', 'f20f110424', '8b542404', '83c408', '81fa0000e041', '7307', 'f20f2cc0',
                                  '33d2', 'c3', 'b8ffffffff', '99', 'c3'),
            # _ftol3_fast, with a long NOP, which names memory that it doesn't touch
            'truncFtol3Fast': ('0f1f4000', '0f2e05', Ref('two63'), '7306', 'f30f2cc0', '99', 'c3', '33c0', 'ba00000080',
                               'c3'),
        }
        image.function('getBits', '89d1', 'c1e914', '89c2', 'c3', export=False)
        v('isa')
        v('notNumber')
        v('two63')
        image.function('byBits', '833d', Ref('isa', 1), '02', '7c08', '83ec04', 'db0c24', '58', 'c3', '83ec0c',
                       'd9c0', 'db3c24', '8b442404', '83c40c', '85c0', '7907', 'd9fc', 'ddd8', 'd1e8', 'c3', 'd81d',
                       Ref('notNumber'), 'b800000080', 'c3', export=False)
        v('sse2')
        v('stored64')
        for caller, code in {**routines, **NOT_CONVERSIONS}.items():
            image.function(f'rt_{caller}', *code, export=False)
            calls(caller, f'rt_{caller}')
        v('cpu')
        v('copied2')
        v('volume')
        v('volumeRaw')

        def calls_xmm(caller, routine):
            # cvtss2sd for the routines that take a double
            widen = ('f30f5ac0',) if 'dtol' in caller.lower() or 'dtoul' in caller.lower() else ()
            f(caller, LOAD, v('dt'), MUL, c('k1000'), *widen, 'e8', Rel(routine), ADD_FROM_EAX, v(f'timer_{caller}'))

        for caller, code in {**xmm, **NOT_XMM_CONVERSIONS}.items():
            image.function(f'rt_{caller}', *code, export=False)
            calls_xmm(caller, f'rt_{caller}')
        # Known by its name alone, since it changes XMM0 before it converts, and one that only ftol: names
        image.function('__dtol3', 'f20f5ac0', 'f30f2cc0', '99', RET)
        calls_xmm('truncNamedDtol3', '__dtol3')
        image.function('hiddenXmm', 'f20f5ac0', 'f30f2cc0', '99', RET, export=False)
        calls_xmm('truncHiddenDtol', 'hiddenXmm')
    # What the candidates are chosen from. Counters read by remainders and masks, a value that no code counts
    # and reads of the timestep in other forms
    f('countTicks', MOV_EAX, v('ticks'), 'ffc0', MOV_FROM_EAX, v('ticks'))
    f('everyThirdTick', 'b856555555', 'f72d', v('ticks'), MOV_FROM_EAX, v('third2'))
    f('tickByte', MOV_EAX, v('ticks'), '83e03f', MOV_FROM_EAX, v('low'))
    for name in ('laps', 'beats', 'waves'):
        f(f'count_{name}', 'ff05', v(name))
        f(f'mask_{name}', MOV_EAX, v(name), '83e03f', MOV_FROM_EAX, v('low'))
    f('setCookie', MOV_EAX, v('input'), MOV_FROM_EAX, v('cookie'))
    f('mixCookie', MOV_EAX, v('cookie'), '83e03f', MOV_FROM_EAX, v('mixed'))
    f('scaleMs', '660f6e0d', v('dtMs'), '0f5bc9', 'f30f590d', c('k001'), 'f30f110d', v('seconds'))
    # An unsigned time goes through a register into an XMM one
    f('scaleMovd', MOV_EAX, v('dtMs'), '660f6ec8', '0f5bc9', 'f30f590d', c('k001'), 'f30f110d', v('seconds3'))
    f('scaleCvtsi', MOV_EAX, v('dtMs'), 'f3480f2ac8' if x64 else 'f30f2ac8', 'f30f590d', c('k001'), 'f30f110d',
      v('seconds4'))
    f('scaleMsSpilled', 'db05', v('dtMs'), '51', 'd91c24', 'd90424', FMUL, c('k001'), FSTP, v('seconds2'), '59')
    # A register loaded before a call doesn't keep the value, so its product is of something else
    for name in ('handedOn', 'handedOn2'):
        if x64:
            f(name, '4883ec28', LOAD, v('handed'), 'e8', Rel('playSound'), MUL, c('half'), STORE, v(name + 'Out'),
              '4883c428')
        else:
            f(name, LOAD, v('handed'), 'e8', Rel('playSound'), MUL, c('half'), STORE, v(name + 'Out'))
    f('scaleInt', FLD, c('half'), 'da0d', v('scale'), FSTP, v('scaled'), FLD, c('half'), 'da0d', v('scale'), FSTP,
      v('scaled2'))
    for name in ('farProduct', 'farProduct2'):
        f(name, LOAD, v('far'), MOV_EAX, v('input'), MOV_EAX, v('input'), MOV_EAX, v('input'), MOV_EAX, v('input'),
          MUL, c('half'), STORE, v(name + 'Out'))

    # The timestep passed as a parameter, directly and through a thunk and a second function
    if x64:
        f('passes', '4883ec28', LOAD, v('dt'), 'e8', Rel('takesStep'), '4883c428')
        f('takesStep', 'f30f100d', v('pos'), 'f30f5ec8', 'f30f110d', v('quotient'))
        f('passesOn', '4883ec28', LOAD, v('dt'), 'e8', Rel('thunk'), '4883c428')
        image.function('thunk', 'e9', Rel('middle'))
        f('middle', '4883ec28', MUL, c('one'), 'e8', Rel('leaf'), '4883c428')
        f('leaf', MUL, c('k1000'), TO_INT, ADD_FROM_EAX, v('timerLeaf'))
        f('consumes', 'f30f590d', c('k1000'), 'f30f2cc1', '01c8', MOV_FROM_EAX, v('timerArg'))
        f('passesClean', '4883ec28', LOAD, v('dt'), 'e8', Rel('integrates'), '4883c428')
        f('integrates', MUL, v('gain'), ADD, v('clean5'), STORE, v('clean5'))
    else:
        f('passes', 'ff35', v('dt'), 'e8', Rel('takesStep'), '83c404')
        f('takesStep', LOAD, v('pos'), 'f30f5e442404', STORE, v('quotient'))
        f('passesOn', 'ff35', v('dt'), 'e8', Rel('thunk'), '83c404')
        image.function('thunk', 'e9', Rel('middle'))
        f('middle', 'ff742404', 'e8', Rel('leaf'), '83c404')
        f('leaf', 'f30f10442404', MUL, c('k1000'), TO_INT, ADD_FROM_EAX, v('timerLeaf'))
        f('consumes', '8b442404', 'f30f10442408', MUL, c('k1000'), 'f30f2cc8', '01c8', MOV_FROM_EAX, v('timerArg'))
        f('passesClean', 'ff35', v('dt'), 'e8', Rel('integrates'), '83c404')
        f('integrates', 'f30f10442404', MUL, v('gain'), ADD, v('clean5'), STORE, v('clean5'))

    # Correct code
    f('integrate', LOAD, v('gain'), MUL, v('dt'), ADD, v('clean1'), STORE, v('clean1'))
    f('integrateX87', FLD, v('gain'), FMUL, v('dt'), FADD, v('clean2'), FSTP, v('clean2'))
    f('flip', LOAD, v('vel'), MUL, c('minusOne'), STORE, v('vel'), *uses('flip'))
    f('turns', LOAD, v('angle2'), SUB, c('twopi'), STORE, v('angle2'), LOAD, v('heading'), ADD, c('degrees'),
      STORE, v('heading'), *uses('turns'))
    f('turnUnits', '8105', imm('units', 4), '00000100', *uses('units'))
    f('identity', LOAD, v('same'), MUL, c('one'), STORE, v('same'), *uses('identity'))
    f('negate', FLD, v('sign'), 'd9e0', FSTP, v('sign'), *uses('sign'))
    f('clampStep', LOAD, v('dt'), '0f2f05', c('maxStep'), '7608', LOAD, c('maxStep'), STORE, v('dt'))
    f('convertStep', LOAD, v('dt'), MUL, c('k001'), STORE, v('dt'))
    f('countFrames', 'ff05', v('frame'))
    f('halfStep', LOAD, v('dt'), DIV, c('two'), STORE, v('halved'))
    f('mirror', LOAD, c('hundred'), SUB, v('mx'), STORE, v('mx'), *uses('mirror'))
    f('inverse', LOAD, c('hundred'), DIV, v('iv'), STORE, v('iv'), *uses('inverse'))
    f('fall', LOAD, v('vy'), ADD, v('gravity'), STORE, v('vy'), *uses('fall'))
    f('halfTurns', *uses('halves'), LOAD, v('a3'), SUB, c('pi'), STORE, v('a3'), LOAD, v('a4'), ADD, c('halfpi'),
      STORE, v('a4'), LOAD, v('a9'), ADD, c('halfDegrees'), STORE, v('a9'), LOAD, v('a10'), ADD, v('zero'), STORE, v('a10'))
    # The old value turned over, which is not scaled by the constant
    f('reflect', *uses('reflected'), LOAD, c('hundred'), SUB, v('rx'), MUL, c('half'), STORE, v('rx'))
    # Comparisons of subtractions that are not the frames since a moment
    f('spread', *uses('spreading'), MOV_EAX, v('s1'), '2b05', v('s2'), '83f81e', '7e0a', *set_flag)
    f('dueSoon', MOV_EAX, v('frame'), '8b0d', v('a7'), '030d', v('a8'), '2bc1', '83f81e', '7e0a', *set_flag)
    # A value read through a pointer doesn't come from the timestep, even when the index does
    if x64:
        f('lookup', '486305', v('dtMs'), '488d0d', v('table'), LOAD, v('pos'), 'f30f5e0481', STORE, v('looked'))
    else:
        f('lookup', MOV_EAX, v('dtMs'), LOAD, v('pos'), 'f30f5e0485', v('table'), STORE, v('looked'))
    # The factor comes from a call that shows no argument, as maths routines often do
    if x64:
        f('factor', LOAD, v('factorValue'))
        f('smoothByCall', *uses('hidden'), '4883ec28', 'e8', Rel('factor'), '4883c428', MUL, v('hv'), STORE, v('hv'))
    else:
        f('factor', FLD, v('factorValue'))
        f('smoothByCall', *uses('hidden'), 'e8', Rel('factor'), 'd80d', v('hv'), FSTP, v('hv'))
    # The same with the values in XMM registers, which 32-bit code passes without the decompiler seeing it
    f('readsEcx', '89c8')
    f('smoothByRegister', *uses('byRegister'), LOAD, v('factorValue'), 'b901000000', 'e8', Rel('readsEcx'), MUL, v('hv2'),
      STORE, v('hv2'))
    f('lateFrame', '833d', imm('frame', 1), '64', '7e0a', *set_flag)
    f('wholeScore', LOAD, v('score'), TO_INT, MOV_FROM_EAX, v('shown'), *uses('score'))
    f('average', MOV_EAX, v('events'), '99', 'f73d', v('count'), MOV_FROM_EAX, v('mean'), *uses('average'))

    # Defects that the audit says it can't see
    f('addsBlind', '8305', imm('blind', 1), '01')
    f('soundEveryCall', *uses('sound'), MOV_EAX, v('playing'), '85c0', '7405', 'e8', Rel('playSound'))
    f('playSound', 'c705', imm('sound', 4), '01000000')
    f('roundsState', LOAD, v('stored'), TO_INT, 'f30f2ac0', STORE, v('stored'), *uses('stored'))
    # Not a sum over the frames, since it starts again from the timestep. The call keeps the two writes apart
    f('offsetStep', LOAD, v('dt'), STORE, v('padded'), 'e8', Rel('playSound'), LOAD, v('padded'), ADD, c('half'),
      STORE, v('padded'))
    f('threshold',LOAD, v('slow'), MUL, v('dt'), '0f2f05', c('eps'), '730a', 'c705', imm('slow', 4), '00000000')
    f('callsHelper', FLD, v('dt'), FMUL, c('k1000'), 'e8', Rel('toInt'), ADD_FROM_EAX, v('timerHelper'))
    f('toInt', FISTP, v('converted'), MOV_EAX, v('converted'))
    f('keepsStep', LOAD, v('dt'), STORE, v('stepCopy'))
    f('readsCopy', LOAD, v('pos'), DIV, v('stepCopy'), STORE, v('copied'))

    # A function of another file, which gets the timestep and can't be followed
    image.imported('Wait')
    image.function('importThunk', 'ff25', Ref('__imp_Wait'), export=False)
    if x64:
        f('passesAway', '4883ec28', LOAD, v('dt'), 'e8', Rel('importThunk'), '4883c428')
    else:
        f('passesAway', 'ff35', v('dt'), 'e8', Rel('importThunk'), '83c404')

    # Reported although nothing is wrong
    f('showRate', LOAD, c('one'), DIV, v('dt'), TO_INT, MOV_FROM_EAX, v('fpsText'))
    f('fixedStep', MOV_EAX, v('accumulated'), '0305', v('dtMs'), '99', 'b910000000', 'f7f9', MOV_FROM_EAX,
      v('steps'), '8915', v('accumulated'))
    f('once', *uses('once'), MOV_EAX, v('died'), '85c0', '7407', '8305', imm('deaths', 1), '01')
    f('loop', *uses('loop'), '31c9', 'ff05', v('sum'), 'ffc1', '83f908', '7cf3')

    if not x64:
        # More instructions than the decompiler takes, so that one function fails on purpose. Only one run
        # reads it, since the decompiler needs seconds to give up
        f('huge', '4048' * 51000)
        # More sums than the audit follows, and only one run reads them
        f('chain', LOAD, v('dtLong'), *(ADD, v('gain')) * 4100, TO_INT, MOV_FROM_EAX, v('chained'))
        # A short function that the decompiler follows into a longer one, as it follows a handler of an
        # interpreter into the others. The longer one is read with the limit of the decompiler
        f('entersLong', MOV_FROM_EAX, v('stuck'), '85c9', '0f84', Rel('longBody'))
        f('mask_stuck', *(MOV_EAX, v('stuck'), '83e03f', MOV_FROM_EAX, v('low')) * 5)
        f('longBody', '4048' * 3000)
    return image


# Marks a function as Function ID does, which needs a real library to happen by itself
MARK_LIBRARY = """
import ghidra.app.script.GhidraScript;

public class MarkLibrary extends GhidraScript {
    @Override
    protected void run() throws Exception {
        for (String address : getScriptArgs()) {
            currentProgram.getBookmarkManager().setBookmark(toAddr(address), "Analysis",
                "Function ID Analyzer", "Library Function");
        }
    }
}
"""


class AuditCase:
    """Runs once per architecture, several audits in one analysis, and the tests read the reports."""

    x64 = False
    REFUSED = {
        'kind': ['other:{dt}'], 'colon': ['dt'], 'text': ['dt:zz'], 'memory': ['dt:0x10'], 'empty': ['dt:{dt}+'],
        'range': ['dt:0x1234567890abcdef01'], 'frameParameter': ['frame:{consumes}@1'], 'middle': ['dt:{inside}@1'],
        'number': ['dt:{consumes}@x'], 'negative': ['dt:{consumes}@-1'], 'second': ['dt:{dt}', 'frame:nothing'],
        'code': ['dt:{consumes}'], 'external': ['dt:{importThunk}@0'], 'frameCode': ['frame:{consumes}'],
        'twoParameters': ['dt:{consumes}@1@2'], 'longNumber': ['dt:{consumes}@9999999999'], 'ftolData': ['ftol:{dt}'],
        'ftolMiddle': ['ftol:{inside}'],
    }

    @classmethod
    def setUpClass(cls):
        cls.project = project = Project()
        cls.addClassCleanup(project.cleanup)
        image = cls.image = program(cls.x64)
        exe = project.write(f'made{64 if cls.x64 else 32}.exe', image)
        places = {name: image.hex(name) for name in ('dt', 'dtMs', 'frame', 'consumes', 'unused', 'importThunk',
                                                     'unusedFirst', 'libraryLeaf')}
        if not cls.x64:
            places.update(ftolNamed=image.hex('ftolNamed'), dtol3=image.hex('__dtol3'))
        places['inside'] = f'0x{image.address("consumes") + 1:x}'
        runs = {
            'candidates': [],
            'main': ['dt:{dt}+{dtMs}+{consumes}@1', 'frame:{frame}'],
            'again': ['dt:{dt}+{dtMs}+{consumes}@1', 'frame:{frame}'],
            'seconds': ['dt:{dt}'],
            'parameter': ['dt:{consumes}@1'],
            'frameOnly': ['frame:{frame}'],
            'warned': ['dt:{consumes}@7+{unused}'],
            'types': ['dt:{consumes}@0+{unusedFirst}@0'],
            **cls.REFUSED,
        }
        if not cls.x64:
            places.update(huge=image.hex('huge'), toInt=image.hex('toInt'), entersLong=image.hex('entersLong'),
                          longBody=image.hex('longBody'))
            runs['unreadable'] = ['dt:{huge}@0+{entersLong}@0+{longBody}@0']
            places.update(hiddenXmm=image.hex('hiddenXmm'), dtLong=image.hex('dtLong'))
            runs['chain'] = ['dt:{dtLong}']
            runs['named'] = ['dt:{dt}', 'ftol:{toInt}+{hiddenXmm}']
        mark = project.path / 'MarkLibrary.java'
        mark.write_text(MARK_LIBRARY, encoding='utf-8')
        # A library has these names on functions whose code alone wouldn't tell
        library = ['libraryLeaf'] + ([] if cls.x64 else ['ftolNamed', 'dtol3'])
        options = ['-postScript', mark.name, *(places[name] for name in library)]
        for name, arguments in runs.items():
            options += ['-postScript', 'AuditTimestep.java', project.path / f'{name}.txt',
                        *(argument.format(**places) for argument in arguments)]
        options += ['-postScript', 'AuditTimestep.java']
        options += ['-postScript', 'AuditTimestep.java', f'dt:{places["dt"]}']
        cls.log = project.headless(exe, *options, scripts=[project.path])

    def text(self, run):
        return (self.project.path / f'{run}.txt').read_text(encoding='utf-8')

    def report(self, run):
        """The (function, kind, detail) rows, with the names of the globals in place of their addresses."""
        symbols = {address: name for name, address in self.image.addresses.items()}
        sections, rows, kind, lines = {}, [], None, []
        for line in self.text(run).splitlines():
            if line.startswith('# '):
                continue
            self.assertFalse(sections and line.startswith('#'), line)
            if not line.startswith('  '):
                count, kind = line.split()
                sections[kind], lines = int(count), []
                continue
            lines.append(line)
            self.assertEqual(lines, sorted(lines))
            found = re.fullmatch(r'  (\S+) 0x([0-9a-f]+)(?:  (.*))?', line)
            self.assertIsNotNone(found, line)
            function, at, detail = found[1], int(found[2], 16), found[3] or ''
            start = self.image.address(function)
            self.assertTrue(at >= start, line)
            detail = re.sub(r'\[0x([0-9a-f]+)\]', lambda m: f'[{symbols.get(int(m[1], 16), m[1])}]', detail)
            detail = re.sub(r'^[^\[ ]+\+0x', 'field+0x', detail)
            # The line of several places gives the first address and then the others
            also = re.search(r'(?:^|  )\((\d+) places, also (.*)\)$', detail)
            if also:
                others = [int(other, 16) for other in also[2].split(', ')]
                self.assertEqual(len(others), int(also[1]) - 1)
                self.assertEqual(others, sorted(others))
                self.assertGreater(others[0], at)
                detail = detail[:also.start()] + ('  ' if also.start() else '') + f'({also[1]} places)'
            else:
                self.assertNotIn(' places', detail, line)
            rows.append((function, kind, detail))
        self.assertEqual(list(sections), ['DIV', 'TRUNC', 'NTH', 'STEP', 'FEEDBACK', 'FAILED'])
        self.assertEqual(sections, {kind: sum(row[1] == kind for row in rows) for kind in sections})
        return rows

    def assert_rows(self, run, want):
        rows = [row for row in self.report(run) if row[1] != 'FAILED']
        self.assertEqual(sorted(rows), sorted(want))

    def test_no_script_failed(self):
        self.assertNotIn('SCRIPT ERROR', self.log)

    def test_every_known_pattern(self):
        self.assert_rows('main', DEFECTS | FALSE_ALARMS | (set() if self.x64 else ROUTINES))

    def test_the_same_report_every_time(self):
        self.assertEqual(self.text('main'), self.text('again'))

    def test_integer_time_is_a_second_place(self):
        want = {row for row in DEFECTS | FALSE_ALARMS if row[1] != 'NTH'} - INTEGER_TIME - {('consumes', 'TRUNC', '')}
        # Without the frame counter, its increment is one more constant added per call
        self.assert_rows('seconds', want | {('tick', 'STEP', '[frame] += 1')} | (set() if self.x64 else ROUTINES))

    def test_parameter_alone(self):
        self.assert_rows('parameter', {('consumes', 'TRUNC', '')})

    def test_frame_counter_alone(self):
        self.assert_rows('frameOnly', {row for row in DEFECTS if row[1] == 'NTH'})

    def test_every_function_was_read(self):
        self.assertEqual([row for row in self.report('main') if row[1] == 'FAILED'], [])

    def test_candidates(self):
        symbols = {address: name for name, address in self.image.addresses.items()}
        lines = self.text('candidates').splitlines()
        counters = lines.index('frame counter candidates, by reads masked with 2^n-1 or divided')
        self.assertEqual(lines[0], 'timestep candidates, by multiplications')

        def listed(part):
            found = [re.fullmatch(r'  0x([0-9a-f]+)  (\d+) .*, read by (\d+) functions, written by (\d+)', line)
                     for line in part]
            return [(symbols[int(line[1], 16)], int(line[2])) for line in found]

        steps = listed(lines[1:counters - 1])
        self.assertEqual(steps[0][0], 'dt')
        self.assertTrue(lines[1].endswith('written by 3'))
        # dtMs is converted to a float before its products, in place, after a MOVD or with CVTSI2SS from a register,
        # and far is loaded some instructions before.
        # far and scale tie and far is read by more functions, as vel is read by more than drag
        self.assertEqual(steps[1:], [('dtMs', 4), ('far', 2), ('scale', 2), ('vel', 1), ('drag', 1)])
        self.assertEqual(lines[counters - 1], '  and 12 more')
        # On x64 the mask that follows the tail call of passesFrame counts as one more read
        self.assertEqual(listed(lines[counters + 1:counters + 5]),
                         [('frame', 10 if self.x64 else 9), ('ticks', 2), ('laps', 2), ('beats', 2)])
        # Four are enough, so waves is left with the ones that are masked and written but never added one
        rest = [f'  and {5 if self.x64 else 6} more that were not checked for a sum of one']
        if not self.x64:
            rest.append(f'  what entersLong {self.image.hex("entersLong")} sums is not known, since it could not be decompiled')
        self.assertEqual(lines[counters + 5:], rest)

    def test_refused_arguments_write_nothing(self):
        for name in self.REFUSED:
            with self.subTest(name):
                self.assertFalse((self.project.path / f'{name}.txt').exists())
        # Also a run with no arguments and one that forgot the file to write
        self.assertEqual(self.log.count('AuditTimestep.java> usage:'), len(self.REFUSED) + 2)
        self.assertNotIn('InvalidPathException', self.log)
        for message in ('expected dt:PLACE, frame:PLACE or ftol:ADDRESS', 'is not an address of this program',
                        'is not in the memory of the program', 'only dt takes a parameter',
                        'expected FUNCTION@NUMBER', 'is code, give a parameter', 'is code, give the address of a global',
                        'is in another file', 'where a routine of a 32-bit x86 program starts'):
            self.assertIn(message, self.log)

    def test_the_report_keeps_the_notes(self):
        unused = self.image.hex('unused')
        self.assertIn(f'# no code refers to {unused}', self.text('warned').splitlines())
        self.assertIn(f'# unusedFirst {self.image.hex("unusedFirst")} never uses parameter 0',
                      self.text('types').splitlines())

    def test_places_that_find_nothing_are_warned(self):
        self.assert_rows('warned', set())
        self.assertIn('has no parameter 7', self.log)
        self.assertIn(f'no code refers to {self.image.hex("unused")}', self.log)

    def test_given_parameters_are_described(self):
        consumes, unused = (f'{name} {self.image.hex(name)}' for name in ('consumes', 'unusedFirst'))
        self.assertRegex(self.log, rf'AuditTimestep: {consumes} is \S+ \(.+, float \S+\)')
        self.assertIn(f'{consumes} takes parameter 0 as ', self.log)
        self.assertIn(', not as a floating point number', self.log)
        self.assertIn(f'{unused} never uses parameter 0', self.log)


@needs_ghidra
class AuditTimestepX86Test(AuditCase, unittest.TestCase):
    def test_many_routines_share_one_line(self):
        notes = re.findall(r'AuditTimestep: (.*) are read as conversions to an integer', self.log)
        self.assertEqual({len(note.split(', ')) for note in notes}, {8})
        for note in notes:
            self.assertRegex(note, r' and \d+ more$')
        self.assertNotIn(' is read as a conversion', self.log)
        # An imported routine is named without an address
        self.assertNotIn('0xEXTERNAL', self.log)

    def test_a_routine_the_user_names_converts(self):
        rows = self.report('named')
        self.assertIn(('callsHelper', 'TRUNC', ''), rows)
        self.assertIn(('truncFtol', 'TRUNC', ''), rows)
        self.assertIn(('truncHiddenDtol', 'TRUNC', ''), rows)

    def test_a_function_that_could_not_be_read_is_listed(self):
        rows = self.report('unreadable')
        self.assertEqual(sorted(row[:2] for row in rows), [('entersLong', 'FAILED'), ('huge', 'FAILED')])
        for row in rows:
            self.assertIn('maximum allowable instructions', row[2])

    def test_a_value_that_was_followed_only_in_part_is_said(self):
        note = 'computes a value in too many steps to follow, so a use of the timestep or of the frame counter can be missing'
        self.assertIn(f'# chain {self.image.hex("chain")} {note}', self.text('chain').splitlines())
        self.assertNotIn(note, self.text('main'))


@needs_ghidra
class AuditTimestepX64Test(AuditCase, unittest.TestCase):
    x64 = True
    REFUSED = AuditCase.REFUSED | {'ftolWide': ['ftol:{consumes}']}


if __name__ == '__main__':
    unittest.main()
