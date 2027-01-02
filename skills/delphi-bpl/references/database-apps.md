# Database applications

Read this when a Delphi program keeps its rules in a database and you need to know which screen edits a
column, which query reads it, or which setting wins when several of them can supply the same value.

In these programs a large part of the behaviour is often declared in the form and data module resources
(queries, field definitions, bindings between controls and fields) rather than written as code. Read
those resources early, because they are cheap and specific. Treat what they say as static evidence of the
design-time state. Code can replace a query, rebind a control or create fields at run time, and the
database can change values behind the program's back, so confirm any conclusion that someone will act on
in the code or in the data.

## From a column to the screen and the code

1. **Look for the column in the literals.** `strings -a app.exe | grep -i COLUMN_NAME` (or
   `bpl-xref strings`) finds the queries and component names that spell it out. It misses SQL that is
   built at run time, read from a file or a table, or kept in the database, so a column with no hit can
   still be used.

2. **Read the queries in the resources.** Datasets keep their SQL in string list properties of the DFM,
   so `bpl-xref dfm app.exe TDMORDERS` prints it as text. The property depends on the component library.
   `SQL.Strings` is used by most query components, `CommandText` by ADO, and `SelectSQL`, `InsertSQL`,
   `UpdateSQL`, `DeleteSQL` and `RefreshSQL` by libraries that keep one statement per operation. A
   separate update component (`TUpdateSQL` and similar) holds the write statements of a read-only query.
   Precedence is often written in the SQL, with `COALESCE`, `CASE`, `FIRST 1 ... ORDER BY` on a priority
   column, or a `LEFT JOIN` per optional filter. When a query has that shape it is a strong lead, as long
   as the code doesn't change the SQL or its parameters before opening it.

3. **Map dataset fields to tables and columns.** Persistent fields are child objects of the dataset in
   the DFM. `FieldName` is the name in the result set. `Origin` usually holds `TABLE.COLUMN`, but it is a
   design-time property that some libraries fill on their own, others leave empty and a developer can
   edit, and a column read through a view, an expression or an alias may not show its real source. Two
   fields with the same `Origin` and different names are worth a look, since the query may read the
   column through two joins or aliases, but they can also be the same value fetched twice.
   The IDE names a persistent field after its dataset plus the field name (`qryOrdersCUSTOMER_ID`), which
   is a hint about the owner, not proof. The DFM nesting is what shows which dataset holds the field.

4. **Find the screen that edits the column.** Data-aware controls bind with `DataSource` and `DataField`.
   Lookup controls add `ListSource`, `KeyField` and `ListField`, and the dataset behind `ListSource`
   often filters the choices (an `ACTIVE = 1` condition in its SQL explains a value missing from the list).
   A `DataSource` names its dataset in `DataSet`, which can point to another module (`DMOrders.qryOrders`).
   The control's parent chain gives the page, tab and group box, and their `Caption` values give the path
   a user follows. Code can also assign `DataSource`, `DataField` or the dataset at run time, or create the
   control itself, so a binding missing from the DFM can still exist when the program runs.

5. **Find the menu entry.** Programs with many screens often open them through actions. The action's
   `Caption` is what the menu shows and its `OnExecute` is the handler. When no `TMenuItem` names the
   action in its `Action` property, the menu may come from an action manager or be built at run time, so
   start from the action and not from the menu.

6. **Find the code that reaches the field object.** Code usually reaches a persistent field through the
   published field of its data module or form, not through its name, so `bpl-xref str` can report the
   field name with no references. Take the offset from `bpl-xref vmt app.exe TDMOrders`
   (`+0x3a8 qryOrdersCUSTOMER_ID: TStringField`) and search for instructions with that displacement
   (`mov reg, [reg + 0x3a8]`, bytes `8B` plus a ModRM byte plus the 4-byte offset). A byte search only
   gives candidates. Any class can have a field at the same offset, and the bytes can sit inside another
   instruction or in data. Keep a hit only after decoding from a known function start shows the instruction
   at that address, and after tracing the base register back to an instance of the class. Data modules and
   auto-created forms usually live in a global variable, so the base often comes from
   `mov eax, [global]` or from a register that holds the address of that global. Code that looks the
   field up with `FieldByName('CUSTOMER_ID')` or through `Fields[i]` doesn't touch the offset at all, so
   search the column name as well.

7. **Read the value calls.** Loading the field object only gets a pointer. The value is read or written
   through virtual calls on it (`mov ecx, [eax]; call dword [ecx + slot]`), such as the getters and
   setters of `AsString`, `AsInteger` and `IsNull`. The VMT of the field class in the same file gives the
   method address behind each slot (slot numbers change between compiler versions). Naming that method
   can still need exports, RTTI or the shape of its code, such as which private field it reads. A chain
   of "read field A, test it, write field B" in one function is often the precedence rule that the SQL
   didn't settle.

## Logic outside the visible queries

Check these before concluding that a screen or a query explains a value:

- **Dynamic SQL.** Code that assigns `SQL.Text`, calls `SQL.Add`, sets `CommandText`, or concatenates
  conditions and parameters before `Open` or `ExecSQL`. Search the dataset's offset for writes to its SQL
  property and the literals around those calls.
- **Dataset events.** `BeforePost`, `AfterPost`, `OnNewRecord`, `BeforeOpen`, `OnCalcFields` and the
  `OnChange`, `OnValidate`, `OnGetText` and `OnSetText` events of fields can fill, overwrite or reject a
  value. `bpl-xref dfm --events` lists the ones it recovers with their handlers, but an event assigned
  in code or missed by the name heuristics won't be there.
- **Calculated and lookup fields.** Fields with `FieldKind` set to `fkCalculated`, `fkInternalCalc` or
  `fkLookup` have no column of their own. Their value comes from `OnCalcFields` or from the lookup
  dataset.
- **Database objects.** Triggers, stored procedures, views, computed columns and defaults can change or
  produce a value after the program writes it. Read their source in the database catalog when you have
  access, and look in the executable for procedure names called through a stored procedure component or
  an `EXECUTE PROCEDURE` or `CALL` statement.

## The database itself

- The connection string or database path is often in an ini file next to the executable or in the DFM of
  the main data module (`DatabaseName`, `Params`, `ConnectionString`). Those properties can also hold a
  user name and a password, so don't copy them into notes or reports.
- Query the live database only with credentials that its owner gave you, and only for reads. Opening the
  file or a copy of it with an embedded engine, or with any route that skips the server's login, bypasses
  the access control even when the machine is yours to administer. Ask first.
- Without access to the data, the resources and the code can still show where a value comes from and
  which setting wins. Say plainly that the stored values and the database objects were not checked.
