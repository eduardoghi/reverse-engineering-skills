// Program fixture is the source of the go-inspect fixtures. It is small on purpose, and every
// function the tests look for is kept out of line.
package main

import "example.com/fixture/shapes"

var genericResult int

//go:noinline
func describe(s shapes.Shape) int { return s.Area() * 2 }

func main() {
	total := 0
	for _, s := range []shapes.Shape{shapes.Rect{W: 2, H: 3}, &shapes.Square{Side: 4}} {
		total += describe(s)
	}
	println("GO_INSPECT_FIXTURE", total, extra(), genericResult, cgoValue())
}
