//go:build fixturecgo
// +build fixturecgo

package main

// static int fixture_twice(int x) { return 2 * x; }
import "C"

//go:noinline
func cgoValue() int { return int(C.fixture_twice(21)) }
