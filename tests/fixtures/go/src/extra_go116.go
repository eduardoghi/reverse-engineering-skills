//go:build go1.16
// +build go1.16

package main

import "example.com/fixturedep"

//go:noinline
func extra() int { return fixturedep.Value() }
