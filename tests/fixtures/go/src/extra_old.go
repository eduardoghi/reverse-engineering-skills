//go:build !go1.16
// +build !go1.16

package main

//go:noinline
func extra() int { return 0 }
