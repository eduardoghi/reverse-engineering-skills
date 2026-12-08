//go:build !fixturecgo
// +build !fixturecgo

package main

//go:noinline
func cgoValue() int { return 0 }
