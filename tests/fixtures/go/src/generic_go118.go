//go:build go1.18
// +build go1.18

package main

//go:noinline
func pick[T any](xs []T) T { return xs[len(xs)-1] }

func init() { genericResult = pick([]int{1, 2}) }
