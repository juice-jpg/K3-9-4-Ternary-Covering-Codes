import Lean.Elab.Term
set_option autoImplicit false
namespace K3.IceCap
open Lean
/-- Decode sparse digits into a Nat literal only. No theorem, decision or result enters here. -/
private def decodeSparse (stride:Nat)(s:String) : Lean.Elab.Term.TermElabM Expr := do
  let mut acc := 0
  let mut chunk := 0
  let mut bits := 0
  for c in s.toList do
    let n := c.toNat - 16384
    if c.toNat < 16384 || n ≥ 32768 then throwError "invalid digit"
    let delta := (n >>> 9) * stride
    chunk := (chunk <<< delta) + (n &&& 511)
    bits := bits + delta
    if bits ≥ 8192 then
      acc := (acc <<< bits) + chunk
      chunk := 0
      bits := 0
  return mkRawNatLit ((acc <<< bits) + chunk)
elab "lanes%" st:str : term => decodeSparse 24 st.getString
elab "flat%" st:str : term => decodeSparse 1 st.getString
elab "packed%" st:str : term => decodeSparse 9 st.getString
end K3.IceCap
