import Proofs.prime_pullback_transcendence
set_option autoImplicit false

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial E291425

theorem homogeneous_prime_annihilator.to_nat_primrec {κ : Type} [Field κ] {m : ℕ} {ι : Fin 3 → hermitian_complex_structure κ 1} {q : hermitian_complex_structure κ 2} (h : homogeneous_prime_annihilator m ι q) : 0 < m :=
  Nat.pos_of_ne_zero fun e => by
    have := totalDegree_eq_zero_iff_eq_C.1 ((h.hom.2.totalDegree h.prime.ne_zero).trans e)
    exact h.prime.not_unit (this ▸ (Ne.isUnit fun h0 => h.prime.ne_zero (by rw [this, h0, map_zero])).map C)

end height_chain_conjectures.approximation_germ_main
