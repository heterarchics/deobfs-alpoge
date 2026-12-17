import Proofs.minkowski_approximation

namespace bounded_height_framework.algebraic_number_theory_minkowski

open entropy_decomposition_determinant

variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]

variable (p) in
private noncomputable abbrev inverse_frobenius_equiv : witt_vector_over_Zp p →+* witt_vector_over_Zp p :=
  (WittVector.frobeniusEquiv p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).symm

variable (p) in
noncomputable def iterated_frobenius_comp (n : ℕ) (τ : R →+* witt_vector_over_Zp p) : R →+* witt_vector_over_Zp p :=
  (((WittVector.frobeniusEquiv p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).symm : witt_vector_over_Zp p →+* witt_vector_over_Zp p) ^ (n - 1)).comp τ

theorem unit_preserved_under_iterated_frobenius {n : ℕ} {τ : R →+* witt_vector_over_Zp p} {x : R} (h : IsUnit (τ x)) :
    IsUnit (iterated_frobenius_comp p n τ x) :=
  h.map (inverse_frobenius_equiv p ^ (n - 1))

private theorem frobenius_inverse_frobenius_cancel (k : ℕ) (z : witt_vector_over_Zp p) :
    WittVector.frobenius^[k] ((inverse_frobenius_equiv p ^ k) z) = z := by
  rw [RingHom.coe_pow]
  exact Function.LeftInverse.iterate
    (WittVector.frobeniusEquiv p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).apply_symm_apply k z

theorem frobenius_power_shift_identity {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (τ : R →+* witt_vector_over_Zp p) (q e : ℕ) (x : R) (y : witt_vector_over_Zp p)
    (h : (q : witt_vector_over_Zp p) ^ e * y = WittVector.frobenius^[n - d] (iterated_frobenius_comp p n τ x)) :
    (q : witt_vector_over_Zp p) ^ e * WittVector.frobenius^[d - 1] y = τ x := by
  have h' := congrArg WittVector.frobenius^[d - 1] h
  rw [← Function.iterate_add_apply, show d - 1 + (n - d) = n - 1 by omega, iterated_frobenius_comp,
    RingHom.comp_apply, frobenius_inverse_frobenius_cancel] at h'
  rw [← h', ← RingHom.coe_pow, map_mul, map_pow, map_natCast]

end bounded_height_framework.algebraic_number_theory_minkowski
