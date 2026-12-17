module
public import Proofs.krull_dim_height_formula

public section

namespace bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

open Polynomial

private theorem maximal_ideal_height_ge_dim_integral_closure_weighted_homogeneous (k : Type) [Field k] :
    ∀ (n : ℕ) (M : Ideal (MvPolynomial (Fin n) k)), M.IsMaximal → (n : ℕ∞) ≤ M.height
  | 0, _, _ => by simp
  | n + 1, M, _ => by
    let e := (MvPolynomial.finSuccEquiv k n).toRingEquiv
    let P := M.map e
    have : P.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have hp : (P.comap C).IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
    have : P.LiesOver (P.comap C) := ⟨rfl⟩
    rw [← e.height_map, Polynomial.height_eq_height_add_one (P.comap C) P, Nat.cast_add,
      Nat.cast_one]
    gcongr
    exact maximal_ideal_height_ge_dim_integral_closure_weighted_homogeneous k n _ hp

theorem krull_dim_hypersurface_proof : krull_dim_hypersurface_in_polynomial_ring := by
  intro k _ d h h0 hu
  obtain ⟨M, hM, h_le_maximal⟩ := Ideal.exists_le_maximal (Ideal.span {h})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  have hdim : ringKrullDim (MvPolynomial (Fin d) k) = d := by
    simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
  refine le_antisymm ?_ ?_
  · rw [← hdim]
    exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero h0)
  · calc ((d : ℕ∞) : WithBot ℕ∞) ≤ M.height := by
          exact_mod_cast maximal_ideal_height_ge_dim_integral_closure_weighted_homogeneous k d M hM
      _ ≤ _ := Ideal.height_le_ringKrullDim_quotient_add_one
          (h_le_maximal (Ideal.mem_span_singleton_self h))

end bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous
