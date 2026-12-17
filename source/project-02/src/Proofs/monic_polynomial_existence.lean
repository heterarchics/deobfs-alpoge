import Proofs.fiber_discriminant_polynomial

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : integral_data k d}

theorem dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.matrix_det_constant_polynomial (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) {h : Fin k → A} (hh : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ h) {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (hM : ∀ a, h a = ∑ a', aeval φ (M a a') * b a') : ∃ c ≠ (0 : ℂ), M.det = C c := by
  obtain ⟨M', hM'⟩ := hh.equiv_between_generators b
  have h1 : M' * M = 1 := by
    ext1 a a'
    refine congrFun (hb.entropy_shift_constant (q := (M' * M) a) (q' := (1 : Matrix (Fin k) (Fin k) ℂ[X]) a) ?_) a'
    have h2 : ∑ l, aeval φ ((1 : Matrix (Fin k) (Fin k) ℂ[X]) a l) * b l = b a := by
      simp [Matrix.one_apply, apply_ite (aeval φ)]
    rw [h2, hM' a]
    simp only [hM, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  obtain ⟨c, hc, e⟩ := Polynomial.isUnit_iff.1 (Matrix.isUnit_det_of_left_inverse h1)
  exact ⟨c, hc.ne_zero, e.symm⟩

theorem discriminant_divisibility_discriminant_fiber_algebra.scaling_zeta_function_truncation (hF : discriminant_and_separability) (hA : order_gap_property A γ) (hk : 0 < k) (hφ : leading_term_at_k k φ.1)
    (hf : leading_term_at_k (k + 1) f.1) {D : ℂ[X]} (hD : discriminant_divisibility_discriminant_fiber_algebra k φ D) (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) :
    ∃ c ≠ (0 : ℂ), ∀ T, (adjoin_element_of_sequence φ T).ncard = k → vandermonde_moment_matrix φ b T = c * D.eval T := by
  obtain ⟨b₀, c, hb₀, hc, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hD
  obtain ⟨M, hM⟩ := hb₀.equiv_between_generators b
  obtain ⟨c', hc', det_bound_divisibility⟩ := hb₀.matrix_det_constant_polynomial hb hM
  obtain ⟨G, hG⟩ := hb₀.discriminant_is_polynomial hk
  obtain rfl : G = C c * D := polynomial_equality_from_eventually_agreeing <| by
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, eventually_fiber_cardinality_eq_k hF hA hk hφ hf] with T h₁ h₂
    rw [← hG T h₂, h₁, eval_C_mul]
  refine ⟨c' ^ 2 * c, mul_ne_zero (pow_ne_zero _ hc') hc, fun T hT => ?_⟩
  rw [discriminant_det_squared (finite_of_ncard_ne_zero (by omega)) hM, hG T hT, det_bound_divisibility, eval_C, eval_C_mul, mul_assoc]

theorem unique_monic_polynomial_existence (hF : discriminant_and_separability) (hA : order_gap_property A γ) (hk : 0 < k) (hφ : leading_term_at_k k φ.1)
    (hf : leading_term_at_k (k + 1) f.1) : ∃! D : ℂ[X], D.Monic ∧ discriminant_divisibility_discriminant_fiber_algebra k φ D := by
  obtain ⟨b, hb⟩ := (hF A γ k φ f hA hk hφ hf).1
  have homogeneous_form_eval_diophantine_approximation_main_2 := eventually_fiber_cardinality_eq_k hF hA hk hφ hf
  refine existsUnique_of_exists_of_unique ?_ fun D D' ⟨hm, hD⟩ ⟨hm', hD'⟩ => ?_
  · obtain ⟨G, hG⟩ := hb.discriminant_is_polynomial hk
    obtain ⟨T, hT⟩ := homogeneous_form_eval_diophantine_approximation_main_2.exists
    have h_min_spec : G ≠ 0 := fun e => hb.discriminant_nonzero_for_basis hk hT (by rw [hG T hT, e, eval_zero])
    have hc := leadingCoeff_ne_zero.2 h_min_spec
    refine ⟨_, monic_mul_leadingCoeff_inv h_min_spec, b, G.leadingCoeff, hb, hc, homogeneous_form_eval_diophantine_approximation_main_2.mono fun T hT => ?_⟩
    rw [hG T hT, eval_mul, eval_C, mul_left_comm, mul_inv_cancel₀ hc, mul_one]
  · obtain ⟨c, hc, h⟩ := hD.scaling_zeta_function_truncation hF hA hk hφ hf hb
    obtain ⟨c', -, h'⟩ := hD'.scaling_zeta_function_truncation hF hA hk hφ hf hb
    have e : C c * D = C c' * D' := polynomial_equality_from_eventually_agreeing <| homogeneous_form_eval_diophantine_approximation_main_2.mono fun T hT => by
      rw [eval_C_mul, eval_C_mul, ← h T hT, h' T hT]
    obtain rfl : c = c' := by simpa [hm.leadingCoeff, hm'.leadingCoeff] using congrArg leadingCoeff e
    exact mul_left_cancel₀ (C_ne_zero.2 hc) e

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
