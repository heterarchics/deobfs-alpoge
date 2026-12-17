module
public import Proofs.pivot_iterated_bound
public import Proofs.bounded_local_solution_existence

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {Γ : ℕ → ℕ} {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d b : ℕ}

theorem reduced_family_structure.model_bounded.lam_bound_exp (hΓ : height_bound_auxiliary Γ) (hs : s.admissible_data_condition_linear_recurrence_and_polynomial_bounds) (hb : s.model_bounded b) (hd : d ≤ b)
    {V : reduced_family_structure hT s d Unit} (hV : V.model_bounded b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    (left_kernel_of_one_minus_eps : (iterated_99_composition^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ()) (a : Fin (fiber_dim_formula s.σ.g 4)) :
    V.lam () ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩ ≤ Real.exp ((m : ℝ)⁻¹ * V.J ()) := by
  have hG : good_function_structure_probabilistic_independence_bounds Γ := hΓ.1
  have h_b_dvd_h : b ≤ iterated_99_composition^[7] Γ b := hG.base_bound_implies_iterate_bound 7 le_rfl
  by_contra hlt
  rw [not_le] at hlt
  have := Nonempty.intro a
  obtain ⟨pivot, hmax⟩ :=
    Finite.exists_max fun a' : Fin (fiber_dim_formula s.σ.g 4) => V.lam () ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a'⟩
  obtain ⟨A, c, hA, hc, hch⟩ := hV.exists_nonempty_lam_bound hG hb hd hm hmb
  obtain ⟨h⟩ := hch () pivot hmax (hlt.le.trans (hmax a))
  have homogeneous_scaling_identity := h.pivot_j_bound hΓ hs (hb.mono h_b_dvd_h) (hd.trans h_b_dvd_h) (hV.mono h_b_dvd_h) hm (hmb.trans h_b_dvd_h)
    (hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 hA (by norm_num)) (by exact_mod_cast hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 hc (by norm_num))
  have hle : (iterated_99_composition^[7] Γ)^[100] (iterated_99_composition^[7] Γ b) ≤ iterated_99_composition^[8] Γ b :=
    hG.bounded_composite_iterate_bound (n := 101) (by norm_num) (Function.iterate_succ_apply _ _ _).ge
  have hsize : (0 : ℝ) ≤ (V.X ()).size := zero_le_one.trans (V.X ()).size_L_at_least_one
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hle) hsize
  linarith

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
