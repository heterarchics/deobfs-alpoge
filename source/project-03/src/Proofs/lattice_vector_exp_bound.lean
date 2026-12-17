module
public import Proofs.jacobian_iterated_bound
public import Proofs.small_resolution_existence
public import Proofs.cardinality_pivot_bounds

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {Γ : ℕ → ℕ} {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d b : ℕ}

theorem reduced_family_structure.model_bounded.exponential_lower_bound_on_lattice_vector (hΓ : height_bound_auxiliary Γ) (hs : s.admissible_data_condition_linear_recurrence_and_polynomial_bounds) (hb : s.model_bounded b) (hd : d ≤ b)
    {V : reduced_family_structure hT s d Unit} (hV : V.model_bounded b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    (left_kernel_of_one_minus_eps : (iterated_99_composition^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ()) (a : Fin (fiber_dim_formula s.σ.g (4 * (8 * s.σ.g - 8)))) :
    Real.exp (-((m : ℝ)⁻¹ * V.J ())) ≤ V.lam () ⟨valuation_subring_structure.pivot_count_bound s.σ.g s.σ.two_le, a⟩ := by
  have hG := hΓ.1
  set H := iterated_99_composition^[7] Γ
  have hH : good_function_structure_probabilistic_independence_bounds H := hG.iterate_f_omega_is_fast_growing 7
  have log_height_upper_bound_height_bounds_and_monotonicity : (0 : ℝ) ≤ (V.X ()).size := zero_le_one.trans (V.X ()).size_L_at_least_one
  by_contra hlt
  obtain ⟨R, A, hR, hA, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ := hV.existence_of_bounded_approximation_for_valuation hG hb hd hm hmb
  have hJ1 : ((iterated_99_composition Γ b : ℕ) : ℝ) * (V.X ()).size ≤ V.J () := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ log_height_upper_bound_height_bounds_and_monotonicity) left_kernel_of_one_minus_eps
    exact_mod_cast hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1) le_rfl (by norm_num)
  obtain ⟨U, q, hU⟩ := eval2_homogeneous_scaling_compatible_embedding_lifting () hJ1
  have root : Fin s.β.r := ⟨0, by have := (V.C ()).two_le; omega⟩
  obtain ⟨τ, hτ, ⟨F⟩⟩ := hU.existence_of_rooted_config_cover hT (not_le.1 hlt).le root
  have h_b_dvd_h : b ≤ H b := (hH.lower_tail_sup b).le
  have hb2 : b ≤ H^[2] b := hH.le_iterate_self 2 b
  have h_poly_identity : R ≤ H b := hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1) hR (by norm_num)
  have h_subgroup_le : A ≤ H b := hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1) hA (by norm_num)
  have h_exp_bound_9 : s.model_bounded (H b) := hb.mono h_b_dvd_h
  have bound_monotone_exponent : ∀ {x : ℕ}, x ≤ iterated_99_composition Γ (H b) → x ≤ H^[2] b := fun {x} hx => by
    have h := hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (k := 1) (l := 7) (i := 1) (x := x) (b := b) (by norm_num)
      (by rw [Function.iterate_one, Function.iterate_one]; exact hx)
    exact h
  have hlt' := F.pivot_j_bound hΓ hs (hb.mono hb2) (hd.trans hb2) (hV.mono hb2) hm (hmb.trans hb2)
    (bound_monotone_exponent (τ.card_bound_first_component_linear_recurrence_and_polynomial_bounds hG h_exp_bound_9)) (bound_monotone_exponent (τ.fiber_product_image_upper_bound hG h_exp_bound_9 h_poly_identity))
    ((τ.pivot_element_satisfies_bound hG h_exp_bound_9 h_poly_identity h_subgroup_le hτ).mono (bound_monotone_exponent le_rfl)) rfl (fun _ => rfl)
  have w_iterated_bound : H^[100] (H^[2] b) ≤ iterated_99_composition^[8] Γ b := by
    rw [← Function.iterate_add_apply]
    exact hG.bounded_composite_iterate_bound (k := 7) (by norm_num) le_rfl
  have : ((H^[100] (H^[2] b) : ℕ) : ℝ) * (V.X ()).size ≤ V.J () :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w_iterated_bound) log_height_upper_bound_height_bounds_and_monotonicity) left_kernel_of_one_minus_eps
  exact absurd hlt' (not_lt.2 this)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
