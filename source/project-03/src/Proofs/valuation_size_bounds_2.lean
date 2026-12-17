module
public import Proofs.iterate_bound_valuation_prop
public import Proofs.tower_extension_degree
public import Proofs.lam_exp_bound
public import Proofs.lattice_vector_exp_bound
public import Proofs.height_bound_lattice_2

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {Γ : ℕ → ℕ} {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d b m : ℕ}

private theorem product_upper_bound_cubic {x y c : ℕ} (hx : x ≤ c) (hy : y ≤ c) : 2 * x * y ≤ (c + 2) ^ 3 := by
  nlinarith [Nat.mul_le_mul hx hy, Nat.zero_le c]

private theorem reduced_family_structure.valuation_size_divisibility (hΓ : height_bound_auxiliary Γ) (hs : s.admissible_data_condition_linear_recurrence_and_polynomial_bounds)
    (hb : s.model_bounded b) (hd : d ≤ b) {V : reduced_family_structure hT s d Unit} (hV : V.model_bounded b) (hm : 0 < m)
    (hmb : m ≤ b) (left_kernel_of_one_minus_eps : (iterated_99_composition^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ())
    (h_sq_bound_3 : ((2 * V.ev_join_meet_defect * m : ℕ) : ℝ) * (V.X ()).size ≤ V.J ()) :
    (V.X ()).ring_integrality_and_unit_existence (V.J () / m) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [div_eq_inv_mul]
  have hJ₀ : 0 ≤ V.J () := zero_le_one.trans ((V.X ()).size_L_at_least_one.trans (V.size_le ()))
  refine V.bounded_lam_implies_bounded_height () (mul_nonneg (inv_nonneg.2 hm'.le) hJ₀) ((V.discriminant_exp_bound_linear_recurrence_and_polynomial_bounds ()).trans (Real.exp_le_exp.2 ?_))
    (hV.lam_bound_exp hΓ hs hb hd hm hmb left_kernel_of_one_minus_eps) (hV.exponential_lower_bound_on_lattice_vector hΓ hs hb hd hm hmb left_kernel_of_one_minus_eps)
  rw [← div_eq_inv_mul, le_div_iff₀ hm']
  push_cast at h_sq_bound_3
  linarith

theorem iterated_map_property_nine {Γ : ℕ → ℕ} (hΓ : height_bound_auxiliary Γ) (hT : combined_properties_bundle_structure) :
    growth_bound_condition_linear_recurrence_and_polynomial_bounds (iterated_99_composition^[9] Γ) := by
  intro g d m b hg hm hgb hdb hmb X hX J e he left_kernel_of_one_minus_eps
  have hG := hΓ.1
  set K := iterated_99_composition^[8] Γ
  have hK : good_function_structure_probabilistic_independence_bounds K := hG.iterate_f_omega_is_fast_growing 8
  have hsize : (0 : ℝ) ≤ X.size := zero_le_one.trans X.size_L_at_least_one
  have hJ₀ : X.size ≤ J := by
    have h1 : (1 : ℝ) ≤ (iterated_99_composition^[9] Γ b : ℕ) := Nat.one_le_cast.2 ((hG.iterate_f_omega_is_fast_growing 9).lower_tail_sup b).pos
    nlinarith
  refine X.valuation_property_propagation hG hg hgb hdb hX hJ₀ he fun s hs quadratic_form_bound_by_rank V hV h_mul_le_mul_6 poly_inequality => ?_
  set b₁ := iterated_99_composition^[6] Γ b
  have h_base_le : b ≤ b₁ := hG.base_bound_implies_iterate_bound 6 le_rfl
  obtain ⟨W, rfl, hW⟩ := hV.tower_extension_exists hG hT quadratic_form_bound_by_rank (hdb.trans h_base_le)
  set b₂ := iterated_99_composition^[6] Γ b₁
  have hb₁₂ : b₁ ≤ b₂ := hG.base_bound_implies_iterate_bound 6 le_rfl
  have h₁ : b₁ ≤ K b := hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 6) (l := 8) le_rfl (by norm_num)
  have h₂ : b₂ ≤ K b₁ := hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 6) (l := 8) le_rfl (by norm_num)
  have hb₂ : b₂ ≤ K (K b) := h₂.trans (hK.1 h₁)
  have h₃ : K b₂ ≤ K^[3] b := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hK.1 hb₂
  have iterate_bound_2 : K b₂ ≤ iterated_99_composition^[9] Γ b := by exact hG.bounded_composite_iterate_bound (k := 8) (n := 3) (by norm_num) h₃
  have h_sq_bound_3 : 2 * W.ev_join_meet_defect * m ≤ iterated_99_composition^[9] Γ b := by
    have h2 : (b₂ + 2) ^ 3 ≤ K b₂ := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hK.2 b₂)
    exact (product_upper_bound_cubic hW.ev_join_meet_defect (hmb.trans (h_base_le.trans hb₁₂))).trans (h2.trans iterate_bound_2)
  have homogeneous_scaling_identity : ∀ n : ℕ, n ≤ iterated_99_composition^[9] Γ b → (n : ℝ) * (W.X ()).size ≤ W.J () := fun n hn => by
    rw [h_mul_le_mul_6, poly_inequality]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hsize).trans left_kernel_of_one_minus_eps
  have := reduced_family_structure.valuation_size_divisibility hΓ hs (quadratic_form_bound_by_rank.mono hb₁₂) (hdb.trans (h_base_le.trans hb₁₂)) hW hm
    (hmb.trans (h_base_le.trans hb₁₂)) (homogeneous_scaling_identity _ iterate_bound_2) (homogeneous_scaling_identity _ h_sq_bound_3)
  rwa [h_mul_le_mul_6] at this

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
