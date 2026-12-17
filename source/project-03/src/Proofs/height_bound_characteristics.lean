module
public import Proofs.iterate_bound_computability
public import Proofs.auxiliary_height_lifting
public import Proofs.specialization_bad_set
public import Proofs.tower_lifting_bounds
public import Proofs.encard_transform_shift_bounds
public import Proofs.resultant_root_size_bounds
public import Proofs.transfer_relation_rho_to_pi
public import Proofs.ring_map_polynomial_preservation
public import Proofs.iterate_shift_property
public import Proofs.iterated_bound_shift

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.height_bound_monomial_system (discr_log_bound_height_bound_monomial_system)

variable {Γ : ℕ → ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ} {b : ℕ} {s : graph_data_with_weight_condition} {ψ φ : Type} [Finite ψ]
  [Finite φ]

theorem cell_solution_data.height_bound_two_characteristics (hΓ : height_bound_auxiliary Γ) (hb : 0 < b) (hd : finrank ℚ F ≤ b) (left_kernel_of_one_minus_eps : 1 ≤ J)
    (hs : s.model_bounded b) (hφ : Nat.card φ ≤ b) {c : cell_data s φ} (hc : c.model_bounded b) {t : cell_solution_data s φ F}
    (ht : t.validity_conditions_ring_homomorphism_compatibility c) (total_coeff_degree : t.model_bounded (trivial_size_measure F) b)
    (fiber_sign_card_bound : ∀ f, ∀ z ∈ t.curry_at_pair c f, (make_size_from_height_scaled F J).size z ≤ b) (h_nonzero_conductor : ∀ f, (make_size_from_height_scaled F J).size (t.summand_weight c f) ≤ b)
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : discr_log_bound_height_bound_monomial_system F ≤ J / iterated_99_composition^[3] Γ b)
    (hw : ∀ l, ∀ z ∈ t.curry_at_pair c (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ t.curry_at_pair c (u v), v z ≤ Real.exp (J / iterated_99_composition^[3] Γ b)) :
    logarithmic_height_sum_diophantine_approximation_framework_2 (t.summand_weight c) u w < J / b := by
  have hG : good_function_structure_probabilistic_independence_bounds Γ := hΓ.1
  have h_level_relation_2 : (iterated_99_composition Γ b : ℝ) ≤ (iterated_99_composition^[3] Γ b : ℕ) :=
    Nat.cast_le.2 (hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1) le_rfl (by norm_num))
  have hpos : (0 : ℝ) < iterated_99_composition Γ b := Nat.cast_pos.2 ((Nat.zero_le b).trans_lt (hG.iterated_99_composition.lower_tail_sup b))
  have h_det_product_inverse : J / (iterated_99_composition^[3] Γ b : ℕ) ≤ J / iterated_99_composition Γ b := div_le_div_of_nonneg_left (by linarith) hpos h_level_relation_2
  obtain ⟨W, hW, hreach⟩ := total_coeff_degree.lift_tower_step hG (i := 0) hs hφ
  refine height_bound_via_lifting hΓ (i := 100) hb (hG.weight_dominate 100 hd) left_kernel_of_one_minus_eps (hG.weight_dominate 100 hφ)
    (hW.trans (by exact_mod_cast hG.lift_iterate_monotone (by norm_num) le_rfl))
    (fun f => (total_coeff_degree.encard_bound_transform_shift40 hG (i := 0) hs c f).trans (by exact_mod_cast hG.lift_iterate_monotone (by norm_num) le_rfl))
    (fun f z hz => hG.weight_dominate 100 (fiber_sign_card_bound f z hz)) (fun f => hG.weight_dominate 100 (h_nonzero_conductor f))
    (fun f => (ht.component_is_unit f).ne_zero) (fun R _ ν ρ hR => ?_) u w (hD.trans h_det_product_inverse) (by norm_num) hw
    fun v z hz => (hu v z hz).trans (Real.exp_le_exp.2 h_det_product_inverse)
  obtain ⟨t₀, heq, ht₀⟩ := hreach R ν ρ hR
  have model_bounded_iterate : t₀.model_bounded ν (Γ^[5] b) := ht₀.mono (hG.lift_iterate_monotone (by omega) le_rfl)
  have h_model_bounded : s.model_bounded (Γ^[5] b) := hs.mono (hG.weight_dominate 5 le_rfl)
  have h_model_bounded_2 : c.model_bounded (Γ^[5] b) := hc.mono (hG.weight_dominate 5 le_rfl)
  refine ⟨t₀.curry_at_pair c, t₀.summand_weight c, fun f => by rw [← heq, cell_solution_data.image_2],
    fun f => by rw [← heq, cell_solution_data.map_component_eq_ring_hom_apply], fun f z hz => hG.up (model_bounded_iterate.polynomial_system_size_bound hG c f z hz) (by omega),
    fun f => hG.up (model_bounded_iterate.size_bound_triple_iteration hG c f) (by omega), fun A _ π hK => ?_⟩
  have h_analytic_at_6 : (t₀.pair_data_map π).validity_conditions_ring_homomorphism_compatibility c :=
    kernel_vanishing_condition.transfer_relation_rho_to_pi hG (i := 5) (hK.val_tendsto_inf hG (by omega)) h_model_bounded h_model_bounded_2 model_bounded_iterate (heq ▸ ht)
  have h_bound_90 := (h_analytic_at_6.iterate_shift_property hG (i := 5) h_model_bounded h_model_bounded_2 (model_bounded_iterate.preserved_under_ring_map_variant6 π)).mono
    (hG.lift_iterate_monotone (j := 100) (by omega) le_rfl)
  have e₁ : (t₀.pair_data_map π).curry_at_pair c = fun f => π '' t₀.curry_at_pair c f := funext fun f => by rw [cell_solution_data.image_2]
  have e₂ : (t₀.pair_data_map π).summand_weight c = fun f => π (t₀.summand_weight c f) := funext fun f => by rw [cell_solution_data.map_component_eq_ring_hom_apply]
  rwa [e₁, e₂] at h_bound_90

theorem full_data_linear_recurrence_and_polynomial_bounds.height_bound_two_characteristics (hΓ : height_bound_auxiliary Γ) (hT : combined_properties_bundle_structure) (hb : 0 < b) (hd : finrank ℚ F ≤ b)
    (left_kernel_of_one_minus_eps : 1 ≤ J) (hs : s.model_bounded b) (hψ : Nat.card ψ ≤ b) (hφ : Nat.card φ ≤ b) {c : extended_structure_with_pivot s ψ φ} (hc : c.model_bounded b)
    {t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ F} (ht : t.validity_conditions_ring_homomorphism_compatibility c) (total_coeff_degree : t.model_bounded (trivial_size_measure F) b)
    (fiber_sign_card_bound : ∀ f, ∀ z ∈ t.curry_at_pair c f, (make_size_from_height_scaled F J).size z ≤ b) (h_nonzero_conductor : ∀ f, (make_size_from_height_scaled F J).size (t.summand_weight c f) ≤ b)
    (u : InfinitePlace F → ψ ⊕ φ) (w : FinitePlace F → ψ ⊕ φ) (hD : discr_log_bound_height_bound_monomial_system F ≤ J / iterated_99_composition^[3] Γ b)
    (hw : ∀ l, ∀ z ∈ t.curry_at_pair c (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ t.curry_at_pair c (u v), v z ≤ Real.exp (J / iterated_99_composition^[3] Γ b)) :
    logarithmic_height_sum_diophantine_approximation_framework_2 (t.summand_weight c) u w < J / b := by
  have hG : good_function_structure_probabilistic_independence_bounds Γ := hΓ.1
  have h_level_relation_2 : (iterated_99_composition Γ b : ℝ) ≤ (iterated_99_composition^[3] Γ b : ℕ) :=
    Nat.cast_le.2 (hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1) le_rfl (by norm_num))
  have hpos : (0 : ℝ) < iterated_99_composition Γ b := Nat.cast_pos.2 ((Nat.zero_le b).trans_lt (hG.iterated_99_composition.lower_tail_sup b))
  have h_det_product_inverse : J / (iterated_99_composition^[3] Γ b : ℕ) ≤ J / iterated_99_composition Γ b := div_le_div_of_nonneg_left (by linarith) hpos h_level_relation_2
  obtain ⟨W, hW, hreach⟩ := total_coeff_degree.lift_tower_step hG (i := 0) hs hψ hφ
  refine height_bound_via_lifting hΓ (i := 100) hb (hG.weight_dominate 100 hd) left_kernel_of_one_minus_eps (hG.up (hG.sum_type_card_le_iterated_growth (i := 0) hψ hφ) (by omega))
    (hW.trans (by exact_mod_cast hG.lift_iterate_monotone (by norm_num) le_rfl))
    (fun f => (total_coeff_degree.encard_bound_transform_shift40 hG (i := 0) hs hc f).trans (by exact_mod_cast hG.lift_iterate_monotone (by norm_num) le_rfl))
    (fun f z hz => hG.weight_dominate 100 (fiber_sign_card_bound f z hz)) (fun f => hG.weight_dominate 100 (h_nonzero_conductor f))
    (fun f => (ht.component_is_unit f).ne_zero) (fun R _ ν ρ hR => ?_) u w (hD.trans h_det_product_inverse) (by norm_num) hw
    fun v z hz => (hu v z hz).trans (Real.exp_le_exp.2 h_det_product_inverse)
  obtain ⟨t₀, heq, ht₀⟩ := hreach R ν ρ hR
  have model_bounded_iterate : t₀.model_bounded ν (Γ^[5] b) := ht₀.mono (hG.lift_iterate_monotone (by omega) le_rfl)
  have h_model_bounded : s.model_bounded (Γ^[5] b) := hs.mono (hG.weight_dominate 5 le_rfl)
  have h_model_bounded_2 : c.model_bounded (Γ^[5] b) := hc.mono (hG.weight_dominate 5 le_rfl)
  refine ⟨t₀.curry_at_pair c, t₀.summand_weight c, fun f => by rw [← heq, full_data_linear_recurrence_and_polynomial_bounds.image_2],
    fun f => by rw [← heq, full_data_linear_recurrence_and_polynomial_bounds.map_component_eq_ring_hom_apply], fun f z hz => hG.up (model_bounded_iterate.polynomial_system_size_bound hG h_model_bounded h_model_bounded_2 f z hz) (by omega),
    fun f => hG.up (model_bounded_iterate.size_bound_triple_iteration hG c f) (by omega), fun A _ π hK => ?_⟩
  have h_analytic_at_6 : (t₀.pair_data_map π).validity_conditions_ring_homomorphism_compatibility c :=
    kernel_vanishing_condition.transfer_relation_rho_to_pi_variant hG (i := 5) (hK.val_tendsto_inf hG (by omega)) h_model_bounded h_model_bounded_2 model_bounded_iterate (heq ▸ ht)
  have h_bound_90 := (h_analytic_at_6.iterate_shift_property hG (i := 5) hT h_model_bounded h_model_bounded_2 (model_bounded_iterate.preserved_under_ring_map_variant6 π)).mono
    (hG.lift_iterate_monotone (j := 100) (by omega) le_rfl)
  have e₁ : (t₀.pair_data_map π).curry_at_pair c = fun f => π '' t₀.curry_at_pair c f := funext fun f => by rw [full_data_linear_recurrence_and_polynomial_bounds.image_2]
  have e₂ : (t₀.pair_data_map π).summand_weight c = fun f => π (t₀.summand_weight c f) := funext fun f => by rw [full_data_linear_recurrence_and_polynomial_bounds.map_component_eq_ring_hom_apply]
  rwa [e₁, e₂] at h_bound_90

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
