import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Local
variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

private theorem valuation_if_formula (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {g : F} (hg : g ≠ 0) (Q : k → Prop)
    (hQ : Q 0) : (if P.upper_tail_sup 0 g⁻¹ ∧ Q (P.val g⁻¹) then P.to_fin_conversion g⁻¹ else 0) = max 0 (-P.to_fin_conversion g) := by
  have hi : P.to_fin_conversion g⁻¹ = -P.to_fin_conversion g := P.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio hg
  have hg' : g⁻¹ ≠ 0 := inv_ne_zero hg
  rcases lt_trichotomy (P.to_fin_conversion g) 0 with h | h | h
  · have h1 : P.upper_tail_sup 1 g⁻¹ := (P.iff_le_valuation hg').2 (by omega)
    have h0 : P.upper_tail_sup 0 g⁻¹ := P.val_mono_valuation_algebraic_properties_3 (by norm_num) h1
    have frame_derivative_formula : P.val g⁻¹ = 0 := (P.val_eq_zero_iff_nonunit hC h0).2 h1
    simp only [frame_derivative_formula, h0, hQ, and_self, ite_true]
    rw [hi, max_eq_right (by omega)]
  · rw [h]
    split_ifs <;> simp [hi, h]
  · have hn : ¬P.upper_tail_sup 0 g⁻¹ := by rw [P.iff_le_valuation hg']; omega
    simp only [hn, false_and, ite_false]
    rw [max_eq_left (by omega)]

private theorem valuation_sum_formula_valuation_residue_field_approximation (hC : conjecture_bundle_reduced_basis_valuation) {g : F} (hg : g ≠ 0) :
    (property_closed_under_division k g).derivation_negativity_degree = ∑ᶠ P : valuation_subring_data_reduced_basis_valuation k F, max 0 (-P.to_fin_conversion g) := by
  unfold divisor_data.derivation_negativity_degree Finsupp.sum
  rw [finsum_eq_sum_of_support_subset _ (s := (property_closed_under_division k g).support) ?_]
  · exact Finset.sum_congr rfl fun P _ => by rw [valuation_agrees_with hC.valuation_finite_support_3 hg]
  · intro P hP
    rw [Function.mem_support] at hP
    rw [Finset.mem_coe, Finsupp.mem_support_iff, valuation_agrees_with hC.valuation_finite_support_3 hg]
    intro h
    apply hP
    rw [h]
    simp

private theorem valuation_support_finite_valuation_residue_field_approximation (hC : conjecture_bundle_reduced_basis_valuation) {g : F} (hg : g ≠ 0) :
    (Function.support fun P : valuation_subring_data_reduced_basis_valuation k F => max 0 (-P.to_fin_conversion g)).Finite := by
  refine (hC.valuation_finite_support_3 k F g hg).subset fun P hP => ?_
  rw [Function.mem_support] at hP
  intro h
  apply hP
  rw [h]
  simp

end Local

private theorem fintype_sigma_finsupp_sum {ι : Type} [Fintype ι] {P : ι → Type} (ψ : (Σ i, P i) → ℤ)
    (h : ∀ i, (Function.support fun p : P i => ψ ⟨i, p⟩).Finite) :
    ∑ᶠ β, ψ β = ∑ i, ∑ᶠ p : P i, ψ ⟨i, p⟩ := by
  rw [finsum_eq_sum_of_support_subset ψ (s := Finset.univ.sigma fun i => (h i).toFinset) ?_,
    Finset.sum_sigma]
  · refine Finset.sum_congr rfl fun i _ => (finsum_eq_sum_of_support_subset _ ?_).symm
    intro p hp
    simpa using hp
  · rintro ⟨i, p⟩ hβ
    simpa using hβ

theorem main_result_136 : degree_additivity_implication := by
  intro hC hG hK h_fiber_count L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have K := hK L Ω F b S V hb hV
  have term_rlfrrq : ∀ (w : Valuation F ℝ≥0) (z : F), valuation_subring_condition_Frame b w z → w z = 1 ∧ valuation_subring_condition_Frame b w z⁻¹ ∧
      (∀ c : Ω, z ≠ algebraMap Ω F c) ∧ ∀ u e : Ω, b u = 1 → b e ≤ 1 →
        valuation_subring_condition_Frame b w (algebraMap Ω F u * z + algebraMap Ω F e) :=
    fun w z => (hG L Ω F b hb w z).2
  have height_one_integral_cond : ∀ i, valuation_subring_condition_Frame b (V.v i) f := fun i => (hf (V.v i)).2 ⟨i, rfl⟩
  have house_one_le_one_house_function_and_theta_polynomials : ∀ i, V.v i f = 1 := fun i => (term_rlfrrq _ _ (height_one_integral_cond i)).1
  obtain ⟨i0⟩ := S.pos
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    have := (term_rlfrrq _ _ (height_one_integral_cond i0)).2.2.1 0
    rwa [map_zero] at this
  have hlist : solution_completeness b V.v f⁻¹ := by
    intro w
    rw [← hf w]
    constructor
    · intro h
      have := (term_rlfrrq w f⁻¹ h).2.1
      rwa [inv_inv] at this
    · intro h
      exact (term_rlfrrq w f h).2.1
  have h_diag_product : ∀ i, V.v i f⁻¹ = 1 := fun i => by rw [map_inv₀, house_one_le_one_house_function_and_theta_polynomials i, inv_one]
  have key := h_fiber_count L Ω F b S V hb hV f⁻¹ f⁻¹ 0 hlist h_diag_product
  have hL : ∑ᶠ (x : valuation_subring_data_reduced_basis_valuation Ω F) (_ : x.upper_tail_sup 0 f⁻¹ ∧ b (x.val f⁻¹ - algebraMap L Ω 0) < 1), x.to_fin_conversion f⁻¹ =
      ∑ᶠ x : valuation_subring_data_reduced_basis_valuation Ω F, max 0 (-x.to_fin_conversion f) := by
    refine finsum_congr fun x => ?_
    rw [finsum_eq_if]
    exact valuation_if_formula hC x rational_in_zmultiples_implies_zero (fun c => b (c - algebraMap L Ω 0) < 1) (by simp)
  have h_main_bound_4 : ∀ i, V.red i f⁻¹ = (V.red i f)⁻¹ := fun i => K.inv i f (house_one_le_one_house_function_and_theta_polynomials i)
  have hg0 : ∀ i, V.red i f ≠ 0 := fun i h => by
    have := (hV.extend_valuation_zero i f (le_of_eq (house_one_le_one_house_function_and_theta_polynomials i))).1 h
    rw [house_one_le_one_house_function_and_theta_polynomials i] at this
    exact lt_irrefl _ this
  have hR : ∑ᶠ (β : S.dependent_pair_type) (_ : V.is_wth_power_form f⁻¹ β ∧ V.ev β f⁻¹ = 0), β.2.to_fin_conversion (V.red β.1 f⁻¹) =
      ∑ᶠ β : S.dependent_pair_type, max 0 (-β.2.to_fin_conversion (V.red β.1 f)) := by
    refine finsum_congr fun β => ?_
    rw [finsum_eq_if]
    unfold valuation_reduction_data_reduced_basis_valuation.is_wth_power_form valuation_reduction_data_reduced_basis_valuation.ev
    rw [h_main_bound_4 β.1]
    exact valuation_if_formula hC β.2 (hg0 β.1) (fun c => c = 0) rfl
  rw [valuation_sum_formula_valuation_residue_field_approximation hC rational_in_zmultiples_implies_zero, ← hL, key, hR,
    fintype_sigma_finsupp_sum _ fun i => valuation_support_finite_valuation_residue_field_approximation hC (hg0 i)]
  exact Finset.sum_congr rfl fun i _ => (valuation_sum_formula_valuation_residue_field_approximation hC (hg0 i)).symm

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
