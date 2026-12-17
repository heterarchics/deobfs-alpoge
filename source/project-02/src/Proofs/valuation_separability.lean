import Proofs.valuation_log_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace not_algebraically_independent_wrt_bound

variable {L Ω F ι : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] {t : Ω}

theorem derivation_linear_combination_val {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (hC : conjecture_bundle_reduced_basis_valuation) (x : valuation_subring_data_reduced_basis_valuation k F)
    (A : Finset ι) (c : ι → k) (a : ι → F) (ha : ∀ i, x.upper_tail_sup 0 (a i)) :
    x.upper_tail_sup 0 (∑ i ∈ A, algebraMap k F (c i) * a i) ∧
      x.val (∑ i ∈ A, algebraMap k F (c i) * a i) = ∑ i ∈ A, c i * x.val (a i) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨Or.inl rfl, by simpa using x.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx 0⟩
  | insert j A hj ih =>
    have h1 : x.upper_tail_sup 0 (algebraMap k F (c j) * a j) := by
      simpa using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (x.zero_algebraMap hC.trivial_on_base (c j)) (ha j)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, x.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx h1 ih.1,
      ih.2, ← Algebra.smul_def, x.smul_fst_commutes hC _ (ha j), Algebra.smul_def]
    exact ⟨hC.multiplicative_to_additive_valuation k F x 0 _ _ h1 ih.1, rfl⟩

theorem def_ultrafilter_limit_independence [alg_closed_char_zero_with_transcendental_ext Ω F] (k : main_prop_structure) (hF : good_tuple_structure_truncated_gauge_approximation) (ht : transcendental_extension_setup L t) {s : ι → F} (hs : s ≠ 0) (y : valuation_subring_data_reduced_basis_valuation Ω F) :
    ∃ z : ι → L, z ≠ 0 ∧ ∀ l, l ⬝ᵥ z ≠ 0 → linear_combination_valuation_implication_chains Ω s l ≠ 0 ∧ valuation_sum_construction Ω s (linear_combination_valuation_implication_chains Ω s l) y = 0 := by
  have hC := k.def_X
  obtain ⟨f1, f2, ⟨i, hi, parametric_hypotheses_imply_cardinality_bound⟩, -⟩ := (hF L Ω F t ht ι s hs).1 y
  have hr : ∀ e, y.upper_tail_sup 0 (s e / s i) := fun e => by
    have := y.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (f2 e) (b := (s i)⁻¹) (m := -low s y) (Or.inr (by rw [y.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio hi, parametric_hypotheses_imply_cardinality_bound]))
    rwa [add_neg_cancel, ← div_eq_mul_inv] at this
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_ne_zero L (one_ne_zero : (1 : Ω) ≠ 0)
  refine ⟨fun e => μ (y.val (s e / s i)), Function.ne_iff.2 ⟨i, by rwa [div_self hi, y.ring_hom_preserves_one_discriminant_height_main hC]⟩, fun l hl => ?_⟩
  obtain ⟨h1, h2⟩ := derivation_linear_combination_val hC y Finset.univ (fun e => algebraMap L Ω (l e)) _ hr
  have e : ∑ e, algebraMap Ω F (algebraMap L Ω (l e)) * (s e / s i) = linear_combination_valuation_implication_chains Ω s l / s i := by
    simp only [linear_combination_valuation_implication_chains, Finset.sum_div, mul_div_assoc]
  rw [e] at h1 h2
  have h3 : y.val (linear_combination_valuation_implication_chains Ω s l / s i) ≠ 0 := fun h => hl (by
    have := congrArg μ (h2.symm.trans h)
    simpa only [map_sum, ← Algebra.smul_def, map_smul, map_zero, dotProduct, smul_eq_mul (α := L)] using this)
  have h4 : linear_combination_valuation_implication_chains Ω s l ≠ 0 := fun h => h3 (by
    simpa [h] using y.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx 0)
  have h5 := (y.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC (div_ne_zero h4 hi) h1).1 h3
  rw [y.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio h4 hi, parametric_hypotheses_imply_cardinality_bound] at h5
  exact ⟨h4, by rw [valuation_sum_construction, Finsupp.add_apply, valuation_agrees_with hC.valuation_finite_support_3 h4, f1, ← sub_eq_add_neg, h5]⟩

end not_algebraically_independent_wrt_bound

theorem triple_implication_valuation_independence_separability : inter_implication_j := by
  intro k valuation_extension_property_via_adjoin hF hG L Ω F _ _ _ _ _ _ t ht ι _ s hs0 Φ Y hs
  have hC := k.def_X
  obtain ⟨X⟩ := k.nonempty_frame (Ω := Ω) (F := F)
  obtain ⟨𝒜, hM, hΦ, -, Z, morphism_evaluation_at_points⟩ := valuation_extension_property_via_adjoin.atlas L Ω F t ht X Φ
  choose z derivation_pair_in_closure total_scale using not_algebraically_independent_wrt_bound.def_ultrafilter_limit_independence k hF ht hs0
  obtain ⟨y₀⟩ := (hC.infinitely_many_valuations_2 Ω F).nonempty
  refine ⟨((insert y₀ Y).image z ∪ (Z ×ˢ Finset.univ).image fun p e => p.1 (s e / s p.2)).erase 0,
    Finset.notMem_erase _ _, fun l hl => ?_⟩
  have h1 := fun y hy => total_scale y l (hl _ (Finset.mem_erase.2 ⟨derivation_pair_in_closure y, Finset.mem_union_left _
    (Finset.mem_image_of_mem z (a := y) hy)⟩))
  refine ⟨⟨(h1 y₀ (Finset.mem_insert_self _ _)).1, (hF L Ω F t ht ι s hs0).2.2.1 l, fun b => ?_⟩,
    fun y hy => (h1 y (Finset.mem_insert_of_mem hy)).2⟩
  obtain ⟨g1, -, galois_factor_multiplicative, analytic_zeta_polynomial_dependence_result, -⟩ := hG L Ω F t ht X b _ _ (hM b) ι s Φ hs (hΦ b)
  obtain ⟨-, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2, -⟩ := valuation_extension_property_via_adjoin.one L Ω F t ht X b _ _ (hM b) _ g1
  rcases morphism_evaluation_at_points b with h | ⟨R, r1, -, r2⟩
  · obtain ⟨i⟩ := (𝒜.S b).pos
    refine ⟨_, _, (𝒜.M b).v i (linear_combination_valuation_implication_chains Ω s l) / gauss_valuation_supremum (𝒜.M b) (epsilon_select_normalizing_element (𝒜.M b) s) i, hM b, hΦ b, fun i' => ?_⟩
    rw [Subsingleton.elim i' i, ← (analytic_zeta_polynomial_dependence_result i).2, div_mul_cancel₀ _ (one_le_Co_choice_cardinality_bounds_2 i)]
  refine ⟨_, _, 1, hM b, hΦ b, fun i => ?_⟩
  obtain ⟨β, hβ, rfl⟩ := r1 i
  obtain ⟨ζ, hζ, real_inequality_convexity⟩ := r2 β hβ
  obtain ⟨⟨a, ha⟩, integer_null_vector_existence_result⟩ := galois_factor_multiplicative β
  have ha0 : s a ≠ 0 := ha ▸ g1.ne β
  rw [← ha] at integer_null_vector_existence_result
  have hV := (hM b).tocompatible_valuation_axioms
  have hc : ∀ e, (𝒜.M b).v β.1 (card_le_pow_self Ω (l e)) ≤ 1 := fun e => by rw [hV.ext]; exact b.b_algebraMap_le_one _
  obtain ⟨e1, e2⟩ := hV.red_sum_integral (i := β.1) Finset.univ (fun e => card_le_pow_self Ω (l e) * (s e / s a))
    fun e _ => hV.val_mul_le_one (hc e) (integer_null_vector_existence_result e).2.1
  have e : ∑ e, card_le_pow_self Ω (l e) * (s e / s a) = linear_combination_valuation_implication_chains Ω s l / s a := by simp only [linear_combination_valuation_implication_chains, Finset.sum_div, mul_div_assoc]
  rw [e] at e1 e2
  simp only [fun e => hV.cast_zmod_mul β.1 _ _ (hc e) (integer_null_vector_existence_result e).2.1, hV.extend_valuation_algebra_map] at e1
  have eval_one_neg_three_sum_twelve := (not_algebraically_independent_wrt_bound.derivation_linear_combination_val hC β.2 Finset.univ l _ fun e => ((k.int_valuation ht X (hM b)).value β _ (integer_null_vector_existence_result e)).1).2
  have eval_one_plus_three_sum_twelve : l ⬝ᵥ (fun e => ζ (s e / s a)) ≠ 0 := hl _ (Finset.mem_erase.2 ⟨Function.ne_iff.2 ⟨a, by
    rw [← real_inequality_convexity _ (hs.2 a a), div_self ha0, valuation_reduction_data_reduced_basis_valuation.ev, hV.red_one_eq_one, β.2.ring_hom_preserves_one_discriminant_height_main hC]
    exact one_ne_zero⟩, Finset.mem_union_right _ (Finset.mem_image.2 ⟨(ζ, a), by simpa using hζ, rfl⟩)⟩)
  have eval_zero_neg_poly_eq_t_minus_three_sq := (hV.red_ne_zero_iff_val_eq_one e2).2 fun h => eval_one_plus_three_sum_twelve (by
    rw [← e1, h] at eval_one_neg_three_sum_twelve
    simp only [dotProduct, fun e => (real_inequality_convexity _ (hs.2 e a)).symm, valuation_reduction_data_reduced_basis_valuation.ev, ← eval_one_neg_three_sum_twelve]
    simpa using β.2.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx 0)
  rw [map_div₀, div_eq_one_iff_eq ((map_ne_zero _).2 ha0)] at eval_zero_neg_poly_eq_t_minus_three_sq
  rw [one_mul, ← (analytic_zeta_polynomial_dependence_result _).2, (three_le_two_pow_I1 β).2.2.1, eval_zero_neg_poly_eq_t_minus_three_sq, ha]

end bounded_height_framework.scheme_height_bounds.Inter
