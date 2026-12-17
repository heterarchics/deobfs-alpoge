import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

namespace loc_prop_8

variable {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k K)
include hC

theorem val_div_pow_nonneg (e : ℕ) {y : K} (hy : P.upper_tail_sup e y) : P.upper_tail_sup 0 (y / P.frame_K_of_other_place ^ e) := by
  have p0 := P.valuation_uniformizer_is_nonzero hC.h_val_surjective
  by_cases residual_vector : y = 0
  · subst residual_vector
    simpa using P.zero_base_valuation_arithmetic_laurent_series 0
  · have h := (P.iff_le_valuation residual_vector).mp hy
    refine Or.inr ?_
    rw [P.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio residual_vector (pow_ne_zero _ p0), P.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio p0, P.valuation_uniformizer_val hC.h_val_surjective]
    linarith

theorem val_eq_iff_unit_div (e : ℕ) {y : K} (hy : P.upper_tail_sup e y) :
    (y ≠ 0 ∧ P.to_fin_conversion y = e) ↔ P.val (y / P.frame_K_of_other_place ^ e) ≠ 0 := by
  have p0 := P.valuation_uniformizer_is_nonzero hC.h_val_surjective
  by_cases residual_vector : y = 0
  · subst residual_vector
    simp only [ne_eq, not_true_eq_false, false_and, zero_div, false_iff, not_not]
    exact (P.val_eq_zero_iff_nonunit hC (P.zero_base_valuation_arithmetic_laurent_series 0)).mpr (P.zero_base_valuation_arithmetic_laurent_series 1)
  · have z0 : y / P.frame_K_of_other_place ^ e ≠ 0 := div_ne_zero residual_vector (pow_ne_zero _ p0)
    rw [P.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC z0 (val_div_pow_nonneg hC P e hy), P.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio residual_vector (pow_ne_zero _ p0),
      P.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio p0, P.valuation_uniformizer_val hC.h_val_surjective]
    constructor
    · rintro ⟨-, h⟩
      rw [h]
      ring
    · intro h
      exact ⟨residual_vector, by linarith⟩

theorem val_sum_on_A {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, P.upper_tail_sup 0 (f i)) :
    P.val (∑ i ∈ s, f i) = ∑ i ∈ s, P.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (P.val_eq_zero_iff_nonunit hC (P.zero_base_valuation_arithmetic_laurent_series 0)).mpr (P.zero_base_valuation_arithmetic_laurent_series 1)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      P.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (h j (Finset.mem_insert_self j s))
        (P.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem algebraMap_mul (n : ℤ) (c : k) {y : K} (hy : P.upper_tail_sup n y) : P.upper_tail_sup n (algebraMap k K c * y) := by
  simpa using P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (P.zero_algebraMap hC.trivial_on_base c) hy

theorem val_scalar_mul_formula (c : k) {y : K} (hy : P.upper_tail_sup 0 y) : P.val (algebraMap k K c * y) = c * P.val y := by
  rw [P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (P.zero_algebraMap hC.trivial_on_base c) hy,
    P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]

end loc_prop_8

open loc_prop_8 in
theorem loc_instance_localization_main_results_2 : loc_prop_8 := by
  intro T hAv hb _ hW hL L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS Z morphism_evaluation_at_points
  have hC := T.extended_scheme_structure_instance.def_X
  have := hB.valuation_field_infinite
  have wr := hW L Ω F t hB X b S M hM.pre
  have li := hL L Ω F t hB hg X b S M hM hS 7
  have ex : ∀ γ : Z, ∃ w ∈ derivative_span_set X b.1, adelic_transcendence_setup γ.1 (construct_germ X M 15 γ.1 w) ∧
      ∀ β ∈ S.count_in_N, β ≠ γ.1 → β.2.upper_tail_sup 2 (construct_germ X M 15 β w) := by
    rintro ⟨γ, hγ⟩
    obtain ⟨a, ha, frame_derivative_formula⟩ := li.1 (by norm_num) γ
    obtain ⟨a', ha', h1, h2⟩ := li.2.2 (by norm_num) γ (morphism_evaluation_at_points γ hγ)
    exact ⟨_, ⟨a, ha, a', ha', rfl⟩, (wr.2 a ha a' ha' γ).1 frame_derivative_formula h1,
      fun β hβ kernel_nonzero => (wr.2 a ha a' ha' β).2 hβ (h2 β hβ kernel_nonzero)⟩
  choose w hw hs hn using ex
  have algebraic_integer_denominator_bound : ∀ i β, w i * M.gen X β ^ 15 ∈ M.computable_with_exp_bound β := fun i β =>
    ((hb L Ω F t hB X b S M hM.pre 15).1 (w i)).mp (wr.1 _ (element_in_span_localization_main_results (hw i))).1 β
  let e : S.dependent_pair_type → ℕ := fun j => if j ∈ S.count_in_N then 1 else 0
  have upper_tail_sup_6 : ∀ i j : Z, j.1.2.upper_tail_sup (e j.1) (construct_germ X M 15 j.1 (w i)) := by
    intro i j
    by_cases hj : j.1 ∈ S.count_in_N
    · simp only [e, hj, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        have h := (hs i).2
        simp only [hj, ↓reduceIte] at h
        exact Or.inr (by rw [h]; rfl)
      · exact valuation_subring_data_reduced_basis_valuation.val_mono_valuation_algebraic_properties_3 _ (by norm_num) (hn i j.1 hj fun h => hij (Subtype.ext h.symm))
    · simp only [e, hj, ↓reduceIte]
      exact (hM.value j.1 _ (algebraic_integer_denominator_bound i j.1)).1
  have sh : ∀ (j : Z) (y : S.K j.1.1), j.1.2.upper_tail_sup (e j.1) y →
      (adelic_transcendence_setup j.1 y ↔ j.1.2.val (y / j.1.2.frame_K_of_other_place ^ e j.1) ≠ 0) := by
    intro j y hy
    rw [← val_eq_iff_unit_div hC _ _ hy]
    unfold adelic_transcendence_setup
    by_cases hj : j.1 ∈ S.count_in_N <;> simp [e, hj]
  let m : Z → Z → L := fun i j => j.1.2.val (construct_germ X M 15 j.1 (w i) / j.1.2.frame_K_of_other_place ^ e j.1)
  obtain ⟨l, hl⟩ := hAv L Z m fun i => (sh i _ (upper_tail_sup_6 i i)).mp (hs i)
  have g_image_finset : ∀ β : S.dependent_pair_type, construct_germ X M 15 β (∑ i, algebraMap L Ω (l i) • w i) =
      ∑ i, algebraMap L (S.K β.1) (l i) * construct_germ X M 15 β (w i) := by
    intro β
    have frame_derivative_formula : ∀ i, M.v β.1 (w i * M.gen X β ^ 15) ≤ 1 := fun i => (algebraic_integer_denominator_bound i β).2.1
    unfold construct_germ
    rw [Finset.sum_mul, (hM.red_sum_integral _ _ fun i _ => ?_).1]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, hM.red_algebraMap_smul (b.b_algebraMap_le_one _) (frame_derivative_formula i)]
    · rw [smul_mul_assoc, hM.val_smul_valuation_order_reduction]
      exact mul_le_one' (b.b_algebraMap_le_one _) (frame_derivative_formula i)
  refine ⟨∑ i, algebraMap L Ω (l i) • w i,
    weighted_sum_linearity _ _ fun i _ => negative_part_smul (b.b_algebraMap_le_one _) (element_in_span_localization_main_results (hw i)), fun γ hγ => ?_, fun β hβ h_kg_tau_le_beta => ?_⟩
  · let j : Z := ⟨γ, hγ⟩
    have hy : ∀ i, γ.2.upper_tail_sup (e γ) (algebraMap L (S.K γ.1) (l i) * construct_germ X M 15 γ (w i)) := fun i =>
      algebraMap_mul hC _ _ _ (upper_tail_sup_6 i j)
    rw [g_image_finset]
    refine (sh j _ (γ.2.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation _ _ _ fun i _ => hy i)).mpr ?_
    rw [Finset.sum_div, val_sum_on_A hC _ _ _ fun i _ => val_div_pow_nonneg hC _ _ (hy i)]
    simp_rw [mul_div_assoc]
    rw [Finset.sum_congr rfl fun i _ => val_scalar_mul_formula hC _ (l i) (val_div_pow_nonneg hC _ _ (upper_tail_sup_6 i j))]
    exact hl j
  · rw [g_image_finset]
    refine β.2.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation _ _ _ fun i _ => algebraMap_mul hC _ _ _ (hn i β hβ fun h => h_kg_tau_le_beta ?_)
    rw [h]
    exact i.2

end bounded_height_framework.scheme_height_bounds.Loc
