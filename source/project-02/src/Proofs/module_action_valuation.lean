import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace module_action_scalar_compat

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] {t : Ω}

theorem module_action_scalar_compatibility (k : main_prop_structure) (hB : transcendental_extension_setup L t) (X : Frame Ω F) (b : ring_hom_data L t) {S : galois_frame_structure L} {M : reduction_problem_data Ω F S}
    (hM : good_model b.1 M) {n : ℤ} (hn : 0 ≤ n) {q : F} (hq : q ∈ X.R n 0) (c : Ω) :
    frame_sup_norm_reduced_basis_valuation X n b.1 (c • q) = b.1 c * frame_sup_norm_reduced_basis_valuation X n b.1 q := by
  have h := k.form.frame_sup_norm_reduced_basis_valuation L Ω F t hB X b S M hM n hn
  rw [(h q hq).2, (h (c • q) (Submodule.smul_mem _ c hq)).2, NNReal.mul_finset_sup]
  refine Finset.sup_congr rfl fun i _ => ?_
  simp only [reduction_problem_data.minimal_bound_implies_main]
  rw [smul_div_assoc, Algebra.smul_def, map_mul, hM.ext]

theorem one_relation_implies_mem (k : main_prop_structure) (hB : transcendental_extension_setup L t) (X : Frame Ω F) (b : ring_hom_data L t) {S : galois_frame_structure L} {M : reduction_problem_data Ω F S}
    (hM : good_model b.1 M) (β : S.dependent_pair_type) {q : F} (hq : q ∈ X.R 3 0) {c : Ω} (hc : c ≠ 0)
    (hqc : frame_sup_norm_reduced_basis_valuation X 3 b.1 q ≤ b.1 c) : q * M.gen X β ^ 3 / algebraMap Ω F c ∈ M.computable_with_exp_bound β := by
  have hq' : c⁻¹ • q ∈ X.R 3 0 := Submodule.smul_mem _ _ hq
  have hn : frame_sup_norm_reduced_basis_valuation X 3 b.1 (c⁻¹ • q) ≤ 1 := by
    rw [module_action_scalar_compatibility k hB X b hM (by norm_num) hq, map_inv₀,
      inv_mul_le_iff₀ (pos_iff_ne_zero.2 ((map_ne_zero _).2 hc)), mul_one]
    exact hqc
  have heq : q * M.gen X β ^ 3 / algebraMap Ω F c = c⁻¹ • q * M.gen X β ^ (3 : ℤ) := by
    rw [zpow_ofNat, Algebra.smul_def, map_inv₀, div_eq_inv_mul]
    ring
  rw [heq]
  obtain ⟨h1, h2, h3, -⟩ := k.form.gen_val_props L Ω F t hB X b S M hM β 3 (c⁻¹ • q)
  have derivation_valuation_transfer_from_hypotheses : (Finset.univ.sup fun i => M.minimal_bound_implies_main X 3 i (c⁻¹ • q)) ≤ 1 := by
    rw [← (k.form.frame_sup_norm_reduced_basis_valuation L Ω F t hB X b S M hM 3 (by norm_num) _ hq').2]
    exact hn
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · by_cases h0 : c⁻¹ • q = 0
    · exact Or.inl (by rw [h0, zero_mul])
    · rcases (k.def_X.valuation_ring_membership Ω F (3 • X.K + 0) (c⁻¹ • q)).1 hq' x with h | h
      · exact absurd h h0
      · refine Or.inr ?_
        rw [h3 h0 x hx]
        simp only [Finsupp.smul_apply, smul_eq_mul, add_zero] at h
        omega
  · rw [h1]
    exact (Finset.le_sup (f := fun i => M.minimal_bound_implies_main X 3 i (c⁻¹ • q)) (Finset.mem_univ β.1)).trans derivation_valuation_transfer_from_hypotheses
  · rw [h2]
    exact (Finset.le_sup (f := fun i => M.minimal_bound_implies_main X 3 i (c⁻¹ • q)) (Finset.mem_univ (S.H_dominates_image β).1)).trans derivation_valuation_transfer_from_hypotheses

end module_action_scalar_compat

theorem extended_scheme_implies_valuation_power_identity : main_implication_3_extended_scheme_cofinal_bounds := by
  intro k valuation_extension_property_via_adjoin L Ω F _ _ _ _ _ _ t hB _ X l n hcan b S M P hP β V hV
  have hM : good_model b.1 M := hP.model.pre
  obtain ⟨s, h_rs_bound, hsn, integrality_under_hasse_derivative_property⟩ := hP.gen β
  have hs1 : s * M.gen X β ^ 3 ∈ M.computable_with_exp_bound β := by
    simpa using module_action_scalar_compat.one_relation_implies_mem k hB X b hM β h_rs_bound one_ne_zero (by simpa using hsn)
  obtain ⟨hs0, h_inv_in_b⟩ := (((valuation_extension_property_via_adjoin.rings L Ω F t hB X b S M hM).2 β).2.2.2 _ hs1).2.2.2.1 integrality_under_hasse_derivative_property
  have hvs : V.valuation (s * M.gen X β ^ 3) = 1 := by
    refine le_antisymm ((V.valuation_le_one_iff _).2 (hV _ hs1)) ?_
    rw [← map_one V.valuation]
    exact (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V hs0).2 (by simpa using hV _ h_inv_in_b)
  obtain ⟨c, hc0, hbc, hvc⟩ : ∃ c : Ω, c ≠ 0 ∧ b.1 c = max 1 (b.1 t) ^ n ∧
      V.valuation (algebraMap Ω F c) = max 1 (V.valuation (algebraMap Ω F t)) ^ n := by
    rcases le_or_gt (b.1 t) 1 with ht | ht
    · have hvt : V.valuation (algebraMap Ω F t) ≤ 1 :=
        (V.valuation_le_one_iff _).2 (hV _ (M.alg_map_mem_valuation_ideal k.def_X hM.tocompatible_valuation_axioms β ht))
      exact ⟨1, one_ne_zero, by simp [ht], by simp [hvt]⟩
    · have height_of_finite_family_nonneg : t ≠ 0 := by
        rintro rfl
        simp at ht
      have hi : b.1 t⁻¹ ≤ 1 := by
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ ht.le
      have hvt : 1 ≤ V.valuation (algebraMap Ω F t) := by
        rw [← map_one V.valuation]
        exact (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V (by simpa using height_of_finite_family_nonneg)).2 (by simpa using hV _ (M.alg_map_mem_valuation_ideal k.def_X hM.tocompatible_valuation_axioms β hi))
      exact ⟨t ^ n, pow_ne_zero _ height_of_finite_family_nonneg, by rw [max_eq_right ht.le, map_pow],
        by rw [max_eq_right hvt, map_pow, map_pow]⟩
  have hcs : frame_sup_norm_reduced_basis_valuation X 3 b.1 (c • s) ≤ max 1 (b.1 t) ^ n := by
    rw [module_action_scalar_compat.module_action_scalar_compatibility k hB X b hM (by norm_num) h_rs_bound, hbc]
    exact mul_le_of_le_one_right zero_le hsn
  obtain ⟨a, imaginary_part_inequality, ha⟩ := (hcan b).2 (c • s) (Submodule.smul_mem _ c h_rs_bound) hcs
  have hl : l.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.sum_empty, smul_eq_zero] at ha
    rcases ha with h | h
    · exact hc0 h
    · exact hs0 (by rw [h, zero_mul])
  obtain ⟨q0, zero_character_bounded_denominator, hsup⟩ := Finset.exists_mem_eq_sup l hl V.valuation
  rw [hsup, ← hvc]
  refine le_antisymm ?_ ?_
  · obtain ⟨obtain_witness_8, h_bounded_denom⟩ := (hcan b).1 q0 zero_character_bounded_denominator
    have hmem := hV _ (module_action_scalar_compat.one_relation_implies_mem k hB X b hM β obtain_witness_8 hc0 (by rw [hbc]; exact h_bounded_denom))
    rw [← map_pow, ← map_mul]
    exact (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V ((map_ne_zero _).2 hc0)).2 hmem
  · calc V.valuation (algebraMap Ω F c) = V.valuation (algebraMap Ω F c) * V.valuation (s * M.gen X β ^ 3) := by
          rw [hvs, mul_one]
      _ = V.valuation (∑ q ∈ l, a q • q * M.gen X β ^ 3) := by
          rw [← Finset.sum_mul, ← ha, ← map_mul, Algebra.smul_def, mul_assoc]
      _ ≤ V.valuation q0 * V.valuation (M.gen X β) ^ 3 := by
          refine Valuation.map_sum_le _ fun q hq => ?_
          have h1 : V.valuation (algebraMap Ω F (a q)) ≤ 1 :=
            (V.valuation_le_one_iff _).2 (hV _ (M.alg_map_mem_valuation_ideal k.def_X hM.tocompatible_valuation_axioms β (imaginary_part_inequality q)))
          have h2 : V.valuation q ≤ V.valuation q0 := hsup ▸ Finset.le_sup (f := V.valuation) hq
          rw [Algebra.smul_def, map_mul, map_mul, map_pow]
          calc V.valuation (algebraMap Ω F (a q)) * V.valuation q * V.valuation (M.gen X β) ^ 3
              ≤ 1 * V.valuation q0 * V.valuation (M.gen X β) ^ 3 := mul_le_mul' (mul_le_mul' h1 h2) le_rfl
            _ = V.valuation q0 * V.valuation (M.gen X β) ^ 3 := by rw [one_mul]

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
