import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.valuation_frame_properties

open Module reduced_basis_valuation
open scoped NNReal Classical

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]

theorem valuation_characterization_by_section {ι : Type} [Fintype ι] (s : ι → F) (D : divisor_data Ω F)
    (independent_on_Z : ∀ (P : valuation_subring_data_reduced_basis_valuation Ω F) i, P.upper_tail_sup (-(D P)) (s i))
    (hex : ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, ∃ i, s i ≠ 0 ∧ P.to_fin_conversion (s i) ≤ -(D P)) : neg_low_s Ω s = D := by
  have ideal_restriction_norm_bound : ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, low s P = -(D P) := by
    intro P
    apply IsLeast.csInf_eq
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi, hle⟩ := hex P
      rcases independent_on_Z P i with h | h
      · exact absurd h hi
      · exact ⟨i, hi, le_antisymm hle h⟩
    · rintro m ⟨i, hi, rfl⟩
      rcases independent_on_Z P i with h | h
      · exact absurd h hi
      · exact h
  have h_sum_elim_eq_2 : (fun P => -low s P) = ⇑D := by
    funext P
    rw [ideal_restriction_norm_bound P, neg_neg]
  unfold neg_low_s
  rw [h_sum_elim_eq_2]
  ext P
  exact divisor_data.finite_support_sum_eval _ (D.support.finite_toSet.subset fun P hP => Finsupp.mem_support_iff.2 hP) P

theorem over_coefficient_identity (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation Ω F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : P.R.valuation a = P.R.valuation b) : P.to_fin_conversion a = P.to_fin_conversion b := by
  have h1 := (valuation_le_iff_relation hC P hb).1 h.le
  have h2 := (valuation_le_iff_relation hC P ha).1 h.ge
  rw [P.iff_le_valuation ha] at h1
  rw [P.iff_le_valuation hb] at h2
  omega

theorem sequence_selector_def (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation Ω F) {ι : Type} (d : Finset ι) (g : ι → F) {w : F}
    (hw : w ≠ 0) (e : ℤ) (hwe : P.to_fin_conversion w = 3 * e)
    (h : (d.sup fun i => P.R.valuation (g i)) ^ 3 = P.R.valuation w) :
    (∃ i ∈ d, g i ≠ 0 ∧ P.to_fin_conversion (g i) = e) ∧ ∀ i ∈ d, P.upper_tail_sup e (g i) := by
  rcases d.eq_empty_or_nonempty with rfl | hd
  · rw [Finset.sup_empty, bot_eq_zero, zero_pow three_ne_zero] at h
    exact absurd ((Valuation.zero_iff _).1 h.symm) hw
  obtain ⟨j, hj, hsup⟩ := d.exists_mem_eq_sup hd fun i => P.R.valuation (g i)
  rw [hsup, ← map_pow] at h
  have hj0 : g j ≠ 0 := by
    intro h0
    rw [h0, zero_pow three_ne_zero, map_zero] at h
    exact hw ((Valuation.zero_iff _).1 h.symm)
  have add_order_eq_n := over_coefficient_identity hC P (pow_ne_zero 3 hj0) hw h
  rw [P.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio hj0, hwe] at add_order_eq_n
  have poly_subst_rename : P.to_fin_conversion (g j) = e := by push_cast at add_order_eq_n; omega
  refine ⟨⟨j, hj, hj0, poly_subst_rename⟩, fun i hi => ?_⟩
  have hle : P.R.valuation (g i) ≤ P.R.valuation (g j) :=
    hsup ▸ Finset.le_sup (f := fun i => P.R.valuation (g i)) hi
  rw [← poly_subst_rename]
  exact (valuation_le_iff_relation hC P hj0).1 hle

theorem flat_case_split (hC : conjecture_bundle_reduced_basis_valuation) {ι : Type} (s : ι → F) (d : Finset ι) (m : ℤ) (K : divisor_data Ω F)
    (hP : ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, (∃ i ∈ d, s i ≠ 0 ∧ P.to_fin_conversion (s i) = -(m * K P)) ∧ ∀ i ∈ d, P.upper_tail_sup (-(m * K P)) (s i)) :
    ((fun i : d => s i.1) ≠ 0 ∧ neg_low_s Ω (fun i : d => s i.1) = m • K) ∧ ∀ i ∈ d, s i ∈ bounded_element_submodule Ω (m • K + 0) := by
  have : Infinite (valuation_subring_data_reduced_basis_valuation Ω F) := hC.infinitely_many_valuations_2 Ω F
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (valuation_subring_data_reduced_basis_valuation Ω F))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨i, hi, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, -⟩ := (hP P₀).1
    intro h
    exact kernel_preservation_bounded_height_polynomials_and_eigenform_exi (congrFun h ⟨i, hi⟩)
  · apply valuation_characterization_by_section
    · intro P i
      simpa using (hP P).2 i.1 i.2
    · intro P
      obtain ⟨i, hi, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, fiber_card_bound_2⟩ := (hP P).1
      exact ⟨⟨i, hi⟩, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, by simp [fiber_card_bound_2]⟩
  · intro i hi
    rw [hC.valuation_ring_membership]
    intro P
    simpa using (hP P).2 i hi

theorem b_exists_lt_one {L : Type} [Field L] [Algebra L Ω] {t : Ω} (b : ring_hom_data L t) :
    ∃ u : Ω, u ≠ 0 ∧ b.1 u < 1 := by
  have key : ∀ a : Ω, neg_log (b.1 a) ≠ 0 → ∃ u : Ω, u ≠ 0 ∧ b.1 u < 1 := by
    intro a ha
    have h0 : b.1 a ≠ 0 := fun h => ha (by simp [h, neg_log])
    have h1 : b.1 a ≠ 1 := fun h => ha (by simp [h, neg_log])
    have ha0 : a ≠ 0 := fun h => h0 (by simp [h])
    rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨a, ha0, h⟩
    · exact ⟨a⁻¹, inv_ne_zero ha0, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩
  rcases b.2.2 with h | ⟨c, h⟩
  · exact key t (by rw [h]; norm_num)
  · exact key _ (by rw [h]; norm_num)

omit [alg_closed_char_zero_with_transcendental_ext Ω F] in
theorem frame_scaling_bound (X : Frame Ω F) (n : ℤ) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (b : ring_hom_data L t)
    (q : F) : ∃ c : Ω, c ≠ 0 ∧ frame_sup_norm_reduced_basis_valuation X n b.1 (c • q) ≤ 1 := by
  obtain ⟨u, hu0, hu1⟩ := b_exists_lt_one b
  by_cases hB : BddAbove {s | ∃ w z, valuation_subring_condition_Frame b.1 w z ∧ s = w (q / X.D z ^ n)}
  · obtain ⟨M, hM⟩ := hB
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ≥0) < (M + 1)⁻¹ by positivity) hu1
    refine ⟨u ^ N, pow_ne_zero N hu0, ?_⟩
    unfold frame_sup_norm_reduced_basis_valuation
    apply csSup_le'
    rintro s ⟨w, z, hw, rfl⟩
    have hx : w (q / X.D z ^ n) ≤ M := hM ⟨w, z, hw, rfl⟩
    rw [Algebra.smul_def, mul_div_assoc, map_mul, (hw (u ^ N)).1, map_pow]
    calc b.1 u ^ N * w (q / X.D z ^ n) ≤ (M + 1)⁻¹ * M := mul_le_mul' hN.le hx
      _ ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity)]
        simp
  · refine ⟨1, one_ne_zero, ?_⟩
    unfold frame_sup_norm_reduced_basis_valuation
    simp only [one_smul]
    rw [csSup_of_not_bddAbove hB, csSup_empty]
    exact zero_le
theorem frame_finset_valuation_property (k : main_prop_structure) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (hb : transcendental_extension_setup L t)
    (hg : 2 ≤ genus_2 Ω F) (X : Frame Ω F) (l : Finset F) (m : ℕ) (hl : derivation_valuation_condition_valuation_derivation_degree L t X l m) (P : valuation_subring_data_reduced_basis_valuation Ω F) :
    (∃ q ∈ l, q ≠ 0 ∧ P.to_fin_conversion q = -(3 * X.K P)) ∧ ∀ q ∈ l, P.upper_tail_sup (-(3 * X.K P)) q := by
  have hC := k.def_X
  obtain ⟨b, -⟩ := nonempty_measurable_set k hb (p := fun _ => True) ⟨1, one_ne_zero, fun _ _ => trivial⟩
  have hE : ∀ Q : valuation_subring_data_reduced_basis_valuation Ω F, ((3 : ℤ) • X.K + 0) Q = 3 * X.K Q := fun Q => by simp
  have independent_on_Z : ∀ q ∈ l, P.upper_tail_sup (-(3 * X.K P)) q := by
    intro q hq
    have h := (hC.valuation_ring_membership Ω F _ q).1 ((hl b).1 q hq).1 P
    rwa [hE] at h
  refine ⟨?_, independent_on_Z⟩
  set E : divisor_data Ω F := (3 : ℤ) • X.K + 0 with h_e_def_2
  have total_coeff_degree : 2 * (genus_2 Ω F : ℤ) ≤ E.degree_2 := by
    have hK := hC.rank_formula_3 Ω F X
    have h0 : (0 : divisor_data Ω F).degree_2 = 0 := by simp [divisor_data.degree_2]
    rw [h_e_def_2, divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, hK, h0]
    have : (2 : ℤ) ≤ genus_2 Ω F := by exact_mod_cast hg
    omega
  have hnb := hC.rank_decrease Ω F E P total_coeff_degree
  have hle : E - Finsupp.single P 1 ≤ E := fun Q => by
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have kernel_nonzero : bounded_element_submodule Ω (E - Finsupp.single P 1) ≠ bounded_element_submodule Ω E := fun h => by
    rw [h] at hnb
    omega
  obtain ⟨v, h_theta_transformations, neg_j_matrix_linear_form⟩ := SetLike.exists_of_lt (lt_of_le_of_ne (frame_rank_monotone hC.valuation_ring_membership hle) kernel_nonzero)
  have not_upper_tail_sup_2 : ¬ P.upper_tail_sup (-(E P) + 1) v := by
    intro h
    apply neg_j_matrix_linear_form
    rw [hC.valuation_ring_membership]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      have : (E - Finsupp.single Q 1 : divisor_data Ω F) Q = E Q - 1 := by simp
      rw [this]
      convert h using 1
      ring
    · have : (E - Finsupp.single P 1 : divisor_data Ω F) Q = E Q := by simp [hQ]
      rw [this]
      exact (hC.valuation_ring_membership Ω F E v).1 h_theta_transformations Q
  have cons_le_sum_pairs : v ≠ 0 := fun h => not_upper_tail_sup_2 (Or.inl h)
  have submodule_bound : P.to_fin_conversion v ≤ -(E P) := by
    rw [P.iff_le_valuation cons_le_sum_pairs] at not_upper_tail_sup_2
    omega
  obtain ⟨c, hc0, derivation_valuation_transfer_from_hypotheses⟩ := frame_scaling_bound X 3 b v
  have h_s_c_ne_zero : c • v ∈ X.R 3 0 := Submodule.smul_mem _ c h_theta_transformations
  obtain ⟨int_to_rat_coe, -, hsum⟩ := (hl b).2 (c • v) h_s_c_ne_zero (derivation_valuation_transfer_from_hypotheses.trans (one_le_pow₀ (le_max_left _ _)))
  by_contra hno
  simp only [not_exists, not_and] at hno
  have cubic_diophantine_bound_for_helper_fn : ∀ q ∈ l, P.upper_tail_sup (-(3 * X.K P) + 1) (int_to_rat_coe q • q) := by
    intro q hq
    have integral_valued_implies_bounded_denominator : P.upper_tail_sup (-(3 * X.K P) + 1) q := by
      by_cases zero_character_bounded_denominator : q = 0
      · exact Or.inl zero_character_bounded_denominator
      · have h1 := independent_on_Z q hq
        rw [P.iff_le_valuation zero_character_bounded_denominator] at h1 ⊢
        have h2 := hno q hq zero_character_bounded_denominator
        omega
    rw [Algebra.smul_def]
    simpa using P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (P.zero_algebraMap hC.trivial_on_base (int_to_rat_coe q)) integral_valued_implies_bounded_denominator
  have hs := P.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation l _ _ cubic_diophantine_bound_for_helper_fn
  rw [← hsum, Algebra.smul_def, P.iff_le_valuation (mul_ne_zero ((map_ne_zero _).2 hc0) cons_le_sum_pairs),
    P.valuation_algebra_map_smul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.trivial_on_base hc0] at hs
  rw [hE] at submodule_bound
  omega

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.valuation_frame_properties

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open reduced_basis_valuation valuation_frame_properties

theorem extended_scheme_implies_elementary_generator_valuation : prop_implication_extended_scheme_cofinal_bounds_7 := by
  unfold prop_implication_extended_scheme_cofinal_bounds_7 valuation_frame_properties frame_height_property_holds
  intro k L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE
  have hC := k.def_X
  have hcan := frame_finset_valuation_property k hb hg E.X E.l E.k hE.can
  obtain ⟨hl, -⟩ := flat_case_split hC (fun q : F => q) E.l 3 E.X.K fun P => by simpa using hcan P
  refine ⟨hl, fun n d hA => ?_⟩
  have pos_log_bound : ∀ P : valuation_subring_data_reduced_basis_valuation Ω F,
      ((∃ i ∈ d, i.s ≠ 0 ∧ P.to_fin_conversion i.s = -(n * E.X.K P)) ∧ ∀ i ∈ d, P.upper_tail_sup (-(n * E.X.K P)) i.s) ∧
      ((∃ i ∈ d, i.g.2 ≠ 0 ∧ P.to_fin_conversion i.g.2 = -((n + 1 : ℤ) * E.X.K P)) ∧
        ∀ i ∈ d, P.upper_tail_sup (-((n + 1 : ℤ) * E.X.K P)) i.g.2) := by
    intro P
    obtain ⟨⟨q, hq, zero_character_bounded_denominator, h_valuation_nonneg_2⟩, independent_on_Z⟩ := hcan P
    have hsup : E.l.sup P.R.valuation = P.R.valuation q :=
      le_antisymm (Finset.sup_le fun q' hq' => (valuation_le_iff_relation hC P zero_character_bounded_denominator).2 (by rw [h_valuation_nonneg_2]; exact independent_on_Z q' hq'))
        (Finset.le_sup (f := P.R.valuation) hq)
    obtain ⟨transcendence_basis_implies_intermediate_field_generation, hsg, -⟩ := hA.sec P.R P.h_algebra_map_mem_3
    rw [hsup, ← map_pow] at transcendence_basis_implies_intermediate_field_generation hsg
    refine ⟨sequence_selector_def hC P d ExtData.s (pow_ne_zero n zero_character_bounded_denominator) _ ?_ transcendence_basis_implies_intermediate_field_generation,
      sequence_selector_def hC P d (fun i => i.g.2) (pow_ne_zero (n + 1) zero_character_bounded_denominator) _ ?_ hsg⟩
    · rw [P.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio zero_character_bounded_denominator, h_valuation_nonneg_2]
      ring
    · rw [P.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio zero_character_bounded_denominator, h_valuation_nonneg_2]
      push_cast
      ring
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := flat_case_split hC ExtData.s d n E.X.K fun P => (pos_log_bound P).1
  obtain ⟨hg1, hg2⟩ := flat_case_split hC (fun i => i.g.2) d (n + 1) E.X.K fun P => (pos_log_bound P).2
  exact ⟨hs1, hg1, fun i hi => ⟨pfaffian_as_determinant_of_submatrix i hi, hg2 i hi⟩⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
