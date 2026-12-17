import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical


namespace frame_valuation_bounds

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]

omit [alg_closed_char_zero_with_transcendental_ext Ω F] in
theorem frame_gen_not_algebra_map (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro h
  have h1 := X.hD
  rw [h, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem finrank_adjoin_frame_ne_zero (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) : finrank Ω⟮X.x⟯ F ≠ 0 := by
  have := (hC.derivation_negativity_degree Ω F X.x (frame_gen_not_algebra_map X)).1
  exact (Module.finrank_pos).ne'

theorem neg_low_s_pair_vanishes (hC : conjecture_bundle_reduced_basis_valuation) {t : Ω} (ht : t ≠ 0) : neg_low_s Ω ![(1 : F), algebraMap Ω F t] = 0 := by
  have ideal_restriction_norm_bound : ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, low ![(1 : F), algebraMap Ω F t] P = 0 := by
    intro P
    unfold low
    have e : {n | ∃ i, ![(1 : F), algebraMap Ω F t] i ≠ 0 ∧ P.to_fin_conversion (![(1 : F), algebraMap Ω F t] i) = n} =
        {0} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, -, rfl⟩
        fin_cases i
        · simpa using P.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio
        · simpa using hC.trivial_on_base Ω F P t ht
      · rintro rfl
        exact ⟨0, by simp, by simpa using P.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio⟩
    rw [e, csInf_singleton]
  unfold neg_low_s divisor_data.witt_vector_curry
  simp only [ideal_restriction_norm_bound, neg_zero]
  ext P
  split_ifs <;> rfl

theorem log_sup_eq_min {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : neg_log (x ⊔ y) = min (neg_log x) (neg_log y) := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.mpr h, min_eq_right (valuation_antitone_reduced_basis_valuation_2 hx h)]
  · rw [sup_eq_left.mpr h, min_eq_left (valuation_antitone_reduced_basis_valuation_2 hy h)]

theorem sup_valuation_is_bounded {t : Ω} (extended_model : integral_valuation_structure L t) {ι : Type} [Fintype ι] (a : ι → Ω) :
    finite_dg_structure (fun b : ring_hom_data L t => neg_log (Finset.univ.sup fun i => b.1 (a i))) := by
  have key : ∀ A : Finset Ω, 0 ∉ A → finite_dg_structure (fun b : ring_hom_data L t => neg_log (A.sup b.1)) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sup_empty, bot_eq_zero', valuation_zero_eq_zero_reduced_basis_valuation]
      exact zero_satisfies_reduced_basis_valuation
    | insert x A hx ih =>
      intro h0
      have hx0 : x ≠ 0 := fun e => h0 (e ▸ Finset.mem_insert_self x A)
      have h_poly_coeff_nonneg : 0 ∉ A := fun e => h0 (Finset.mem_insert_of_mem e)
      have hpx := (extended_model.product x hx0).1
      rcases A.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · simpa using hpx
      have e : (fun b : ring_hom_data L t => neg_log ((insert x A).sup b.1)) =
          fun b => min (neg_log (b.1 x)) (neg_log (A.sup b.1)) := by
        funext b
        rw [Finset.sup_insert]
        have h1 : 0 < b.1 x := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hx0)
        have hy0 : y ≠ 0 := fun e => h_poly_coeff_nonneg (e ▸ hy)
        have h2 : 0 < A.sup b.1 :=
          lt_of_lt_of_le (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hy0)) (Finset.le_sup hy)
        exact log_sup_eq_min h1 h2
      rw [e]
      exact extended_model.map₂ (fun u v => min u v) _ _ (by simp) hpx (ih h_poly_coeff_nonneg)
  have e : (fun b : ring_hom_data L t => neg_log (Finset.univ.sup fun i => b.1 (a i))) =
      fun b => neg_log (((Finset.univ.image a).filter (· ≠ 0)).sup b.1) := by
    funext b
    congr 1
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      by_cases hi : a i = 0
      · simp [hi]
      · exact Finset.le_sup (f := b.1)
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem a (Finset.mem_univ i), hi⟩)
    · apply Finset.sup_le
      intro y hy
      obtain ⟨hy1, -⟩ := Finset.mem_filter.mp hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy1
      exact Finset.le_sup (f := fun i => b.1 (a i)) (Finset.mem_univ i)
  rw [e]
  exact key _ (by simp)

omit [alg_closed_char_zero_with_transcendental_ext Ω F] in
theorem smul_bound_frame_valuation_bounds (X : Frame Ω F) (n : ℤ) (b : Valuation Ω ℝ≥0) (c : Ω) {q : F} {a : ℝ≥0}
    (hq : frame_sup_norm_reduced_basis_valuation X n b q ≤ a) : frame_sup_norm_reduced_basis_valuation X n b (c • q) ≤ b c * a := by
  unfold frame_sup_norm_reduced_basis_valuation at hq ⊢
  have key : ∀ w z, valuation_subring_condition_Frame b w z → w ((c • q) / X.D z ^ n) = b c * w (q / X.D z ^ n) := by
    intro w z hw
    rw [smul_div_assoc, hw.val_smul_eq_b_mul]
  by_cases homogeneous_poly_eval_bound_galois_valuation_analytic_structure : BddAbove {s | ∃ w z, valuation_subring_condition_Frame b w z ∧ s = w (q / X.D z ^ n)}
  · apply csSup_le'
    rintro s ⟨w, z, hw, rfl⟩
    rw [key w z hw]
    exact mul_le_mul_of_nonneg_left ((le_csSup homogeneous_poly_eval_bound_galois_valuation_analytic_structure ⟨w, z, hw, rfl⟩).trans hq) zero_le
  · by_cases hc : b c = 0
    · apply csSup_le'
      rintro s ⟨w, z, hw, rfl⟩
      simp [key w z hw, hc]
    · have hnb : ¬BddAbove {s | ∃ w z, valuation_subring_condition_Frame b w z ∧ s = w ((c • q) / X.D z ^ n)} := by
        rintro ⟨M, hM⟩
        apply homogeneous_poly_eval_bound_galois_valuation_analytic_structure
        refine ⟨M / b c, ?_⟩
        rintro s ⟨w, z, hw, rfl⟩
        rw [le_div_iff₀ (pos_iff_ne_zero.mpr hc), mul_comm, ← key w z hw]
        exact hM ⟨w, z, hw, rfl⟩
      rw [csSup_of_not_bddAbove hnb, csSup_empty]
      exact bot_le

theorem valuation_cubic_quotient_bound (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) (P : valuation_subring_data_reduced_basis_valuation Ω F) {q : F} (hq : q ∈ X.R 3 0) :
    P.upper_tail_sup 0 (q / X.D P.frame_K_of_other_place ^ 3) := by
  have hz := P.valuation_uniformizer_val hC.h_val_surjective
  have hw := X.frame_derivative_nonzero_at_root_reduced_basis_valuation hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value P hz
  have hK := hC.frame_k_formula Ω F X P P.frame_K_of_other_place hz
  by_cases zero_character_bounded_denominator : q = 0
  · left
    simp [zero_character_bounded_denominator]
  right
  rw [P.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio zero_character_bounded_denominator (pow_ne_zero 3 hw), P.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio hw]
  have h := (hC.valuation_ring_membership Ω F (3 • X.K + 0) q).mp hq P
  rw [P.iff_le_valuation zero_character_bounded_denominator] at h
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hK] at h
  push_cast
  linarith

theorem valuation_additive_zero_shift (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation Ω F) (z : F) {f : F} (hf : P.upper_tail_sup 0 f) :
    P.basis_enum z 0 f = P.val f := by
  unfold valuation_subring_data_reduced_basis_valuation.basis_enum
  rcases eq_or_ne f 0 with rfl | rational_in_zmultiples_implies_zero
  · simp [valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero, valuation_subring_data_reduced_basis_valuation.reduced_power]
  have ho : 0 ≤ P.to_fin_conversion f := (P.iff_le_valuation rational_in_zmultiples_implies_zero).mp hf
  rcases ho.lt_or_eq with h | h
  · simp only [h, ↓reduceIte]
    exact (P.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
      (Or.inr (by rw [map_zero, sub_zero]; omega))).symm
  · simp only [show ¬(0 < P.to_fin_conversion f) by omega, ↓reduceIte, show (0 - P.to_fin_conversion f).toNat = 0 by omega]
    simp [valuation_subring_data_reduced_basis_valuation.reduced_power, ← h]

theorem val_sum_on_A (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation Ω F) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.upper_tail_sup 0 (f i)) : P.val (∑ i ∈ s, f i) = ∑ i ∈ s, P.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, P.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
      (h a (Finset.mem_insert_self a s))
      (P.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem ring_hom_invertible_nonzero (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation Ω F) {f : F} (hf : f ≠ 0) (h0 : P.to_fin_conversion f = 0) :
    P.val f ≠ 0 := by
  intro frame_derivative_formula
  have h := P.val_residue_exists hC.val_residue_approx (Or.inr h0.ge)
  rw [frame_derivative_formula, map_zero, sub_zero] at h
  rcases h with h | h
  · exact hf h
  · omega

theorem val_zero_iff_degree_one (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation Ω F) {f : F} (h : 0 < P.to_fin_conversion f) : P.val f = 0 :=
  P.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (Or.inr (by rw [map_zero, sub_zero]; omega))

theorem extension_degree_lower_bound (k : main_prop_structure) (valuation_extension_property_via_adjoin : hyperelliptic_data_bundle) {t : Ω} (ht : transcendental_extension_setup L t) (hg : 2 ≤ genus_2 Ω F) {ρ r : ℕ}
    (E : Ext Ω F ρ r) (hc : derivation_valuation_condition_valuation_derivation_degree L t E.X E.l E.k) (P : valuation_subring_data_reduced_basis_valuation Ω F) :
    (E.k : ℝ) ≤ weighted_sum_sieve_parameters_and_approximation L (fun q : E.l => q.1) t P := by
  have hC := k.def_X
  have extended_model := k.local_existence_main ht
  have hz := P.valuation_uniformizer_val hC.h_val_surjective
  have norm_nonneg_z := P.valuation_uniformizer_is_nonzero hC.h_val_surjective
  have hw := E.X.frame_derivative_nonzero_at_root_reduced_basis_valuation hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value P hz
  set w := E.X.D P.frame_K_of_other_place with h_w_def
  obtain ⟨b₀⟩ := k.nonempty_scheme_height_bounds ht
  have hR : ∀ q ∈ E.l, q ∈ E.X.R 3 0 := fun q hq => ((hc b₀).1 q hq).1
  have independent_on_Z : ∀ q ∈ E.X.R 3 0, P.upper_tail_sup 0 (q / w ^ 3) := fun q hq => valuation_cubic_quotient_bound hC E.X P hq
  have add_order_eq_n : ∀ q : F, q ≠ 0 → P.to_fin_conversion (q / w ^ 3) = P.to_fin_conversion q - 3 * P.to_fin_conversion w := by
    intro q hq
    rw [P.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio hq (pow_ne_zero 3 hw), P.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio hw]
    push_cast
    ring
  obtain ⟨C, hCX⟩ := k.family L Ω F t ht E.X
  obtain ⟨h, hh⟩ := k.height L Ω F t ht hg C P
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := (k.sign L Ω F t ht hg C).2 P h hh
  obtain ⟨μ, hμ, hμs, rfl⟩ := hh
  rw [hCX] at hμ
  have hμ0 : ∀ b, μ b ≠ 0 := by
    intro b h0
    obtain ⟨s₀, -, -, hu⟩ := (hμ b).unit
    rw [h0] at hu
    simp at hu
  have hpos : ∀ b : ring_hom_data L t, 0 < max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 := fun b =>
    mul_pos (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _)
      (pow_pos (inv_pos.mpr (pos_iff_ne_zero.mpr (hμ0 b))) _)
  have S1 : ∀ b : ring_hom_data L t, max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 ≤
      Finset.univ.sup fun q : E.l => b.1 (P.val (q.1 / w ^ 3)) := by
    intro b
    obtain ⟨s₀, hs₀, hn, hu⟩ := (hμ b).unit
    have hcf : lattice_reduction_core.dual_coefficient_map E.X 3 P.frame_K_of_other_place P 0 s₀ = P.val (s₀ / w ^ 3) := by
      unfold lattice_reduction_core.dual_coefficient_map
      rw [zpow_ofNat]
      exact valuation_additive_zero_shift hC P _ (independent_on_Z s₀ hs₀)
    have complex_sign_to_zmod2 : b.1 (P.val (s₀ / w ^ 3)) = (μ b)⁻¹ ^ 3 := by
      rw [← hcf, inv_pow]
      exact eq_inv_of_mul_eq_one_left hu
    set c : Ω := if 1 < b.1 t then t ^ E.k else 1 with h_c_def
    have hbc : b.1 c = max 1 (b.1 t) ^ E.k := by
      rw [h_c_def]
      split_ifs with h1
      · rw [map_pow, max_eq_right h1.le]
      · rw [map_one, max_eq_left (not_lt.mp h1), one_pow]
    have hcs : c • s₀ ∈ E.X.R 3 0 := Submodule.smul_mem _ c hs₀
    have derivation_valuation_transfer_from_hypotheses : frame_sup_norm_reduced_basis_valuation E.X 3 b.1 (c • s₀) ≤ max 1 (b.1 t) ^ E.k := by
      have h' := smul_bound_frame_valuation_bounds E.X 3 b.1 c hn
      rwa [mul_one, hbc] at h'
    obtain ⟨int_to_rat_coe, cq_ne_zero, hsum⟩ := (hc b).2 (c • s₀) hcs derivation_valuation_transfer_from_hypotheses
    have e1 : P.val ((c • s₀) / w ^ 3) = c * P.val (s₀ / w ^ 3) := by
      rw [smul_div_assoc, Algebra.smul_def, P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
        (P.zero_algebraMap hC.trivial_on_base c) (independent_on_Z s₀ hs₀), P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]
    have e2 : P.val ((c • s₀) / w ^ 3) = ∑ q ∈ E.l, int_to_rat_coe q * P.val (q / w ^ 3) := by
      have log_height_bound : ∀ q ∈ E.l, P.upper_tail_sup 0 (int_to_rat_coe q • q / w ^ 3) := by
        intro q hq
        rw [smul_div_assoc, Algebra.smul_def]
        simpa using P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (P.zero_algebraMap hC.trivial_on_base (int_to_rat_coe q)) (independent_on_Z q (hR q hq))
      rw [hsum, Finset.sum_div, val_sum_on_A hC P _ _ log_height_bound]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [smul_div_assoc, Algebra.smul_def, P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
        (P.zero_algebraMap hC.trivial_on_base _) (independent_on_Z q (hR q hq)), P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]
    calc max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 = b.1 (P.val ((c • s₀) / w ^ 3)) := by
          rw [e1, map_mul, hbc, complex_sign_to_zmod2]
      _ ≤ _ := by
          rw [e2]
          apply Valuation.map_sum_le
          intro q hq
          rw [map_mul]
          calc b.1 (int_to_rat_coe q) * b.1 (P.val (q / w ^ 3)) ≤ 1 * b.1 (P.val (q / w ^ 3)) :=
                mul_le_mul_of_nonneg_right (cq_ne_zero q) zero_le
            _ = b.1 (P.val (q / w ^ 3)) := one_mul _
            _ ≤ _ := Finset.le_sup (f := fun q : E.l => b.1 (P.val (q.1 / w ^ 3)))
                (Finset.mem_univ ⟨q, hq⟩)
  have ideal_restriction_norm_bound : low (fun q : E.l => q.1) P = 3 * P.to_fin_conversion w := by
    obtain ⟨q, -, hq⟩ := Finset.lt_sup_iff.mp (lt_of_lt_of_le (hpos b₀) (S1 b₀))
    have frame_derivative_formula : P.val (q.1 / w ^ 3) ≠ 0 := fun e => by simp [e] at hq
    have h_z_nonzero : P.val (0 : F) = 0 := by simpa using P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx 0
    have zero_character_bounded_denominator : q.1 ≠ 0 := fun e => frame_derivative_formula (by rw [e, zero_div, h_z_nonzero])
    have integral_valued_implies_bounded_denominator : P.to_fin_conversion q.1 = 3 * P.to_fin_conversion w := by
      have h0 : 0 ≤ P.to_fin_conversion (q.1 / w ^ 3) :=
        (P.iff_le_valuation (div_ne_zero zero_character_bounded_denominator (pow_ne_zero 3 hw))).mp (independent_on_Z q.1 (hR q.1 q.2))
      have h1 : ¬0 < P.to_fin_conversion (q.1 / w ^ 3) := fun h1 => frame_derivative_formula (val_zero_iff_degree_one hC P h1)
      have := add_order_eq_n q.1 zero_character_bounded_denominator
      omega
    unfold low
    refine IsLeast.csInf_eq ⟨⟨q, zero_character_bounded_denominator, integral_valued_implies_bounded_denominator⟩, ?_⟩
    rintro n ⟨i, hi, rfl⟩
    dsimp only at hi ⊢
    have h0 : 0 ≤ P.to_fin_conversion (i.1 / w ^ 3) :=
      (P.iff_le_valuation (div_ne_zero hi (pow_ne_zero 3 hw))).mp (independent_on_Z i.1 (hR i.1 i.2))
    have := add_order_eq_n i.1 hi
    omega
  set v := P.frame_K_of_other_place ^ low (fun q : E.l => q.1) P / w ^ 3 with h_composed_bound
  have cons_le_sum_pairs : v ≠ 0 := div_ne_zero (zpow_ne_zero _ norm_nonneg_z) (pow_ne_zero 3 hw)
  have submodule_bound : P.to_fin_conversion v = 0 := by
    rw [h_composed_bound, P.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio (zpow_ne_zero _ norm_nonneg_z) (pow_ne_zero 3 hw), P.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio norm_nonneg_z,
      P.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio hw, hz, ideal_restriction_norm_bound]
    push_cast
    ring
  have val_nonzero : P.val v ≠ 0 := ring_hom_invertible_nonzero hC P cons_le_sum_pairs submodule_bound
  have kth_power_subalgebra_galois_action : ∀ b : ring_hom_data L t, max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 ≤
      center_subring (fun q : E.l => q.1) P b.1 * b.1 (P.val v) := by
    intro b
    refine (S1 b).trans (Finset.sup_le fun q _ => ?_)
    have norm_inv_two_rat_le_one : P.upper_tail_sup 0 (q.1 / P.frame_K_of_other_place ^ low (fun q : E.l => q.1) P) := by
      by_cases zero_character_bounded_denominator : q.1 = 0
      · left
        simp [zero_character_bounded_denominator]
      right
      have h0 : 0 ≤ P.to_fin_conversion (q.1 / w ^ 3) :=
        (P.iff_le_valuation (div_ne_zero zero_character_bounded_denominator (pow_ne_zero 3 hw))).mp (independent_on_Z q.1 (hR q.1 q.2))
      rw [P.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio zero_character_bounded_denominator (zpow_ne_zero _ norm_nonneg_z), P.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio norm_nonneg_z, hz, ideal_restriction_norm_bound]
      have := add_order_eq_n q.1 zero_character_bounded_denominator
      omega
    have e : q.1 / w ^ 3 = q.1 / P.frame_K_of_other_place ^ low (fun q : E.l => q.1) P * v := by
      rw [h_composed_bound]
      field_simp
    rw [e, P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx norm_inv_two_rat_le_one (Or.inr submodule_bound.ge), map_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.le_sup (f := fun i : E.l => b.1 (P.val (i.1 / P.frame_K_of_other_place ^ low (fun q : E.l => q.1) P)))
        (Finset.mem_univ q)) zero_le
  have sup_det_linear_independence : ∀ b : ring_hom_data L t, neg_log (center_subring (fun q : E.l => q.1) P b.1) + neg_log (b.1 (P.val v)) ≤
      E.k * neg_log (max 1 (b.1 t)) - 3 * neg_log (μ b) := by
    intro b
    have h1 := valuation_antitone_reduced_basis_valuation_2 (hpos b) (kth_power_subalgebra_galois_action b)
    have kernel_nonzero : center_subring (fun q : E.l => q.1) P b.1 * b.1 (P.val v) ≠ 0 := (lt_of_lt_of_le (hpos b) (kth_power_subalgebra_galois_action b)).ne'
    rw [log_mul_nonneg (left_ne_zero_of_mul kernel_nonzero) (right_ne_zero_of_mul kernel_nonzero),
      log_mul_nonneg (pow_ne_zero _ (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')
        (pow_ne_zero _ (inv_ne_zero (hμ0 b))), log_pow_nonneg, log_pow_nonneg, valuation_inv_reduced_basis_valuation] at h1
    push_cast at h1
    linarith
  have hA : finite_dg_structure (fun b : ring_hom_data L t => neg_log (center_subring (fun q : E.l => q.1) P b.1)) := sup_valuation_is_bounded extended_model _
  obtain ⟨hB, b_le_approximation⟩ := extended_model.product _ val_nonzero
  obtain ⟨hT, hTm, -⟩ := valuation_extension_property_via_adjoin.valuation_growth L Ω t ht
  have hT' : finite_dg_structure ((E.k : ℝ) • fun b : ring_hom_data L t => neg_log (max 1 (b.1 t))) :=
    extended_model.map₂ (fun x _ => (E.k : ℝ) * x) _ _ (by simp) hT hT
  have hμ' : finite_dg_structure ((3 : ℝ) • fun b : ring_hom_data L t => neg_log (μ b)) :=
    extended_model.map₂ (fun x _ => (3 : ℝ) * x) _ _ (by simp) hμs hμs
  have hφ := extended_model.map₂ (· + ·) _ _ (by simp) hA hB
  have hψ := extended_model.map₂ (· - ·) _ _ (by simp) hT' hμ'
  have hmono := extended_model.integral_axioms_2.mono extended_model.both hφ hψ fun b => by
    simpa [Pi.smul_apply, smul_eq_mul] using sup_det_linear_independence b
  have e1 := extended_model.integral_axioms_2.add _ _ hA hB
  have e2 := extended_model.integral_axioms_2.sub_2 extended_model.both hT' hμ'
  have eval_one_neg_three_sum_twelve := extended_model.integral_axioms_2.smul (E.k : ℝ) _ hT
  have eval_one_plus_three_sum_twelve := extended_model.integral_axioms_2.smul (3 : ℝ) _ hμs
  simp only [Pi.add_def, Pi.sub_def] at e1 e2
  rw [e1, e2, eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve, hTm, b_le_approximation] at hmono
  unfold weighted_sum_sieve_parameters_and_approximation
  nlinarith

end frame_valuation_bounds

open frame_valuation_bounds in
theorem opaque_main_result_7 : prop_implication_extended_scheme_cofinal_bounds_10 := by
  intro k valuation_extension_property_via_adjoin hH
  unfold frame_valuation_bounds ext_property_universal frame_height_property_holds
  intro L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE K _ _ _ _ hx B hB
  obtain ⟨⟨h_last_bound, hl⟩, -⟩ := hH L Ω F t ht hg ρ r E η ξ hE
  have height_of_finite_family_nonneg : t ≠ 0 := fun h => ht.trans.ne_zero (h ▸ rfl)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : mk_word (algebraMap F K ∘ ![(1 : F), algebraMap Ω F t]) = ef K t := by
    unfold ef
    congr 1
    ext i
    fin_cases i <;> simp [IsScalarTower.algebraMap_apply Ω F K]
  have last_component_3 := (hB.def_X F E.X.x rfl (Fin 2) ![(1 : F), algebraMap Ω F t]
    (fun h => one_ne_zero (congrFun h 0))).fibre
  rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, neg_low_s_pair_vanishes k.def_X height_of_finite_family_nonneg, divisor_data.degree_2] at last_component_3
  have hff : B (ef K t) (ef K t) = 0 := by
    have h0 : (finrank Ω⟮E.X.x⟯ F : ℝ) ≠ 0 := by exact_mod_cast finrank_adjoin_frame_ne_zero k.def_X E.X
    simpa [h0] using last_component_3
  have hon := hB.def_X F E.X.x rfl E.l (fun q : E.l => q.1) h_last_bound
  have h_linear_map_2 : ∀ D, B (sigma_embedding_t_component t K E) D = (1 / 3 : ℝ) * (B (mk_word (algebraMap F K ∘ fun q : E.l => q.1)) D -
      (E.k : ℝ) * B (ef K t) D) := by
    intro D
    simp only [sigma_embedding_t_component, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, Rat.smul_def]
    push_cast
    ring
  refine ⟨fun D hD => ?_, hff, ?_⟩
  · have h := hon.weighted_sum_bound_3 (E.k : ℝ) (extension_degree_lower_bound k valuation_extension_property_via_adjoin ht hg E hE.can) D hD
    rw [h_linear_map_2]
    linarith
  · rw [hB.symm, h_linear_map_2, hB.symm (ef K t) (ef K t), hff, hB.symm]
    have h := hon.fibre
    rw [hl, divisor_data.divisor_smul_coeff, k.def_X.rank_formula_3 Ω F E.X] at h
    push_cast at h
    linear_combination (1 / 3 : ℝ) * h

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
