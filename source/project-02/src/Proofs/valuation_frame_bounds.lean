import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.injective_nonzero_galois_stable

open Module reduced_basis_valuation
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] {t : Ω}

theorem over_implies_valuation_bound_at_squared_generator (hK : main_prop_structure) (hB : transcendental_extension_setup L t) (X : Frame Ω F) (b : ring_hom_data L t) {S : galois_frame_structure L}
    {M : reduction_problem_data Ω F S} (hM : good_model b.1 M) {q : F} (hq : q ∈ X.R 2 0) {β : S.dependent_pair_type} {x : valuation_subring_data_reduced_basis_valuation Ω F}
    (hx : M.Over x β) : x.upper_tail_sup 0 (q * M.gen X β ^ 2) := by
  by_cases zero_character_bounded_denominator : q = 0
  · subst zero_character_bounded_denominator
    rw [zero_mul]
    exact Or.inl rfl
  have h := (hK.form.gen_val_props L Ω F t hB X b S M hM β 2 q).2.2.1 zero_character_bounded_denominator x hx
  have hL := (hK.def_X.valuation_ring_membership Ω F _ q).mp hq x
  refine Or.inr ?_
  rw [show M.gen X β ^ 2 = M.gen X β ^ (2 : ℤ) by norm_num, h]
  rcases hL with h0 | h1
  · exact absurd h0 zero_character_bounded_denominator
  · simp at h1
    omega

theorem finsupp_single_sum_degree {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (s : Finset (valuation_subring_data_reduced_basis_valuation k K)) :
    (∑ P ∈ s, Finsupp.single P (1 : ℤ) : divisor_data k K).degree_2 = s.card := by
  induction s using Finset.induction_on with
  | empty => simp [divisor_data.degree_2]
  | insert P s hP ih =>
    rw [Finset.sum_insert hP, divisor_data.add_is_additive, ih, Finset.card_insert_of_notMem hP]
    simp [divisor_data.degree_2, Finsupp.sum_single_index]
    ring

theorem frame_sup_bound (hK : main_prop_structure) (hB : transcendental_extension_setup L t) (hg : 2 ≤ genus_2 Ω F) (X : Frame Ω F) (b : ring_hom_data L t)
    {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} (hM : full_reduction_structure_axioms X b.1 M) (T : ∀ i, Finset (valuation_subring_data_reduced_basis_valuation L (S.K i)))
    (hT : ∀ i, ∀ P ∈ T i, (⟨i, P⟩ : S.dependent_pair_type) ∉ S.count_in_N) (hcard : ∀ i, 2 * S.d i < (T i).card)
    (y : S.dependent_pair_type → valuation_subring_data_reduced_basis_valuation Ω F) (hy : ∀ β ∈ Finset.univ.sigma T, M.sp (y β) = β) {q : F} (hq : q ∈ X.R 2 0) :
    frame_sup_norm_reduced_basis_valuation X 2 b.1 q ≤ (Finset.univ.sigma T).sup fun β => b.1 ((y β).val (q * M.gen X β ^ 2)) := by
  have hC := hK.def_X
  have hpre := hM.pre
  have := S.pos
  set m := (Finset.univ.sigma T).sup fun β => b.1 ((y β).val (q * M.gen X β ^ 2)) with hm
  have derivation_valuation_transfer_from_hypotheses := (hK.form.frame_sup_norm_reduced_basis_valuation L Ω F t hB X b S M hpre 2 (by norm_num) q hq).2
  by_contra hlt
  rw [not_le, derivation_valuation_transfer_from_hypotheses] at hlt
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => M.minimal_bound_implies_main X 2 i q
  rw [hi] at hlt
  obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ (2 : ℤ))
  have tendsto_v : M.minimal_bound_implies_main X 2 i q = b.1 c := hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [tendsto_v, map_zero] at hlt
    exact absurd hlt (not_lt.mpr zero_le)
  have hbc : b.1 c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  set q' := c⁻¹ • q with h_forall_a_b
  have hq' : q' ∈ X.R 2 0 := Submodule.smul_mem _ _ hq
  have hvf : ∀ j, M.minimal_bound_implies_main X 2 j q' = (b.1 c)⁻¹ * M.minimal_bound_implies_main X 2 j q := by
    intro j
    simp only [reduction_problem_data.minimal_bound_implies_main, h_forall_a_b, smul_div_assoc]
    rw [hM.tocompatible_valuation_axioms.val_smul_valuation_order_reduction, map_inv₀]
  have hle : ∀ j, M.minimal_bound_implies_main X 2 j q' ≤ 1 := by
    intro j
    rw [hvf]
    have hj := Finset.le_sup (f := fun i => M.minimal_bound_implies_main X 2 i q) (Finset.mem_univ j)
    rw [hi, tendsto_v] at hj
    calc (b.1 c)⁻¹ * M.minimal_bound_implies_main X 2 j q ≤ (b.1 c)⁻¹ * b.1 c := mul_le_mul' le_rfl hj
      _ = 1 := inv_mul_cancel₀ hbc
  have house_one_le_one_house_function_and_theta_polynomials : M.minimal_bound_implies_main X 2 i q' = 1 := by rw [hvf, tendsto_v, inv_mul_cancel₀ hbc]
  have cone_witt_cond := ((hK.form.triple_from_pair L Ω F t hB hg X b S M hM).2.2.2.2 2 0
    (fun x hx => (hx (Finsupp.zero_apply)).elim)).1 q' hq' hle
  have hsk := hK.model.skel L S
  have hmem := ((hsk.2.2.2.2.2.1 2 (M.push 0) (M.scaled_reduction X 2 q')
    (fun β _ => by rw [M.push_zero]; rfl)).mp cone_witt_cond).1 i
  rw [M.push_zero, add_zero] at hmem
  have rational_in_zmultiples_implies_zero : M.scaled_reduction X 2 q' i ≠ 0 := (hM.tocompatible_valuation_axioms.red_ne_zero_iff_val_eq_one (hle i)).mp house_one_le_one_house_function_and_theta_polynomials
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ P ∈ T i, 1 - 2 * (S.X i).K P ≤ P.to_fin_conversion (M.scaled_reduction X 2 q' i) := by
    intro P hP
    have h_card_le_iterate_2 : (⟨i, P⟩ : S.dependent_pair_type) ∈ Finset.univ.sigma T := Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hP⟩
    have beta_prime_bound := hT i P hP
    have h_le_two_s_minus_t : S.H_dominates_image ⟨i, P⟩ = ⟨i, P⟩ := S.not_mem_ramification_iff_fixed.mp beta_prime_bound
    have hx : M.Over (y ⟨i, P⟩) ⟨i, P⟩ := Or.inl (hy _ h_card_le_iterate_2)
    obtain ⟨hv1, -, -, u, hu0, hu, -, h_main_bound_4⟩ := hK.form.gen_val_props L Ω F t hB X b S M hpre ⟨i, P⟩ 2 q'
    have main_implication_one_holds_number_theoretic_transfer : q' * M.gen X ⟨i, P⟩ ^ 2 = q' * M.gen X ⟨i, P⟩ ^ (2 : ℤ) := by norm_num
    have h_aeval_integral : q' * M.gen X ⟨i, P⟩ ^ 2 ∈ M.computable_with_exp_bound ⟨i, P⟩ := by
      refine ⟨fun x' hx' => over_implies_valuation_bound_at_squared_generator hK hB X b hpre hq' hx', ?_, ?_⟩
      · rw [main_implication_one_holds_number_theoretic_transfer, hv1]
        exact hle _
      · rw [h_le_two_s_minus_t, main_implication_one_holds_number_theoretic_transfer, hv1]
        exact hle _
    obtain ⟨independent_on_Z, box_extension_bound⟩ := hM.value ⟨i, P⟩ _ h_aeval_integral
    have h_j_bound_5 : b.1 ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2)) < 1 := by
      have hreg := over_implies_valuation_bound_at_squared_generator hK hB X b hpre hq hx
      rw [h_forall_a_b, smul_mul_assoc, (y ⟨i, P⟩).smul_fst_commutes hC _ hreg, map_mul, map_inv₀]
      have hxm : b.1 ((y ⟨i, P⟩).val (q * M.gen X ⟨i, P⟩ ^ 2)) ≤ m :=
        Finset.le_sup (f := fun β => b.1 ((y β).val (q * M.gen X β ^ 2))) h_card_le_iterate_2
      rw [tendsto_v] at hlt
      calc (b.1 c)⁻¹ * b.1 ((y ⟨i, P⟩).val (q * M.gen X ⟨i, P⟩ ^ 2)) ≤ (b.1 c)⁻¹ * m :=
            mul_le_mul' le_rfl hxm
        _ < (b.1 c)⁻¹ * b.1 c := mul_lt_mul_of_pos_left hlt (inv_pos.mpr (pos_iff_ne_zero.mpr hbc))
        _ = 1 := inv_mul_cancel₀ hbc
    have h_z_nonzero : P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2)) = 0 := by
      by_contra kernel_nonzero
      have h1 := box_extension_bound _ hx
      have h2 : b.1 (algebraMap L Ω (P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2)))) = 1 := b.b_algebraMap_ne_zero kernel_nonzero
      have h3 := Valuation.map_sub b.1 ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2))
        ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2) -
          algebraMap L Ω (P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2))))
      rw [sub_sub_cancel, h2] at h3
      exact lt_irrefl _ (lt_of_le_of_lt h3 (max_lt h_j_bound_5 h1))
    have h_map_degree := h_main_bound_4 (hle i)
    rw [← main_implication_one_holds_number_theoretic_transfer] at h_map_degree
    change M.red i (q' * M.gen X ⟨i, P⟩ ^ 2) = M.scaled_reduction X 2 q' i * S.gen ⟨i, P⟩ ^ (2 : ℤ) * u at h_map_degree
    rw [h_map_degree] at h_z_nonzero independent_on_Z
    have hgen := (hsk.2.2.1 ⟨i, P⟩)
    have hcusp : S.indicator_divisor i P = 0 := by simp [hsk.2.1 i P, beta_prime_bound]
    have hg0 : M.scaled_reduction X 2 q' i * S.gen ⟨i, P⟩ ^ (2 : ℤ) * u ≠ 0 :=
      mul_ne_zero (mul_ne_zero rational_in_zmultiples_implies_zero (zpow_ne_zero _ hgen.1)) hu0
    have h1 := (P.val_eq_zero_iff_nonunit hC independent_on_Z).mp h_z_nonzero
    rw [P.iff_le_valuation hg0] at h1
    have hM' := hC.valuation_log_index_multiplicative_height_valuation_decompositio L (S.K i)
    rw [hM' P _ _ (mul_ne_zero rational_in_zmultiples_implies_zero (zpow_ne_zero _ hgen.1)) hu0, hM' P _ _ rational_in_zmultiples_implies_zero (zpow_ne_zero _ hgen.1),
      P.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio hgen.1] at h1
    change P.to_fin_conversion u = 0 at hu
    have h_sober : P.to_fin_conversion (S.gen ⟨i, P⟩) = (S.X i).K P + S.indicator_divisor i P := hgen.2
    rw [h_sober, hcusp, hu] at h1
    omega
  have h_reg_cond : M.scaled_reduction X 2 q' i ∈ bounded_element_submodule L ((2 : ℤ) • (S.X i).K + (2 : ℤ) • S.indicator_divisor i - ∑ P ∈ T i, Finsupp.single P 1) := by
    rw [hC.valuation_ring_membership L (S.K i)]
    intro P
    have hP0 := (hC.valuation_ring_membership L (S.K i) _ _).mp hmem P
    refine Or.inr ?_
    have hs : (∑ P' ∈ T i, Finsupp.single P' (1 : ℤ)) P = if P ∈ T i then 1 else 0 := by
      rw [Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply]
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hs]
    split_ifs with hP
    · have h := house_zero_eq_zero_house_function_and_theta_polynomials P hP
      have hcusp : S.indicator_divisor i P = 0 := by simp [hsk.2.1 i P, hT i P hP]
      omega
    · rcases hP0 with h | h
      · exact absurd h rational_in_zmultiples_implies_zero
      · simp at h
        omega
  have total_coeff_degree : ((2 : ℤ) • (S.X i).K + (2 : ℤ) • S.indicator_divisor i - ∑ P ∈ T i, Finsupp.single P 1).degree_2 < 0 := by
    rw [divisor_data.degree_sub, divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, divisor_data.divisor_smul_coeff, finsupp_single_sum_degree]
    have hd : S.d i = ((S.X i).K + S.indicator_divisor i).degree_2 := rfl
    rw [divisor_data.add_is_additive] at hd
    have := hcard i
    omega
  rw [hC.neg_degree_trivial L (S.K i) _ total_coeff_degree] at h_reg_cond
  exact rational_in_zmultiples_implies_zero ((Submodule.mem_bot L).mp h_reg_cond)

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.injective_nonzero_galois_stable
