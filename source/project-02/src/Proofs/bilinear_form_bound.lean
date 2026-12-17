import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical

namespace frame_valuation_power_bounds

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem frame_module_power_membership (k : main_prop_structure) [alg_closed_char_zero_with_transcendental_ext Ω F] (hB : transcendental_extension_setup L t) (hg : 2 ≤ genus_2 Ω F) {X : Frame Ω F}
    {b : ring_hom_data L t} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} (hM : full_reduction_structure_axioms X b.1 M) {m : ℕ} (hm : 1 ≤ m) {q : F}
    (hq : q ∈ X.R m 0) (h1 : ∀ i, M.minimal_bound_implies_main X m i q ≤ 1) (β : S.dependent_pair_type) : q * M.gen X β ^ m ∈ M.computable_with_exp_bound β := by
  obtain ⟨-, add_order_eq_n, hgen, -, -⟩ := k.form.triple_from_pair L Ω F t hB hg X b S M hM
  have complex_sign_to_zmod2 : ∀ i, M.v i (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) = 1 → M.v i (q * M.gen X β ^ m) ≤ 1 := by
    intro i hi
    have hD : X.D (M.z i) ≠ 0 := by
      intro h0
      rw [h0] at hi
      simp at hi
    have e : q * M.gen X β ^ m = q / X.D (M.z i) ^ (m : ℤ) * (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) ^ m := by
      rw [zpow_neg_one, zpow_natCast]
      field_simp
      ring
    rw [e, map_mul, map_pow, hi, one_pow, mul_one]
    exact h1 i
  refine ⟨fun x hx => ?_, complex_sign_to_zmod2 _ (hgen β).1, complex_sign_to_zmod2 _ (hgen β).2.1⟩
  have q_pair : x.upper_tail_sup (-(m * X.K x)) q := by
    have := (k.def_X.valuation_ring_membership Ω F _ q).1 hq x
    simpa [Frame.R] using this
  have hgx : x.upper_tail_sup (m * X.K x) (M.gen X β ^ m) := by
    by_cases h0 : M.gen X β = 0
    · exact Or.inl (by simp [h0, show m ≠ 0 by omega])
    · exact Or.inr (by rw [x.valuation_nat_pow_scales k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio h0, add_order_eq_n β x hx])
  simpa using x.field_valuation_mul k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio q_pair hgx

theorem frame_coefficient_bound (k : main_prop_structure) (valuation_extension_property_via_adjoin : hyperelliptic_data_bundle) (hca : module_action_scalar_compat) [alg_closed_char_zero_with_transcendental_ext Ω F] (hB : transcendental_extension_setup L t) (hg : 2 ≤ genus_2 Ω F)
    {X : Frame Ω F} {l : Finset F} {ceil_t_pow : ℕ} (hcan : derivation_valuation_condition_valuation_derivation_degree L t X l ceil_t_pow) (hl : l.Nonempty) (b : ring_hom_data L t)
    {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} (hP : good_model_structure_scheme_height_bounds X b.1 M ∅) {n : ℕ} (hn : 1 ≤ n) {v : F}
    (frame_derivative_formula : v ∈ X.R ((3 * n : ℕ) : ℤ) 0) :
    inf_coefficient_bound (fun q : l => q.1) n b.1 v ≤ (max 1 (b.1 t))⁻¹ ^ (ceil_t_pow * n) * frame_sup_norm_reduced_basis_valuation X ((3 * n : ℕ) : ℤ) b.1 v := by
  have hM := hP.model
  obtain ⟨-, -, -, derivation_valuation_transfer_from_hypotheses, -⟩ := k.form.triple_from_pair L Ω F t hB hg X b S M hM
  have h_s_c_ne_zero := derivation_valuation_transfer_from_hypotheses ((3 * n : ℕ) : ℤ) (by omega) v frame_derivative_formula
  set t0 : Ω := if 1 < b.1 t then t else 1 with height_of_finite_family_nonneg
  have b_eq_max_one : b.1 t0 = max 1 (b.1 t) := by
    by_cases h : 1 < b.1 t
    · simp [height_of_finite_family_nonneg, h, h.le]
    · simp [height_of_finite_family_nonneg, h, not_lt.1 h]
  have t_ne_zero : t0 ≠ 0 := by
    intro h0
    have := b_eq_max_one
    rw [h0, map_zero] at this
    exact absurd this.symm (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _)))
  have h_adjoin_condition : ∀ V : ValuationSubring F, adjoin_simple_condition b.1 V →
      max 1 (V.valuation (algebraMap Ω F t)) = V.valuation (algebraMap Ω F t0) := by
    intro V hV
    by_cases h : 1 < b.1 t
    · have htne : t ≠ 0 := by
        rintro rfl
        simp at h
      have hinv : algebraMap Ω F t⁻¹ ∈ V := hV _ (by rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ h).le)
      rw [← V.valuation_le_one_iff, map_inv₀, map_inv₀] at hinv
      have h1 : 1 ≤ V.valuation (algebraMap Ω F t) := by
        have kernel_nonzero : V.valuation (algebraMap Ω F t) ≠ 0 := by simp [htne]
        exact (inv_le_one₀ (zero_lt_iff.2 kernel_nonzero)).1 hinv
      simp [height_of_finite_family_nonneg, h, h1]
    · have ht : algebraMap Ω F t ∈ V := hV _ (not_lt.1 h)
      rw [← V.valuation_le_one_iff] at ht
      simp [height_of_finite_family_nonneg, h, ht]
  have key : ∀ c : Ω, c ≠ 0 → frame_sup_norm_reduced_basis_valuation X ((3 * n : ℕ) : ℤ) b.1 v ≤ b.1 c * max 1 (b.1 t) ^ (ceil_t_pow * n) →
      inf_coefficient_bound (fun q : l => q.1) n b.1 v ≤ b.1 c := by
    intro c hc hle
    apply csInf_le (OrderBot.bddBelow _)
    refine ⟨c, hc, rfl, fun V hV => ?_⟩
    obtain ⟨β, hβ⟩ := valuation_extension_property_via_adjoin.centre L Ω F t hB X b S M hM.pre V hV
    have h_bound_60 := hca L Ω F t hB hg X l ceil_t_pow hcan b S M ∅ hP β V hβ
    obtain ⟨q, q_ne_zero_2, hqs⟩ := l.exists_mem_eq_sup hl V.valuation
    rw [h_adjoin_condition V hV, hqs] at h_bound_60
    have valuation_t0_ne_zero : V.valuation (algebraMap Ω F t0) ≠ 0 := by simp [t_ne_zero]
    have zero_character_bounded_denominator : q ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul] at h_bound_60
      exact pow_ne_zero _ valuation_t0_ne_zero h_bound_60.symm
    have hg0 : M.gen X β ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_pow (by norm_num), mul_zero] at h_bound_60
      exact pow_ne_zero _ valuation_t0_ne_zero h_bound_60.symm
    set c1 : Ω := c * t0 ^ (ceil_t_pow * n) with hc1
    have c1_nonneg : c1 ≠ 0 := mul_ne_zero hc (pow_ne_zero _ t_ne_zero)
    have hw : (c1⁻¹ • v) * M.gen X β ^ (3 * n) ∈ M.computable_with_exp_bound β := by
      refine frame_module_power_membership k hB hg hM (by omega) ((X.R _ 0).smul_mem _ frame_derivative_formula) (fun i => ?_) β
      simp only [reduction_problem_data.minimal_bound_implies_main, smul_div_assoc]
      rw [hM.tocompatible_valuation_axioms.val_smul_valuation_order_reduction, map_inv₀]
      have h1 : M.minimal_bound_implies_main X ((3 * n : ℕ) : ℤ) i v ≤ b.1 c1 := by
        rw [hc1, map_mul, map_pow, b_eq_max_one]
        exact (h_s_c_ne_zero ▸ Finset.le_sup (f := fun i => M.minimal_bound_implies_main X ((3 * n : ℕ) : ℤ) i v) (Finset.mem_univ i)).trans hle
      have hb1 : b.1 c1 ≠ 0 := by simp [c1_nonneg]
      calc (b.1 c1)⁻¹ * M.v i (v / X.D (M.z i) ^ ((3 * n : ℕ) : ℤ)) ≤ (b.1 c1)⁻¹ * b.1 c1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := inv_mul_cancel₀ hb1
    refine ⟨⟨q, q_ne_zero_2⟩, v / (algebraMap Ω F c * q ^ n), ?_, ?_⟩
    · have ha : v / (algebraMap Ω F c * q ^ n) = ((c1⁻¹ • v) * M.gen X β ^ (3 * n)) *
          (algebraMap Ω F t0 ^ (ceil_t_pow * n) / (q * M.gen X β ^ 3) ^ n) := by
        have : algebraMap Ω F t0 ≠ 0 := by simp [t_ne_zero]
        have : algebraMap Ω F c ≠ 0 := by simp [hc]
        rw [hc1, Algebra.smul_def, map_inv₀, map_mul, map_pow]
        field_simp
        ring
      rw [ha]
      refine V.mul_mem _ _ (hβ _ hw) ?_
      rw [← V.valuation_le_one_iff, map_div₀, map_pow, map_pow, map_mul, map_pow, h_bound_60, pow_mul]
      exact (div_self (pow_ne_zero _ (pow_ne_zero _ valuation_t0_ne_zero))).le
    · have : algebraMap Ω F c ≠ 0 := by simp [hc]
      rw [Algebra.smul_def]
      field_simp
  by_cases h0 : frame_sup_norm_reduced_basis_valuation X ((3 * n : ℕ) : ℤ) b.1 v = 0
  · rw [h0, mul_zero]
    obtain ⟨c, hc0, hc1⟩ := b.b_exists_lt_one
    by_contra hpos
    rw [not_le] at hpos
    obtain ⟨N, hN⟩ := b.b_pow_arbitrarily_small hpos hc1
    have := key (c ^ N) (pow_ne_zero _ hc0) (by rw [h0]; positivity)
    exact lt_irrefl _ (this.trans_lt hN)
  · have kernel_nonzero : (Finset.univ : Finset S.ι).Nonempty := by
      by_contra kernel_nonzero
      rw [Finset.not_nonempty_iff_eq_empty] at kernel_nonzero
      exact h0 (by rw [h_s_c_ne_zero, kernel_nonzero, Finset.sup_empty]; rfl)
    obtain ⟨i, -, hi⟩ := Finset.univ.exists_mem_eq_sup kernel_nonzero fun i => M.minimal_bound_implies_main X ((3 * n : ℕ) : ℤ) i v
    obtain ⟨c0, hc0⟩ := hM.group i (v / X.D (M.z i) ^ ((3 * n : ℕ) : ℤ))
    have h_cn_nonneg : frame_sup_norm_reduced_basis_valuation X ((3 * n : ℕ) : ℤ) b.1 v = b.1 c0 := by rw [h_s_c_ne_zero, hi, reduction_problem_data.minimal_bound_implies_main, hc0]
    have c0_nonneg : c0 ≠ 0 := by
      rintro rfl
      exact h0 (by rw [h_cn_nonneg, map_zero])
    have hT : max 1 (b.1 t) ^ (ceil_t_pow * n) ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _)))
    have := key (c0 / t0 ^ (ceil_t_pow * n)) (div_ne_zero c0_nonneg (pow_ne_zero _ t_ne_zero)) (by
      rw [map_div₀, map_pow, b_eq_max_one, div_mul_cancel₀ _ hT, h_cn_nonneg])
    rw [map_div₀, map_pow, b_eq_max_one] at this
    rw [h_cn_nonneg, inv_pow, mul_comm]
    exact this


theorem quadratic_inequality_asymptotic {scaled_la_minus_delta la Q c a g ceil_t_pow : ℝ} (h : ∀ n : ℕ, 1 ≤ n →
    la + (3 * n) * (3 * n - 1) / 2 * scaled_la_minus_delta + (3 * n * a + 1 - g) * (ceil_t_pow * n) ≤ n ^ 2 / 2 * Q + c * (n + 1)) :
    9 * scaled_la_minus_delta + 6 * ceil_t_pow * a ≤ Q := by
  by_contra hlt
  rw [not_le] at hlt
  set δ := 9 * scaled_la_minus_delta + 6 * ceil_t_pow * a - Q with hδ
  have h_delta_nonneg : 0 < δ := by linarith
  set R := 4 * |c| + 2 * |la| + 3 * |scaled_la_minus_delta| + 2 * |(1 - g) * ceil_t_pow| with hR
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
  have h1 := h (N + 1) (by omega)
  push_cast at h1
  set x : ℝ := N + 1 with hx
  have hx1 : 1 ≤ x := by simp [hx]
  have hxR : R < x * δ := by
    rw [div_lt_iff₀ h_delta_nonneg] at hN
    nlinarith
  have key : x ^ 2 * δ ≤ 2 * c * (x + 1) - 2 * la + 3 * x * scaled_la_minus_delta - 2 * ((1 - g) * ceil_t_pow) * x := by
    rw [hδ]; nlinarith
  have hb : 2 * c * (x + 1) - 2 * la + 3 * x * scaled_la_minus_delta - 2 * ((1 - g) * ceil_t_pow) * x ≤ x * R := by
    have e1 : c * (x + 1) ≤ |c| * (2 * x) := by
      have := le_abs_self c
      have := abs_nonneg c
      nlinarith
    have e2 : -la ≤ |la| * x := by
      have := neg_abs_le la
      have := abs_nonneg la
      nlinarith
    have eval_one_neg_three_sum_twelve : x * scaled_la_minus_delta ≤ x * |scaled_la_minus_delta| := mul_le_mul_of_nonneg_left (le_abs_self scaled_la_minus_delta) (by linarith)
    have eval_one_plus_three_sum_twelve : -(((1 - g) * ceil_t_pow) * x) ≤ |(1 - g) * ceil_t_pow| * x := by
      have := neg_abs_le ((1 - g) * ceil_t_pow)
      nlinarith
    rw [hR]; nlinarith
  nlinarith


theorem valuation_power_properties_2 (valuation_extension_property_via_adjoin : hyperelliptic_data_bundle) (hB : transcendental_extension_setup L t) (extended_model : integral_valuation_structure L t) (j : ℕ) :
    finite_dg_structure (fun b : ring_hom_data L t => neg_log ((max 1 (b.1 t))⁻¹ ^ j)) ∧
      step_mean (fun b : ring_hom_data L t => neg_log ((max 1 (b.1 t))⁻¹ ^ j)) = j := by
  obtain ⟨hS, hM, -⟩ := valuation_extension_property_via_adjoin.valuation_growth L Ω t hB
  have e : (fun b : ring_hom_data L t => neg_log ((max 1 (b.1 t))⁻¹ ^ j)) = (-(j : ℝ)) • fun b : ring_hom_data L t => neg_log (max 1 (b.1 t)) := by
    funext b
    simp only [log_pow_nonneg, valuation_inv_reduced_basis_valuation, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  refine ⟨?_, by rw [extended_model.integral_axioms_2.smul _ _ hS, hM]; ring⟩
  exact extended_model.map₂ (fun x _ => -(j : ℝ) * x) _ _ (by simp) hS hS

theorem norm_bot_eq_zero (extended_model : integral_valuation_structure L t) {V : Type} [AddCommGroup V] [Module Ω V] (ν : ring_hom_data L t → V → ℝ≥0) :
    volume_of_submodule ν (⊥ : Submodule Ω V) = 0 := by
  have h : ∀ (r : ℕ) (e : Fin r → V), r = 0 → ∀ w : V → ℝ≥0, atom_2 Ω w e = 1 := by
    rintro r e rfl w
    simp [atom_2]
  have h0 : (fun b : ring_hom_data L t => neg_log (atom_2 Ω (ν b) (lift_to_extended_index (⊥ : Submodule Ω V)))) = 0 := by
    funext b
    rw [h _ _ (finrank_bot Ω V), valuation_one_eq_zero_reduced_basis_valuation]
    rfl
  rw [volume_of_submodule, h0, extended_model.integral_axioms_2.zero_2]

end frame_valuation_power_bounds

open frame_valuation_power_bounds in
theorem main_result_bilinear_form_upper_bound : bilinear_form_degree_bound_implication := by
  intro k valuation_extension_property_via_adjoin hca h_mul_le_mul_15 h_extra_67 h_decomp_12 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hI C hCX
  set s : E.l → F := fun q => q.1 with hs
  obtain ⟨⟨hs0, h_total_degree⟩, -⟩ := h_extra_67 L Ω F t hB hg ρ r E η ξ hE
  have neg_low_s_eq : neg_low_s Ω s = (3 : ℤ) • E.X.K := h_total_degree
  have h_deficiency_inv := hI.def_X F E.X.x rfl E.l s hs0
  obtain ⟨hff, h_diff_det_2⟩ := (h_decomp_12 L Ω F t hB hg ρ r E η ξ hE K hx B hI).2
  have degree_map_preserved := k.def_X.rank_formula_3 Ω F E.X
  set D : ℝ := (finrank Ω⟮E.X.x⟯ F : ℝ)
  set schwarz_form_and_metric_smoothness := mk_word (algebraMap F K ∘ s) with h_log_height_nonneg_4
  have hsym := hI.symm (ef K t) schwarz_form_and_metric_smoothness
  have supported_by_k : D * B (sigma_embedding_t_component t K E) (sigma_embedding_t_component t K E) = (D * B schwarz_form_and_metric_smoothness schwarz_form_and_metric_smoothness - 2 * E.k * (D * B (ef K t) schwarz_form_and_metric_smoothness)) / 9 := by
    simp only [sigma_embedding_t_component, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, Rat.smul_def] at h_diff_det_2 ⊢
    rw [← h_log_height_nonneg_4] at h_diff_det_2 ⊢
    rw [hsym] at *
    push_cast at h_diff_det_2 ⊢
    rw [hff] at h_diff_det_2 ⊢
    ring
  have hfX : D * B (ef K t) schwarz_form_and_metric_smoothness = 3 * (2 * genus_2 Ω F - 2) := by
    simp only [sigma_embedding_t_component, map_smul, map_sub, Rat.smul_def] at h_diff_det_2
    rw [← h_log_height_nonneg_4, hff] at h_diff_det_2
    push_cast at h_diff_det_2
    linarith
  have hK : (E.X.K.degree_2 : ℝ) = 2 * genus_2 Ω F - 2 := by exact_mod_cast degree_map_preserved
  have total_coeff_degree : 0 < (neg_low_s Ω s).degree_2 := by
    rw [neg_low_s_eq, divisor_data.divisor_smul_coeff, degree_map_preserved]
    have : (2 : ℤ) ≤ genus_2 Ω F := by exact_mod_cast hg
    nlinarith
  obtain ⟨c, hc⟩ := h_deficiency_inv.volume total_coeff_degree
  rw [supported_by_k, hfX]
  suffices h : 9 * C.scaled_la_minus_delta + 6 * E.k * (2 * genus_2 Ω F - 2) ≤ D * B schwarz_form_and_metric_smoothness schwarz_form_and_metric_smoothness by linarith
  refine quadratic_inequality_asymptotic (la := C.la) (c := c) (g := genus_2 Ω F) fun n hn => ?_
  obtain ⟨h_vol_bound_2, hvol⟩ := hc n
  set m : ℤ := ((3 * n : ℕ) : ℤ) with hm
  have exponential_inverse_for_level_two : (2 : ℤ) ≤ m := by omega
  have bound_n := (k.delta_lacunary_formula L Ω F t hB hg C).2.2 m exponential_inverse_for_level_two
  have h_flatten_triple := (k.flatten_triple_indexed_function L Ω F t hB hg C m exponential_inverse_for_level_two).1
  simp only [hCX] at bound_n h_flatten_triple
  have hW : bounded_element_submodule Ω (n • neg_low_s Ω s) = E.X.R m 0 := by
    rw [neg_low_s_eq, Frame.R, add_zero, ← natCast_zsmul, smul_smul]
    congr 1
    rw [hm]
    push_cast
    ring_nf
  have hdim := k.def_X.finrank_degree Ω F (m • E.X.K) (by
    rw [divisor_data.divisor_smul_coeff, degree_map_preserved]
    have : (2 : ℤ) ≤ genus_2 Ω F := by exact_mod_cast hg
    nlinarith)
  rw [divisor_data.divisor_smul_coeff, degree_map_preserved, ← add_zero (m • E.X.K), ← Frame.R] at hdim
  have hd : (finrank Ω (E.X.R m 0) : ℝ) = 3 * n * (2 * genus_2 Ω F - 2) + 1 - genus_2 Ω F := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hdim
    push_cast at this
    rw [this, hm]
    push_cast
    ring
  have extended_model := k.local_existence_main hB
  obtain ⟨im_eq_neg_c_sq, h_sieve_weight⟩ := valuation_power_properties_2 valuation_extension_property_via_adjoin hB extended_model (E.k * n)
  have hl : E.l.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h =>
    hs0 (funext fun q => absurd q.2 (by simp [h]))
  have hml := (k.combined_axioms.degree L Ω t hB F F F).map_le (C.ν m) (fun b => inf_coefficient_bound s n b.1) LinearMap.id
    (E.X.R m 0) (fun b => (max 1 (b.1 t))⁻¹ ^ (E.k * n)) h_flatten_triple (by rw [Submodule.map_id, ← hW]; exact h_vol_bound_2)
    (fun b => pow_pos (inv_pos.2 (lt_of_lt_of_le one_pos (le_max_left _ _))) _) im_eq_neg_c_sq (fun b v frame_derivative_formula => by
      obtain ⟨S, M, hP⟩ := (h_mul_le_mul_15 L Ω F t hB hg ρ r E η ξ hE).1 b
      have := frame_coefficient_bound k valuation_extension_property_via_adjoin hca hB hg hE.can hl b hP hn frame_derivative_formula
      show inf_coefficient_bound s n b.1 v ≤ _ * frame_sup_norm_reduced_basis_valuation C.X m b.1 v
      rw [hCX]
      exact this)
  rw [Submodule.map_id, LinearMap.ker_id, inf_bot_eq, norm_bot_eq_zero extended_model, h_sieve_weight, bound_n, hd] at hml
  rw [hW] at hvol
  have unitary_inverse_product : (m : ℝ) = 3 * n := by rw [hm]; push_cast; ring
  rw [unitary_inverse_product] at hml
  push_cast at hml hvol ⊢
  linarith

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
