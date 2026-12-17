import Proofs.valuation_deriv_axioms

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open IntermediateField
open scoped NNReal Classical

namespace bounded_valuation_uniqueness

theorem bounded_valuation_rational_is_zero {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [CharZero L] (b : ring_hom_data L t) (q : ℚ)
    (h : b.1 (q : Ω) < 1) : q = 0 := by
  by_contra hq
  have := b.2.1 (q : L) (Rat.cast_ne_zero.mpr hq)
  rw [map_ratCast] at this
  rw [this] at h
  exact lt_irrefl _ h

theorem val_lt_one_sub {Ω : Type} [Field Ω] (v : Valuation Ω ℝ≥0) {x y : Ω} (hx : v x < 1) (hy : v y < 1) :
    v (x - y) < 1 :=
  lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx hy)

theorem floor_div_unique {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hB : transcendental_extension_setup L t) (b : ring_hom_data L t)
    (τ : Ω) (ρ ρ' : ℚ) (h : tau_rho_condition b τ ρ) (h' : tau_rho_condition b τ ρ') : ρ = ρ' := by
  haveI := hB.char
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have key : ∀ x : Ω, b.1 (x - ρ) < 1 → b.1 (x - ρ') < 1 → ρ = ρ' := fun x h1 h2 => by
    have := val_lt_one_sub b.1 h2 h1
    rw [show x - (ρ' : Ω) - (x - ρ) = ((ρ - ρ' : ℚ) : Ω) by push_cast; ring] at this
    exact sub_eq_zero.mp (bounded_valuation_rational_is_zero b _ this)
  rcases b.2.2 with hi | ⟨c, hc⟩
  · exact key _ (h.1 hi) (h'.1 hi)
  · exact key _ (h.2 c hc) (h'.2 c hc)

end bounded_valuation_uniqueness

set_option maxHeartbeats 2000000 in
open bounded_valuation_uniqueness in
theorem prop_chain : prop_hypothesis_chain_three_approximation := by
  intro group_action_orbit_separation dominates_level L Ω _ _ _ t hB τ φ hφ
  have diophantine_approximation_property_matrix_quadratic_form_bounds := dominates_level.mean L Ω t hB
  haveI := hB.char
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  refine ⟨fun b ρ hρ => floor_div_unique hB b τ ρ (φ b) hρ (hφ b), ?_⟩
  obtain ⟨N, -, hs, -⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.level ⟨⊥, inferInstance⟩ {τ}
  have hτ : τ ∈ N.1 := hs _ (by simp)
  have ht : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  obtain ⟨h_separation_3, π, hsurj, -, hlg, aeval_homogeneous_scaling_span_integrality_transcendence, hK⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.nonempty_extension_existence_valuation_ideal_multiplicative_properties N
  letI := h_separation_3
  set eta_T_extended : N.1 := ⟨t, ht⟩ with applied_result
  set h_tau_exists_2 : N.1 := ⟨τ, hτ⟩ with tau_n_le_inv_j
  have hnc : ∀ c : L, eta_T_extended ≠ algebraMap L N.1 c := fun c h => hB.trans (by
    have : t = algebraMap L Ω c := congrArg Subtype.val h
    rw [this]; exact isAlgebraic_algebraMap c)
  have height_of_finite_family_nonneg : eta_T_extended ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  obtain ⟨D, hD⟩ := group_action_orbit_separation.exists_derivation_unit L N.1 eta_T_extended hnc
  set X : Frame L N.1 := ⟨eta_T_extended, D, hD⟩ with hX
  have hKX := hK X rfl
  have loc : ∀ b : ring_hom_data L t, ∃ m : ℤ, ((φ b * m : ℚ) : L) = X.residue_map_abbrev (π b) h_tau_exists_2 ∧ (m : ℝ) * b.stdBasis_x N = 1 := by
    intro b
    have hu := (diophantine_approximation_property_matrix_quadratic_form_bounds.pair_AD_satisfies N b).1
    set P := π b with hP
    have bpos : ∀ x : N.1, x ≠ 0 → (0 : ℝ) < b.1 (x : Ω) := fun x hx => by
      have : b.1 (x : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hx (Subtype.ext h))
      exact_mod_cast pos_iff_ne_zero.mpr this
    have h_upper_tail_sup_9 : ∀ x : N.1, b.1 (x : Ω) < 1 → P.upper_tail_sup 1 x := fun x h => by
      by_cases hx : x = 0
      · exact Or.inl hx
      · right
        have hl := Real.log_neg (bpos x hx) (by exact_mod_cast h)
        have e := hlg b x
        unfold neg_log at e
        have : (0 : ℝ) < P.to_fin_conversion x := by
          by_contra hh; push_neg at hh; nlinarith
        exact_mod_cast (show (0 : ℤ) < P.to_fin_conversion x by exact_mod_cast this)
    have fin : ∀ (s h : N.1) (K0 : ℤ), s ≠ 0 → h_tau_exists_2 = (algebraMap L N.1 (φ b : L) + h) * (D s / s) → P.upper_tail_sup 1 h →
        P.upper_tail_sup (-K0 - 1) (D s / s) → X.K P = K0 → neg_log (b.1 (s : Ω)) = 1 →
        ∃ m : ℤ, ((φ b * m : ℚ) : L) = X.residue_map_abbrev P h_tau_exists_2 ∧ (m : ℝ) * b.stdBasis_x N = 1 := by
      intro s h K0 hs0 obtain_result_2 hh hw hK0 hls
      refine ⟨P.to_fin_conversion s, ?_, ?_⟩
      · have hreg : X.residue_map_abbrev P (h * (D s / s)) = 0 := by
          apply group_action_orbit_separation.frame_vanishing_2 L N.1 X P
          have := valuation_subring_data_reduced_basis_valuation.field_valuation_mul P group_action_orbit_separation.valuation_log_index_multiplicative_height_valuation_decompositio hh hw
          rw [hK0]; convert this using 1; ring
        have nonvanishing_log_representation : X.residue_map_abbrev P (X.D s / s) = (P.to_fin_conversion s : L) := group_action_orbit_separation.residue_log_deriv L N.1 X P s hs0
        rw [obtain_result_2, add_mul, (group_action_orbit_separation.h_frame_map_linearity L N.1 X P _ _ 0).1, (group_action_orbit_separation.h_frame_map_linearity L N.1 X P (D s / s) 0 (φ b : L)).2,
          hreg, add_zero]
        rw [show X.D = D from rfl] at nonvanishing_log_representation
        rw [nonvanishing_log_representation]; push_cast; ring
      · rw [← hls, hlg b s]
    rcases b.2.2 with hi | ⟨c, hc⟩
    ·
      set s : N.1 := eta_T_extended⁻¹ with h_sigma_over_sqrt_m
      have hs0 : s ≠ 0 := inv_ne_zero height_of_finite_family_nonneg
      have hDs : D s / s = -s := by
        rw [h_sigma_over_sqrt_m, Derivation.leibniz_inv, hD, smul_eq_mul, mul_one]
        field_simp
      have hls : neg_log (b.1 (s : Ω)) = 1 := by
        rw [h_sigma_over_sqrt_m, show ((eta_T_extended⁻¹ : N.1) : Ω) = t⁻¹ from rfl, map_inv₀]
        unfold neg_log at hi ⊢
        rw [NNReal.coe_inv, Real.log_inv]; linarith
      set m := P.to_fin_conversion s with hm
      have h_mu_bound_2 : (m : ℝ) * b.stdBasis_x N = 1 := by rw [← hls, hlg b s]
      have h_box_count_ineq := hKX b
      rw [hi] at h_box_count_ineq
      have term_twkbab : X.K P = -m - 1 := by
        have : ((X.K P : ℤ) : ℝ) * b.stdBasis_x N = ((-m - 1 : ℤ) : ℝ) * b.stdBasis_x N := by
          push_cast; rw [h_box_count_ineq]; norm_num; nlinarith
        exact_mod_cast mul_right_cancel₀ (ne_of_gt hu) this
      refine fin s (-eta_T_extended * h_tau_exists_2 - algebraMap L N.1 (φ b : L)) (-m - 1) hs0 ?_ ?_ ?_ term_twkbab hls
      · rw [hDs, h_sigma_over_sqrt_m]; field_simp; ring
      · apply h_upper_tail_sup_9
        have := (hφ b).1 hi
        rw [← map_ratCast (algebraMap L Ω)] at this
        exact this
      · rw [hDs]
        refine (valuation_subring_data_reduced_basis_valuation.iff_le_valuation P (neg_ne_zero.mpr hs0)).mpr ?_
        rw [valuation_subring_data_reduced_basis_valuation.valuation_neg_symmetry P group_action_orbit_separation.valuation_log_index_multiplicative_height_valuation_decompositio]; omega
    ·
      set s : N.1 := eta_T_extended - algebraMap L N.1 c with h_sigma_over_sqrt_m
      have hs0 : s ≠ 0 := fun h => hnc c (sub_eq_zero.mp h)
      have hDs : D s / s = 1 / s := by
        rw [h_sigma_over_sqrt_m, map_sub, hD, Derivation.map_algebraMap, sub_zero]
      have hls : neg_log (b.1 (s : Ω)) = 1 := hc
      set m := P.to_fin_conversion s with hm
      have h_mu_bound_2 : (m : ℝ) * b.stdBasis_x N = 1 := by rw [← hls, hlg b s]
      have hbt : 0 ≤ neg_log (b.1 t) := by
        have h1 : b.1 (t - algebraMap L Ω c) < 1 := by
          have hp := bpos s hs0
          have : Real.log (b.1 (s : Ω)) = -1 := by unfold neg_log at hls; linarith
          have h2 : (b.1 (s : Ω) : ℝ) < 1 := by
            rw [← Real.exp_log hp, this, ← Real.exp_zero, Real.exp_lt_exp]; norm_num
          exact_mod_cast h2
        have h2 : b.1 (algebraMap L Ω c) ≤ 1 := by
          by_cases hc0 : c = 0
          · rw [hc0, map_zero, map_zero]; exact zero_le_one
          · rw [b.2.1 c hc0]
        have h3 : b.1 t ≤ 1 := by
          have := Valuation.map_add b.1 (t - algebraMap L Ω c) (algebraMap L Ω c)
          rw [sub_add_cancel] at this
          exact le_trans this (max_le h1.le h2)
        unfold neg_log
        have : Real.log (b.1 t) ≤ 0 := Real.log_nonpos (by positivity) (by exact_mod_cast h3)
        linarith
      have h_box_count_ineq := hKX b
      rw [min_eq_left hbt] at h_box_count_ineq
      have term_twkbab : X.K P = m - 1 := by
        have : ((X.K P : ℤ) : ℝ) * b.stdBasis_x N = ((m - 1 : ℤ) : ℝ) * b.stdBasis_x N := by
          push_cast; rw [h_box_count_ineq]; nlinarith
        exact_mod_cast mul_right_cancel₀ (ne_of_gt hu) this
      refine fin s (s * h_tau_exists_2 - algebraMap L N.1 (φ b : L)) (m - 1) hs0 ?_ ?_ ?_ term_twkbab hls
      · rw [hDs]; field_simp; ring
      · apply h_upper_tail_sup_9
        have := (hφ b).2 c hc
        rw [← map_ratCast (algebraMap L Ω)] at this
        exact this
      · rw [hDs]
        refine (valuation_subring_data_reduced_basis_valuation.iff_le_valuation P (one_div_ne_zero hs0)).mpr ?_
        rw [one_div, valuation_subring_data_reduced_basis_valuation.valuation_inv_negates P group_action_orbit_separation.valuation_log_index_multiplicative_height_valuation_decompositio hs0]; omega
  choose m hm using loc
  set conditional_selector := Function.surjInv hsurj with h_poly_eval
  set r : valuation_subring_data_reduced_basis_valuation L N.1 → ℚ := fun P => φ (conditional_selector P) * m (conditional_selector P) with hr
  have hres : ∀ P, (r P : L) = X.residue_map_abbrev P h_tau_exists_2 := fun P => by
    have e := (hm (conditional_selector P)).1
    rw [Function.surjInv_eq hsurj P] at e
    exact e
  have computable_bound_existence_established : ∀ b, r (π b) = φ b * m b := fun b =>
    Rat.cast_injective ((hres (π b)).trans (hm b).1.symm)
  have h_adjoin_ratio : ∀ b, (φ b : ℝ) = (r (π b) : ℝ) * b.stdBasis_x N := fun b => by
    rw [computable_bound_existence_established b]; push_cast; rw [mul_assoc, (hm b).2, mul_one]
  obtain ⟨S, hS0, h_finite_support_7⟩ := group_action_orbit_separation.residue_sum_zero_2 L N.1 X h_tau_exists_2
  have supp : ∀ P, (fun P => (r P : ℝ)) P ≠ 0 → P ∈ S := fun P hP => by
    by_contra h_weighted_homog_sum
    apply hP
    have := hS0 P h_weighted_homog_sum
    rw [← hres P] at this
    simp only [Rat.cast_eq_zero] at this ⊢
    exact this
  set ψ : valuation_subring_data_reduced_basis_valuation L N.1 →₀ ℝ := Finsupp.onFinset S (fun P => (r P : ℝ)) supp with hψ
  have h_sum_bound_3 : (fun b => (φ b : ℝ)) = fun b => ψ (π b) * b.stdBasis_x N := funext fun b => by
    rw [hψ, Finsupp.onFinset_apply, h_adjoin_ratio b]
  rw [h_sum_bound_3]
  refine ⟨(aeval_homogeneous_scaling_span_integrality_transcendence ψ).1, ?_⟩
  rw [(aeval_homogeneous_scaling_span_integrality_transcendence ψ).2, hψ, Finsupp.onFinset_sum _ (fun _ => rfl)]
  have log_sum_eq : ((∑ P ∈ S, r P : ℚ) : L) = 0 := by
    rw [Rat.cast_sum, Finset.sum_congr rfl (fun P _ => hres P)]
    exact h_finite_support_7
  have h0 : ∑ P ∈ S, r P = 0 := by exact_mod_cast log_sum_eq
  rw [show ∑ P ∈ S, (r P : ℝ) = ((∑ P ∈ S, r P : ℚ) : ℝ) by push_cast; rfl, h0]
  simp

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
