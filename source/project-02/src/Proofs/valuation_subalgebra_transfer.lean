import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace valuation_subring_transfer_and_uniqueness

variable {M : auxiliary_polynomial_system_height_bound_transcendence} {Γ : pullback_context M}

theorem element_in_A_lies_in_V {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} (hA : good_chart_condition Γ Q A) {x : M.K}
    (hx : x ∈ A) : x ∈ Γ.V :=
  hA.le hx

theorem rho_of_V_element_in_Q {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} (hA : good_chart_condition Γ Q A) (x : Γ.V)
    (hx : x.1 ∈ A) : Γ.ρ x ∈ Q := by
  have : Γ.ρ x ∈ (Q : Set Γ.L) := by rw [← hA.image]; exact ⟨x, hx, rfl⟩
  exact this

theorem valuation_lt_one_transfer_forward {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} {W : ValuationSubring M.K}
    (hA : good_chart_condition Γ Q A) (hW : valuation_dominance_condition_main_multivariable_approximation W (A : Set M.K)) (x : Γ.V) (hx : x.1 ∈ A)
    (hq : Q.valuation (Γ.ρ x) < 1) : W.valuation x.1 < 1 := by
  rcases lt_or_eq_of_le ((W.valuation_le_one_iff x.1).2 (hW.1 hx)) with h | h
  · exact h
  · exfalso
    have hx0 : x.1 ≠ 0 := by rintro h0; rw [h0, map_zero] at h; exact zero_ne_one h
    have hinv : x.1⁻¹ ∈ A := hW.2 x.1 hx h
    have hxV : x.1⁻¹ ∈ Γ.V := element_in_A_lies_in_V hA hinv
    have h1 : Γ.ρ x * Γ.ρ ⟨x.1⁻¹, hxV⟩ = 1 := by
      rw [← map_mul]
      have : x * ⟨x.1⁻¹, hxV⟩ = 1 := Subtype.ext (by simp [hx0])
      rw [this, map_one]
    have hmem : Γ.ρ ⟨x.1⁻¹, hxV⟩ ∈ Q := rho_of_V_element_in_Q hA ⟨x.1⁻¹, hxV⟩ hinv
    have h2 := (Q.valuation_le_one_iff _).2 hmem
    have h3 := congrArg Q.valuation h1
    rw [map_mul, map_one] at h3
    have : Q.valuation (Γ.ρ x) * Q.valuation (Γ.ρ ⟨x.1⁻¹, hxV⟩) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h2) hq
    rw [h3] at this
    exact lt_irrefl _ this

theorem valuation_lt_one_transfer_backward {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} {W : ValuationSubring M.K}
    (hA : good_chart_condition Γ Q A) (hW : valuation_dominance_condition_main_multivariable_approximation W (A : Set M.K)) (x : Γ.V) (hx : x.1 ∈ A)
    (hw : W.valuation x.1 < 1) : Q.valuation (Γ.ρ x) < 1 := by
  have hmem : Γ.ρ x ∈ Q := rho_of_V_element_in_Q hA x hx
  rcases lt_or_eq_of_le ((Q.valuation_le_one_iff _).2 hmem) with h | h
  · exact h
  · exfalso
    have hx0 : x.1 ≠ 0 := by
      intro h0
      have : x = 0 := Subtype.ext h0
      rw [this, map_zero, map_zero] at h; exact zero_ne_one h
    have hinv := hA.unit x hx h
    have implies_sum_bounds : W.valuation x.1⁻¹ ≤ 1 := (W.valuation_le_one_iff _).2 (hW.1 hinv)
    have h3 : W.valuation x.1 * W.valuation x.1⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    have : W.valuation x.1 * W.valuation x.1⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' implies_sum_bounds) hw
    rw [h3] at this
    exact lt_irrefl _ this

theorem subalgebra_uniqueness (monomial_power_basis : extended_structure_field_extension_valuation) {Q : ValuationSubring Γ.L} {A A' : Subalgebra M.O M.K}
    (hA : good_chart_condition Γ Q A) (hA' : good_chart_condition Γ Q A') : A = A' := by
  obtain ⟨-, eisenstein_series_bounds_2, -, h_w_nonneg⟩ := monomial_power_basis.valuation_hom_prop M.K Γ.L Γ.V Γ.ρ Q Γ.surjective_cover
  have dom : ∀ A : Subalgebra M.O M.K, good_chart_condition Γ Q A → valuation_dominance_condition_main_multivariable_approximation eisenstein_series_bounds_2 (A : Set M.K) := by
    intro A hA
    refine ⟨fun x hx => ?_, fun x hx h => ?_⟩
    · exact (h_w_nonneg ⟨x, element_in_A_lies_in_V hA hx⟩).1.2 (rho_of_V_element_in_Q hA ⟨x, element_in_A_lies_in_V hA hx⟩ hx)
    · exact hA.unit ⟨x, element_in_A_lies_in_V hA hx⟩ hx ((h_w_nonneg ⟨x, element_in_A_lies_in_V hA hx⟩).2.1 h)
  exact (monomial_power_basis.structure_uniqueness_property M Γ Γ Q Q A A' hA hA').1 eisenstein_series_bounds_2 (dom A hA) (dom A' hA')

end valuation_subring_transfer_and_uniqueness

theorem valuation_subring_transfer_and_uniqueness : extended_structure_implies_subalgebra_approximation := by
  classical
  intro monomial_power_basis h_obtained_15 h_ideal_gen_prop h_intro_var_11 M Γ P₀ T B hO y hy
  have h_main_6 : admissible_growth M.torsor_construction T := fun c hc => by
    obtain ⟨J, left_kernel_of_one_minus_eps, hu⟩ := hO.chain_from_atTop_convergence c hc
    exact ⟨J, fun f hf P hP => left_kernel_of_one_minus_eps f hf P (Set.mem_insert_of_mem _ hP), hu⟩
  have pos_log_bound : ∀ P ∈ T, Over M.F P ∧ P ≠ ⊤ := fun P hP =>
    hO.place P (Set.mem_insert_of_mem _ hP)
  have h_t0_bound : ∀ P ∈ T, P ≠ P₀ := fun P hP h => hO.off (h ▸ hP)
  obtain ⟨e, heB, h_ramification_bound, h_intro_97⟩ :
      ∃ e ∈ B, (∀ P ∈ T, P.valuation e < 1) ∧ Γ.V.valuation e = 1 := by
    set D := Algebra.adjoin M.F (B : Set M.K) with hd_def
    have hD := hO.lifted_polynomial
    have := hD.fraction
    have h_divisor_2 : ∀ P : ValuationSubring M.K, P ≠ P₀ → Over M.F P → ∀ x ∈ D, x ∈ P := by
      intro P hP hF x hx
      let S : Subalgebra M.F M.K := { P.toSubring with algebraMap_mem' := hF }
      have hle : D ≤ S := Algebra.adjoin_le (fun f hf => ((hO.mem f).1 hf).2 P hP hF)
      exact hle hx
    have hd : ∀ P ∈ T, ∃ d ∈ D, d ≠ 0 ∧ P.valuation d < 1 := by
      intro P hP
      obtain ⟨hF, kernel_nonzero⟩ := pos_log_bound P hP
      obtain ⟨x, hx⟩ : ∃ x, x ∉ P := by
        by_contra hc; exact kernel_nonzero (eq_top_iff.2 fun x _ => not_not.1 fun h => hc ⟨x, h⟩)
      obtain ⟨d1, d2, modular_difference_expression_derivative, hxd⟩ := IsFractionRing.div_surjective (A := D) x
      have e1 : algebraMap D M.K d1 = (d1 : M.K) := rfl
      have e2 : algebraMap D M.K d2 = (d2 : M.K) := rfl
      rw [e1, e2] at hxd
      have modular_diff_hyp : (d2 : M.K) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero modular_difference_expression_derivative (Subtype.ext h0)
      refine ⟨d2, d2.2, modular_diff_hyp, ?_⟩
      by_contra independent_on_Z
      have h1 : P.valuation (d2 : M.K) = 1 :=
        le_antisymm ((P.valuation_le_one_iff _).2 (h_divisor_2 P (h_t0_bound P hP) hF _ d2.2)) (not_lt.1 independent_on_Z)
      have h2 : P.valuation (d1 : M.K) ≤ 1 :=
        (P.valuation_le_one_iff _).2 (h_divisor_2 P (h_t0_bound P hP) hF _ d1.2)
      have h3 : (d1 : M.K) = x * d2 := by rw [← hxd]; field_simp
      rw [h3, map_mul, h1, mul_one] at h2
      exact hx ((P.valuation_le_one_iff _).1 h2)
    choose! d h_finrank_pos moller_character_formula h_forall_k_j using hd
    have hT := hO.finite
    set e0 := ∏ P ∈ hT.toFinset, d P with he0
    have e0_in_prod : e0 ∈ D := Subalgebra.prod_mem _ fun P hP => h_finrank_pos P (hT.mem_toFinset.1 hP)
    have h_e0_ne_zero : e0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun P hP => moller_character_formula P (hT.mem_toFinset.1 hP)
    have valuation_lt_one_3 : ∀ P ∈ T, P.valuation e0 < 1 := by
      intro P hP
      rw [he0, map_prod, ← Finset.mul_prod_erase _ _ (hT.mem_toFinset.2 hP)]
      refine lt_of_le_of_lt (mul_le_of_le_one_right' (Finset.prod_le_one fun P' hP' => ?_))
        (h_forall_k_j P hP)
      exact (P.valuation_le_one_iff _).2 (h_divisor_2 P (h_t0_bound P hP) (pos_log_bound P hP).1 _
        (h_finrank_pos P' (hT.mem_toFinset.1 (Finset.mem_of_mem_erase hP'))))
    obtain ⟨-, -, hgen, -⟩ := monomial_power_basis.h_good_hypothesis_2 M Γ
    obtain ⟨a, ha⟩ := hgen e0
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at ha
      exact h_e0_ne_zero ((Valuation.zero_iff _).1 ha)
    have complex_sign_to_zmod2 : Γ.V.valuation (algebraMap M.F M.K a⁻¹ * e0) = 1 := by
      rw [map_mul, ha, map_inv₀, map_inv₀, inv_mul_cancel₀]
      rw [Ne, Valuation.zero_iff, map_eq_zero]
      exact ha0
    refine ⟨algebraMap M.F M.K a⁻¹ * e0, ?_, fun P hP => ?_, complex_sign_to_zmod2⟩
    · refine (hO.mem _).2 ⟨(Γ.V.valuation_le_one_iff _).1 complex_sign_to_zmod2.le, fun P hP hF => ?_⟩
      exact mul_mem (hF a⁻¹) (h_divisor_2 P hP hF e0 e0_in_prod)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff _).2
        ((pos_log_bound P hP).1 a⁻¹))) (valuation_lt_one_3 P hP)
  have e_in_gamma_v : e ∈ Γ.V := (Γ.V.valuation_le_one_iff e).1 h_intro_97.le
  set eval_at_point_derivation_wronskian_galois_invariance : Γ.V := ⟨e, e_in_gamma_v⟩ with h_eval_wronskian
  have h_factorization_4 : Γ.ρ eval_at_point_derivation_wronskian_galois_invariance ≠ 0 := by
    obtain ⟨h0, -⟩ := monomial_power_basis.valuation_hom_prop M.K Γ.L Γ.V Γ.ρ ⊤ Γ.surjective_cover
    intro h; have := (h0 eval_at_point_derivation_wronskian_galois_invariance).1 h; rw [show eval_at_point_derivation_wronskian_galois_invariance.1 = e from rfl, h_intro_97] at this
    exact lt_irrefl _ this
  obtain ⟨B', h_left_kernel_10, hB'⟩ := hO.fibre
  have h_closure_3 : IsDedekindDomain B'.toSubring := hB'.is_dedekind_domain_2
  have h_intro_44 : IsFractionRing B'.toSubring Γ.L := hB'.fraction
  have mem_to_subring_iff : ∀ z, z ∈ B'.toSubring ↔ ∃ g : Γ.V, g.1 ∈ B ∧ Γ.ρ g = z := by
    intro z
    change z ∈ (B' : Set Γ.L) ↔ _
    rw [h_left_kernel_10]; rfl
  have h_in_subring : Γ.ρ eval_at_point_derivation_wronskian_galois_invariance ∈ B'.toSubring := (mem_to_subring_iff _).2 ⟨eval_at_point_derivation_wronskian_galois_invariance, heB, rfl⟩
  let R : ValuationSubring Γ.L → Γ.V → Prop := fun Q a => ∃ P ∈ T, ∃ A : Subalgebra M.O M.K,
    good_chart_condition Γ Q A ∧ a.1 ∈ A ∧ (A : Set M.K) ⊆ P ∧ P.valuation (y - a.1) < 1
  let tgt : ValuationSubring Γ.L → Γ.L := fun Q =>
    if hQ : ∃ a, R Q a then Γ.ρ hQ.choose else 0
  have h_t_zero_beyond_m : ∀ Q, tgt Q ∈ Q := by
    intro Q
    by_cases hQ : ∃ a, R Q a
    · have e1 : tgt Q = Γ.ρ hQ.choose := dite_eq_left hQ
      obtain ⟨P, -, A, hA, ha, -⟩ := hQ.choose_spec
      rw [e1]; exact valuation_subring_transfer_and_uniqueness.rho_of_V_element_in_Q hA _ ha
    · have e1 : tgt Q = 0 := dite_eq_right hQ
      rw [e1]; exact Q.zero_mem
  have hfin := ((monomial_power_basis.valuation_props Γ.L B'.toSubring h_closure_3 h_intro_44).2.1 (Γ.ρ eval_at_point_derivation_wronskian_galois_invariance)⁻¹)
  obtain ⟨f, hf1, hf2⟩ := monomial_power_basis.eval_homogeneous_component_vanishes Γ.L B'.toSubring h_closure_3 h_intro_44 hfin.toFinset tgt (Γ.ρ eval_at_point_derivation_wronskian_galois_invariance)⁻¹
    (fun Q hQ => ((hfin.mem_toFinset).1 hQ).1)
  have h_f_mem_subring : f ∈ B'.toSubring := by
    refine (monomial_power_basis.valuation_props Γ.L B'.toSubring h_closure_3 h_intro_44).1 B'.toSubring le_rfl f (fun Q hQ => ?_)
    by_cases hS : Q ∈ hfin.toFinset
    · have h1 := hf1 Q hS
      have h2 : Γ.ρ eval_at_point_derivation_wronskian_galois_invariance ∈ Q := hQ h_in_subring
      have : f = Γ.ρ eval_at_point_derivation_wronskian_galois_invariance * ((Γ.ρ eval_at_point_derivation_wronskian_galois_invariance)⁻¹ * (f - tgt Q)) + tgt Q := by
        field_simp
        ring
      rw [this]
      exact add_mem (mul_mem h2 h1) (h_t_zero_beyond_m Q)
    · exact hf2 Q hS hQ
  obtain ⟨g, hgB, hgf⟩ := (mem_to_subring_iff f).1 h_f_mem_subring
  refine ⟨g.1, hgB, fun P hP W h_intro_param w_continuous_on => ?_⟩
  have h_valuation_lt_one_3 : ∀ z, P.valuation z < 1 → W.valuation z < 1 := fun z hz =>
    (W.mem_nonunits_iff).1
      (ValuationSubring.nonunits_le_nonunits.2 h_intro_param ((P.mem_nonunits_iff).2 hz))
  obtain ⟨Q, A, hA, h_complexity_bound_2⟩ := h_obtained_15 M Γ W w_continuous_on
  obtain ⟨-, h_result_26⟩ := h_intro_var_11 M Γ P₀ T B hO P hP W h_intro_param w_continuous_on
  obtain ⟨hBA, hyA⟩ := h_result_26 Q A hA h_complexity_bound_2
  obtain ⟨a, h_succ_le_pow_two, ha⟩ := (hyA y).1 (hy P hP W h_intro_param w_continuous_on)
  have h_sigma_3 : (A : Set M.K) ⊆ P := fun x hx => h_intro_param (h_complexity_bound_2.1 hx)
  have hex : ∃ a, R Q a := ⟨⟨a, valuation_subring_transfer_and_uniqueness.element_in_A_lies_in_V hA h_succ_le_pow_two⟩, P, hP, A, hA, h_succ_le_pow_two, h_sigma_3, ha⟩
  obtain ⟨P', hP', A', hA', h_divisibility_9, h_spec_component, ha'⟩ := hex.choose_spec
  have exp_cancel : A' = A := valuation_subring_transfer_and_uniqueness.subalgebra_uniqueness monomial_power_basis hA' hA
  subst exp_cancel
  have h_closed_ball_prop : P' = P := (h_ideal_gen_prop M Γ Q A' T hA h_main_6 pos_log_bound P hP h_sigma_3).1 P' hP' h_spec_component
  subst h_closed_ball_prop
  set a' := hex.choose with a'_def
  have h_subalgebra_incl : tgt Q = Γ.ρ a' := dite_eq_left hex
  have valuation_lt_one_4 : Q.valuation (Γ.ρ eval_at_point_derivation_wronskian_galois_invariance) < 1 :=
    valuation_subring_transfer_and_uniqueness.valuation_lt_one_transfer_backward hA h_complexity_bound_2 eval_at_point_derivation_wronskian_galois_invariance (hBA heB) (h_valuation_lt_one_3 e (h_ramification_bound P' hP'))
  have h_q_lt_two_pow : Q ∈ hfin.toFinset := by
    rw [hfin.mem_toFinset]
    refine ⟨fun z hz => ?_, fun opaque_X_property_from_group_data => ?_⟩
    · obtain ⟨g', h_card_bound_47, rfl⟩ := (mem_to_subring_iff z).1 hz
      exact valuation_subring_transfer_and_uniqueness.rho_of_V_element_in_Q hA g' (hBA h_card_bound_47)
    · have h3 : Q.valuation (Γ.ρ eval_at_point_derivation_wronskian_galois_invariance) * Q.valuation (Γ.ρ eval_at_point_derivation_wronskian_galois_invariance)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ h_factorization_4, map_one]
      have : Q.valuation (Γ.ρ eval_at_point_derivation_wronskian_galois_invariance) * Q.valuation (Γ.ρ eval_at_point_derivation_wronskian_galois_invariance)⁻¹ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 opaque_X_property_from_group_data)) valuation_lt_one_4
      rw [h3] at this
      exact lt_irrefl _ this
  have h1 := hf1 Q h_q_lt_two_pow
  rw [h_subalgebra_incl] at h1
  have bilinear_form_add_left_pointwise_product_bilinear_shift : Q.valuation (Γ.ρ (a' - g)) < 1 := by
    have : Γ.ρ (a' - g) = -(Γ.ρ eval_at_point_derivation_wronskian_galois_invariance * ((Γ.ρ eval_at_point_derivation_wronskian_galois_invariance)⁻¹ * (f - Γ.ρ a'))) := by
      rw [map_sub, hgf]; field_simp; ring
    rw [this, Valuation.map_neg, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 h1)) valuation_lt_one_4
  have mem_adjoin : (a' - g).1 ∈ A' := by
    have : (a' - g).1 = a'.1 - g.1 := rfl
    rw [this]; exact A'.sub_mem h_divisibility_9 (hBA hgB)
  have implies_sum_bounds := valuation_subring_transfer_and_uniqueness.valuation_lt_one_transfer_forward hA h_complexity_bound_2 (a' - g) mem_adjoin bilinear_form_add_left_pointwise_product_bilinear_shift
  have inv_decomp_hypotheses := h_valuation_lt_one_3 _ ha'
  have : y - g.1 = (y - a'.1) + (a' - g).1 := by
    have : (a' - g).1 = a'.1 - g.1 := rfl
    rw [this]; ring
  rw [this]
  exact Valuation.map_add_lt _ inv_decomp_hypotheses implies_sum_bounds

end bounded_height_framework.smooth_proper_integral_curve
