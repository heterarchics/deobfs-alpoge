module

public import Proofs.zmod_gauss_measure_bounds
public import Proofs.modular_measure_approximation

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds mixed_radix_combining_and_crt

variable {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → CoefficientData g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.field_sieve_data sc (q α) (S α).iterative_join} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

private theorem chinese_remainder_injectivity_additive_combinatorics_sieve {h D : ℕ} [NeZero h] [NeZero D] [NeZero (D * h ^ 2)] {v v' : ZMod (h ^ 2)}
    {y y' : ZMod D}
    (he : ((v.val * D + y.val : ℕ) : ZMod (D * h ^ 2)) = ((v'.val * D + y'.val : ℕ) : ZMod (D * h ^ 2))) :
    v = v' ∧ y = y' := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne _)
  have := modular_arithmetic_and_measure_bounds.zmod_inj_of_lt_modular_arithmetic_and_measure_bounds (modular_arithmetic_and_measure_bounds.mul_add_lt (ZMod.val_lt v) y.val_lt)
    (modular_arithmetic_and_measure_bounds.mul_add_lt (ZMod.val_lt v') y'.val_lt) he
  obtain ⟨h1, h2⟩ := modular_arithmetic_and_measure_bounds.div_mod_unique_2 hD y.val_lt y'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem crt_component_injective {h D : ℕ} [NeZero h] [NeZero D] {a a' : ZMod h} {l l' : ZMod D} (y : ZMod D)
    (he : ((a.val * D + l.val : ℕ) : ZMod (h * D)) - ((y.val : ℕ) : ZMod (h * D)) =
      ((a'.val * D + l'.val : ℕ) : ZMod (h * D)) - ((y.val : ℕ) : ZMod (h * D))) : a = a' ∧ l = l' := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne _)
  have coroot_commutes_with_other_e := sub_left_inj.1 he
  have hlt : ∀ {b x : ℕ}, b < h → x < D → b * D + x < h * D := fun hb hx => by
    rw [mul_comm h]; exact modular_arithmetic_and_measure_bounds.mul_add_lt hb hx
  have := modular_arithmetic_and_measure_bounds.zmod_inj_of_lt_modular_arithmetic_and_measure_bounds (hlt a.val_lt l.val_lt) (hlt a'.val_lt l'.val_lt) coroot_commutes_with_other_e
  obtain ⟨h1, h2⟩ := modular_arithmetic_and_measure_bounds.div_mod_unique_2 hD l.val_lt l'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem lift_v0_component (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : product_finite_type → ∀ α, ZMod (q α)) (Rx : product_finite_type → ∀ α, Fin (v α)) (U : product_finite_type → ∀ α, ZMod (ST.exponent_bound α))
    (V₀ : product_finite_type → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : product_finite_type → ∀ _ : σ, ZMod ST.h) (L : product_finite_type → ∀ α, ZMod (ST.D α))
    (Y₀ : product_finite_type → ∀ α, ZMod (ST.D α)) (boolean_component_weight : uniform_random_variable (shifted_pair (shifted_pair X Rx) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀))) :
    uniform_random_variable (fun ω α => (X ω α, combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀ ω α)) := by
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.exponent_bound α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.D α * ST.h ^ 2)) × ((∀ α, Fin (v α)) × ((∀ α, ZMod (ST.exponent_bound α)) ×
        ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) := fun p =>
    (fun α => (p.1.1 α, (((p.2.1.2.1 α).val * ST.D α + (p.2.2 α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2))),
      (p.1.2, (p.2.1.1, p.2.1.2.2)))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, psi_beta, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', u'_eq_u, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, h_infimum, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ psi_beta α = u'_eq_u α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := chinese_remainder_injectivity_additive_combinatorics_sieve e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have h_mul_self_sqrt : psi_beta = u'_eq_u := funext fun α => (k α).2.1
      have hy : y = y' := funext fun α => (k α).2.2
      subst hr hu h_infimum hl hx h_mul_self_sqrt hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact independent_family_measure.indep_fst (independent_family_measure.indep_equiv_map boolean_component_weight (Equiv.ofBijective f hf))

private theorem lift_u_component (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : product_finite_type → ∀ α, ZMod (q α)) (Rx : product_finite_type → ∀ α, Fin (v α)) (U : product_finite_type → ∀ α, ZMod (ST.exponent_bound α))
    (V₀ : product_finite_type → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : product_finite_type → ∀ _ : σ, ZMod ST.h) (L : product_finite_type → ∀ α, ZMod (ST.D α))
    (Y₀ : product_finite_type → ∀ α, ZMod (ST.D α)) (boolean_component_weight : uniform_random_variable (shifted_pair (shifted_pair X Rx) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀))) :
    uniform_random_variable (fun ω α => (adjust_X_mod_q q ST.exponent_bound (fun _ => ST.h) ST.D P X U (combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀) ω α,
      U ω α - ((P * (combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀ ω α).val : ℕ) : ZMod (ST.exponent_bound α)),
      combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀ ω α)) := by
  let select_prime_by_index : ∀ α, ZMod (ST.h ^ 2) → ZMod (ST.D α) → ZMod (ST.D α * ST.h ^ 2) := fun α a b =>
    ((a.val * ST.D α + b.val : ℕ) : ZMod (ST.D α * ST.h ^ 2))
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.exponent_bound α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.exponent_bound α) × ZMod (ST.D α * ST.h ^ 2)) × ((∀ α, Fin (v α)) ×
        ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α)))) := fun p =>
    (fun α => (p.1.1 α + ((P * (select_prime_by_index α (p.2.1.2.1 α) (p.2.2 α)).val : ℕ) : ZMod (q α)) -
        (((p.2.1.1 α).val : ℕ) : ZMod (q α)),
      p.2.1.1 α - ((P * (select_prime_by_index α (p.2.1.2.1 α) (p.2.2 α)).val : ℕ) : ZMod (ST.exponent_bound α)),
      select_prime_by_index α (p.2.1.2.1 α) (p.2.2 α)), (p.1.2, p.2.1.2.2))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, psi_beta, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', u'_eq_u, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, h_infimum, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ u α = u' α ∧ psi_beta α = u'_eq_u α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨eZ, C_eps_plus_T_pow_plus_r2_term_plus_exp, teichmuller_lift_one_teichmuller_lift_aggregation⟩ := e
        obtain ⟨e1, e2⟩ := chinese_remainder_injectivity_additive_combinatorics_sieve teichmuller_lift_one_teichmuller_lift_aggregation
        rw [e1, e2] at eZ C_eps_plus_T_pow_plus_r2_term_plus_exp
        have exists_derivative_operator := sub_left_inj.1 C_eps_plus_T_pow_plus_r2_term_plus_exp
        rw [exists_derivative_operator] at eZ
        exact ⟨add_left_inj _ |>.1 (sub_left_inj.1 eZ), exists_derivative_operator, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have hu : u = u' := funext fun α => (k α).2.1
      have h_mul_self_sqrt : psi_beta = u'_eq_u := funext fun α => (k α).2.2.1
      have hy : y = y' := funext fun α => (k α).2.2.2
      subst hr h_infimum hl hx hu h_mul_self_sqrt hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact independent_family_measure.indep_fst (independent_family_measure.indep_equiv_map boolean_component_weight (Equiv.ofBijective f hf))

private theorem lift_hl_component (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : product_finite_type → ∀ α, ZMod (q α)) (Rx : product_finite_type → ∀ α, Fin (v α)) (U : product_finite_type → ∀ α, ZMod (ST.exponent_bound α))
    (V₀ : product_finite_type → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : product_finite_type → ∀ _ : σ, ZMod ST.h) (L : product_finite_type → ∀ α, ZMod (ST.D α))
    (Y₀ : product_finite_type → ∀ α, ZMod (ST.D α)) (boolean_component_weight : uniform_random_variable (shifted_pair (shifted_pair X Rx) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀))) :
    uniform_random_variable (fun ω α => (X ω α, combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H L Y₀ ω α)) := by
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.exponent_bound α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.h * ST.D α)) × ((∀ α, Fin (v α)) × ((∀ α, ZMod (ST.exponent_bound α)) ×
        ((∀ _ : σ, ZMod (ST.h ^ 2)) × (∀ α, ZMod (ST.D α))))) := fun p =>
    (fun α => (p.1.1 α, (((p.2.1.2.2.1 α).val * ST.D α + (p.2.1.2.2.2 α).val : ℕ) : ZMod (ST.h * ST.D α)) -
        (((p.2.2 α).val : ℕ) : ZMod (ST.h * ST.D α))),
      (p.1.2, (p.2.1.1, (p.2.1.2.1, p.2.2))))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, psi_beta, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', u'_eq_u, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, h_mul_self_sqrt, hy⟩ := he
      subst hr hu h_mul_self_sqrt hy
      have k : ∀ α, x α = x' α ∧ hh α = hh' α ∧ l α = l' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := crt_component_injective (y α) e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have h_shifted_eval : hh = hh' := funext fun α => (k α).2.1
      have hl : l = l' := funext fun α => (k α).2.2
      subst hx h_shifted_eval hl
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact independent_family_measure.indep_fst (independent_family_measure.indep_equiv_map boolean_component_weight (Equiv.ofBijective f hf))

theorem main_conclusion_truncated (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : product_finite_type → ∀ α, ZMod (q α)) (Rx : product_finite_type → ∀ α, Fin (v α)) (U : product_finite_type → ∀ α, ZMod (ST.exponent_bound α))
    (V₀ : product_finite_type → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : product_finite_type → ∀ _ : σ, ZMod ST.h) (L : product_finite_type → ∀ α, ZMod (ST.D α))
    (Y₀ : product_finite_type → ∀ α, ZMod (ST.D α)) (boolean_component_weight : uniform_random_variable (shifted_pair (shifted_pair X Rx) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀))) :
    let divisibility_witness := combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀
    let Z := adjust_X_mod_q q ST.exponent_bound (fun _ => ST.h) ST.D P X U divisibility_witness
    let U₀ : product_finite_type → ∀ α, ZMod (ST.exponent_bound α) := fun ω α => U ω α - ((P * (divisibility_witness ω α).val : ℕ) : ZMod (ST.exponent_bound α))
    uniform_random_variable (fun ω α => (Z ω α, U₀ ω α, divisibility_witness ω α)) ∧ uniform_random_variable U₀ ∧
      (∀ α, measurable_wrt (fun ω => X ω α) (fun ω => (Z ω α, U₀ ω α, divisibility_witness ω α))) ∧
      (∀ α, uniform_random_variable (shifted_pair (fun ω => X ω α) (fun ω => divisibility_witness ω α))) ∧
      ∀ α, probability_x (fun ω => lift_vec_to_O (fun ω => X ω α) ω ≠ lift_vec_to_O (fun ω => Z ω α) ω + lift_vec_to_O (fun ω => U₀ ω α) ω) ≤
        4 * (sc.T ^ 40)⁻¹ := by
  intro divisibility_witness Z U₀
  have hT : uniform_random_variable (fun ω α => (Z ω α, U₀ ω α, divisibility_witness ω α)) := lift_u_component ST X Rx U V₀ H L Y₀ boolean_component_weight
  have hXY : uniform_random_variable (fun ω α => (X ω α, divisibility_witness ω α)) := lift_v0_component ST X Rx U V₀ H L Y₀ boolean_component_weight
  have forall_m_in_finset_icc : uniform_random_variable U := independent_family_measure.indep_fst (independent_family_measure.indep_fst (independent_family_measure.pair_independent_snd boolean_component_weight))
  have k : ∀ ω α, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (divisibility_witness ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    simp only [Z, adjust_X_mod_q]
    ring
  refine ⟨hT, ?_, ?_, fun α => (indep_pi_iff.1 hXY).1 α, ?_⟩
  · let e : (∀ α, ZMod (q α) × ZMod (ST.exponent_bound α) × ZMod (ST.D α * ST.h ^ 2)) ≃
        (∀ α, ZMod (ST.exponent_bound α)) × (∀ α, ZMod (q α) × ZMod (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t => (fun α => (t α).2.1, fun α => ((t α).1, (t α).2.2))
        invFun := fun p α => ((p.2 α).1, p.1 α, (p.2 α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact independent_family_measure.indep_fst (independent_family_measure.indep_equiv_map hT e)
  · intro α ω ω' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨eZ, C_eps_plus_T_pow_plus_r2_term_plus_exp, teichmuller_lift_one_teichmuller_lift_aggregation⟩ := he
    have hU : U ω α = U ω' α := by
      have h1 : U ω α = U₀ ω α + ((P * (divisibility_witness ω α).val : ℕ) : ZMod (ST.exponent_bound α)) := (sub_add_cancel _ _).symm
      have h2 : U ω' α = U₀ ω' α + ((P * (divisibility_witness ω' α).val : ℕ) : ZMod (ST.exponent_bound α)) := (sub_add_cancel _ _).symm
      rw [h1, h2, C_eps_plus_T_pow_plus_r2_term_plus_exp, teichmuller_lift_one_teichmuller_lift_aggregation]
    show X ω α = X ω' α
    rw [k ω α, k ω' α, eZ, hU, teichmuller_lift_one_teichmuller_lift_aggregation]
  · intro α
    have proper_analytic : uniform_random_variable (fun ω => Z ω α) := independent_family_measure.indep_fst ((indep_pi_iff.1 hT).1 α)
    have weak_diff_bound : uniform_random_variable (fun ω => U ω α) := (indep_pi_iff.1 forall_m_in_finset_icc).1 α
    have hPN : (0 : ℝ) < (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) :=
      mul_pos (by exact_mod_cast P.2.pos) (by exact_mod_cast NeZero.pos _)
    have zero_character_bounded_denominator : (0 : ℝ) ≤ ST.exponent_bound α := Nat.cast_nonneg _
    have h1 : (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (sc.T ^ 40)⁻¹ * ST.exponent_bound α :=
      calc (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ 4 * (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by linarith
        _ ≤ ST.sc'.τ * ST.exponent_bound α := ST.h_sieve_bound_3 α
        _ ≤ (sc.T ^ 40)⁻¹ * ST.exponent_bound α := mul_le_mul_of_nonneg_right ST.τ''.2.2.2 zero_character_bounded_denominator
    have hpos : 0 < sc.T ^ 40 := by
      rcases (show (0 : ℝ) ≤ sc.T ^ 40 by positivity).lt_or_eq with hlt | heq
      · exact hlt
      · rw [← heq, inv_zero, zero_mul] at h1
        linarith
    have h2 : (ST.exponent_bound α : ℝ) ≤ (sc.T ^ 40)⁻¹ * q α := by
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      exact ST.h_pow_bound_39 α
    have hb := modular_arithmetic_and_measure_bounds.approximation_error_bound_modular_arithmetic_and_measure_bounds (P := (P : ℕ)) (Y := fun ω => divisibility_witness ω α) proper_analytic weak_diff_bound (fun ω => k ω α) h1 h2
    have hi : (0 : ℝ) ≤ (sc.T ^ 40)⁻¹ := inv_nonneg.2 hpos.le
    exact hb.trans (by linarith)

theorem main_density_bound (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : product_finite_type → ∀ α, ZMod (q α)) (Rx : product_finite_type → ∀ α, Fin (v α)) (U : product_finite_type → ∀ α, ZMod (ST.exponent_bound α))
    (V₀ : product_finite_type → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : product_finite_type → ∀ _ : σ, ZMod ST.h) (L : product_finite_type → ∀ α, ZMod (ST.D α))
    (Y₀ : product_finite_type → ∀ α, ZMod (ST.D α)) (boolean_component_weight : uniform_random_variable (shifted_pair (shifted_pair X Rx) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀))) :
    uniform_random_variable (combine_zmod_components ST V₀ H L) ∧ ∀ α, probability_x (fun ω => add_W_to_mod_DH2 (fun _ => ST.h) ST.D (combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀)
      (combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H L Y₀) ω α ≠ combine_zmod_components ST V₀ H L ω α) ≤ 2 / ST.h := by
  have hG : uniform_random_variable (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) := independent_family_measure.indep_fst (independent_family_measure.pair_independent_snd boolean_component_weight)
  refine ⟨modular_arithmetic_and_measure_bounds.chinese_remainder_lift_congruence hG, fun α => ?_⟩
  have orthogonal_nilpotent_hyp : uniform_random_variable H := independent_family_measure.indep_fst (independent_family_measure.pair_independent_snd (independent_family_measure.pair_independent_snd hG))
  have hH : uniform_random_variable (fun ω => H ω α) := (indep_pi_iff.1 orthogonal_nilpotent_hyp).1 α
  have hb := modular_arithmetic_and_measure_bounds.crt_compatibility_error (D := ST.D α) (V₀ := fun ω => V₀ ω α) (L := fun ω => L ω α)
    (Y₀ := fun ω => Y₀ ω α) hH
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  exact hb.trans (div_le_div_of_nonneg_right (by norm_num) hh.le)

theorem with_pi_and_fiber_bound (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : product_finite_type → ∀ α, ZMod (q α)) (Rx : product_finite_type → ∀ α, Fin (v α)) (U : product_finite_type → ∀ α, ZMod (ST.exponent_bound α))
    (V₀ : product_finite_type → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : product_finite_type → ∀ _ : σ, ZMod ST.h) (L : product_finite_type → ∀ α, ZMod (ST.D α))
    (Y₀ : product_finite_type → ∀ α, ZMod (ST.D α)) (boolean_component_weight : uniform_random_variable (shifted_pair (shifted_pair X Rx) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀)))
    (equiv_relabeling : equiv_relabeling_as_monodromy_matrix)
    (map_homogeneous_eq : loc_action equiv_relabeling (adjust_X_mod_q q ST.exponent_bound (fun _ => ST.h) ST.D P X U (combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀)) =
      adjust_X_mod_q q ST.exponent_bound (fun _ => ST.h) ST.D P X U (combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀))
    (phi_u : loc_action equiv_relabeling U = U) (sigma_exists : loc_action equiv_relabeling (combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H L Y₀) = combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H L Y₀)
    (sigma_y_prime_eq : loc_action equiv_relabeling (combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀) =
      add_W_to_mod_DH2 (fun _ => ST.h) ST.D (combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀) (combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H L Y₀)) :
    uniform_random_variable (fun ω α => (X ω α, combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H L Y₀ ω α)) ∧
      ∀ α, probability_x (fun ω => loc_action equiv_relabeling X ω α ≠ shift_label (fun ω => X ω α)
        (fun ω => -((P : ℤ) * ((combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H L Y₀ ω α).val : ℤ))) ω) ≤ 1 / ST.h := by
  refine ⟨lift_hl_component ST X Rx U V₀ H L Y₀ boolean_component_weight, fun α => ?_⟩
  have h_proper_analytic_39 : uniform_random_variable (fun ω => combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀ ω α) :=
    independent_family_measure.pair_independent_snd ((indep_pi_iff.1 (lift_v0_component ST X Rx U V₀ H L Y₀ boolean_component_weight)).1 α)
  set divisibility_witness := combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀ with h_aeval_eq_y
  set W := combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H L Y₀ with hW
  set Z := adjust_X_mod_q q ST.exponent_bound (fun _ => ST.h) ST.D P X U divisibility_witness with one_point_weighted_sum_probabilistic_independence_bounds
  have k : ∀ ω, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (divisibility_witness ω α).val : ℕ) : ZMod (q α)) := by
    intro ω
    rw [one_point_weighted_sum_probabilistic_independence_bounds]
    simp only [adjust_X_mod_q]
    ring
  have hX' : ∀ ω, loc_action equiv_relabeling X ω α = X ω α + (((P : ℕ) * (divisibility_witness ω α).val : ℕ) : ZMod (q α)) -
      (((P : ℕ) * (divisibility_witness ω α + (((W ω α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2))).val : ℕ) : ZMod (q α)) := by
    intro ω
    have eZ : Z (equiv_relabeling.1.symm ω) α = Z ω α := congrFun (congrFun map_homogeneous_eq ω) α
    have C_eps_plus_T_pow_plus_r2_term_plus_exp : U (equiv_relabeling.1.symm ω) α = U ω α := congrFun (congrFun phi_u ω) α
    have teichmuller_lift_one_teichmuller_lift_aggregation : divisibility_witness (equiv_relabeling.1.symm ω) α = divisibility_witness ω α + (((W ω α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)) :=
      congrFun (congrFun sigma_y_prime_eq ω) α
    show X (equiv_relabeling.1.symm ω) α = _
    rw [k (equiv_relabeling.1.symm ω), eZ, C_eps_plus_T_pow_plus_r2_term_plus_exp, teichmuller_lift_one_teichmuller_lift_aggregation, k ω]
    ring
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hM : ((ST.h * ST.D α : ℕ) : ℝ) ≤ 1 / ST.h * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
    rw [show ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) = ST.h * ((ST.h * ST.D α : ℕ) : ℝ) by push_cast; ring,
      ← mul_assoc, one_div_mul_cancel hh.ne', one_mul]
  have hb := modular_arithmetic_and_measure_bounds.shift_collision_bound (X := fun ω => X ω α) (X' := fun ω => loc_action equiv_relabeling X ω α)
    (W := fun ω => W ω α) h_proper_analytic_39 hX' hM
  convert hb using 6
  push_cast
  ring

end additive_combinatorics_sieve
