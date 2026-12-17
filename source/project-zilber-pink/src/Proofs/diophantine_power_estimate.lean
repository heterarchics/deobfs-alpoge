module
public import Proofs.diophantine_approximation_frame
public import Proofs.power_decay_inequality
public import Proofs.energy_estimate_bounds
public import Proofs.eigenvalue_pushforward_identity

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.real_power_identities_inequalities

theorem pow_thirty_mul_pow (t : ℝ) (k : ℤ) : (t ^ 30) ^ k = t ^ (30 * k) := by
  rw [← zpow_natCast, ← zpow_mul]
  norm_num

theorem mul_bound_bounded_arithmetic_instances_2 {t : ℝ} (ht : 0 < t) (a b : ℤ) : t ^ a * t ^ b = t ^ (a + b) :=
  (zpow_add₀ ht.ne' a b).symm

theorem real_pow_mono_int {t : ℝ} (ht : 1 ≤ t) {a b : ℤ} (h : a ≤ b) : t ^ a ≤ t ^ b :=
  zpow_le_zpow_right₀ ht h

theorem index_type_constructor {t : ℝ} (ht : 100 ≤ t) : 20 * t ^ (-600 : ℤ) + t ^ (-142 : ℤ) ≤ t ^ (-140 : ℤ) := by
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have h1 : t ^ (-600 : ℤ) ≤ t ^ (-142 : ℤ) := real_pow_mono_int (by linarith) (by norm_num)
  have h2 : t ^ (2 : ℤ) * t ^ (-142 : ℤ) = t ^ (-140 : ℤ) := by rw [mul_bound_bounded_arithmetic_instances_2 height_of_finite_family_nonneg]; norm_num
  have h3 : (21 : ℝ) ≤ t ^ (2 : ℤ) := by
    have : t ^ (2 : ℤ) = t ^ 2 := by exact_mod_cast zpow_natCast t 2
    rw [this]; nlinarith
  have h4 : 0 ≤ t ^ (-142 : ℤ) := by positivity
  nlinarith

theorem power_inequality_with_x {t x : ℝ} (ht : 100 ≤ t) (hx : 0 ≤ x) (hx2 : x ^ 2 ≤ t ^ 6) :
    (x + 1) * (t ^ 30) ^ (-8 : ℤ) ≤ t ^ (-200 : ℤ) := by
  have height_of_finite_family_nonneg : 0 < t := by linarith
  rw [pow_thirty_mul_pow]
  have g_inverse_lipschitz : t ^ (3 : ℤ) = t ^ 3 := by exact_mod_cast zpow_natCast t 3
  have hx3 : x ≤ t ^ 3 := by
    have hp : 0 < x + t ^ 3 := by positivity
    nlinarith
  have h1 : 1 ≤ t ^ 3 := one_le_pow₀ (by linarith)
  have h3 : x + 1 ≤ 2 * t ^ (3 : ℤ) := by rw [g_inverse_lipschitz]; linarith
  have h4 : (2 : ℝ) ≤ t ^ (37 : ℤ) := by
    have : t ^ (37 : ℤ) = t ^ 37 := by exact_mod_cast zpow_natCast t 37
    rw [this]; nlinarith [le_self_pow₀ (show (1 : ℝ) ≤ t by linarith) (show (37 : ℕ) ≠ 0 by norm_num)]
  have ha : 0 ≤ t ^ ((30 : ℤ) * (-8 : ℤ)) := by positivity
  calc (x + 1) * t ^ ((30 : ℤ) * (-8 : ℤ)) ≤ (2 * t ^ (3 : ℤ)) * t ^ ((30 : ℤ) * (-8 : ℤ)) :=
        mul_le_mul_of_nonneg_right h3 ha
    _ = 2 * (t ^ (3 : ℤ) * t ^ ((30 : ℤ) * (-8 : ℤ))) := by ring
    _ ≤ t ^ (37 : ℤ) * (t ^ (3 : ℤ) * t ^ ((30 : ℤ) * (-8 : ℤ))) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = t ^ (-200 : ℤ) := by rw [mul_bound_bounded_arithmetic_instances_2 height_of_finite_family_nonneg, mul_bound_bounded_arithmetic_instances_2 height_of_finite_family_nonneg]; norm_num

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.real_power_identities_inequalities

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace main_structure_main_existence_theorem

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {C : Type} [Fintype C] [DecidableEq C] {p : transcendental_witness L}
  (S : main_structure_main_existence_theorem w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p)

set_option maxHeartbeats 800000 in
theorem iterated_99_composition (ζ : martingale_type_via_monotone_linear_growth (prime_field_construction p.1.P) (w.A.res p.1.P).M) (shifted_family HI : ℝ≥0) (extended_sum_with_sigma def_height_bounds_and_constructions_5 : ℝ)
    (left_kernel_of_one_minus_eps : S.good_zeta_condition ζ shifted_family HI extended_sum_with_sigma def_height_bounds_and_constructions_5) (h_beta_le_shifted : g.β ≤ shifted_family) (shifted_family_bound : (shifted_family : ℝ) ≤ g.β * S.r_val ^ 2)
    (h_shifted_family_eq : (shifted_family : ℝ) = S.E.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) (shifted_le_lo : (shifted_family : ℝ) ≤ S.E.lo) (h_one_le_hi : 1 ≤ HI) (h_hi_le_hi : S.E.hi ≤ HI)
    (h_hi_le_beta_t2 : (HI : ℝ) ≤ g.β * sc.T ^ 2) (h_card_bound_32 : (HI : ℝ) ≤ g.β * S.r_val ^ 3) (hi_le_half_product : (HI : ℝ) ≤ Fintype.card C * shifted_family / 2) :
    fin_sum_inclusion (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ fin_sum_inclusion ζ S.E.def_height_bounds_and_constructions_2 + S.r_val ^ (-31 : ℤ) := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  haveI : Nonempty C := ⟨S.D.c₀⟩
  obtain ⟨j_squared_eq_neg_one, h_j_le_pow_n, hJ1, hJ2, modular_estimates_2, conjecture_main_3⟩ := left_kernel_of_one_minus_eps
  have h_sc_lower_bound : (100 : ℝ) ≤ S.r_val := S.h_lower_bound_17
  have valuation_subring_integral : 0 < S.r_val := by linarith
  have beta_ne_zero : 0 < g.β := g.beta_pos_x
  have h_card_bound_28 : (1 : ℝ) ≤ sc.T := by rw [S.T_eq]; exact one_le_pow₀ (by linarith)
  have one_le_exp_beta : 1 ≤ g.β := by
    obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := S.E.jacobian_u_bound_exp
    exact (one_le_pow₀ h_card_bound_28).trans h3
  have h_shifted_nonneg : (0 : ℝ) ≤ shifted_family := shifted_family.2
  have h_hi_nonneg : (0 : ℝ) ≤ HI := HI.2
  have shifted_pos : 0 < shifted_family := by
    have : (0 : ℝ) < shifted_family := lt_of_lt_of_le beta_ne_zero h_beta_le_shifted
    exact_mod_cast this
  have h_hi_pos : 0 < HI := lt_of_lt_of_le one_pos h_one_le_hi
  have h_iterated_derivations : ((S.δ : ℝ≥0) : ℝ) = S.r_val ^ (-40 : ℤ) := Real.coe_toNNReal _ (by positivity)
  have hδ : 0 < S.δ := Real.toNNReal_pos.2 (by positivity)
  have hδ1 : S.δ ≤ 1 := by
    have : S.r_val ^ (-40 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    exact Real.toNNReal_le_one.2 this
  have h_applied_to_j : 0 ≤ S.epsilon_param := by unfold epsilon_param; positivity
  have ho₁ : (0 : ℝ) ≤ S.r_val ^ (-200 : ℤ) := by positivity
  have order_k_property : S.E.o = 20 * g.β * S.r_val ^ (-600 : ℤ) := by
    unfold field_construction_data_main_existence_theorem_3.o; rw [S.T_eq, real_power_identities_inequalities.pow_thirty_mul_pow]; norm_num
  have construction_bound := real_power_identities_inequalities.index_type_constructor h_sc_lower_bound
  have pow_neg_le_pow : S.r_val ^ (-143 : ℤ) ≤ S.r_val ^ (-142 : ℤ) := real_power_identities_inequalities.real_pow_mono_int (by linarith) (by norm_num)
  have neg_pow_le_neg_pow : S.r_val ^ (-198 : ℤ) ≤ S.r_val ^ (-142 : ℤ) := real_power_identities_inequalities.real_pow_mono_int (by linarith) (by norm_num)
  have e2 : S.r_val ^ 2 * S.r_val ^ (-145 : ℤ) = S.r_val ^ (-143 : ℤ) := by
    rw [← zpow_natCast, real_power_identities_inequalities.mul_bound_bounded_arithmetic_instances_2 valuation_subring_integral]; norm_num
  have g_inverse_lipschitz : S.r_val ^ 3 * S.r_val ^ (-145 : ℤ) = S.r_val ^ (-142 : ℤ) := by
    rw [← zpow_natCast, real_power_identities_inequalities.mul_bound_bounded_arithmetic_instances_2 valuation_subring_integral]; norm_num
  have finrank_dual_sum : S.r_val ^ 2 * S.r_val ^ (-200 : ℤ) = S.r_val ^ (-198 : ℤ) := by
    rw [← zpow_natCast, real_power_identities_inequalities.mul_bound_bounded_arithmetic_instances_2 valuation_subring_integral]; norm_num
  have h_epsilon_param_eq : S.epsilon_param = g.β * S.r_val ^ (-140 : ℤ) := rfl
  have hinj : Function.Injective S.E.scaled_y0 := fun a b h => S.E.inj (OnePoint.coe_injective h)
  obtain ⟨g_at_base, hleft⟩ : ∃ g_at_base : OnePoint (algebraic_closure_zmod p.1.P) → C, ∀ v, g_at_base (S.E.scaled_y0 v) = v :=
    ⟨Function.invFun S.E.scaled_y0, Function.leftInverse_invFun hinj⟩
  set V : Finset (OnePoint (algebraic_closure_zmod p.1.P)) := Finset.univ.image S.E.scaled_y0 with h_eval_3
  have inf_notin_v : (OnePoint.infty : OnePoint (algebraic_closure_zmod p.1.P)) ∉ V := by
    simp [h_eval_3, field_construction_data_main_existence_theorem_3.scaled_y0]
  have hcard : V.card = Fintype.card C := by
    rw [h_eval_3, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hq : 1 ≤ V.card := by rw [hcard]; exact Fintype.card_pos
  have card_bound_8 : (HI : ℝ) ≤ V.card * shifted_family / 2 := by rw [hcard]; exact hi_le_half_product
  have hoff : ∀ v v', S.E.signed_divisors.τ • S.D.ul v ≠ (S.E.cur.cN v' : 𝓞 L) := by
    intro v v'; have := S.E.off v v'; rwa [S.term_mpxtrk] at this
  have hh : ∀ v, Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ sc.T ^ 2 := by
    intro v
    have hH := S.E.abs_le_mul_height_one v
    rw [S.term_mpxtrk] at hH
    have h_alg_indep_apply : 0 ≤ NumberField.house (S.D.ul v : L) := NumberField.house_nonneg _
    have h_sc_t_ge_100 : (100 : ℝ) ≤ sc.T := by
      rw [S.T_eq]; exact h_sc_lower_bound.trans (le_self_pow₀ (by linarith) (by norm_num))
    have h_lambda_shrink : 1 ≤ sc.T ^ 62 := one_le_pow₀ h_card_bound_28
    have h1 : 1 + NumberField.house (S.D.ul v : L) ≤ sc.T ^ 63 := by
      have : sc.T ^ 63 = sc.T * sc.T ^ 62 := by ring
      rw [this]; nlinarith
    have h2 : Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ 63 * Real.log sc.T := by
      have e : Real.log (sc.T ^ 63) = 63 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      rw [← e]; exact Real.log_le_log (by linarith) h1
    have h3 : Real.log sc.T ≤ sc.T := by
      have := Real.log_le_sub_one_of_pos (show 0 < sc.T by linarith); linarith
    nlinarith
  have beta_power_ineq : 20 * (g.β * S.r_val ^ (-600 : ℤ)) + g.β * S.r_val ^ (-142 : ℤ) ≤ g.β * S.r_val ^ (-140 : ℤ) := by
    have := mul_le_mul_of_nonneg_left construction_bound beta_ne_zero.le
    linarith
  have h_pow_le_8 : g.β * S.r_val ^ (-143 : ℤ) ≤ g.β * S.r_val ^ (-142 : ℤ) := mul_le_mul_of_nonneg_left pow_neg_le_pow beta_ne_zero.le
  have h_beta_power_bound : g.β * S.r_val ^ (-198 : ℤ) ≤ g.β * S.r_val ^ (-142 : ℤ) := mul_le_mul_of_nonneg_left neg_pow_le_neg_pow beta_ne_zero.le
  have h_pow_lower : 0 ≤ g.β * S.r_val ^ (-600 : ℤ) := by positivity
  have h_nonneg_product_19 : 0 ≤ g.β * S.r_val ^ (-142 : ℤ) := by positivity
  have hx0 : 0 ≤ p_adic_norm_formula (w.field_map p (S.us S.D.c₀)) := dist_nonneg
  have hs := real_power_identities_inequalities.power_inequality_with_x h_sc_lower_bound hx0 S.squared_eval_bound_valuation_bounds_existence_3
  have h_eta_nonneg_2 : p_adic_norm_formula S.E.def_height_bounds_and_constructions_2 ^ 2 ≤ S.base_u_squared + S.r_val ^ (-200 : ℤ) := by
    obtain ⟨V₀, v_bound, hpr, pred_trace⟩ := S.witt_congruence_pair_2 S.D.c₀
    have h := S.E.height_squared_inequality (S.D.ul S.D.c₀) (hoff S.D.c₀) (hh S.D.c₀) V₀ v_bound hpr _ pred_trace
    rw [S.T_eq] at h
    unfold main_structure_main_existence_theorem.base_u_squared main_structure_main_existence_theorem.u
    linarith
  have map_witt_vector_eq : 0 ≤ S.E.def_height_bounds_and_constructions_5 := by
    unfold field_construction_data_main_existence_theorem_3.def_height_bounds_and_constructions_5 single_weight_integral_sum
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      setIntegral_nonneg measurableSet_Ioi fun _ hμ => div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have hFs : ∀ z ∈ V, S.E.is_eisenstein_conjugate S.E.Y ⊞₂ (fun z => S.E.is_eisenstein_conjugate fun o => (S.E.def_height_bounds_and_constructions_4 (g_at_base z) o, S.E.signed_divisors.T₀ o)) z =
      w.field_map p (S.B.top w.W) := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact eigenvalue_pushforward_identity_2.eigenvalue_pushforward_identity S v
  have hΦ : ∀ z ∈ V, p_adic_norm_formula ((fun z => S.Φ (g_at_base z)) z) ^ 2 = S.base_x_squared := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, main_structure_main_existence_theorem.Φ, main_structure_main_existence_theorem.base_x_squared, S.eval_eq_at_base_valuation_bounds_existence_2 v]
  have hu : ∀ z ∈ V, p_adic_norm_formula ((fun z => S.u (g_at_base z)) z) ^ 2 = S.base_u_squared := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, main_structure_main_existence_theorem.u, main_structure_main_existence_theorem.base_u_squared, S.eval_eq_at_base_valuation_bounds_existence_3 v]
  have he : ∀ z ∈ V, fin_sum_inclusion (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ fin_sum_inclusion ((fun z => S.Φ (g_at_base z)) z) ((fun z => S.u (g_at_base z)) z) := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, main_structure_main_existence_theorem.Φ, main_structure_main_existence_theorem.u]
    exact le_of_eq (S.invariant_2 v).symm
  have h_lipschitz_bound : -S.epsilon_param ≤ martingale_type_via_monotone_linear_growth.derivation_image OnePoint.infty (HI • S.E.is_eisenstein_conjugate S.E.Y) S.E.def_height_bounds_and_constructions_2 - S.E.def_height_bounds_and_constructions_2.digit_weighted_with_piecewise_gamma := by
    have h := S.E.lower_bound_scaled_distance HI h_one_le_hi h_hi_le_hi h_hi_le_beta_t2
    have : (0 : ℝ) ≤ HI * S.E.def_height_bounds_and_constructions_5 := mul_nonneg h_hi_nonneg map_witt_vector_eq
    rw [h_epsilon_param_eq]
    linarith
  have lipschitz_approx : ∀ z ∈ V, (shifted_family : ℝ) * extended_sum_with_sigma - S.epsilon_param ≤
      martingale_type_via_monotone_linear_growth.derivation_image z (shifted_family • (fun z => S.E.is_eisenstein_conjugate fun o => (S.E.def_height_bounds_and_constructions_4 (g_at_base z) o, S.E.signed_divisors.T₀ o)) z) ζ := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact hJ2 v
  have h_lipschitz_bound_3 : ∀ z ∈ V, (shifted_family : ℝ) * S.base_u_squared - S.epsilon_param ≤
      martingale_type_via_monotone_linear_growth.derivation_image z (shifted_family • (fun z => S.E.is_eisenstein_conjugate fun o => (S.E.def_height_bounds_and_constructions_4 (g_at_base z) o, S.E.signed_divisors.T₀ o)) z) S.E.def_height_bounds_and_constructions_2 := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    have h := S.E.height_lower_bound_finite_v v shifted_family shifted_le_lo
    have h1 : (shifted_family : ℝ) * S.base_u_squared ≤ shifted_family * (S.E.extended_sum_with_sigma + S.delta_mul_preserves_relation) := mul_le_mul_of_nonneg_left S.field_power_bound h_shifted_nonneg
    have h2 : (shifted_family : ℝ) * S.delta_mul_preserves_relation ≤ g.β * S.r_val ^ 2 * S.r_val ^ (-145 : ℤ) :=
      mul_le_mul shifted_family_bound S.delta_mul_bound S.delta_mul_preserves_relation_2 (by positivity)
    rw [mul_assoc, e2] at h2
    rw [h_epsilon_param_eq]
    linarith
  have h_approx_bound_23 : ∀ z ∈ V, ((S.δ * shifted_family : ℝ≥0) : ℝ) * S.base_x_squared - S.epsilon_param ≤
      martingale_type_via_monotone_linear_growth.derivation_image z ((S.δ * shifted_family) • (fun z => S.Φ (g_at_base z)) z) ζ := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact modular_estimates_2 v
  have lipschitz_bound : ∀ z ∈ V, (shifted_family : ℝ) * S.base_u_squared - S.epsilon_param ≤ martingale_type_via_monotone_linear_growth.derivation_image z (shifted_family • (fun z => S.u (g_at_base z)) z) S.E.def_height_bounds_and_constructions_2 := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    obtain ⟨V₁, hV₁, combined_to_right_projection, sigma_two⟩ := S.witt_congruence_pair_2 v
    have h := S.E.height_inequality_scaled (S.D.ul v) (hoff v) (hh v) v (by rw [S.term_mpxtrk]) V₁ hV₁ combined_to_right_projection (S.us v) sigma_two shifted_family h_shifted_family_eq.le
    rw [S.eval_eq_at_base_valuation_bounds_existence_3 v, S.T_eq] at h
    have h3 : (shifted_family : ℝ) * ((p_adic_norm_formula (w.field_map p (S.us S.D.c₀)) + 1) * (S.r_val ^ 30) ^ (-8 : ℤ)) ≤
        g.β * S.r_val ^ 2 * S.r_val ^ (-200 : ℤ) := mul_le_mul shifted_family_bound hs (by positivity) (by positivity)
    rw [mul_assoc, finrank_dual_sum] at h3
    unfold main_structure_main_existence_theorem.base_u_squared main_structure_main_existence_theorem.u
    rw [h_epsilon_param_eq]
    linarith
  have h_inner_product_bound_3 : -(HI : ℝ) * S.base_u_squared - S.epsilon_param ≤ HI * fin_sum_inclusion S.E.def_height_bounds_and_constructions_2 (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (prime_field_construction p.1.P) (w.field_map p (S.B.neg_2 w.W))) := by
    have hB' : S.B.Is fun o => (S.E.signed_divisors.X o, S.E.signed_divisors.T₀ o, S.E.Y o) := by
      rw [S.X_eq, S.theta_level_eq, S.Y_apply]; exact S.hB
    have h := S.E.height_lower_bound_via_basis S.B hB'
    have h1 := mul_le_mul_of_nonneg_left h h_hi_nonneg
    have hm := mul_le_mul_of_nonneg_left S.power_le_bound_from_chain h_hi_nonneg
    have q_e_o_nonneg : 0 ≤ S.E.o := by rw [order_k_property]; positivity
    have hr : (HI : ℝ) / (g.β * sc.T ^ 2) ≤ 1 := div_le_one_of_le₀ h_hi_le_beta_t2 (by positivity)
    have h2 : (HI : ℝ) * (S.E.o / (g.β * sc.T ^ 2)) ≤ S.E.o := by
      rw [← mul_div_assoc, mul_comm, mul_div_assoc]
      exact mul_le_of_le_one_right q_e_o_nonneg hr
    have h3 : (HI : ℝ) * S.delta_mul_preserves_relation ≤ g.β * S.r_val ^ 3 * S.r_val ^ (-145 : ℤ) :=
      mul_le_mul h_card_bound_32 S.delta_mul_bound S.delta_mul_preserves_relation_2 (by positivity)
    rw [mul_assoc, g_inverse_lipschitz] at h3
    unfold main_structure_main_existence_theorem.base_u_squared main_structure_main_existence_theorem.u
    rw [h_epsilon_param_eq]
    linarith
  have key := additive_combinatorics_sieve.Field.main_existence_theorem.energy_estimate_vector_valued (K := algebraic_closure_zmod p.1.P) (M := (w.A.res p.1.P).M) (p.1.P : ℕ) V inf_notin_v hq shifted_family HI S.δ
    shifted_pos h_hi_pos card_bound_8 hδ hδ1 h_applied_to_j ho₁ (T := w.field_map p (S.B.top w.W)) (T' := w.field_map p (S.B.neg_2 w.W))
    (centralizer_module_def := S.E.is_eisenstein_conjugate S.E.Y) S.is_orthogonal_pair_2 (fun z => S.E.is_eisenstein_conjugate fun o => (S.E.def_height_bounds_and_constructions_4 (g_at_base z) o, S.E.signed_divisors.T₀ o))
    (fun z => S.Φ (g_at_base z)) (fun z => S.u (g_at_base z)) hFs extended_sum_with_sigma def_height_bounds_and_constructions_5 S.base_x_squared S.base_u_squared (fin_sum_inclusion (S.Φ S.D.c₀) (S.u S.D.c₀)) hΦ hu he
    (ξ := ζ) (η := S.E.def_height_bounds_and_constructions_2) j_squared_eq_neg_one S.E.property_2 h_j_le_pow_n h_eta_nonneg_2 hJ1 h_lipschitz_bound lipschitz_approx h_lipschitz_bound_3 h_approx_bound_23 lipschitz_bound conjecture_main_3 h_inner_product_bound_3
  rw [h_iterated_derivations, h_epsilon_param_eq] at key
  have hnum := power_decay_inequality_main_existence_theorem (nN := S.base_x_squared) (base_u_squared := S.base_u_squared) h_sc_lower_bound one_le_exp_beta h_beta_le_shifted (sq_nonneg _) S.squared_eval_bound_valuation_bounds_existence_2 (sq_nonneg _) S.squared_eval_bound_valuation_bounds_existence_3
  refine key.trans ?_
  show fin_sum_inclusion ζ S.E.def_height_bounds_and_constructions_2 + S.r_val ^ (-40 : ℤ) * (S.base_x_squared + S.base_u_squared) / 2 + 12 * (g.β * S.r_val ^ (-140 : ℤ)) / ((S.r_val ^ (-40 : ℤ)) ^ 2 * shifted_family) +
    2 * S.r_val ^ (-200 : ℤ) / S.r_val ^ (-40 : ℤ) ≤ fin_sum_inclusion ζ S.E.def_height_bounds_and_constructions_2 + S.r_val ^ (-31 : ℤ)
  linarith

end main_structure_main_existence_theorem

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
