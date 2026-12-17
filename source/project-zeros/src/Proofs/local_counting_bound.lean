module
public import Proofs.zmod_gauss_measure_bounds
public import Proofs.probabilistic_bilinear_lower_bound
public import Proofs.measurability_entropy_bound
public import Proofs.admissible_pair_construction
public import Proofs.pl_preserves_distance

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds mixed_radix_combining_and_crt

variable {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → CoefficientData g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.field_sieve_data sc (q α) (S α).iterative_join} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

private theorem loc_bounded_implies_bdd_above {C : product_finite_type → ℕ} (h : Loc C) : ∃ M : ℕ, ∀ ω, C ω ≤ M := by
  obtain ⟨M, hM⟩ := h.step_property_implies_finite_step_range.bddAbove
  exact ⟨M, fun ω => hM ⟨ω, rfl⟩⟩

private theorem monotone_in_first_arg_additive_combinatorics_sieve {τ τ' L L' : ℝ} (h0 : 0 ≤ τ) (h : τ ≤ τ') (h' : τ' ≤ 1 / 2) (hL : 0 ≤ L)
    (h_reg_cond : L ≤ L') : entropy_growth_bound τ L ≤ entropy_growth_bound τ' L' := by
  unfold entropy_growth_bound
  apply Real.sqrt_le_sqrt
  have h1 : Real.binEntropy τ ≤ Real.binEntropy τ' :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ h
  nlinarith [mul_le_mul h h_reg_cond hL (by linarith)]

private theorem loc_analytic_inequality {T P D q Ω h : ℝ} (hT : 100 ≤ T) (hP : 1 ≤ P) (wronskian_vanishing_membership : P ≤ T) (hh : 1 ≤ h)
    (hq : 0 < q) (sym_implies : T ^ 41 ≤ Ω) (omega_bound_2 : Ω * T ^ 41 ≤ D) (hD : P * h * D * T ^ 41 ≤ q) :
    10 * (P * D / q + Ω / D + P / Ω) ≤ 30 * (T ^ 40)⁻¹ := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_bound_86 : 0 < T ^ 40 := pow_pos valuation_subring_integral 40
  have q_lam_sq_nonneg : T ^ 41 = T * T ^ 40 := by ring
  have h_omega_ne_zero : 0 < Ω := lt_of_lt_of_le (pow_pos valuation_subring_integral 41) sym_implies
  have hD0 : 0 < D := by nlinarith [pow_pos valuation_subring_integral 41]
  have e1 : P * D / q ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hq, inv_mul_eq_div, le_div_iff₀ h_bound_86]
    have : P * D * T ^ 40 ≤ P * h * D * T ^ 41 := by
      rw [q_lam_sq_nonneg]
      have h_product_bound_6 : 0 ≤ P * D * T ^ 40 := by positivity
      nlinarith [mul_le_mul hh (by linarith : (1 : ℝ) ≤ T) zero_le_one (by linarith : (0 : ℝ) ≤ h)]
    linarith
  have e2 : Ω / D ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ h_bound_86]
    have : Ω * T ^ 40 ≤ Ω * T ^ 41 := by
      rw [q_lam_sq_nonneg]; nlinarith [mul_pos h_omega_ne_zero h_bound_86]
    linarith
  have eval_rename_sum_inr_eq_aeval_map : P / Ω ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ h_omega_ne_zero, inv_mul_eq_div, le_div_iff₀ h_bound_86]
    rw [q_lam_sq_nonneg] at sym_implies
    nlinarith
  linarith

theorem loc_main_counting_bound (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS)
    (h_remaining_16 : ∀ α, (S α).morphism_structure (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hspec_applied : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T)
    (Ω : σ → ℕ) (witt_map_in_graded_ideal : ∀ α, 1 ≤ Ω α) (sym_implies : ∀ α, sc.T ^ 41 ≤ Ω α) (omega_bound_2 : ∀ α, (Ω α : ℝ) * sc.T ^ 41 ≤ ST.D α)
    {v : σ → ℕ} [∀ α, NeZero (v α)] (boolean_component_weight : ∀ α, Real.log (v α) ≤ z)
    (X : product_finite_type → ∀ α, ZMod (q α)) (Rx : product_finite_type → ∀ α, Fin (v α)) (G : product_finite_type → ST.local_data_modular_frame_parameters)
    (Y₀ : product_finite_type → ∀ α, ZMod (ST.D α)) (X'' : product_finite_type → ∀ α, ZMod (q α))
    (hU : uniform_random_variable (shifted_pair (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G))
    (hX : ∀ ω α, X ω α = X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))) :
    (w.A.pl P).b (w.multi_sieve_apply J fun α ω => X ω α)
        ((w.A.pl P).base_point (matrix_patch w.A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
          build_measure ST s₀ G)) -
        Fintype.card σ * s₀ * (200 * Fintype.card σ * ST.scale_params_2.e * sc.T) -
        3 * sc.T * (Fintype.card σ * s₀ * (2 * entropy_growth_bound (30 * (sc.T ^ 40)⁻¹) (2 * sc.T))) ≤
      (w.A.pl P).b (w.multi_sieve_apply J fun α ω => X ω α)
        ((w.A.pl P).base_point ((span_of_finset_pairwise Finset.univ fun α => (s α).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
          (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) ⊞₂ build_measure ST s₀ G)) := by
  classical
  have : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have extension_defect : uniform_random_variable fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α) := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst hU
  have hG : uniform_random_variable G := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.pair_independent_snd hU
  have weak_diff_bound : ∀ α, uniform_random_variable (shifted_pair (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α =>
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst
      (((indep_pi_iff (E := fun α ω => ((X'' ω α, Y₀ ω α), Rx ω α))).mp extension_defect).1 α)
  let e : (∀ α, (ZMod (q α) × ZMod (ST.D α)) × Fin (v α)) ≃
      (∀ α, ZMod (q α)) × (∀ α, ZMod (ST.D α) × Fin (v α)) :=
    { toFun := fun f => (fun α => (f α).1.1 - ((P * ((f α).1.2).val : ℕ) : ZMod (q α)),
        fun α => ((f α).1.2, (f α).2))
      invFun := fun g => fun α => ((g.1 α + ((P * ((g.2 α).1).val : ℕ) : ZMod (q α)), (g.2 α).1), (g.2 α).2)
      left_inv := fun f => by funext α; simp
      right_inv := fun g => by ext <;> simp }
  have h_x_le_u : uniform_random_variable fun ω α => X ω α := by
    have h2 := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map extension_defect e
    have h3 : (fun ω => e (fun α => ((X'' ω α, Y₀ ω α), Rx ω α))) =
        shifted_pair (fun ω α => X ω α) (fun ω α => (Y₀ ω α, Rx ω α)) := by
      funext ω; simp [e, shifted_pair, hX]
    rw [h3] at h2
    exact entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst h2
  have proper_analytic_action_4 : ∀ α, uniform_random_variable fun ω => X ω α := fun α => ((indep_pi_iff (E := fun α ω => X ω α)).mp h_x_le_u).1 α
  have h_s_c_ne_zero := fun α => construct_admissible_pair (q := q α) (D := ST.D α) (Ω := Ω α) (P := (P : ℕ)) P.prop.one_lt.le
    (witt_map_in_graded_ideal α) (weak_diff_bound α)
  choose C Y' hCf h_coeff_bound_8 measurable_wrt_3 cf_cg_cond indep_pair_2 cf cg hcf hcg using h_s_c_ne_zero
  have h_shifted_loc : ∀ α, Loc (shifted_pair (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α => (weak_diff_bound α).1
  have hM : ∀ α, ∃ M : ℕ, ∀ ω, C α ω ≤ M := fun α => loc_bounded_implies_bdd_above ((h_shifted_loc α).pair_relation_base (hCf α))
  choose M hM using hM
  let galois_orbit_finiteness_2 : ∀ α, product_finite_type → Fin (M α + 1) := fun α ω => ⟨C α ω, Nat.lt_succ_of_le (hM α ω)⟩
  have intro_hypothesis_4 : ∀ α, measurable_wrt (galois_orbit_finiteness_2 α) (C α) := fun α ω ω' h => Fin.ext h
  have c0_j_bound : ∀ α, measurable_wrt (C α) (galois_orbit_finiteness_2 α) := fun α ω ω' h => congrArg Fin.val h
  have h_measurable_wrt_6 : ∀ α, measurable_wrt (galois_orbit_finiteness_2 α) (shifted_pair (fun ω => X'' ω α) (fun ω => Y₀ ω α)) :=
    fun α ω ω' h => intro_hypothesis_4 α ω ω' (hCf α ω ω' h)
  let bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo : ∀ α, product_finite_type → ZMod (P : ℕ) × Fin (q α) := fun α ω =>
    (((X ω α).val : ZMod (P : ℕ)), ⟨(X ω α).val / Ω α, lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _)⟩)
  have h_one_in_sup : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
  have hτ : ∀ α, 10 * (((P : ℕ) : ℝ) * (ST.D α : ℝ) / (q α : ℝ) + (Ω α : ℝ) / (ST.D α : ℝ) +
      ((P : ℕ) : ℝ) / (Ω α : ℝ)) ≤ 30 * (sc.T ^ 40)⁻¹ := fun α =>
    loc_analytic_inequality hT (by exact_mod_cast P.prop.one_lt.le) hP (h_one_in_sup.trans ST.t_pow_le_h)
      (Nat.cast_pos.mpr (NeZero.pos _)) (sym_implies α) (omega_bound_2 α) (ST.q_lower_bound_3 α)
  have hτ2 : 30 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have pos_power_term : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have discriminant_pos : ∀ α, (0 : ℝ) < ST.D α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have h_bound_31 : ∀ α, (ST.D α : ℝ) ≤ q α := by
    intro α
    have h1 := ST.q_lower_bound_3 α
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have norm_le_one_2 : (1 : ℝ) ≤ ST.h := h_one_in_sup.trans ST.t_pow_le_h
    have q_lam_sq_nonneg : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have : (ST.D α : ℝ) ≤ (P : ℝ) * ST.h * ST.D α * sc.T ^ 41 := by
      have a1 : (1 : ℝ) ≤ (P : ℝ) * ST.h := one_le_mul_of_one_le_of_one_le hP1 norm_le_one_2
      have a2 : (1 : ℝ) ≤ (P : ℝ) * ST.h * sc.T ^ 41 := one_le_mul_of_one_le_of_one_le a1 q_lam_sq_nonneg
      nlinarith [discriminant_pos α]
    linarith
  have h_log_nonneg_59 : ∀ α, 0 ≤ Real.log (q α) + Real.log (ST.D α) := fun α =>
    add_nonneg (Real.log_nonneg (by exact_mod_cast NeZero.one_le)) (Real.log_nonneg (by exact_mod_cast NeZero.one_le))
  have nonvanishing_log_representation : ∀ α, Real.log (q α) + Real.log (ST.D α) ≤ 2 * sc.T := fun α => by
    have a := Real.log_le_log (discriminant_pos α) (h_bound_31 α)
    linarith [hq α]
  have hφ : ∀ α, dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (fun ω => X'' ω α) (galois_orbit_finiteness_2 α)))
      (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo α) (Y' α))) ≤ 2 * entropy_growth_bound (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := by
    intro α
    have e1 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (fun ω => X'' ω α) (galois_orbit_finiteness_2 α)) =
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (fun ω => X'' ω α) (C α)) :=
      W_eq_of_mutual_equiv (fun ω ω' h => by
          simp only [shifted_pair, Prod.mk.injEq] at h ⊢; exact ⟨h.1, intro_hypothesis_4 α ω ω' h.2⟩)
        (fun ω ω' h => by
          simp only [shifted_pair, Prod.mk.injEq] at h ⊢; exact ⟨h.1, c0_j_bound α ω ω' h.2⟩)
    have e2 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo α) (Y' α)) =
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (fun ω => ((((X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))).val :
          ZMod (P : ℕ))), (X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))).val / Ω α)) (Y' α)) :=
      W_eq_of_mutual_equiv (fun ω ω' h => by
          simp only [shifted_pair, bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo, Prod.mk.injEq, Fin.mk.injEq, ← hX] at h ⊢; exact h)
        (fun ω ω' h => by
          simp only [shifted_pair, bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo, Prod.mk.injEq, Fin.mk.injEq, ← hX] at h ⊢; exact h)
    rw [e1, e2]
    have hcd := dist_bound_via_approximate_bijections w.A.toadmissible_structure_entropy_decomposition_determinant (weak_diff_bound α) (C α) (Y' α) (hCf α) (measurable_wrt_3 α) ((hτ α).trans hτ2)
      (cf α) (cg α) (hcf α) (hcg α)
    refine hcd.trans (mul_le_mul_of_nonneg_left
      (monotone_in_first_arg_additive_combinatorics_sieve (by positivity) (hτ α) hτ2 (h_log_nonneg_59 α) (nonvanishing_log_representation α)) (by norm_num))
  have multi_sieve_eq : w.multi_sieve_apply ST.h_approx_field (fun α ω => X ω α) = w.multi_sieve_apply J (fun α ω => X ω α) := by
    simp only [main_construction_data_additive_combinatorics_sieve.multi_sieve_apply, ST.operator_J_as_sum_of_X]
  have h_weighted_op_sum_eq_sieve : w.weighted_operator_sum J (fun _ => 1) (fun α ω => X ω α) = w.multi_sieve_apply J (fun α ω => X ω α) := by
    simp only [main_construction_data_additive_combinatorics_sieve.weighted_operator_sum, main_construction_data_additive_combinatorics_sieve.multi_sieve_apply, one_smul]
  have hy0 : (w.multi_sieve_apply J (fun α ω => X ω α)).step_mean = 0 := h_weighted_op_sum_eq_sieve ▸ w.operator_sum_in_cone J (fun _ => 1) h_x_le_u
  have hy : stabilizer_of_coloring (fun ω α => X ω α) (w.multi_sieve_apply J (fun α ω => X ω α)) := h_weighted_op_sum_eq_sieve ▸ w.weighted_combination_independent J (fun _ => 1) h_x_le_u
  have h_red : norm_from_origin (w.multi_sieve_apply J (fun α ω => X ω α)) ≤ 3 * sc.T :=
    bound_J_X_norm ST h_remaining_16 hf hP hσ hs hs₀ hspec_applied hq hz (fun α ω => X ω α) h_x_le_u
  have h_o_nonneg : 0 ≤ 200 * (Fintype.card σ : ℝ) * ST.scale_params_2.e * sc.T := by
    rw [ST.e'']; positivity
  have ho : ∀ α, -(200 * (Fintype.card σ : ℝ) * ST.scale_params_2.e * sc.T) ≤
      inner_product_form (w.multi_sieve_apply J (fun α ω => X ω α)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (galois_orbit_finiteness_2 α)) := by
    intro α
    have h_local_analytic_frac : Loc (galois_orbit_finiteness_2 α) := (h_shifted_loc α).pair_relation_base (h_measurable_wrt_6 α)
    have hH : H (galois_orbit_finiteness_2 α) ≤ ST.scale_params_2.T := by
      have a1 := entropy_deterministic_map (h_shifted_loc α) (h_measurable_wrt_6 α)
      have a2 := (weak_diff_bound α).H
      rw [a2] at a1
      rw [ST.t_eq_two_sc_t.2.2.2.2]
      simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul] at a1
      rw [Real.log_mul (pos_power_term α).ne' (discriminant_pos α).ne'] at a1
      linarith [nonvanishing_log_representation α]
    have := w.valuation_of_sum_lower_bound ST.h_approx_field (fun α ω => X ω α) proper_analytic_action_4 (galois_orbit_finiteness_2 α) h_local_analytic_frac hH
    rw [multi_sieve_eq, ST.t_eq_two_sc_t.2.2.2.2] at this
    linarith
  obtain ⟨hr0, hr⟩ := (measure_equivalence_and_vanishing ST s₀).2 G hG
  have hI : isometry_on_units w.A := fun ℓ x x' hx hx' => pl_preserves_distance w.exact ℓ hx hx'
  have hXe : ∀ α, (fun ω => X ω α) = fun ω => X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) :=
    fun α => funext fun ω => hX ω α
  have indep_poly_degree : ∀ α, Indep (galois_orbit_finiteness_2 α) (fun ω => X'' ω α) := fun α =>
    (h_coeff_bound_8 α).mono (intro_hypothesis_4 α) (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_self _)
  have hXY : ∀ α, uniform_random_variable (shifted_pair (fun ω => X ω α) (Y' α)) := fun α => by rw [hXe α]; exact indep_pair_2 α
  have h_elliptic_relation : ∀ α, measurable_wrt (shifted_pair (fun ω => X ω α) (Y' α)) (shifted_pair (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := by
    intro α ω ω' h
    simp only [shifted_pair, Prod.mk.injEq] at h ⊢
    refine ⟨by rw [hX, hX, h.1, h.2], measurable_wrt_3 α ω ω' ?_⟩
    simp only [shifted_pair, Prod.mk.injEq]
    exact ⟨by rw [h.1, h.2], h.2⟩
  have h_y2_eq_x2_cubic : ∀ α, measurable_wrt (shifted_pair (fun ω => X'' ω α) (fun ω => Y₀ ω α)) (shifted_pair (fun ω => X ω α) (Y' α)) := by
    intro α ω ω' h
    simp only [shifted_pair, Prod.mk.injEq] at h ⊢
    have hy₀ : Y₀ ω α = Y₀ ω' α := cf_cg_cond α ω ω' (by
      simp only [shifted_pair, Prod.mk.injEq]
      exact ⟨by rw [← hX, ← hX, h.1], h.2⟩)
    refine ⟨?_, hy₀⟩
    calc X'' ω α = X ω α + ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) := by rw [hX]; ring
      _ = X ω' α + ((P * (Y₀ ω' α).val : ℕ) : ZMod (q α)) := by rw [h.1, hy₀]
      _ = X'' ω' α := by rw [hX]; ring
  have h_proper_analytic_38 : ∀ α, measurable_wrt (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo α) (fun ω => X ω α) := fun α ω ω' h => by
    simp only [bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo] at h ⊢
    simp only [h]
  have key := probabilistic_lower_bound hI P (fun α ω => X'' ω α) (fun α ω => Y₀ ω α) (fun α ω => X ω α) Y'
    (fun α ω => Rx ω α) galois_orbit_finiteness_2 bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo G hU h_measurable_wrt_6 indep_poly_degree hXY h_elliptic_relation h_y2_eq_x2_cubic h_proper_analytic_38 hφ hy0 hy h_o_nonneg ho hr0 hr
    (fun α => (s α).toNNReal) (fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α))
  have bilinear_sum_eq : matrix_patch w.A.toadmissible_structure_entropy_decomposition_determinant (fun α => shifted_pair (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo α) (fun ω => Rx ω α)) (fun α => (s α).toNNReal) =
      span_of_finset_pairwise Finset.univ fun α => (s α).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
        (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α)) := by
    unfold matrix_patch
    congr 1; funext α; congr 1
    exact W_eq_of_mutual_equiv (fun ω ω' h => by simp only [shifted_pair, bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; tauto)
      (fun ω ω' h => by simp only [shifted_pair, bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; tauto)
  rw [bilinear_sum_eq] at key
  have hK : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (2 * entropy_growth_bound (30 * (sc.T ^ 40)⁻¹) (2 * sc.T)) := by
    have : 0 ≤ entropy_growth_bound (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
    positivity
  have hmul := mul_le_mul_of_nonneg_right h_red hK
  linarith

end additive_combinatorics_sieve
