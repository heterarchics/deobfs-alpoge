module

public import Proofs.sieve_entropy_bound
public import Proofs.orthogonal_update_property
public import Proofs.large_sieve_inequality_3
public import Proofs.additive_combinatorics_sieve_6
public import Proofs.finite_sum_convex_fubini
public import Proofs.pl_preserves_distance
public import Proofs.additive_sieve_properties
public import Proofs.fiber_cardinality_sieve
public import Proofs.coboundary_entropy
public import Proofs.pairwise_independence_sum
public import Proofs.integral_element_isometry
public import Proofs.weighted_sum_bounds
public import Proofs.continuous_lub_embedding_2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

private theorem private_property_A (w : main_construction_data_additive_combinatorics_sieve) : isometry_on_units w.A :=
  fun ℓ _ _ hx hx' => pl_preserves_distance w.exact ℓ hx hx'

private def pi_prod_distrib {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

private def decompose_zmod_fin {σ : Type} {q v : σ → ℕ} (Ω : σ → ℕ) (P : ℕ) (α : σ)
    (p : (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) : ZMod P × ℕ × Fin (v α) :=
  (((p.1 α).val : ZMod P), (p.1 α).val / Ω α, p.2 α)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q v : σ → ℕ} [∀ α, NeZero (q α)]

private theorem family_satisfies_property (Ω : σ → ℕ) (P : ℕ) {E : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))}
    (hE : uniform_random_variable E) : mutually_independent fun α ω => decompose_zmod_fin Ω P α (E ω) := by
  have h1 : uniform_random_variable fun ω α => ((E ω).1 α, (E ω).2 α) := independent_family_measure.indep_equiv_map hE (pi_prod_distrib _ _)
  have h2 : mutually_independent fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((indep_pi_iff (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact injective_map_composition h2 fun α (p : ZMod (q α) × Fin (v α)) => (((p.1).val : ZMod P), p.1.val / Ω α, p.2)

private theorem decompose_measurable (A : matroid_structure_entropy_decomposition_determinant_3) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0) :
    eqv_and_measurable_structure (fun E : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, Fin (v α)) =>
      matrix_patch A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => decompose_zmod_fin Ω P α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => decompose_zmod_fin Ω P α (E ω) := fun α => hE.1.comp (decompose_zmod_fin Ω P α)
    unfold matrix_patch
    rw [smul_finite_sum]
    congr 1
    funext α
    rw [smul_comm g (s α), W_equivariance g (hL α)]
    rfl
  · exact zero_implies_vanishing_under_hypothesis A.prod (loc_construction_vanishes (fun α => hE.1.comp (decompose_zmod_fin Ω P α)) s)

private theorem decompose_satisfies_bound (A : matroid_structure_entropy_decomposition_determinant_3) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0)
    {E : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))} (hE : uniform_random_variable E) :
    field_surj_onto A (matrix_patch A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => decompose_zmod_fin Ω P α (E ω)) s) :=
  weighted_sum_pair_decomposition.weighted_sum_property_preservation _ (family_satisfies_property Ω P hE) s

private theorem fubini_univ_swap (w : main_construction_data_additive_combinatorics_sieve) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : σ × ι → Type}
    {Z : ∀ k, product_finite_type → Γ k} (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (u : σ × ι → w.A.M.F) (hu : ∀ k, (u k).step_mean = 0 ∧ stabilizer_of_coloring (Z k) (u k)) :
    span_of_finset_pairwise Finset.univ u = span_of_finset_pairwise Finset.univ fun i => span_of_finset_pairwise Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family one_point_weighted_sum_probabilistic_independence_bounds (x := u) fun k => ⟨zero_implies_vanishing_under_hypothesis w.A.prod (hu k).1, (hu k).2⟩
  exact finite_sum_fubini hK u hmem

theorem implies_opaque_prop (h : uniform_nonempty_property) : main_approximation_property_field_galois_approximation := by
  obtain ⟨c₀, h_intro_4⟩ := main_existence_theorem_additive_combinatorics_sieve_2 h (rel_update h)
  refine ⟨max c₀ 12, ?_⟩
  intro w sc g sieve_card_bound σ _ _ threshold_x S h_finite_4 hi h_remaining_16 q _ z hq hqz hypothesis_z J R D ε h_final_bound_6 hR1 h_smul_collinear h_remaining_21 hε0 epsilon_minus_one_mem Ω witt_map_in_graded_ideal hypothesis_var h_aeval_zero_3
    Ps p_condition s minkowski_construction hs b_mem_m h_sqrt_nonneg_10 N h_meet_step h_norm_not_dvd v _ h_val_bound_4 X Rx hU ν hνs h_pos_pow
  have hc0 : c₀ ≤ max c₀ 12 := le_max_left _ _
  have h_cost_bound_2 : 12 ≤ max c₀ 12 := le_max_right _ _
  have h_sc_lower_bound : 100 ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : 1 ≤ sc.T := by linarith
  have h_weight_bound_12 : 1 ≤ sc.T ^ max c₀ 12 := one_le_pow₀ analytic_approx
  have h_bound_122 : sc.T ^ max c₀ 12 ≤ g.β := sieve_card_bound.2.2.2.1
  have one_le_exp_beta : 1 ≤ g.β := le_trans h_weight_bound_12 h_bound_122
  have h_product_ge_one : 1 ≤ g.β * sc.T := by nlinarith
  have hN1 : (1 : ℝ) ≤ N := le_trans h_weight_bound_12 h_meet_step
  have n_ge_one : 1 ≤ N := by exact_mod_cast hN1
  have h_lemma_eq : main_hypothesis_bundle_main_sieve_estimate c₀ sc g := main_hypothesis_bundle_main_sieve_estimate.mono hc0 sieve_card_bound
  have h_pow_pos_2 : sc.T ^ c₀ ≤ sc.T ^ max c₀ 12 := pow_le_pow_right₀ analytic_approx hc0
  have h_pow_le_max_pow : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ h_product_ge_one hc0
  have zero_character_bounded_denominator : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left h_pow_le_max_pow hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by positivity)
      exact le_trans h0 (Nat.cast_nonneg _)
  have sc_pow_le_omega : ∀ α, sc.T ^ c₀ ≤ Ω α := fun α => le_trans h_pow_pos_2 (hypothesis_var α)
  have omega_times_t_pow_le : ∀ α, (Ω α : ℝ) * sc.T ^ c₀ ≤ q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left h_pow_pos_2 (Nat.cast_nonneg _)) (h_aeval_zero_3 α)
  have one_le_nrsct : 1 ≤ (N : ℝ) * R * sc.T := by
    have h1 : 1 ≤ (N : ℝ) * R := one_le_mul_of_one_le_of_one_le hN1 hR1
    exact one_le_mul_of_one_le_of_one_le h1 analytic_approx
  have h_beta_in_g : Real.exp 1 ≤ g.β * sc.G := by
    have hG : 100 ≤ sc.G := le_trans h_sc_lower_bound sc.t_upper_bound
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith
  have complexification_tensor_lift : 1 ≤ Real.log (g.β * sc.G) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) h_beta_in_g)]
    exact h_beta_in_g
  have h_lower_bound_20 : 1 ≤ (N : ℝ) * R * sc.T * Real.log (g.β * sc.G) := one_le_mul_of_one_le_of_one_le one_le_nrsct complexification_tensor_lift
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have hD : 0 ≤ D := multi_sieve_quality.s_nonneg w h_final_bound_6
    refine ⟨0, ?_, ?_, ?_⟩
    · exact (IsRat.zero_2 w.f_prime_additive).mono (pow_nonneg (by linarith) _)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _))
    · have h0 : w.multi_sieve_apply (fun k : σ × Fin N => J k.1) X = 0 := by
        unfold main_construction_data_additive_combinatorics_sieve.multi_sieve_apply
        rw [Finset.univ_eq_empty, finite_sum_empty_eq_zero]
      rw [h0, dist_self]
      positivity
    · have h0 : w.d.corrected_integral_def ν 0 = 0 := by
        unfold entropy_structure.corrected_integral_def
        rw [entropy_structure.diameter_of_zero_is_zero, Finset.sum_eq_zero fun ℓ _ => by rw [theory_with_continuous_lub.prime_pl_coeff_zero, mul_zero], sub_zero]
      rw [h0]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, sub_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _)
  set k : ℝ := (Fintype.card σ : ℝ) with hk
  have from_membership : 1 ≤ k := by
    rw [hk]
    exact_mod_cast Fintype.card_pos
  have norm_nonneg_z : 0 ≤ z := by
    obtain ⟨α⟩ := hσ
    have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact le_trans (Real.log_nonneg integral_valued_implies_bounded_denominator) (hqz α)
  have iterate_g_le_mono : sc.T ^ 9 ≤ N := le_trans (pow_le_pow_right₀ analytic_approx (by omega)) h_meet_step
  set sM : Nat.Primes → ℝ := fun P => min (minkowski_construction P) (g.β * sc.T) with sm_def
  have sm_nonneg : ∀ P, 0 ≤ sM P := fun P => le_min (h_sqrt_nonneg_10 P) (by positivity)
  have h_sm_le_beta_sct : ∀ P, sM P ≤ g.β * sc.T := fun P => min_le_right _ _
  have h_s_le_sm : ∀ α P, s α P ≤ sM P := by
    intro α P
    refine le_min (b_mem_m α P) ?_
    rcases hs α P with h0 | h0
    · rw [h0]; positivity
    · exact h0.2
  let param_index_for_constant : (product_finite_type → ∀ α, ZMod (q α)) → w.A.M.F := fun E => w.multi_sieve_apply J fun α ω => E ω α
  let tt : Nat.Primes → (product_finite_type → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) → w.A.M.F := fun P E =>
    matrix_patch w.A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => decompose_zmod_fin Ω (P : ℕ) α (E ω)) fun α => (s α P).toNNReal
  let γ : Nat.Primes → ℝ := fun P => ∑ α, ((S α).defect_term (hi α) (s α P) P - g.β / (2 * sc.T))
  let ϱ : Nat.Primes → ℝ := fun P => 10 * sM P * Real.sqrt (k * z)
  have v_le_bound_expr : ∀ P : Nat.Primes, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (product_finite_type → Θ) → w.A.M.F),
      Eqv r ∧ (∀ G, uniform_random_variable G → (r G).step_mean = 0) ∧ (P ∈ Ps → ∀ (E : product_finite_type → ∀ α, ZMod (q α))
        (E' : product_finite_type → ∀ α, Fin (v α)) (G : product_finite_type → Θ), uniform_random_variable (shifted_pair (shifted_pair E E') G) →
        γ P ≤ (w.A.pl P).b (param_index_for_constant E) ((w.A.pl P).base_point (tt P (shifted_pair E E') ⊞₂ r G)) ∧
        norm_from_origin (tt P (shifted_pair E E') ⊞₂ r G) ≤ ϱ P ∧ norm_from_origin (r G) ≤ ϱ P) := by
    intro P
    by_cases hP : P ∈ Ps
    · obtain ⟨Θ, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, r, hr, hr0, hm⟩ := h_intro_4 w sc g h_lemma_eq σ threshold_x S h_finite_4 hi h_remaining_16 q z zero_character_bounded_denominator hqz hypothesis_z J Ω witt_map_in_graded_ideal
        sc_pow_le_omega omega_times_t_pow_le P (p_condition P hP) (fun α => s α P) (sM P) (fun α => hs α P) (fun α => h_s_le_sm α P) (sm_nonneg P)
        (h_sm_le_beta_sct P) v h_val_bound_4
      exact ⟨Θ, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · have hP2 : ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℝ) ≤ sc.T := by
        show ((2 : ℕ) : ℝ) ≤ sc.T
        norm_num
        linarith
      obtain ⟨Θ, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, r, hr, hr0, -⟩ := h_intro_4 w sc g h_lemma_eq σ threshold_x S h_finite_4 hi h_remaining_16 q z zero_character_bounded_denominator hqz hypothesis_z J Ω witt_map_in_graded_ideal
        sc_pow_le_omega omega_times_t_pow_le ⟨2, Nat.prime_two⟩ hP2 (fun α => s α P) (sM P) (fun α => hs α P) (fun α => h_s_le_sm α P)
        (sm_nonneg P) (h_sm_le_beta_sct P) v h_val_bound_4
      exact ⟨Θ, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, r, hr, hr0, fun h => absurd h hP⟩
  choose Θ residue_field_alg_inst iN r hr hr0 hm using v_le_bound_expr
  let _ : ∀ P, Fintype (Θ P) := residue_field_alg_inst
  have _ : ∀ P, Nonempty (Θ P) := iN
  let is_bounded_element_bounded_integer_matrix_constructions : Fin N → product_finite_type → ∀ α, ZMod (q α) := fun i ω α => X (α, i) ω
  let h_matrix_map : Fin N → product_finite_type → ∀ α, Fin (v α) := fun i ω α => Rx (α, i) ω
  let denominator_bound_bound_expression_positivity : (∀ k : σ × Fin N, ZMod (q k.1) × Fin (v k.1)) ≃ (Fin N → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) :=
    { toFun := fun f i => (fun α => (f (α, i)).1, fun α => (f (α, i)).2)
      invFun := fun f k => ((f k.2).1 k.1, (f k.2).2 k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUs : uniform_random_variable fun ω i => (is_bounded_element_bounded_integer_matrix_constructions i ω, h_matrix_map i ω) := independent_family_measure.indep_equiv_map hU denominator_bound_bound_expression_positivity
  have h_upper_bound_7 := (indep_pi_iff (E := fun k ω => (X k ω, Rx k ω))).mp hU
  have four_k_eq : ∀ k, uniform_random_variable (X k) := fun k => ((indep_pair_iff_probabilistic_independence_bounds_3 (E := X k) (E' := Rx k)).1 (h_upper_bound_7.1 k)).1
  have norm_sq_eq_3 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).base_point (span_of_finset_pairwise Finset.univ fun i => tt P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) := by
    intro P hP
    rw [h_pos_pow P hP]
    congr 1
    refine fubini_univ_swap w h_upper_bound_7.2 _ fun k => ⟨?_, ?_⟩
    · exact ((to_is_integral (A := w.A) ((h_upper_bound_7.1 k).1.comp
        fun p : ZMod (q k.1) × Fin (v k.1) => (((p.1).val : ZMod (P : ℕ)), p.1.val / Ω k.1, p.2))).smul _).F_map_mean_zero
    · refine (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ ((W_Z_satisfies_predicate ((h_upper_bound_7.1 k).1.comp
        fun p : ZMod (q k.1) × Fin (v k.1) => (((p.1).val : ZMod (P : ℕ)), p.1.val / Ω k.1, p.2))).mono ?_)
      intro ω ω' e
      simp only [Function.comp, Prod.mk.injEq] at e ⊢
      rw [e.1, e.2]
      exact ⟨rfl, rfl, rfl⟩
  have h_build_mf_eq : w.multi_sieve_apply (fun k : σ × Fin N => J k.1) X = span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i) := by
    refine fubini_univ_swap w h_upper_bound_7.2 _ fun k => ⟨(J k.1).mean (X k) (four_k_eq k), ?_⟩
    exact ((J k.1).fix (X k) (four_k_eq k)).mono fun ω ω' e => congrArg Prod.fst e
  have h_diag_eq_pow : Eqv param_index_for_constant := by
    intro g' E hE
    show g' • span_of_finset_pairwise Finset.univ _ = span_of_finset_pairwise Finset.univ _
    rw [smul_finite_sum]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) ((indep_pi_iff (E := fun α ω => E ω α)).mp hE |>.1 α)]
    rfl
  have h_ring_int_ne_zero : ∀ E, uniform_random_variable E → (param_index_for_constant E).step_mean = 0 := fun E hE =>
    w.sum_vanishes Finset.univ _ fun α _ => (J α).mean _ ((indep_pi_iff (E := fun α ω => E ω α)).mp hE |>.1 α)
  have hδ : (0 : ℝ) < 1 / (N * sc.T ^ 5) := by positivity
  have hδ1 : 1 / ((N : ℝ) * sc.T ^ 5) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ analytic_approx
    nlinarith
  obtain ⟨y, hy1, hy2, h_recursion_snd⟩ := per_vertex_budget w (private_property_A w) Θ Ps param_index_for_constant h_diag_eq_pow h_ring_int_ne_zero (R := R) (D := D) (ε' := ε * √k)
    (ζ := 2 * √sc.T * k) (δ := 1 / (N * sc.T ^ 5)) hR1 hδ hδ1 (fun E hE => h_final_bound_6 (fun α ω => E ω α) hE)
    (fun E hE => character_sum_bound w sc J (fun α ω => E ω α) hE) tt (fun P => decompose_measurable w.A Ω P _)
    (fun P E hE => decompose_satisfies_bound w.A Ω P _ hE) r hr hr0 γ ϱ (fun P hP E E' G hG => (hm P hP E E' G hG).1)
    (fun P hP E E' G hG => (hm P hP E E' G hG).2) n_ge_one is_bounded_element_bounded_integer_matrix_constructions h_matrix_map hUs ν hνs norm_sq_eq_3
  obtain ⟨m1, double_poly_map, implication_chain_3, galois_division_valuation⟩ := polynomial_growth_bounds_2 (N := N) (R := R) (T := sc.T) (β := g.β) (G := sc.G) (k := k)
    (ε := ε) (δ := 1 / (N * sc.T ^ 5)) hN1 hR1 h_sc_lower_bound h_beta_in_g from_membership hε0 rfl
  have one_le_dim_2 : ((N : ℝ) * R * sc.T) ^ 12 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ one_le_nrsct h_cost_bound_2
  have hpow2 : ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ 12 ≤
      ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ max c₀ 12 := pow_le_pow_right₀ h_lower_bound_20 h_cost_bound_2
  have h_nonneg_pow_2 : 0 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_nonneg (by linarith) _
  have hper : ∀ P ∈ Ps, (N : ℝ) * (Real.log P * ∑ α, ((S α).defect_term (hi α) (s α P) P - g.β / sc.T -
      100 * ε * minkowski_construction P * Real.sqrt z)) ≤ Real.log P * (N * (γ P - ε * √k * ϱ P) -
        (√N * (2 * √sc.T * k + ε * √k) + 16 * N ^ 2 * (1 / (N * sc.T ^ 5))) * ϱ P) := by
    intro P _
    have nonvanishing_log_representation : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hnum := analytic_inequality_main_field_galois_approximation (T := sc.T) (N := N) (k := k) (z := z) (ε := ε) (β := g.β)
      (ζ := 2 * √sc.T * k) (minkowski_construction := minkowski_construction P) (δ := 1 / (N * sc.T ^ 5)) h_sc_lower_bound from_membership threshold_x norm_nonneg_z hypothesis_z hε0 epsilon_minus_one_mem iterate_g_le_mono h_norm_not_dvd
      (by positivity) le_rfl (h_sqrt_nonneg_10 P) rfl
    have e1 : ∑ α, ((S α).defect_term (hi α) (s α P) P - g.β / sc.T - 100 * ε * minkowski_construction P * Real.sqrt z) =
        ∑ α, (S α).defect_term (hi α) (s α P) P - k * (g.β / sc.T) - k * (100 * ε * minkowski_construction P * Real.sqrt z) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have e2 : γ P = ∑ α, (S α).defect_term (hi α) (s α P) P - k * (g.β / (2 * sc.T)) := by
      simp only [γ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have eval_rename_sum_inr_eq_aeval_map : ϱ P = 10 * min (minkowski_construction P) (g.β * sc.T) * √(k * z) := rfl
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
    have opaque_X_property_from_group_data : (N : ℝ) * (∑ α, (S α).defect_term (hi α) (s α P) P - k * (g.β / sc.T) -
        k * (100 * ε * minkowski_construction P * Real.sqrt z)) ≤ N * (∑ α, (S α).defect_term (hi α) (s α P) P -
          k * (g.β / (2 * sc.T)) - ε * √k * (10 * min (minkowski_construction P) (g.β * sc.T) * √(k * z))) -
        (√N * (2 * √sc.T * k + ε * √k) + 16 * N ^ 2 * (1 / (N * sc.T ^ 5))) *
          (10 * min (minkowski_construction P) (g.β * sc.T) * √(k * z)) := by
      have bounded_rational_projection_from_linear_map : (N : ℝ) * k * g.β / (2 * sc.T) = N * (k * (g.β / (2 * sc.T))) := by ring
      have bounded_height_and_index_main_implication : (N : ℝ) * k * (g.β / sc.T + 100 * ε * minkowski_construction P * √z) =
          N * (k * (g.β / sc.T)) + N * (k * (100 * ε * minkowski_construction P * √z)) := by ring
      have nonzero_weight_existence_main_implication_chains_2 : (N : ℝ) * (ε * √k) * (10 * min (minkowski_construction P) (g.β * sc.T) * √(k * z)) =
          N * (ε * √k * (10 * min (minkowski_construction P) (g.β * sc.T) * √(k * z))) := by ring
      linarith
    calc (N : ℝ) * (Real.log P * (∑ α, (S α).defect_term (hi α) (s α P) P - k * (g.β / sc.T) -
          k * (100 * ε * minkowski_construction P * Real.sqrt z)))
        = Real.log P * ((N : ℝ) * (∑ α, (S α).defect_term (hi α) (s α P) P - k * (g.β / sc.T) -
          k * (100 * ε * minkowski_construction P * Real.sqrt z))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left opaque_X_property_from_group_data nonvanishing_log_representation
  have hsum := Finset.sum_le_sum hper
  rw [← Finset.mul_sum] at hsum
  refine ⟨y, hy1.mono (m1.trans one_le_dim_2) (by linarith), ?_, ?_⟩
  · rw [h_build_mf_eq]
    exact hy2.trans galois_division_valuation
  · linarith

end additive_combinatorics_sieve
