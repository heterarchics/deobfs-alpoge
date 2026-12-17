module
public import Proofs.galois_approximation_properties
public import Proofs.sieve_entropy_bounds
public import Proofs.galois_approximation_bounds
public import Proofs.parameter_restriction_separation
public import Proofs.fiber_cardinality_sieve
public import Proofs.approximation_bound_galois
public import Proofs.field_isometry_condition
public import Proofs.weighted_sum_independence
public import Proofs.field_sieve_approximation_3
public import Proofs.galois_approximation_lipschitz
public import Proofs.rat_integral_functional
public import Proofs.finite_sum_convex_fubini
public import Proofs.probabilistic_independence_bounds_4

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

namespace galois_family_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nonneg_set_nonempty (h : masking_structure L) : convex_cone_with_addition {x : h.W.M.F | is_nonpositive_on_special_set x} where
  zero := by
    have h0 : is_nonpositive_on_special_set (kernel_quotient_path_construction h.W (fun _ : product_finite_type => ())) := loc_implies_of_construction ⟨∅, fun _ _ _ => rfl⟩
    have := (h.toExt.norm_add_nonneg_smul).2.2 0 _ h0
    rwa [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] at this
  smul c x hx := (h.toExt.norm_add_nonneg_smul).2.2 c x hx
  box x hx y hy := (h.toExt.norm_add_nonneg_smul).2.1 x y hx hy

def pi_prod_distrib {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {theta_value : σ → Type}
  [∀ α, Fintype (theta_value α)]

def decompose_zmod_fin (w : main_construction_data_additive_combinatorics_sieve L) (approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (α : σ)
    (p : (∀ α, vec_mod_q w.D (q α)) × (∀ α, theta_value α)) : (𝓞 L ⧸ 𝔫) × (w.D → ℕ) × theta_value α :=
  (Ideal.Quotient.mk 𝔫 (lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (p.1 α)), quotient_by_omega (Ω α) (p.1 α), p.2 α)

theorem family_satisfies_property (w : main_construction_data_additive_combinatorics_sieve L) (approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ)
    {E : product_finite_type → (∀ α, vec_mod_q w.D (q α)) × (∀ α, theta_value α)} (hE : uniform_random_variable E) :
    mutually_independent fun α ω => decompose_zmod_fin w approximation_step_frobenius_approximation_convergence 𝔫 Ω α (E ω) := by
  have h1 : uniform_random_variable fun ω α => ((E ω).1 α, (E ω).2 α) := independent_family_measure.indep_equiv_map hE (pi_prod_distrib _ _)
  have h2 : mutually_independent fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((indep_pi_iff (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact injective_map_composition h2 fun α (p : vec_mod_q w.D (q α) × theta_value α) =>
    (Ideal.Quotient.mk 𝔫 (lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) p.1), quotient_by_omega (Ω α) p.1, p.2)

theorem decompose_measurable (w : main_construction_data_additive_combinatorics_sieve L) (approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (s : σ → ℝ≥0) :
    eqv_and_measurable_structure (fun E : product_finite_type → (∀ α, vec_mod_q w.D (q α)) × (∀ α, theta_value α) =>
      matrix_patch w.W (fun α ω => decompose_zmod_fin w approximation_step_frobenius_approximation_convergence 𝔫 Ω α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => decompose_zmod_fin w approximation_step_frobenius_approximation_convergence 𝔫 Ω α (E ω) := fun α => hE.1.comp (decompose_zmod_fin w approximation_step_frobenius_approximation_convergence 𝔫 Ω α)
    unfold matrix_patch
    rw [smul_finite_sum]
    congr 1
    funext α
    rw [smul_comm g (s α), W_equivariance g (hL α)]
    rfl
  · exact (nonneg_set_nonempty w.tomasking_structure).span_of_finset_pairwise fun α _ =>
      (nonneg_set_nonempty w.tomasking_structure).smul _ _ (loc_implies_of_construction (hE.1.comp (decompose_zmod_fin w approximation_step_frobenius_approximation_convergence 𝔫 Ω α)))

theorem decompose_satisfies_bound (w : main_construction_data_additive_combinatorics_sieve L) (approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (s : σ → ℝ≥0)
    {E : product_finite_type → (∀ α, vec_mod_q w.D (q α)) × (∀ α, theta_value α)} (hE : uniform_random_variable E) :
    field_surj_onto w.tomasking_structure (matrix_patch w.W (fun α ω => decompose_zmod_fin w approximation_step_frobenius_approximation_convergence 𝔫 Ω α (E ω)) s) :=
  weighted_sum_property_preservation _ (family_satisfies_property w approximation_step_frobenius_approximation_convergence 𝔫 Ω hE) s

theorem fubini_univ_swap (w : main_construction_data_additive_combinatorics_sieve L) {ι : Type} [Fintype ι] [DecidableEq ι]
    {Γ : σ × ι → Type} {Z : ∀ k, product_finite_type → Γ k} (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (u : σ × ι → w.W.M.F)
    (hu : ∀ k, is_nonpositive_on_special_set (u k) ∧ stabilizer_of_coloring (Z k) (u k)) :
    span_of_finset_pairwise Finset.univ u = span_of_finset_pairwise Finset.univ fun i => span_of_finset_pairwise Finset.univ fun α => u (α, i) := by
  haveI : w.W.IsDense := w.toExt.is_dense_field_ext
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family one_point_weighted_sum_probabilistic_independence_bounds (x := u) hu
  exact finite_sum_fubini hK u hmem

theorem algebraic_inequality_rearrangement {N k A β T supported_by_K_only ε minkowski_construction z δ ζ ϱ : ℝ}
    (hnum : N * k * β / (2 * T) + N * ((supported_by_K_only + 1) * (ε * √k) + δ) * ϱ +
      (√N * (ζ + ((supported_by_K_only + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * ϱ ≤ N * k * (β / T + 400 * supported_by_K_only * ε * minkowski_construction * √z)) :
    N * (A - k * (β / T) - k * (400 * supported_by_K_only * ε * minkowski_construction * √z)) ≤
      N * (A - k * (β / (2 * T)) - ((supported_by_K_only + 1) * (ε * √k) + δ) * ϱ) -
        (√N * (ζ + ((supported_by_K_only + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * ϱ := by
  linear_combination hnum

end galois_family_construction

theorem implies_opaque_prop (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : uniform_nonempty_property L) :
    main_approximation_property_field_galois_approximation L := by
  obtain ⟨c₀, h_intro_4⟩ := main_existence_theorem_additive_combinatorics_sieve_2 L hH (rel_update hH)
  refine ⟨max c₀ 12, ?_⟩
  intro w sc g sieve_card_bound approximation_step_frobenius_approximation_convergence σ _ _ threshold_x S h_finite_4 hi h_remaining_16 q _ z hq hqz hypothesis_z J R D ε h_final_bound_6 hR1 h_smul_collinear h_remaining_21 hε0 epsilon_minus_one_mem Ω witt_map_in_graded_ideal
    h_aeval_zero_3 Ps p_condition π 𝔫 hπ s minkowski_construction hs b_mem_m h_sqrt_nonneg_10 N h_meet_step h_norm_not_dvd theta_value _ _ _ last_arg X Rx hU ν hνs h_pos_pow
  have hc0 : c₀ ≤ max c₀ 12 := le_max_left _ _
  have h_cost_bound_2 : 12 ≤ max c₀ 12 := le_max_right _ _
  have h_sc_lower_bound : 100 ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : 1 ≤ sc.T := by linarith
  have valuation_subring_integral : 0 ≤ sc.T := by linarith
  have h_weight_bound_12 : 1 ≤ sc.T ^ max c₀ 12 := one_le_pow₀ analytic_approx
  have h_bound_122 : sc.T ^ max c₀ 12 ≤ g.β := sieve_card_bound.1.2.2.2.1
  have one_le_exp_beta : 1 ≤ g.β := le_trans h_weight_bound_12 h_bound_122
  have h_product_ge_one : 1 ≤ g.β * sc.T := by nlinarith
  have hN1 : (1 : ℝ) ≤ N := le_trans h_weight_bound_12 h_meet_step
  have n_ge_one : 1 ≤ N := by exact_mod_cast hN1
  have h_lemma_eq : w.full_approximation_property_field_sieve_construction c₀ sc g := main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.mono w hc0 sieve_card_bound
  have h_supported_by_k_2 : 1 ≤ w.supported_by_K_only := by linarith [w.entropy_admissible.hundred]
  have c_lt_length : w.supported_by_K_only ≤ sc.T := le_trans (le_self_pow₀ h_supported_by_k_2 (by norm_num)) sieve_card_bound.2.2.2
  have h_pow_pos_2 : sc.T ^ c₀ ≤ sc.T ^ max c₀ 12 := pow_le_pow_right₀ analytic_approx hc0
  have h_pow_le_max_pow : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ h_product_ge_one hc0
  have zero_character_bounded_denominator : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left h_pow_le_max_pow hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      exact le_trans h0 (Nat.cast_nonneg _)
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
    · exact (Ext.IsRat.zero_2).mono (pow_nonneg (by linarith) _)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _))
    · have h0 : w.multi_sieve_apply (fun k : σ × Fin N => J k.1) X = 0 := by
        unfold main_construction_data_additive_combinatorics_sieve.multi_sieve_apply
        rw [Finset.univ_eq_empty, finite_sum_empty_eq_zero]
      rw [h0, dist_self]
      have h4 : 0 ≤ 4 * w.supported_by_K_only * (ε + 1 / sc.T) := by
        have : 0 ≤ 1 / sc.T := by positivity
        have : 0 ≤ ε + 1 / sc.T := by linarith
        positivity
      exact mul_nonneg h4 (Real.sqrt_nonneg _)
    · rw [w_function_at_zero w.tomasking_structure ν]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, sub_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _)
  set k : ℝ := (Fintype.card σ : ℝ) with hk
  have from_membership : 1 ≤ k := by
    rw [hk]
    exact_mod_cast Fintype.card_pos
  have norm_nonneg_z : 0 ≤ z := by
    obtain ⟨α⟩ := hσ
    have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg integral_valued_implies_bounded_denominator)) (hqz α)
  have iterate_g_le_mono : sc.T ^ 9 ≤ N := le_trans (pow_le_pow_right₀ analytic_approx (by omega)) h_meet_step
  set sM : place_type_measure_minkowski_constructions L → ℝ := fun p => min (minkowski_construction p) (g.β * sc.T) with sm_def
  have sm_nonneg : ∀ p, 0 ≤ sM p := fun p => le_min (h_sqrt_nonneg_10 p) (by linarith)
  have h_sm_le_beta_sct : ∀ p, sM p ≤ g.β * sc.T := fun p => min_le_right _ _
  have h_s_le_sm : ∀ α p, s α p ≤ sM p := by
    intro α p
    refine le_min (b_mem_m α p) ?_
    rcases hs α p with h0 | h0
    · rw [h0]; linarith
    · exact h0.2
  let param_index_for_constant : (product_finite_type → ∀ α, vec_mod_q w.D (q α)) → w.W.M.F := fun E => w.multi_sieve_apply J fun α ω => E ω α
  let tt : place_type_measure_minkowski_constructions L → (product_finite_type → (∀ α, vec_mod_q w.D (q α)) × (∀ α, theta_value α)) → w.W.M.F := fun p E =>
    matrix_patch w.W (fun α ω => galois_family_construction.decompose_zmod_fin w approximation_step_frobenius_approximation_convergence (𝔫 p) Ω α (E ω)) fun α => (s α p).toNNReal
  let γ : place_type_measure_minkowski_constructions L → ℝ := fun p => ∑ α, ((S α).defect_term (hi α) (s α p) (p.1.P : ℕ) - g.β / (2 * sc.T))
  let ϱ : place_type_measure_minkowski_constructions L → ℝ := fun p => 10 * sM p * Real.sqrt (k * z)
  have v_le_bound_expr : ∀ p : place_type_measure_minkowski_constructions L, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (product_finite_type → Θ) → w.W.M.F),
      Eqv r ∧ (∀ G, uniform_random_variable G → is_nonpositive_on_special_set (r G)) ∧ (p ∈ Ps → ∀ (E : product_finite_type → ∀ α, vec_mod_q w.D (q α))
        (E' : product_finite_type → ∀ α, theta_value α) (G : product_finite_type → Θ), uniform_random_variable (shifted_pair (shifted_pair E E') G) →
        γ p ≤ (w.pair_equiv_fin_mul p).b (param_index_for_constant E) ((w.pair_equiv_fin_mul p).base_point (tt p (shifted_pair E E') ⊞₂ r G)) ∧
        norm_from_origin (tt p (shifted_pair E E') ⊞₂ r G) ≤ ϱ p ∧ norm_from_origin (r G) ≤ ϱ p) := by
    intro p
    by_cases hp : p ∈ Ps
    · obtain ⟨hι, pi_ne_zero_2, norm_le_one_2, h_infimum, eval_le, h_ideal_le_span, hnorm⟩ := hπ p hp
      have hA1 : (1 : ℝ) ≤ (Ideal.absNorm (𝔫 p) : ℝ) := by
        have kernel_nonzero_2 : Ideal.absNorm (𝔫 p) ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr kernel_nonzero_2
      have hrp : (1 : ℝ) ≤ (Ideal.absNorm (𝔫 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) :=
        Real.one_le_rpow hA1 (by positivity)
      have norm_zero_2 : ∀ α, sc.T ^ c₀ * (Ideal.absNorm (𝔫 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α :=
        fun α => le_trans (mul_le_mul_of_nonneg_right h_pow_pos_2 (by positivity)) (hnorm α)
      have sc_pow_le_omega : ∀ α, sc.T ^ c₀ ≤ Ω α := fun α =>
        le_trans (le_mul_of_one_le_right (pow_nonneg valuation_subring_integral _) hrp) (norm_zero_2 α)
      obtain ⟨Θ, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, r, hr, hr0, hm⟩ := h_intro_4 w sc g h_lemma_eq approximation_step_frobenius_approximation_convergence σ threshold_x S h_finite_4 hi h_remaining_16 q z zero_character_bounded_denominator hqz hypothesis_z J Ω
        witt_map_in_graded_ideal sc_pow_le_omega omega_times_t_pow_le p (p_condition p hp) (π p) hι pi_ne_zero_2 norm_le_one_2 h_infimum (𝔫 p) eval_le h_ideal_le_span norm_zero_2 (fun α => s α p) (sM p)
        (fun α => hs α p) (fun α => h_s_le_sm α p) (sm_nonneg p) (h_sm_le_beta_sct p) theta_value last_arg
      exact ⟨Θ, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · exact ⟨PUnit, inferInstance, inferInstance, fun _ => 0, fun g' _ _ => smul_zero_eq_zero_indexed_family_kernel_3 g',
        fun _ _ => (galois_family_construction.nonneg_set_nonempty w.tomasking_structure).zero, fun h => absurd h hp⟩
  choose Θ residue_field_alg_inst iN r hr hr0 hm using v_le_bound_expr
  let _ : ∀ p, Fintype (Θ p) := residue_field_alg_inst
  have _ : ∀ p, Nonempty (Θ p) := iN
  let is_bounded_element_bounded_integer_matrix_constructions : Fin N → product_finite_type → ∀ α, vec_mod_q w.D (q α) := fun i ω α => X (α, i) ω
  let h_matrix_map : Fin N → product_finite_type → ∀ α, theta_value α := fun i ω α => Rx (α, i) ω
  let denominator_bound_bound_expression_positivity : (∀ k : σ × Fin N, vec_mod_q w.D (q k.1) × theta_value k.1) ≃
      (Fin N → (∀ α, vec_mod_q w.D (q α)) × (∀ α, theta_value α)) :=
    { toFun := fun f i => (fun α => (f (α, i)).1, fun α => (f (α, i)).2)
      invFun := fun f k => ((f k.2).1 k.1, (f k.2).2 k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUs : uniform_random_variable fun ω i => (is_bounded_element_bounded_integer_matrix_constructions i ω, h_matrix_map i ω) := independent_family_measure.indep_equiv_map hU denominator_bound_bound_expression_positivity
  have h_upper_bound_7 := (indep_pi_iff (E := fun k ω => (X k ω, Rx k ω))).mp hU
  have four_k_eq : ∀ k, uniform_random_variable (X k) := fun k => ((indep_pair_iff_probabilistic_independence_bounds_3 (E := X k) (E' := Rx k)).1 (h_upper_bound_7.1 k)).1
  have norm_sq_eq_3 : ∀ p ∈ Ps, ν.n p = (w.pair_equiv_fin_mul p).base_point (span_of_finset_pairwise Finset.univ fun i => tt p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) := by
    intro p hp
    rw [h_pos_pow p hp]
    congr 1
    refine galois_family_construction.fubini_univ_swap w h_upper_bound_7.2 _ fun k => ⟨?_, ?_⟩
    · exact (galois_family_construction.nonneg_set_nonempty w.tomasking_structure).smul _ _ (loc_implies_of_construction ((h_upper_bound_7.1 k).1.comp
        fun pr : vec_mod_q w.D (q k.1) × theta_value k.1 =>
          (Ideal.Quotient.mk (𝔫 p) (lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) pr.1), quotient_by_omega (Ω k.1) pr.1, pr.2)))
    · refine (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ ((W_Z_satisfies_predicate ((h_upper_bound_7.1 k).1.comp
        fun pr : vec_mod_q w.D (q k.1) × theta_value k.1 =>
          (Ideal.Quotient.mk (𝔫 p) (lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) pr.1), quotient_by_omega (Ω k.1) pr.1, pr.2))).mono ?_)
      intro ω ω' e
      simp only [Function.comp, Prod.mk.injEq] at e ⊢
      rw [e.1, e.2]
      exact ⟨rfl, rfl, rfl⟩
  have h_build_mf_eq : w.multi_sieve_apply (fun k : σ × Fin N => J k.1) X = span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i) := by
    refine galois_family_construction.fubini_univ_swap w h_upper_bound_7.2 _ fun k => ⟨(J k.1).apply_satisfies (X k) (four_k_eq k), ?_⟩
    exact ((J k.1).fix (X k) (four_k_eq k)).mono fun ω ω' e => congrArg Prod.fst e
  have h_diag_eq_pow : Eqv param_index_for_constant := by
    intro g' E hE
    show g' • span_of_finset_pairwise Finset.univ _ = span_of_finset_pairwise Finset.univ _
    rw [smul_finite_sum]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) ((indep_pi_iff (E := fun α ω => E ω α)).mp hE |>.1 α)]
    rfl
  have h_ring_int_ne_zero : ∀ E, uniform_random_variable E → is_nonpositive_on_special_set (param_index_for_constant E) := fun E hE =>
    (galois_family_construction.nonneg_set_nonempty w.tomasking_structure).span_of_finset_pairwise fun α _ =>
      (J α).apply_satisfies _ ((indep_pi_iff (E := fun α ω => E ω α)).mp hE |>.1 α)
  have hδ : (0 : ℝ) < 1 / (N * sc.T ^ 5) := by
    have : (0 : ℝ) < N * sc.T ^ 5 := mul_pos (by linarith) (pow_pos (by linarith) _)
    positivity
  have hδ1 : 1 / ((N : ℝ) * sc.T ^ 5) ≤ 1 := by
    rw [div_le_one (mul_pos (by linarith) (pow_pos (by linarith) _))]
    have : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ analytic_approx
    nlinarith
  have zeta_nonneg : 0 ≤ 2 * √sc.T * k := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
  obtain ⟨y, hy1, hy2, h_recursion_snd⟩ := per_vertex_budget w (field_isometry_holds w.tomasking_structure) Θ Ps param_index_for_constant h_diag_eq_pow h_ring_int_ne_zero (R := R) (D := D)
    (ε' := ε * √k) (ζ := 2 * √sc.T * k) (δ := 1 / (N * sc.T ^ 5)) hR1 hδ hδ1
    (fun E hE => h_final_bound_6 (fun α ω => E ω α) hE) (fun E hE => character_sum_bound w sc approximation_step_frobenius_approximation_convergence J (fun α ω => E ω α) hE) tt
    (fun p => galois_family_construction.decompose_measurable w approximation_step_frobenius_approximation_convergence (𝔫 p) Ω _) (fun p E hE => galois_family_construction.decompose_satisfies_bound w approximation_step_frobenius_approximation_convergence (𝔫 p) Ω _ hE)
    r hr hr0 γ ϱ (fun p hp E E' G hG => (hm p hp E E' G hG).1) (fun p hp E E' G hG => (hm p hp E E' G hG).2)
    n_ge_one is_bounded_element_bounded_integer_matrix_constructions h_matrix_map hUs ν hνs norm_sq_eq_3
  obtain ⟨m1, double_poly_map, implication_chain_3, galois_division_valuation⟩ := polynomial_growth_bounds_2 (N := N) (R := R) (T := sc.T) (β := g.β) (G := sc.G) (k := k)
    (ε := ε) (δ := 1 / (N * sc.T ^ 5)) (supported_by_K_only := w.supported_by_K_only) hN1 hR1 h_sc_lower_bound h_supported_by_k_2 c_lt_length h_beta_in_g from_membership hε0 rfl
  have one_le_dim_2 : ((N : ℝ) * R * sc.T) ^ 12 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ one_le_nrsct h_cost_bound_2
  have hpow2 : ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ 12 ≤
      ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ max c₀ 12 := pow_le_pow_right₀ h_lower_bound_20 h_cost_bound_2
  have hper : ∀ p ∈ Ps, w.normalized_log_norm_field_ext_galois_submodule p * ((N : ℝ) * ∑ α, ((S α).defect_term (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
      400 * w.supported_by_K_only * ε * minkowski_construction p * Real.sqrt z)) ≤ w.normalized_log_norm_field_ext_galois_submodule p * (N * (γ p - ((w.supported_by_K_only + 1) * (ε * √k) +
        1 / (N * sc.T ^ 5)) * ϱ p) - (√N * (2 * √sc.T * k + ((w.supported_by_K_only + 1) * (ε * √k) + 1 / (N * sc.T ^ 5))) +
          32 * N ^ 2 * (1 / (N * sc.T ^ 5))) * ϱ p) := by
    intro p _
    have hwt : 0 ≤ w.normalized_log_norm_field_ext_galois_submodule p :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
    have hnum := analytic_inequality_main_field_galois_approximation (T := sc.T) (N := N) (k := k) (z := z) (ε := ε) (β := g.β)
      (ζ := 2 * √sc.T * k) (minkowski_construction := minkowski_construction p) (δ := 1 / (N * sc.T ^ 5)) (supported_by_K_only := w.supported_by_K_only) h_sc_lower_bound h_supported_by_k_2 c_lt_length from_membership threshold_x
      norm_nonneg_z hypothesis_z hε0 epsilon_minus_one_mem iterate_g_le_mono h_norm_not_dvd zeta_nonneg le_rfl (h_sqrt_nonneg_10 p) rfl
    have e1 : ∑ α, ((S α).defect_term (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T - 400 * w.supported_by_K_only * ε * minkowski_construction p * Real.sqrt z) =
        ∑ α, (S α).defect_term (hi α) (s α p) (p.1.P : ℕ) - k * (g.β / sc.T) -
          k * (400 * w.supported_by_K_only * ε * minkowski_construction p * Real.sqrt z) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have e2 : γ p = ∑ α, (S α).defect_term (hi α) (s α p) (p.1.P : ℕ) - k * (g.β / (2 * sc.T)) := by
      simp only [γ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have eval_rename_sum_inr_eq_aeval_map : ϱ p = 10 * min (minkowski_construction p) (g.β * sc.T) * √(k * z) := rfl
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
    exact mul_le_mul_of_nonneg_left (galois_family_construction.algebraic_inequality_rearrangement hnum) hwt
  have hsum := Finset.sum_le_sum hper
  refine ⟨y, hy1.mono (m1.trans one_le_dim_2) (by linarith), ?_, ?_⟩
  · rw [h_build_mf_eq]
    exact hy2.trans galois_division_valuation
  · have h_weight : (N : ℝ) * (D - ∑ p ∈ Ps, w.normalized_log_norm_field_ext_galois_submodule p * ∑ α, ((S α).defect_term (hi α) (s α p) (p.1.P : ℕ) -
        g.β / sc.T - 400 * w.supported_by_K_only * ε * minkowski_construction p * Real.sqrt z)) = N * D - ∑ p ∈ Ps, w.normalized_log_norm_field_ext_galois_submodule p *
          ((N : ℝ) * ∑ α, ((S α).defect_term (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
            400 * w.supported_by_K_only * ε * minkowski_construction p * Real.sqrt z)) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [h_weight]
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
