module

public import Proofs.cone_error_bound_2
public import Proofs.energy_decomposition_bound
public import Proofs.entropy_triple_independence
public import Proofs.entropy_independent_family
public import Proofs.row_update_equidistribution
public import Proofs.independence_factorization
public import Proofs.integral_inequality

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D)
  {n : ℕ} {T homogeneous_approximation lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))


private theorem polynomial_inequality_bound_additive_combinatorics_sieve_5 {k homogeneous_approximation T φ schmidt_subspace_conditions height_cardinality_instances nu power_equivalence_condition lo : ℝ} (hk : 3 ≤ k) (b_le_approximation : 0 ≤ homogeneous_approximation) (hT : 1 ≤ T) (hφ : 0 ≤ φ)
    (h_analytic_3 : schmidt_subspace_conditions ≤ 4 * homogeneous_approximation * T * φ) (abs_norm_ne_zero : 0 ≤ height_cardinality_instances) (h_sc_reaches : height_cardinality_instances ≤ homogeneous_approximation * T) (h_v_nonneg : 0 ≤ nu)
    (norm_sq_eq_3 : nu ≤ 2 * homogeneous_approximation * T) (h_lo_nonneg_2 : 0 ≤ lo) (hlo : lo ≤ homogeneous_approximation) (h_alg_indep_apply : 0 ≤ power_equivalence_condition) (hH : power_equivalence_condition ≤ T ^ 2) :
    (k * schmidt_subspace_conditions) * (k * (2 * height_cardinality_instances)) + ((k + 1) * schmidt_subspace_conditions) * ((k + 1) * (2 * (height_cardinality_instances + nu))) + lo ^ 2 * power_equivalence_condition + 20 * homogeneous_approximation ^ 2 * T ≤
      10 ^ 4 * homogeneous_approximation ^ 2 * T ^ 4 * (1 + k ^ 2 * φ) := by
  have transition_matrix_existence : 0 ≤ k := by linarith
  have valuation_subring_integral : 0 ≤ T := by linarith
  have iterated_tower_bounds_2 : T ≤ T ^ 2 := by nlinarith
  have h_t24_ge_14 : T ^ 2 ≤ T ^ 4 := by nlinarith
  have e1 : (k * schmidt_subspace_conditions) * (k * (2 * height_cardinality_instances)) ≤ (k * (4 * homogeneous_approximation * T * φ)) * (k * (2 * (homogeneous_approximation * T))) := by gcongr
  have e2 : ((k + 1) * schmidt_subspace_conditions) * ((k + 1) * (2 * (height_cardinality_instances + nu))) ≤
      ((k + 1) * (4 * homogeneous_approximation * T * φ)) * ((k + 1) * (2 * (homogeneous_approximation * T + 2 * homogeneous_approximation * T))) := by gcongr
  have eval_rename_sum_inr_eq_aeval_map : lo ^ 2 * power_equivalence_condition ≤ homogeneous_approximation ^ 2 * T ^ 2 := by gcongr
  have from_membership : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
  have hB : 0 ≤ homogeneous_approximation ^ 2 * T ^ 2 * φ := by positivity
  have bounded_rational_projection_from_linear_map : ((k + 1) * (4 * homogeneous_approximation * T * φ)) * ((k + 1) * (2 * (homogeneous_approximation * T + 2 * homogeneous_approximation * T))) =
      24 * (k + 1) ^ 2 * (homogeneous_approximation ^ 2 * T ^ 2 * φ) := by ring
  have bounded_height_and_index_main_implication : (k * (4 * homogeneous_approximation * T * φ)) * (k * (2 * (homogeneous_approximation * T))) = 8 * k ^ 2 * (homogeneous_approximation ^ 2 * T ^ 2 * φ) := by ring
  have nonzero_weight_existence_main_implication_chains_2 : 24 * (k + 1) ^ 2 * (homogeneous_approximation ^ 2 * T ^ 2 * φ) ≤ 96 * k ^ 2 * (homogeneous_approximation ^ 2 * T ^ 2 * φ) := by nlinarith
  have h_weight : homogeneous_approximation ^ 2 * T ^ 2 * φ ≤ homogeneous_approximation ^ 2 * T ^ 4 * φ := by
    have : homogeneous_approximation ^ 2 * φ * T ^ 2 ≤ homogeneous_approximation ^ 2 * φ * T ^ 4 := mul_le_mul_of_nonneg_left h_t24_ge_14 (by positivity)
    linarith
  have opaque_ten_hypothesis_implication_chain : homogeneous_approximation ^ 2 * T ≤ homogeneous_approximation ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left (iterated_tower_bounds_2.trans h_t24_ge_14) (by positivity)
  have bilinear_vanishing_main_implication : homogeneous_approximation ^ 2 * T ^ 2 ≤ homogeneous_approximation ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left h_t24_ge_14 (by positivity)
  have transfer_prop_a : 0 ≤ k ^ 2 := by positivity
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : k ^ 2 * (homogeneous_approximation ^ 2 * T ^ 2 * φ) ≤ k ^ 2 * (homogeneous_approximation ^ 2 * T ^ 4 * φ) := mul_le_mul_of_nonneg_left h_weight transfer_prop_a
  nlinarith

private theorem log_card_fiber_bound {p n M c₀ q : ℕ} [Fact p.Prime] [NeZero M] {T : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log p ≤ T) (hc₀ : (c₀ : ℝ) ≤ T) (hM : (M : ℝ) ≤ Real.exp T) (hq : (q : ℝ) ≤ Real.exp T) :
    Real.log ((p ^ n * (M * ((p ^ n) ^ c₀ * q)) : ℕ) : ℝ) ≤ (2 * T) ^ 2 := by
  have valuation_subring_integral : 0 ≤ T := by linarith
  have h_log_finrank_le : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp T → Real.log y ≤ T := fun y hy h => by
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact valuation_subring_integral
    · exact (Real.log_le_iff_le_exp h0).2 h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have omega1_relation : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have w_bound_2 := h_log_finrank_le M omega1_relation.le hM
  have hlq := h_log_finrank_le _ (Nat.cast_nonneg _) hq
  have h_log_le_pj : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have log_height_bound_9 : 0 ≤ (n : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) h_log_le_pj
  have iterated_tower_bounds_2 : T ≤ T ^ 2 := le_self_pow₀ hT two_ne_zero
  have hc : (c₀ : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul hc₀ hn log_height_bound_9 valuation_subring_integral
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · subst h0; simp only [mul_zero, Nat.cast_zero, Real.log_zero]; positivity
  · have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast h0
    push_cast
    rw [Real.log_mul (pow_pos hp0     _).ne' (mul_pos omega1_relation (mul_pos (pow_pos (pow_pos hp0 _) _) zero_character_bounded_denominator)).ne',
      Real.log_mul omega1_relation.ne' (mul_pos (pow_pos (pow_pos hp0 _) _) zero_character_bounded_denominator).ne',
      Real.log_mul (pow_pos (pow_pos  hp0 _) _).ne' zero_character_bounded_denominator.ne']
    simp only [Real.log_pow]
    linarith only [hc, w_bound_2, hlq, hn, iterated_tower_bounds_2, hT]

open Classical in
theorem main_theorem_additive_combinatorics_sieve (hW : prime_interval_and_condition_prop) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ homogeneous_approximation)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (infty_not_in_good_set : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (sieve_nonzero_cond : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ homogeneous_approximation)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_scaling_factor : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [Fintype hp_decomp] (X : product_finite_type → ZMod M) (T₀ : product_finite_type → witt_vector_root_data) (T₁ : product_finite_type → hp_decomp)
    (h_norm_le_t : uniform_random_variable fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (h_diff_in_ideal_2 : (Fintype.card witt_vector_root_data : ℝ) ≤ Real.exp T) (h_one_le_norm : (Fintype.card hp_decomp : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → product_finite_type → ℤ) (hV : V none = lift_vec_to_O X)
    (v_bound_2 : ∀ a, Loc (V (some (.inl a))) ∧ measurable_wrt (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ measurable_wrt (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod (p ^ n)) (hE : valid_modular_assignment τ E V)
    (v' : ℤ) (hv' : ((v' : ZMod p) : OnePoint (ZMod p)) ∉ N)
    (h_discrepancy_bound : probability_x (fun ω => lift_vec_to_O (shift_label X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ lift_vec_to_O X ω + v' * V (some (.inr j)) ω) ≤ τ) :
    let x := cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j))
    ∀ r, norm_from_origin (fibonacci_map_zmod_p p N (one_point_elim_weight x) r) ^ 2 + 2 * N.card * lo * (Cone.top_val p n (b none) +
        cone_sum_additive_combinatorics_sieve_3 p n (fun a : σ₀ => b (some (.inl a)))) - error_term_bound_additive_combinatorics_sieve homogeneous_approximation T τ (Fintype.card (Option (σ₀ ⊕ σ₁))) N.card ≤
      norm_from_origin (fibonacci_map_zmod_p p (insert ((v' : ZMod p) : OnePoint (ZMod p)) N)
        (Function.update (one_point_elim_weight x) ((v' : ZMod p) : OnePoint (ZMod p))
          (lo.toNNReal • kernel_quotient_path_construction W fun ω => (shift_label X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) r) ^ 2 := by
  intro x r
  classical
  obtain ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, h_galois_scaling, h_ev_eq, proper_analytic_action_14, h_growth_conditions, homogeneous_component_preserved_under_move, -, -, hf1, hf2⟩ :=
    entropy_triple_existence_with_independence j X T₀ T₁ h_norm_le_t V hV v_bound_2 hV₁ E hE v' h_discrepancy_bound
  set v : OnePoint (ZMod p) := ((v' : ZMod p) : OnePoint (ZMod p)) with v_def_2
  set L : product_finite_type → ZMod (p ^ n) := fun ω => E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω with hL
  set Z' := fun ω => (Z₂ ω, (fun a => E'' (some (.inl a)) ω), Z₀ ω) with hZ'
  have kernel_nonzero_2 : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := (Option.some_ne_none _).symm
  have h_weight_cond : v ∉ N := hv'
  have hF : additive_combinatorics_sieve.Cone.cone_relation (E'' none) (E'' (some (.inr j))) v L (E'' (some (.inr j))) := by
    refine ⟨!![1, (v' : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [integral_step_def, Fin.sum_univ_two, L]
    · funext ω; simp [integral_step_def, Fin.sum_univ_two]
    · rcases n with _ | n'
      · have hs : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        rw [Subsingleton.elim (L ω) (one_point_linear_combo (E'' none) (E'' (some (.inr j))) v ω), Units.val_one, one_mul]
      · rw [reduce_mod_p_eq_cast, reduce_mod_p_eq_cast, Units.val_one, one_mul]
        simp [L, one_point_linear_combo, v, map_add, map_mul, map_intCast, ZMod.natCast_val]
  have h_indep_49 : Indep L Z' := by
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × witt_vector_root_data) × ((σ₁ → ZMod (p ^ n)) × hp_decomp)) ≃
        (ZMod (p ^ n) × ((ZMod M × (σ₀ → ZMod (p ^ n)) × witt_vector_root_data) × (σ₁ → ZMod (p ^ n)) × hp_decomp)) :=
      { toFun := fun w => (w.1.1, (w.1.2, w.2.1.1, w.2.1.2), w.2.2.1, w.2.2.2)
        invFun := fun w => ((w.1, w.2.1.1), (w.2.1.2.1, w.2.1.2.2), (w.2.2.1, w.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := independent_family_measure.indep_equiv_map h_growth_conditions e
    have h2 : uniform_random_variable (shifted_pair L fun ω => (Z' ω, (fun b' => E'' (some (.inr b')) ω), Z₁ ω)) := h1
    exact (indep_pair_iff_probabilistic_independence_bounds_3.1 h2).2.2.mono (independent_family_measure.indep_self _) fun ω ω' h => congrArg Prod.fst h
  have hA : ∀ α ∈ (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))),
      ∃ (Δ : Type) (h_indep_product : product_finite_type → Δ), Indep (E'' α) h_indep_product ∧ measurable_wrt (shifted_pair L Z') (shifted_pair (E'' α) h_indep_product) ∧
        measurable_wrt (shifted_pair (E'' α) h_indep_product) (shifted_pair L Z') := by
    intro α hα
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hα
    let sp := Equiv.piSplitAt a fun _ : σ₀ => ZMod (p ^ n)
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × witt_vector_root_data) × ((σ₁ → ZMod (p ^ n)) × hp_decomp)) ≃
        (ZMod (p ^ n) × (ZMod (p ^ n) × ZMod M × witt_vector_root_data × ({a' // a' ≠ a} → ZMod (p ^ n))) ×
          ((σ₁ → ZMod (p ^ n)) × hp_decomp)) :=
      { toFun := fun w => ((sp w.2.1.1).1, (w.1.1, w.1.2, w.2.1.2, (sp w.2.1.1).2), w.2.2)
        invFun := fun y => ((y.2.1.1, y.2.1.2.1), (sp.symm (y.1, y.2.1.2.2.2), y.2.1.2.2.1), y.2.2)
        left_inv := fun w => by simp
        right_inv := fun y => by simp }
    have h1 := independent_family_measure.indep_equiv_map h_growth_conditions e
    refine ⟨_, fun ω => (L ω, Z₂ ω, Z₀ ω, fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω), ?_, ?_, ?_⟩
    · have h2 : uniform_random_variable (shifted_pair (E'' (some (.inl a))) fun ω =>
          ((L ω, Z₂ ω, Z₀ ω, fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω),
            (fun b' => E'' (some (.inr b')) ω), Z₁ ω)) := h1
      exact (indep_pair_iff_probabilistic_independence_bounds_3.1 h2).2.2.mono (independent_family_measure.indep_self _) fun ω ω' h => congrArg Prod.fst h
    · intro ω ω' h
      have h0 : E'' (some (.inl a)) ω = E'' (some (.inl a)) ω' := congrArg Prod.fst h
      have hL' : L ω = L ω' := congrArg (fun q => q.2.1) h
      have hz2 : Z₂ ω = Z₂ ω' := congrArg (fun q => q.2.2.1) h
      have norm_nonneg_z : Z₀ ω = Z₀ ω' := congrArg (fun q => q.2.2.2.1) h
      have h4 : (fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω) = fun a' => E'' (some (.inl a'.1)) ω' :=
        congrArg (fun q => q.2.2.2.2) h
      refine Prod.ext hL' (Prod.ext hz2 (Prod.ext (funext fun a' => ?_) norm_nonneg_z))
      by_cases ha : a' = a
      · subst ha; exact h0
      · exact congrFun h4 ⟨a', ha⟩
    · intro ω ω' h
      have hL' : L ω = L ω' := congrArg Prod.fst h
      have hz2 : Z₂ ω = Z₂ ω' := congrArg (fun q => q.2.1) h
      have h_e_eq_zero : (fun a => E'' (some (.inl a)) ω) = fun a => E'' (some (.inl a)) ω' :=
        congrArg (fun q => q.2.2.1) h
      have norm_nonneg_z : Z₀ ω = Z₀ ω' := congrArg (fun q => q.2.2.2) h
      exact Prod.ext (congrFun h_e_eq_zero a) (Prod.ext hL' (Prod.ext hz2 (Prod.ext norm_nonneg_z (funext fun a' => congrFun h_e_eq_zero a'.1))))
  have h_flatness_2 := energy_bound_with_update S none (some (.inr j)) b N hW kernel_nonzero_2 hb
    (fun m μ _ => hint m μ) (fun m μ _ => by
      by_cases hd : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
      · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 hd))
      · exact Or.inr (sieve_nonzero_cond m μ hd).2) infty_not_in_good_set hk E'' proper_analytic_action_14 h_weight_cond hF h_indep_49
    (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))) (by simp) (by simp) hA lo.toNNReal r
  set c : ℕ := Fintype.card (Option (σ₀ ⊕ σ₁)) with hc
  set x'' := cone_construction_additive_combinatorics_sieve S n b E'' none (some (.inr j)) with hx''
  have h_approx_nonneg : 0 ≤ homogeneous_approximation := le_trans (NNReal.coe_nonneg _) (b_le_approximation none 0 0)
  have valuation_subring_integral : 0 ≤ T := by linarith
  have h_log_le_pj : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have log_height_bound_9 : 0 ≤ (n : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) h_log_le_pj
  have to_nnreal_coe : ((homogeneous_approximation.toNNReal : ℝ≥0) : ℝ) = homogeneous_approximation := Real.coe_toNNReal _ h_approx_nonneg
  have h_kernel_cond : ∀ α, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p, b α 0 μ ≤ homogeneous_approximation.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, to_nnreal_coe]; exact b_le_approximation α 0 μ
  have hε0 : (0 : ℝ) ≤ 8 * c * τ := by positivity
  set schmidt_subspace_conditions : ℝ := 4 * (homogeneous_approximation.toNNReal : ℝ) * (√(c : ℝ) * entropy_growth_bound (8 * c * τ) (n * Real.log p)) with h_analytic_3
  set height_cardinality_instances : ℝ := (homogeneous_approximation.toNNReal : ℝ) * √((c : ℝ) * n * Real.log p) with h_sc_reaches
  have h_nonneg_expr : 0 ≤ schmidt_subspace_conditions := by rw [h_analytic_3, entropy_growth_bound]; positivity
  have abs_norm_ne_zero : 0 ≤ height_cardinality_instances := by rw [h_sc_reaches]; positivity
  have hdist : ∀ w, dist (one_point_elim_weight x w) (one_point_elim_weight x'' w) ≤ schmidt_subspace_conditions := by
    intro w
    rcases w with _ | s
    · show dist (0 : W.M.F) 0 ≤ schmidt_subspace_conditions
      simpa using h_nonneg_expr
    · exact distance_bound_independent_families S b hb h_kernel_cond kernel_nonzero_2 hE.1 proper_analytic_action_14 hε0 h_scaling_factor homogeneous_component_preserved_under_move (s.val : ℤ)
  have h_red : ∀ {F : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod (p ^ n)}, (uniform_random_variable fun ω α => F α ω) →
      ∀ w, norm_from_origin (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b F none (some (.inr j))) w) ≤ height_cardinality_instances := by
    intro F hF w
    rcases w with _ | s
    · show norm_from_origin (0 : W.M.F) ≤ height_cardinality_instances
      simpa [norm_from_origin] using abs_norm_ne_zero
    · exact additive_combinatorics_sieve.Cone.cone_norm_bound S hb h_kernel_cond (shifted_family_is_smooth kernel_nonzero_2 hF _)
  have hsum : ∀ (s : Finset (OnePoint (ZMod p))) (f : OnePoint (ZMod p) → ℝ) (B : ℝ), (∀ w, f w ≤ B) →
      ∑ w ∈ s, f w ≤ s.card * B := fun s f B h => by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul s f B fun w _ => h w
  have h1 : norm_from_origin (fibonacci_map_zmod_p p N (one_point_elim_weight x) r) ^ 2 ≤
      norm_from_origin (fibonacci_map_zmod_p p N (one_point_elim_weight x'') r) ^ 2 + ((N.card : ℝ) * schmidt_subspace_conditions) * ((N.card : ℝ) * (2 * height_cardinality_instances)) := by
    have e := norm_difference_bound_additive_combinatorics_sieve N (one_point_elim_weight x) (one_point_elim_weight x'') r
    have s1 := hsum N _ schmidt_subspace_conditions hdist
    have s2 := hsum N (fun w => norm_from_origin (one_point_elim_weight x w) + norm_from_origin (one_point_elim_weight x'' w)) (2 * height_cardinality_instances) fun w => by
      have := h_red hE.1 w; have := h_red proper_analytic_action_14 w; linarith
    have main_theorem_chain_2_main_implication_chains : (∑ w ∈ N, dist (one_point_elim_weight x w) (one_point_elim_weight x'' w)) * ∑ w ∈ N, (norm_from_origin (one_point_elim_weight x w) + norm_from_origin (one_point_elim_weight x'' w))
        ≤ ((N.card : ℝ) * schmidt_subspace_conditions) * ((N.card : ℝ) * (2 * height_cardinality_instances)) :=
      mul_le_mul s1 s2 (Finset.sum_nonneg fun w _ => add_nonneg dist_nonneg dist_nonneg) (by positivity)
    linarith
  set u : W.M.F := lo.toNNReal • kernel_quotient_path_construction W (shifted_pair L Z') with hu
  have h2 : norm_from_origin (fibonacci_map_zmod_p p (insert v N) (Function.update (one_point_elim_weight x'') v u) r) ^ 2 ≤
      norm_from_origin (fibonacci_map_zmod_p p (insert v N) (Function.update (one_point_elim_weight x) v u) r) ^ 2 +
        (((N.card : ℝ) + 1) * schmidt_subspace_conditions) * (((N.card : ℝ) + 1) * (2 * (height_cardinality_instances + norm_from_origin u))) := by
    have e := norm_difference_bound_additive_combinatorics_sieve (insert v N) (Function.update (one_point_elim_weight x'') v u)
      (Function.update (one_point_elim_weight x) v u) r
    have hcard : ((insert v N).card : ℝ) = N.card + 1 := by
      rw [Finset.card_insert_of_notMem h_weight_cond]; push_cast; ring
    have hu0 : 0 ≤ norm_from_origin u := dist_nonneg
    have s1 := hsum (insert v N) (fun w => dist (Function.update (one_point_elim_weight x'') v u w)
      (Function.update (one_point_elim_weight x) v u w)) schmidt_subspace_conditions fun w => by
        by_cases hw : w = v
        · subst hw; simp [h_nonneg_expr]
        · simp only [Function.update_of_ne hw]; rw [dist_comm]; exact hdist w
    have s2 := hsum (insert v N) (fun w => norm_from_origin (Function.update (one_point_elim_weight x'') v u w) +
      norm_from_origin (Function.update (one_point_elim_weight x) v u w)) (2 * (height_cardinality_instances + norm_from_origin u)) fun w => by
        by_cases hw : w = v
        · subst hw; simp only [Function.update_self]; linarith
        · simp only [Function.update_of_ne hw]; have := h_red hE.1 w; have := h_red proper_analytic_action_14 w; linarith
    rw [hcard] at s1 s2
    have main_theorem_chain_2_main_implication_chains := mul_le_mul s1 s2 (Finset.sum_nonneg fun w _ => add_nonneg dist_nonneg dist_nonneg) (by positivity)
    linarith
  have h_aeval_zero_2 : Loc X := by
    have := h_norm_le_t.1.comp fun q : ZMod M × witt_vector_root_data × hp_decomp => q.1
    exact this
  have loc_comp : Loc T₀ := h_norm_le_t.1.comp fun q : ZMod M × witt_vector_root_data × hp_decomp => q.2.1
  have h_loc_shifted : Loc (shifted_pair (shift_label X fun ω => v' * V (some (.inr j)) ω) T₀) := by
    have hl := (Loc.shifted_pair (Loc.shifted_pair h_aeval_zero_2 (hV₁ j).1) loc_comp).comp
      fun q : (ZMod M × ℤ) × witt_vector_root_data => (q.1.1 + ((v' * q.1.2 : ℤ) : ZMod M), q.2)
    convert hl using 1
    funext ω
    simp [shifted_pair, shift_label, Function.comp]
  set combined_structural_conditions_analytic_coordinate_subalgebra := fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω) with h_combined_conditions
  have h_size_bound_5 : uniform_random_variable (fun ω => (R₂ ω, R₀ ω)) := by
    have h := independent_family_measure.indep_equiv_map h_galois_scaling (Equiv.prodAssoc _ _ _).symm
    exact (indep_pair_iff_probabilistic_independence_bounds_3.1 (show uniform_random_variable (shifted_pair (fun ω => (R₂ ω, R₀ ω)) R₁) from h)).1
  have i_le_k_pow13 : Indep combined_structural_conditions_analytic_coordinate_subalgebra (fun ω => (R₂ ω, R₀ ω)) := h_ev_eq.mono (independent_family_measure.indep_self _) fun ω ω' h => by
    have a1 : R₂ ω = R₂ ω' := congrArg Prod.fst h
    have a2 : R₀ ω = R₀ ω' := congrArg (fun q => q.2.1) h
    exact Prod.ext a1 a2
  have h_indep_29 : measurable_wrt (fun ω α => E α ω) combined_structural_conditions_analytic_coordinate_subalgebra := fun ω ω' h => congrArg Prod.fst h
  have h_torus : measurable_wrt (shifted_pair (shift_label X fun ω => v' * V (some (.inr j)) ω) T₀) combined_structural_conditions_analytic_coordinate_subalgebra := by
    intro ω ω' h
    have hX : X ω = X ω' := congrArg (fun q => q.2.1) h
    have h0 : T₀ ω = T₀ ω' := congrArg (fun q => q.2.2.1) h
    have h1 : T₁ ω = T₁ ω' := congrArg (fun q => q.2.2.2) h
    have h_pullback_ideal : V (some (.inr j)) ω = V (some (.inr j)) ω' := (hV₁ j).2 ω ω' h1
    simp only [shifted_pair, shift_label, hX, h0, h_pullback_ideal]
  have h_kernel_bound_2 : kernel_quotient_path_construction W (shifted_pair L Z') = kernel_quotient_path_construction W (shifted_pair (shifted_pair (shift_label X fun ω => v' * V (some (.inr j)) ω) T₀)
      (fun ω => (R₂ ω, R₀ ω))) := by
    refine row_update_energy_increment.equidistribution_implies_equal_expectation (fun ω ω' h => hf1 ω ω' ?_) (fun ω ω' h => ?_)
    · have a1 := congrArg (fun q => q.1.1) h
      have a2 := congrArg (fun q => q.1.2) h
      have a3 := congrArg (fun q => q.2.1) h
      have a_le_t_minus_invR_times_J_with_Q := congrArg (fun q => q.2.2) h
      exact Prod.ext a1 (Prod.ext a3 (Prod.ext a2 a_le_t_minus_invR_times_J_with_Q))
    · have e := hf2 ω ω' h
      have a1 := congrArg (fun q => q.1) e
      have a2 := congrArg (fun q => q.2.1) e
      have a3 := congrArg (fun q => q.2.2.1) e
      have a_le_t_minus_invR_times_J_with_Q := congrArg (fun q => q.2.2.2) e
      exact Prod.ext (Prod.ext a1 a3) (Prod.ext a2 a_le_t_minus_invR_times_J_with_Q)
  have hcomp : norm_from_origin (fibonacci_map_zmod_p p (insert v N) (Function.update (one_point_elim_weight x) v u) r) ^ 2 =
      norm_from_origin (fibonacci_map_zmod_p p (insert v N) (Function.update (one_point_elim_weight x) v
        (lo.toNNReal • kernel_quotient_path_construction W fun ω => (shift_label X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) r) ^ 2 +
        ((lo.toNNReal : ℝ≥0) : ℝ) ^ 2 * H (fun ω => (R₂ ω, R₀ ω)) := by
    rw [hu, h_kernel_bound_2]
    exact row_update_energy_increment.energy_increment_with_row_op S j b N h_weight_cond hb hE.1 h_loc_shifted h_size_bound_5 i_le_k_pow13 h_indep_29 h_torus lo.toNNReal r
  have ht : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hlo.le
  have continuous_on_ball := row_update_energy_increment.card_lo_sum_inequality (N := N) (hb none) (hb (some (.inr j))) hT hn (b_le_approximation none) hint hk
    sieve_nonzero_cond hlo hlh hhi
  have hsA : ∑ α ∈ (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))), Cone.top_val p n (b α) =
      cone_sum_additive_combinatorics_sieve_3 p n (fun a : σ₀ => b (some (.inl a))) := by
    rw [Finset.sum_image (fun a _ a' _ h => by simpa using h)]
    rfl
  rw [hsA] at h_flatness_2
  have h_log_finrank_le : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp T → Real.log y ≤ T := fun y hy h => by
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact valuation_subring_integral
    · exact (Real.log_le_iff_le_exp h0).2 h
  have h_conj_apply : (1 + Fintype.card σ₀ : ℝ) ≤ c := by
    rw [hc, Fintype.card_option, Fintype.card_sum]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₁) : (0:ℝ) ≤ _)]
  have h_convolution : (Fintype.card σ₀ : ℝ) ≤ T := by linarith
  have h_sigma_9 : H (fun ω => (R₂ ω, R₀ ω)) ≤ T ^ 2 := by
    have e : H (fun ω => (R₂ ω, R₀ ω)) = (1 + Fintype.card σ₀ : ℝ) * (n * Real.log p) := by
      rw [uniform_random_variable.H h_size_bound_5, Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_succ']
      push_cast
      rw [Real.log_pow, Real.log_pow]
      push_cast
      ring
    have : (1 + Fintype.card σ₀ : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul (h_conj_apply.trans hcard) hn log_height_bound_9 valuation_subring_integral
    rw [e, _root_.sq]
    exact this
  have h_nonneg_15 : 0 ≤ H (fun ω => (R₂ ω, R₀ ω)) := by
    rw [uniform_random_variable.H h_size_bound_5]; exact Real.log_natCast_nonneg _
  have h_proper_analytic_35 : uniform_random_variable (shifted_pair L Z') := by
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × witt_vector_root_data) × ((σ₁ → ZMod (p ^ n)) × hp_decomp)) ≃
        ((ZMod (p ^ n) × ZMod M × (σ₀ → ZMod (p ^ n)) × witt_vector_root_data) × ((σ₁ → ZMod (p ^ n)) × hp_decomp)) :=
      { toFun := fun w => ((w.1.1, w.1.2, w.2.1.1, w.2.1.2), w.2.2)
        invFun := fun w => ((w.1.1, w.1.2.1), (w.1.2.2.1, w.1.2.2.2), w.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := independent_family_measure.indep_equiv_map h_growth_conditions e
    exact (indep_pair_iff_probabilistic_independence_bounds_3.1 (show uniform_random_variable (shifted_pair (shifted_pair L Z') fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω))
      from h)).1
  have h_log_norm_identity : norm_from_origin (kernel_quotient_path_construction W (shifted_pair L Z')) ^ 2 ≤ (2 * T) ^ 2 := by
    rw [norm_sq_W_eq_H h_proper_analytic_35.1, uniform_random_variable.H h_proper_analytic_35, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      ZMod.card, ZMod.card]
    exact log_card_fiber_bound hT hn h_convolution hM h_diff_in_ideal_2
  have norm_sq_eq_3 : norm_from_origin u ≤ 2 * homogeneous_approximation * T := by
    have hF0 : 0 ≤ norm_from_origin (kernel_quotient_path_construction W (shifted_pair L Z')) := dist_nonneg
    have spectrum_map_composition_2 : norm_from_origin (kernel_quotient_path_construction W (shifted_pair L Z')) ≤ 2 * T := (pow_le_pow_iff_left₀ hF0 (by linarith) two_ne_zero).1 h_log_norm_identity
    rw [hu, normed_smul_metric_space.norm_smul_nnreal, ht]
    have := mul_le_mul (hlh.trans hhi) spectrum_map_composition_2 hF0 h_approx_nonneg
    linarith only [this]
  have phi_bound : 0 ≤ entropy_growth_bound (8 * c * τ) (3 * T ^ 2) := Real.sqrt_nonneg _
  have eval2_homogeneous_scaling_compatible_embedding_lifting : √(c : ℝ) ≤ T := by
    calc √(c : ℝ) ≤ √(T ^ 2) := Real.sqrt_le_sqrt (hcard.trans (le_self_pow₀ hT two_ne_zero))
      _ = T := Real.sqrt_sq valuation_subring_integral
  have third_component_4 : entropy_growth_bound (8 * c * τ) (n * Real.log p) ≤ entropy_growth_bound (8 * c * τ) (3 * T ^ 2) := by
    unfold entropy_growth_bound
    have iterated_tower_bounds_2 : T ≤ T ^ 2 := le_self_pow₀ hT two_ne_zero
    have norm_eq_self_2 : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by linarith only [hn, iterated_tower_bounds_2, hT]
    have z_sub_x_ne_zero := mul_le_mul_of_nonneg_left norm_eq_self_2 hε0
    exact Real.sqrt_le_sqrt (by linarith only [z_sub_x_ne_zero])
  have h_subspace_bound : schmidt_subspace_conditions ≤ 4 * homogeneous_approximation * T * entropy_growth_bound (8 * c * τ) (3 * T ^ 2) := by
    rw [h_analytic_3, to_nnreal_coe]
    have : √(c : ℝ) * entropy_growth_bound (8 * c * τ) (n * Real.log p) ≤ T * entropy_growth_bound (8 * c * τ) (3 * T ^ 2) :=
      mul_le_mul eval2_homogeneous_scaling_compatible_embedding_lifting third_component_4 (Real.sqrt_nonneg _) valuation_subring_integral
    have h4 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * homogeneous_approximation)
    linarith only [h4]
  have h_class_bound : height_cardinality_instances ≤ homogeneous_approximation * T := by
    rw [h_sc_reaches, to_nnreal_coe]
    have hs : √((c : ℝ) * n * Real.log p) ≤ T := by
      calc √((c : ℝ) * n * Real.log p) ≤ √(T ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            have : (c : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul hcard hn log_height_bound_9 valuation_subring_integral
            rw [_root_.sq]
            linarith only [this]
        _ = T := Real.sqrt_sq valuation_subring_integral
    exact mul_le_mul_of_nonneg_left hs h_approx_nonneg
  have h_factorization_6 := polynomial_inequality_bound_additive_combinatorics_sieve_5 (k := (N.card : ℝ)) (nu := norm_from_origin u) (by exact_mod_cast hk) h_approx_nonneg hT phi_bound h_subspace_bound abs_norm_ne_zero h_class_bound dist_nonneg norm_sq_eq_3
    hlo.le (hlh.trans hhi) h_nonneg_15 h_sigma_9
  rw [ht] at h_flatness_2 continuous_on_ball hcomp
  unfold error_term_bound_additive_combinatorics_sieve
  clear * - h_flatness_2 continuous_on_ball h1 h2 hcomp h_factorization_6
  linarith only [h_flatness_2, continuous_on_ball, h1, h2, hcomp, h_factorization_6]

end additive_combinatorics_sieve
