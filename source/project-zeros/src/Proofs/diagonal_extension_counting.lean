module

public import Proofs.approximation_existence_2
public import Proofs.lattice_point_height_bound
public import Proofs.lattice_bound_sieve
public import Proofs.cone_construction_norm
public import Proofs.energy_decomposition_bound_2
public import Proofs.coprime_matrix_submodule
public import Proofs.projection_orth_decomp
public import Proofs.joint_measure_shifts
public import Proofs.event_probability_bounds
public import Proofs.finset_sum_pair_ops
public import Proofs.zmod_lift_independence

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

private def extend_diagonal_data_succ {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) (g : Matrix (Fin 2) (Fin 2) ℚ) (det_bound_divisibility : g.det ≠ 0)
    (hap : ∀ v, D.g v 0 0 * g 0 1 ≠ D.g v 0 1 * g 0 0) (z : A.M.F) (R : ℕ) (hz : is_step_function_matrix_step_filtration_foundations z R) :
    matrix_step_filtration_foundations.matrix_step_function_data_structure A.M (k + 1) where
  g := Fin.lastCases g D.g
  det v := by
    induction v using Fin.lastCases with
    | last => simpa using det_bound_divisibility
    | cast v => simpa using D.det v
  reduced_matrix_construction := by
    intro v v' hvv'
    induction v using Fin.lastCases with
    | last =>
      induction v' using Fin.lastCases with
      | last => exact absurd rfl hvv'
      | cast v' =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        intro h
        exact hap v' (by linear_combination -h)
    | cast v =>
      induction v' using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact hap v
      | cast v' =>
        simp only [Fin.lastCases_castSucc]
        exact D.reduced_matrix_construction fun h => hvv' (by rw [h])
  z := Fin.lastCases z D.z
  R := Fin.lastCases R D.R
  int v := by
    induction v using Fin.lastCases with
    | last => simpa using hz
    | cast v => simpa using D.int v

private theorem height_bound_via_sum {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    norm_from_origin (D.mk_step_function_data.support_pair p) ≤ ∑ v, norm_from_origin (D.z v) := by
  let D' : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k :=
    { g := D.g, det := D.det, reduced_matrix_construction := D.reduced_matrix_construction, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => probabilistic_independence_bounds.lattice_element_bounds_and_evaluations.zero_element_property }
  have h_matrix_eq : D'.total_rank_sum = 0 := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, D']
  have hm : top_val (A.M.Sub Unit) = 1 := probabilistic_independence_bounds.submodule_index_one A
  have h_val_ideal : norm_from_origin (D'.mk_step_function_data.support_pair p).is_rat_of ≤ 0 := by
    have h := euclidean_step_telescoping_bounds.le_R (D'.bound_at_infinity hp)
    rwa [h_matrix_eq, Nat.cast_zero] at h
  have h_sieve_weight_2 : (D'.mk_step_function_data.support_pair p).step_mean = 0 := by
    rw [D'.equals_sum hp]
    simp [D', step_function_structure_entropy_decomposition_determinant.F_map_mean_zero]
  have hsq := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm (D'.mk_step_function_data.support_pair p)
  have h0 : norm_from_origin (D'.mk_step_function_data.support_pair p) = 0 := by
    have hc0 : norm_from_origin (D'.mk_step_function_data.support_pair p).is_rat_of = 0 := le_antisymm h_val_ideal (norm_nonneg_normed_cone_structure_3 _)
    rw [hc0, h_sieve_weight_2] at hsq
    have h2 : norm_from_origin (D'.mk_step_function_data.support_pair p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances D D' rfl p hp
  calc norm_from_origin (D.mk_step_function_data.support_pair p) ≤ dist (D.mk_step_function_data.support_pair p) (D'.mk_step_function_data.support_pair p) + norm_from_origin (D'.mk_step_function_data.support_pair p) := probabilistic_independence_bounds.iterated_step.norm_le_dist_add_norm _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, norm_from_origin (D.z v) := rfl

private theorem existence_small_height_element {A : matroid_structure_entropy_decomposition_determinant_3} {T : ℝ} {N : ℕ} [NeZero N] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [Fintype hp_decomp]
    (X : product_finite_type → ZMod N) (T₀ : product_finite_type → witt_vector_root_data) (T₁ : product_finite_type → hp_decomp) (h_norm_le_t : uniform_random_variable fun ω => (X ω, T₀ ω, T₁ ω))
    (hN : (N : ℝ) ≤ Real.exp T) (h_diff_in_ideal_2 : (Fintype.card witt_vector_root_data : ℝ) ≤ Real.exp T)
    (h_one_le_norm : (Fintype.card hp_decomp : ℝ) ≤ Real.exp T) (U : product_finite_type → ℤ) (hU : measurable_wrt U T₁) (P : Nat.Primes) :
    ∃ matrix_block_diagonal_support : partition_block, norm_from_origin (matrix_block_diagonal_support.top A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 ≤ 3 * T ∧
      A.field_map P (matrix_block_diagonal_support.top A.toadmissible_structure_entropy_decomposition_determinant) ⊞₂ A.field_map P (matrix_block_diagonal_support.tag_negate A.toadmissible_structure_entropy_decomposition_determinant) = 0 ∧
      ∀ u : ℤ, A.field_map P (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant T₁) ⊞₂
        A.field_map P (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant fun ω => (shift_label X (fun ω => u * U ω) ω, T₀ ω)) = A.field_map P (matrix_block_diagonal_support.top A.toadmissible_structure_entropy_decomposition_determinant) := by
  classical
  obtain ⟨matrix_block_diagonal_support, hb_cast_k, -⟩ := uniform_random_variable.indep_implies_exists_basis h_norm_le_t (modular_update_probability.indep_trivial h_norm_le_t.1)
  have valuation_subring_integral : 0 ≤ T := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
    have h2 := h1.trans hN
    by_contra h'
    have := Real.exp_lt_exp.2 (lt_of_not_ge h')
    rw [Real.exp_zero] at this
    linarith only [h2, this]
  refine ⟨matrix_block_diagonal_support, ?_, ?_, ?_⟩
  · rw [partition_block.Is.top hb_cast_k, norm_sq_W_eq_H h_norm_le_t.1]
    refine (entropy_upper_bound_log_card h_norm_le_t.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card (ZMod N × witt_vector_root_data × hp_decomp)) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      linarith only [valuation_subring_integral]
    · have hc : (Fintype.card (ZMod N × witt_vector_root_data × hp_decomp) : ℝ) ≤ Real.exp (3 * T) := by
        rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]
        push_cast
        have eval_rename_sum_inr_eq_aeval_map : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [eval_rename_sum_inr_eq_aeval_map]
        have k_nonneg : (0 : ℝ) ≤ (Fintype.card witt_vector_root_data : ℝ) := by positivity
        have h_coeff_eq_5 : (0 : ℝ) ≤ (Fintype.card hp_decomp : ℝ) := by positivity
        have valuation_bound_submodule_2 : (0 : ℝ) ≤ (N : ℝ) := by positivity
        exact mul_le_mul hN (mul_le_mul h_diff_in_ideal_2 h_one_le_norm h_coeff_eq_5 (Real.exp_pos T).le) (by positivity) (Real.exp_pos T).le
      calc Real.log (Fintype.card (ZMod N × witt_vector_root_data × hp_decomp)) ≤ Real.log (Real.exp (3 * T)) :=
            Real.log_le_log (by exact_mod_cast h0) hc
        _ = 3 * T := Real.log_exp _
  · have htop : A.field_map P (matrix_block_diagonal_support.top A.toadmissible_structure_entropy_decomposition_determinant) = matrix_block_diagonal_support.top (A.res P) := by
      rw [partition_block.Is.top hb_cast_k, partition_block.Is.top hb_cast_k, projection_commutes_with_local_section P h_norm_le_t.1]
    have hneg : A.field_map P (matrix_block_diagonal_support.tag_negate A.toadmissible_structure_entropy_decomposition_determinant) = matrix_block_diagonal_support.tag_negate (A.res P) := by
      unfold partition_block.tag_negate indexed_module_construction
      rw [projection_commutes_with_smul_probabilistic_independence_bounds_3]
      congr 1
      exact matroid_structure_entropy_decomposition_determinant_3.res_map_compatibility A P (top_level_finset_satisfies_property _)
    rw [htop, hneg, normed_smul_metric_space.op_commutativity]
    exact modular_pair_constructions.add_top_eq_zero matrix_block_diagonal_support
  · intro u
    have hE : uniform_random_variable (shifted_pair (fun ω => (X ω, T₀ ω)) T₁) := by
      have h := independent_family_measure.indep_equiv_map h_norm_le_t (Equiv.prodAssoc (ZMod N) witt_vector_root_data hp_decomp).symm
      exact h
    obtain ⟨h_e_eq_zero, analytic_approx, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
    let f : hp_decomp → ℤ := fun t => if h : ∃ ω, T₁ ω = t then U h.choose else 0
    have hf : ∀ ω, U ω = f (T₁ ω) := by
      intro ω
      have h : ∃ ω', T₁ ω' = T₁ ω := ⟨ω, rfl⟩
      simp only [f, h, dite_true]
      exact hU ω h.choose h.choose_spec.symm
    let e : hp_decomp → (ZMod N × witt_vector_root_data) ≃ (ZMod N × witt_vector_root_data) := fun t =>
      (Equiv.addRight (((u * f t : ℤ)) : ZMod N)).prodCongr (Equiv.refl witt_vector_root_data)
    obtain ⟨h_det_is_unit_2, h_diag_nonneg⟩ := Indep.rel_update h_e_eq_zero hind e
    have hY : (fun ω => (e (T₁ ω)) (X ω, T₀ ω)) = fun ω => (shift_label X (fun ω => u * U ω) ω, T₀ ω) := by
      funext ω
      simp [e, shift_label, hf ω]
    rw [hY] at h_det_is_unit_2 h_diag_nonneg
    rw [projection_commutes_with_local_section P analytic_approx.1, projection_commutes_with_local_section P h_det_is_unit_2.1, partition_block.Is.top hb_cast_k, projection_commutes_with_local_section P h_norm_le_t.1,
      ← (indep_pair_map_add_and_orthogonal (W := A.res P) h_diag_nonneg.symm).1]
    apply W_eq_of_mutual_equiv
    · intro ω ω' h
      simp only [shifted_pair, Prod.mk.injEq] at h ⊢
      obtain ⟨hX, h0, h1⟩ := h
      refine ⟨h1, ?_, h0⟩
      simp only [shift_label, hf ω, hf ω', hX, h1]
    · intro ω ω' h
      simp only [shifted_pair, Prod.mk.injEq] at h ⊢
      obtain ⟨h1, hX, h0⟩ := h
      refine ⟨?_, h0, h1⟩
      simp only [shift_label, hf ω, hf ω', h1] at hX
      exact add_right_cancel hX

variable (w : main_construction_data_additive_combinatorics_sieve) {ω : prime_weight_structure} {n : ℕ} {T homogeneous_approximation lo hi h_lo_nonneg τ tau_val ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → product_finite_type → ℤ) (c : Fin k → ℤ) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k)

theorem main_counting_estimate_additive_combinatorics_sieve (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, decreasing_truncated_sequence_prop n (b α))
    (homogeneous_approx_bound : 100 ≤ homogeneous_approximation) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ homogeneous_approximation) (he₁ : e₁ ≤ homogeneous_approximation)
    (approx_bound_2 : homogeneous_approximation ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_lo_nonneg)
    (prime_lower_bound : ∀ P ∈ ω.S, h_lo_nonneg ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (sieve_nonzero_cond : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ homogeneous_approximation) (hV : ∀ α, Loc (V α))
    (evasion_condition : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V)
    (hτ : 0 ≤ τ) (tau_le_bound : τ ≤ tau_val) (h_bound_11 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * tau_val ≤ 1 / 2)
    (hc : Function.Injective c) (nonvanishing_log_representation : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (injective_mod_p : ω.weight_exception_sum_bound ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = foldr_update (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.finite_step_range_condition (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (almost_every : ∀ v, ω.weight_exception_sum_bound ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V →
      dist (w.A.field_map P (D.z v)) (w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    {N : ℕ} [NeZero N] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [Fintype hp_decomp] (X : product_finite_type → ZMod N) (T₀ : product_finite_type → witt_vector_root_data) (T₁ : product_finite_type → hp_decomp)
    (h_norm_le_t : uniform_random_variable fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (h_diff_in_ideal_2 : (Fintype.card witt_vector_root_data : ℝ) ≤ Real.exp T) (h_one_le_norm : (Fintype.card hp_decomp : ℝ) ≤ Real.exp T) (poly_inequality : V none = lift_vec_to_O X)
    (v_bound_2 : ∀ a, measurable_wrt (V (some (.inl a))) T₀) (hV₁ : ∀ b', measurable_wrt (V (some (.inr b'))) T₁)
    (P : Nat.Primes) (ul : ZMod P → ℤ) (hul : ∀ v, ((ul v : ℤ) : ZMod P) = v)
    (w_field : ∀ v, Real.log (1 + |(ul v : ℝ)|) ≤ T ^ 2) (h_col_ne_ul : ∀ v w', c w' ≠ ul v)
    (hv' : ∀ v, ω.weight_exception_sum_bound ε fun P' => ∀ w', (c w' : ZMod P') ≠ (ul v : ZMod P'))
    (h_discrepancy_bound : ∀ v, probability_x (fun ω => lift_vec_to_O (shift_label X (fun ω => ul v * V (some (.inr j)) ω)) ω ≠
      lift_vec_to_O X ω + ul v * V (some (.inr j)) ω) ≤ tau_val)
    {θ : ℝ} (hθ : 0 < θ) (h_theta_le_bound_2 : θ ≤ 1) (h_ratio_in_oval : hi / lo ≤ ((P : ℕ) : ℝ) * (1 - θ))
    {q : ℕ} (hq : 2 * ceiling_w_squared_T_squared homogeneous_approximation T ≤ q) (v : ZMod P) :
    integrated P D.mk_step_function_data v q ≤ (1 + 1 / θ) * (5 * (1 + hi / lo) * error_bound_expression_additive_combinatorics_sieve homogeneous_approximation T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k) := by
  classical
  have from_membership : 1 ≤ k := le_trans (by norm_num) hk
  have transition_matrix_existence : (1 : ℝ) ≤ k := by exact_mod_cast from_membership
  have k_at_least_three : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have valuation_subring_integral : (0 : ℝ) ≤ T := by linarith only [hT]
  have h_approx_nonneg : (0 : ℝ) ≤ homogeneous_approximation := by linarith only [homogeneous_approx_bound]
  have h_lo_nonneg_2 : (0 : ℝ) ≤ lo := by linarith only [hlo]
  have h_ratio_nonneg : (0 : ℝ) ≤ hi := by linarith only [hlo, hlh]
  have h_e1_nonneg : 0 ≤ e₁ := by
    have epsilon_minus_one_mem : ε < 1 := by
      by_contra h'
      have h := not_lt.mp h'
      have transfer_prop_a : (0 : ℝ) ≤ k + 2 := by positivity
      linarith only [mul_le_mul_of_nonneg_left h transfer_prop_a, hε, transition_matrix_existence]
    obtain ⟨P', hP', hQ⟩ := prime_weight_structure.weight_exception_sum_bound.exists ω (almost_every ⟨0, lt_of_lt_of_le (by norm_num) hk⟩) epsilon_minus_one_mem
    obtain ⟨E, hE⟩ := evasion_condition P' hP'
    exact dist_nonneg.trans (hQ E hE)
  obtain ⟨h_norm_pos_3, sqrt_bound_result, h_z_eq_neg_sum, h_scaled_bound_12, hneg⟩ := main_height_bound_theorem_additive_combinatorics_sieve w j b V c D hT hn hcard hb homogeneous_approx_bound b_le_approximation he₁ approx_bound_2 hsupp prime_lower_bound
    hint hk sieve_nonzero_cond (by linarith only [hlo]) hlh hhi hV evasion_condition hτ tau_le_bound h_bound_11 hc nonvanishing_log_representation injective_mod_p hg hR hfin hD almost_every hε hΛ
  obtain ⟨y, -, h_decomp, h_directed, h_y_pow_ne_zero, h_approx_bound_12⟩ := main_approximation_existence_additive_combinatorics_sieve_2 w j b V c D hT hn hcard hb homogeneous_approx_bound b_le_approximation he₁ approx_bound_2 hsupp prime_lower_bound
    hint hk sieve_nonzero_cond hlo hlh hhi hV evasion_condition hτ tau_le_bound h_bound_11 hc nonvanishing_log_representation injective_mod_p hg hR hfin hD almost_every hε hΛ X T₀ T₁ h_norm_le_t hN h_diff_in_ideal_2 h_one_le_norm
    poly_inequality v_bound_2 hV₁
  have existence_special_eigenvector := fun v : ZMod P => main_existence_and_optimality_theorem w j b V c D hT hn hcard hb homogeneous_approx_bound b_le_approximation he₁ approx_bound_2 hsupp prime_lower_bound
    hint hk sieve_nonzero_cond hlo hlh hhi hV evasion_condition hτ tau_le_bound h_bound_11 hc nonvanishing_log_representation injective_mod_p hg hR hfin hD almost_every hε hΛ X T₀ T₁ h_norm_le_t hN h_diff_in_ideal_2 h_one_le_norm
    poly_inequality v_bound_2 hV₁ (ul v) (w_field v) (hv' v) (h_discrepancy_bound v)
  choose x _ h_is_integral_4 hxd hxn h_special_eigenvector using existence_special_eigenvector
  obtain ⟨matrix_block_diagonal_support, hb_cast_k, h_busemann_retraction_2, effective_transfer_property_holds⟩ := existence_small_height_element (A := w.A) X T₀ T₁ h_norm_le_t hN h_diff_in_ideal_2 h_one_le_norm (V (some (.inr j))) (hV₁ j) P
  have h_error_term_nonneg : 0 ≤ error_term_bound_additive_combinatorics_sieve homogeneous_approximation T tau_val (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold error_term_bound_additive_combinatorics_sieve entropy_growth_bound
    positivity
  have h_sum_bound_3 : 100 * (k : ℝ) ^ 2 * (e₁ + 3) * homogeneous_approximation * T + 10 * homogeneous_approximation ^ 2 * T + 1 ≤
      error_bound_expression_additive_combinatorics_sieve homogeneous_approximation T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold error_bound_expression_additive_combinatorics_sieve
    linarith only [h_error_term_nonneg]
  have h_lower_bound_21 : (1 : ℝ) ≤ homogeneous_approximation * T := by nlinarith only [homogeneous_approx_bound, hT]
  have degree_le_x : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [transition_matrix_existence]
  have last_component_5 : (matrix_from_fin3 (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by
    simp [matrix_from_fin3, Matrix.det_fin_two_of]
  have h_matrix_entry_neq : ∀ v, D.g v 0 0 * matrix_from_fin3 (OnePoint.infty : OnePoint ℚ) 0 1 ≠
      D.g v 0 1 * matrix_from_fin3 (OnePoint.infty : OnePoint ℚ) 0 0 := by
    intro v
    rw [hg v]
    simp [matrix_from_fin3, foldr_update]
  have h_forall_k_j : ∀ v : ZMod P, (foldr_update (ul v)).det ≠ 0 := by
    intro v
    simp [foldr_update, Matrix.det_fin_two_of]
  have h_shift_nonzero : ∀ (v : ZMod P) w', D.g w' 0 0 * foldr_update (ul v) 0 1 ≠ D.g w' 0 1 * foldr_update (ul v) 0 0 := by
    intro v w'
    rw [hg w']
    have h1 : ((c w' : ℤ) : ℚ) ≠ ((ul v : ℤ) : ℚ) := by exact_mod_cast h_col_ne_ul v w'
    simp only [foldr_update, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, one_mul, mul_one]
    intro h
    exact h1 (by linarith only [h])
  let h_step_filtration := extend_diagonal_data_succ D (matrix_from_fin3 OnePoint.infty) last_component_5 h_matrix_entry_neq y (ceiling_w_squared_T_squared homogeneous_approximation T) h_decomp
  let derivation_structure_standard_etale_charts : ZMod P → matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1) := fun v =>
    extend_diagonal_data_succ D (foldr_update (ul v)) (h_forall_k_j v) (h_shift_nonzero v) (x v) (ceiling_w_squared_T_squared homogeneous_approximation T) (h_is_integral_4 v)
  have hgi : ∀ w' : Fin k, h_step_filtration.g w'.castSucc = D.g w' := fun w' => by simp [h_step_filtration, extend_diagonal_data_succ]
  have hzi : ∀ w' : Fin k, h_step_filtration.z w'.castSucc = D.z w' := fun w' => by simp [h_step_filtration, extend_diagonal_data_succ]
  have h_ev_eq : ∀ w' : Fin k, h_step_filtration.R w'.castSucc = D.R w' := fun w' => by simp [h_step_filtration, extend_diagonal_data_succ]
  have coeff_eval_eq : ∀ v (w' : Fin k), (derivation_structure_standard_etale_charts v).g w'.castSucc = D.g w' := fun v w' => by simp [derivation_structure_standard_etale_charts, extend_diagonal_data_succ]
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : ∀ v (w' : Fin k), (derivation_structure_standard_etale_charts v).z w'.castSucc = D.z w' := fun v w' => by simp [derivation_structure_standard_etale_charts, extend_diagonal_data_succ]
  have mul_inv_cancel_2 : ∀ v (w' : Fin k), (derivation_structure_standard_etale_charts v).R w'.castSucc = D.R w' := fun v w' => by simp [derivation_structure_standard_etale_charts, extend_diagonal_data_succ]
  have h_last_map : h_step_filtration.g (Fin.last k) = matrix_from_fin3 OnePoint.infty := by simp [h_step_filtration, extend_diagonal_data_succ]
  have h_place_bound_2 : h_step_filtration.z (Fin.last k) = y := by simp [h_step_filtration, extend_diagonal_data_succ]
  have coeff_bound_3 : h_step_filtration.R (Fin.last k) = ceiling_w_squared_T_squared homogeneous_approximation T := by simp [h_step_filtration, extend_diagonal_data_succ]
  have hgl : ∀ v, (derivation_structure_standard_etale_charts v).g (Fin.last k) = foldr_update (ul v) := fun v => by simp [derivation_structure_standard_etale_charts, extend_diagonal_data_succ]
  have h_eval_vanishes : ∀ v, (derivation_structure_standard_etale_charts v).z (Fin.last k) = x v := fun v => by simp [derivation_structure_standard_etale_charts, extend_diagonal_data_succ]
  have radius_bound : ∀ v, (derivation_structure_standard_etale_charts v).R (Fin.last k) = ceiling_w_squared_T_squared homogeneous_approximation T := fun v => by simp [derivation_structure_standard_etale_charts, extend_diagonal_data_succ]
  have h_coe_to_nnreal_3 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ h_ratio_nonneg
  have to_nn_real_coe_eq : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_lo_nonneg_2
  have h_log_ratio : (0 : ℝ≥0) < lo.toNNReal := Real.toNNReal_pos.mpr (by linarith only [hlo])
  have to_nnreal_mono : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have h_ratio_in_o : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ ((P : ℕ) : ℝ) * (1 - θ) := by
    rw [h_coe_to_nnreal_3, to_nn_real_coe_eq]; exact h_ratio_in_oval
  have hsq := Real.sq_sqrt h_norm_pos_3
  have hs0 := Real.sqrt_nonneg (sum_additive_combinatorics_sieve_2 n b)
  have h_nonneg_22 : 0 ≤ (k : ℝ) ^ 2 * homogeneous_approximation * T := by positivity
  have hz2 : ∀ w', norm_from_origin (D.z w') ^ 2 ≤ sum_additive_combinatorics_sieve_2 n b + 3 * homogeneous_approximation * T * e₁ := by
    intro w'
    have h2 : norm_from_origin (D.z w') ^ 2 ≤ (√(sum_additive_combinatorics_sieve_2 n b) + e₁) ^ 2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (h_z_eq_neg_sum w') 2
    have h3 := mul_le_mul_of_nonneg_right sqrt_bound_result h_e1_nonneg
    have h4 := mul_le_mul_of_nonneg_right he₁ h_e1_nonneg
    have h5 : homogeneous_approximation * e₁ * 1 ≤ homogeneous_approximation * e₁ * T :=
      mul_le_mul_of_nonneg_left (by linarith only [hT]) (mul_nonneg h_approx_nonneg h_e1_nonneg)
    nlinarith only [h2, hsq, h3, h4, h5]
  have z_decomposition : ∀ w', (k : ℝ) ^ 2 * norm_from_origin (D.z w') ^ 2 ≤ (k : ℝ) ^ 2 * sum_additive_combinatorics_sieve_2 n b +
      error_bound_expression_additive_combinatorics_sieve homogeneous_approximation T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    intro w'
    have h1 := mul_le_mul_of_nonneg_left (hz2 w') (sq_nonneg (k : ℝ))
    have h2 : 3 * (k : ℝ) ^ 2 * homogeneous_approximation * T * e₁ ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * homogeneous_approximation * T := by
      nlinarith only [h_nonneg_22, h_e1_nonneg]
    nlinarith only [h1, h2, h_sum_bound_3, h_approx_nonneg, valuation_subring_integral]
  have h_kronecker : 0 ≤ error_bound_expression_additive_combinatorics_sieve homogeneous_approximation T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * homogeneous_approximation * T := by
      have : 0 ≤ e₁ + 3 := by linarith only [h_e1_nonneg]
      positivity
    nlinarith only [this, h_sum_bound_3, h_approx_nonneg, valuation_subring_integral]
  have last_component_7 : norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) ≤ k * (homogeneous_approximation * T + e₁) := by
    refine (height_bound_via_sum D (by simp)).trans ?_
    calc ∑ w', norm_from_origin (D.z w') ≤ ∑ w_sum_bound : Fin k, (homogeneous_approximation * T + e₁) :=
          Finset.sum_le_sum fun w' _ => (h_z_eq_neg_sum w').trans (by linarith only [sqrt_bound_result])
      _ = k * (homogeneous_approximation * T + e₁) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hδ : 3 * norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) ≤ error_bound_expression_additive_combinatorics_sieve homogeneous_approximation T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have h1 : 3 * ((k : ℝ) * (homogeneous_approximation * T)) ≤ 300 * ((k : ℝ) ^ 2 * homogeneous_approximation * T) := by
      nlinarith only [mul_le_mul_of_nonneg_right degree_le_x (by positivity : (0 : ℝ) ≤ homogeneous_approximation * T), h_nonneg_22]
    have h2 : 3 * ((k : ℝ) * e₁) ≤ 100 * ((k : ℝ) ^ 2 * homogeneous_approximation * T) * e₁ := by
      have h3 : (k : ℝ) * e₁ ≤ (k : ℝ) ^ 2 * e₁ := mul_le_mul_of_nonneg_right degree_le_x h_e1_nonneg
      have h4 : (k : ℝ) ^ 2 * e₁ ≤ (k : ℝ) ^ 2 * (homogeneous_approximation * T) * e₁ := by
        have h5 : 0 ≤ (k : ℝ) ^ 2 * e₁ := by positivity
        nlinarith only [h5, h_lower_bound_21]
      nlinarith only [h3, h4, h_e1_nonneg, h_nonneg_22]
    have reduction_coordinate_height_dichotomy : 100 * ((k : ℝ) ^ 2 * homogeneous_approximation * T) * e₁ + 300 * ((k : ℝ) ^ 2 * homogeneous_approximation * T) =
        100 * (k : ℝ) ^ 2 * (e₁ + 3) * homogeneous_approximation * T := by ring
    nlinarith only [last_component_7, h1, h2, reduction_coordinate_height_dichotomy, h_sum_bound_3, h_approx_nonneg, valuation_subring_integral]
  have h_shifted_eval := h_scaled_bound_12
  have h_main_7 := h_approx_bound_12 h_step_filtration hgi hzi h_ev_eq h_last_map h_place_bound_2 coeff_bound_3
  rw [← h_coe_to_nnreal_3] at h_main_7
  have h_mul_self_sqrt : ∀ v, 2 * k * (lo.toNNReal : ℝ) * (single_weight_integral_sum n (b none) +
      sum_additive_combinatorics_sieve_3 n (fun a : σ₀ => b (some (.inl a)))) - error_bound_expression_additive_combinatorics_sieve homogeneous_approximation T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      norm_from_origin ((derivation_structure_standard_etale_charts v).mk_step_function_data.support_pair (0, 1)) ^ 2 - norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) ^ 2 := by
    intro v
    rw [to_nn_real_coe_eq]
    exact h_special_eigenvector v (derivation_structure_standard_etale_charts v) (coeff_eval_eq v) (evaluation_degree_bound_weighted_homogeneity_evaluation_integral v) (mul_inv_cancel_2 v) (hgl v) (h_eval_vanishes v) (radius_bound v)
  have h_place_height : -(k * (hi.toNNReal : ℝ) * (sum_additive_combinatorics_sieve_3 n (fun b' : σ₁ => b (some (.inr b'))) +
      (single_weight_integral_sum n (b none) + sum_additive_combinatorics_sieve_3 n (fun a : σ₀ => b (some (.inl a)))))) -
      error_bound_expression_additive_combinatorics_sieve homogeneous_approximation T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      (hi.toNNReal : ℝ) * ∑ w', inner_product_form (D.z w') (matrix_block_diagonal_support.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) := by
    rw [h_coe_to_nnreal_3]
    set M := sum_additive_combinatorics_sieve_3 n (fun b' : σ₁ => b (some (.inr b'))) +
      (single_weight_integral_sum n (b none) + sum_additive_combinatorics_sieve_3 n (fun a : σ₀ => b (some (.inl a))))
    have hsum : (k : ℝ) * (-M - 10 * (e₁ + 3) * T) ≤ ∑ w', inner_product_form (D.z w') (matrix_block_diagonal_support.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) := by
      calc (k : ℝ) * (-M - 10 * (e₁ + 3) * T) = ∑ w_sum_bound : Fin k, (-M - 10 * (e₁ + 3) * T) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun w' _ => hneg matrix_block_diagonal_support hb_cast_k w'
    have h1 := mul_le_mul_of_nonneg_left hsum h_ratio_nonneg
    have h2 : hi * ((k : ℝ) * (10 * (e₁ + 3) * T)) ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * homogeneous_approximation * T := by
      have h_ratio_bound_6 : 0 ≤ (e₁ + 3) * T := by
        have : 0 ≤ e₁ + 3 := by linarith only [h_e1_nonneg]
        positivity
      have h3 : hi * (k : ℝ) ≤ homogeneous_approximation * (k : ℝ) ^ 2 :=
        mul_le_mul hhi degree_le_x (by positivity) h_approx_nonneg
      have hpos : 0 ≤ homogeneous_approximation * (k : ℝ) ^ 2 * ((e₁ + 3) * T) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right h3 h_ratio_bound_6, hpos]
    nlinarith only [h1, h2, h_sum_bound_3, h_approx_nonneg, valuation_subring_integral]
  have key := main_lattice_bound_additive_combinatorics_sieve (A := w.A) P from_membership D h_step_filtration derivation_structure_standard_etale_charts hgi hzi h_ev_eq coeff_eval_eq evaluation_degree_bound_weighted_homogeneity_evaluation_integral mul_inv_cancel_2 h_log_ratio to_nnreal_mono hθ h_theta_le_bound_2 h_ratio_in_o
    (fun v => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω => (shift_label X (fun ω => ul v * V (some (.inr j)) ω) ω, T₀ ω))
    ul hul h_busemann_retraction_2 (fun v => effective_transfer_property_holds (ul v)) hq x h_decomp h_is_integral_4 h_last_map h_place_bound_2 coeff_bound_3 hgl h_eval_vanishes radius_bound h_directed hxd h_kronecker z_decomposition h_shifted_eval h_main_7
    h_mul_self_sqrt h_place_height h_y_pow_ne_zero hxn hδ v
  rw [h_coe_to_nnreal_3, to_nn_real_coe_eq] at key
  exact key

end additive_combinatorics_sieve
