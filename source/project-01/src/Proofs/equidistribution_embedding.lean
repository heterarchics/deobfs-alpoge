module

public import Proofs.equidistribution_independence
public import Proofs.equidistribution_fiber_bounds
public import Proofs.probabilistic_independence_bounds_7
import Proofs.lattice_valuation_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
open normed_smul_metric_space

section zmod_equidistribution_main
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

omit [NeZero q] [NeZero q'] in
theorem existence_independent_extension {s : Sc} (B : Box q q') {E₀ : product_finite_type → ZMod m} (h₀ : zmod_equidistribution_main s E₀ (term_inv B.Y)) :
    ∃ E : product_finite_type → ZMod m, zmod_equidistribution_main s E (term_inv B.Y) ∧ Indep B.X (computable_pair_computable_function_closure_5_2 B.Y E) ∧ ∀ v, loc_rename (B.g v) E = E := by
  classical
  have loc_y : Loc B.Y := ⟨_, depends_on_singleton_modular_update_probability_2 _ _⟩
  have unit : Indep E₀ fun _ => () := ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [probability_x]⟩
  obtain ⟨E, U, hd, hE, -, of_target, lift_to_zmod_p_pow⟩ := extend_independent_field (V := real_span_lie m (term_inv B.Y))
    (loc_y.pair_is_dependent fun _ _ e => by simp only [real_span_lie, term_inv, e]) h₀.1 unit B.I
  have h_finitely_generated_2 : measurable_wrt E (computable_pair_computable_function_closure_5_2 B.Y (prime_homogeneity_conjecture U)) := fun _ _ e => lift_to_zmod_p_pow _ _ <| by
    simp only [computable_pair_computable_function_closure_5_2, real_span_lie, term_inv, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  refine ⟨E, ⟨hE, of_target.trans h₀.2⟩, ?_, fun v => fixing_Z_implies_fixing_E h_finitely_generated_2 (funext fun ω => Prod.ext
    (congrFun (B.seq_j_invariant_toM v) ω) (congrFun (Renaming.renaming_fixes_disjoint (B.multi_poly_index_map v) hd (reindex_depends_on U)) ω))⟩
  refine (indep_of_disjoint_supports_probabilistic_independence_bounds (Z' := computable_pair_computable_function_closure_5_2 B.Y (prime_homogeneity_conjecture U)) (I' := insert (valuation_subring_not_mem_iff q' B.box_nat) U) (depends_on_singleton_modular_update_probability_2 _ _)
    (fun ω ω' h => Prod.ext (depends_on_singleton_modular_update_probability_2 _ _ fun n hn => h n ?_) (reindex_depends_on U fun n hn => h n ?_)) ?_).mono
    measurable_self (indep_pair_projection relation_left_projection h_finitely_generated_2)
  · simp [show n = _ by simpa using hn]
  · simp [Finset.mem_coe.1 hn]
  · rw [Finset.disjoint_singleton_left, Finset.mem_insert, not_or]
    exact ⟨B.ne, Finset.disjoint_left.1 hd (by simp)⟩

theorem prob_union_bound_modular_update_probability_2 {A B C : product_finite_type → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : probability_x A ≤ probability_x B + probability_x C :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | C ω}) h).trans (measureReal_union_le _ _)

omit [NeZero m] in
theorem collision_probability_bound_equidistribution_approximation {X : product_finite_type → ZMod q} {Y : product_finite_type → ZMod q'} {E : product_finite_type → ZMod m} (hX : proper_analytic_action_data X) (hi : Indep X Y) (v : ℕ) :
    probability_x (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠ ((poly_aeval X (fun ω => v * term_inv Y ω) ω).val : ZMod m)) ≤
      probability_x (fun ω => E ω ≠ real_span_lie m (term_inv Y) ω) + v * q' / q := by
  have wrap := small_v_discrepancy_bound (V := fun ω => v * term_inv Y ω) (m := v * q') hX
    (hi.mono measurable_self fun _ _ e => by simp only [term_inv, e]) fun ω => by
      have : ((Y ω).val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt _).le
      simp only [term_inv, Int.cast_mul, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      gcongr
  refine (prob_union_bound_modular_update_probability_2 fun ω h => ?_).trans (add_le_add le_rfl wrap)
  by_contra! e
  have cast := congrArg (Int.cast : ℤ → ZMod m) e.2
  simp only [term_inv, Int.cast_add, Int.cast_mul, Int.cast_natCast] at cast
  exact h (by simp only [e.1, real_span_lie, term_inv, Int.cast_natCast, cast])
end zmod_equidistribution_main

theorem almost_everywhere_independent_extension_bound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ (p : divisibility_constraints_full C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1)) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k), ∃ E : product_finite_type → ZMod ((p.1 : ℕ) ^ n), zmod_equidistribution_main s E (term_inv B.Y) ∧
      Indep B.X (computable_pair_computable_function_closure_5_2 B.Y E) ∧ (∀ v, loc_rename (B.g v) E = E) ∧ ∀ v ≤ s.sc_J_pow_floor C₀ + 1,
      probability_x (fun ω => project_x p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ project_x p.1 n (poly_aeval B.X (fun ω => v * term_inv B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [eventually_X_satisfies_property n (C₀ := C₀) (by omega), parameter_size_constraints_complexity_degree_bounds.hat, eventually_ratio_bound n h₀, eventually_c_le_J 2] with s implies_sieve_eventually hat wrap left_kernel_of_one_minus_eps p k hk B
  obtain ⟨hX, hY, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (B.bool_generator (s.sc_lower_bound_sc_parameter_definitions _ _ _) (s.sc_lower_bound_sc_parameter_definitions _ _ _))
  obtain ⟨E₀, h_disjoint_surj_2⟩ := hat (implies_sieve_eventually _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, residue_field_alg_instance, next_n_formula⟩ := existence_independent_extension B h_disjoint_surj_2
  refine ⟨E, hE, residue_field_alg_instance, next_n_formula, fun v ratio_le_sum_cross => (collision_probability_bound_equidistribution_approximation hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.sc_J_pow_floor C₀ + 1 : ℕ) * (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k : ℝ)) / s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)

theorem dense_map_continuity (n C₀ : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ (p : divisibility_constraints_full C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense]
    (T : bounded_computable_fn W n s.lam s.inv_sq), ∀ j < n, ∀ L L', proper_analytic_action_data L → proper_analytic_action_data L' → probability_x (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [eventually_entropy_bound 2, eventually_log_power_bound n C₀, eventually_and_lam_bound, eventually_c_le_lam 8, eventually_c_le_J 2] with s entropy_bound_expression log ⟨_, hi⟩ hl left_kernel_of_one_minus_eps p W _
    T j hj L L' hL hL' h
  have pair_of_fin2 : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have of_target := equicontinuous_dist_bound (T.h_eqv_measurable j hj).eqv (top_le_preimage_iff_mem.1 (T.q_bounded_by_operator_norm j hj)) hL hL' h pair_of_fin2
  have threshold_power := entropy_bound_expression _ _ (by positivity) le_rfl (log p)
  have small : s.sc_inv_lam_pow_c 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at of_target
  refine of_target.trans (le_trans ?_ (threshold_power.trans small))
  gcongr
  nlinarith

theorem scaling_approximation_bound (n C₀ : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ (p : divisibility_constraints_full C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense]
    (T : bounded_computable_fn W n s.lam s.inv_sq), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂) →
    dist (local_height T j E₁ E₂ c) ((local_height T j E₁ E₂ c).is_unit_dilation a) ≤ s.sc_inv_lam_pow_c 17 := by
  filter_upwards [eventually_dist_bound 17, eventually_and_lam_bound, eventually_t_le_lam_le_J, eventually_c_le_t (1600 * (n + 1))] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := combined_seq_pair_property hE c
  obtain ⟨h₁, h₂, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hL
  have hG : hermitian_norm (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.norm_moment_bound j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : hermitian_norm (local_height T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (sup_det_nonneg _) (by linarith)
    linarith [norm_subadditive_sieve_projection_bounds (T.q j (linear_form_shift E₁ E₂ c)) (epsilon_bound_v2 s.inv_sq s.lam • T.G j E₂), gauss_valuation_smul (epsilon_bound_v2 s.inv_sq s.lam) (T.G j E₂),
      T.cocycle_norm_bound j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √s.t := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.moment_bound j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √s.t * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√s.t * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√s.t * √s.t) := by gcongr; linarith
    _ = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]

theorem distortion_bound : ∀ᶠ s : Sc in good_filter, ∀ {L : Type} [valued_complete_lattice L] (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ≥0), moment_bound_double_factorial x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * hermitian_norm x ^ 2 ≤ a ^ 2 → epsilon_bound_v2 s.inv_sq s.lam * dist x (x.is_unit_dilation a) ≤ s.sc_inv_lam_pow_c 17 := by
  filter_upwards [eventually_dist_bound 19, c_lam_pow_b_w_succ_le_w 2 1 17, eventually_and_lam_bound, eventually_t_le_lam_le_J] with s clip sc_inv_lam_pow_c ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have of_target := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi of_target dist_nonneg (by linarith)).trans (by simpa using sc_inv_lam_pow_c)

theorem parametrized_family_existence {p : ℕ} [Fact p.Prime] [NeZero p] {witness_structure_algebraic_independence_closure : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {lam η : ℝ} (S : dense_embedding_data witness_structure_algebraic_independence_closure n lam η)
    (L : valuation_extension_structure S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0}
    {r : ℕ} {π R : ℝ} (h_threshold_pos : 0 < ϑ) (hν : ultraproduct_transfer_framework ν π) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R)
    (hr : R + ϑ ≤ r * ϑ) (g : ι → equiv_relabeling_as_monodromy_matrix) {w : S.W.M.F} (hw : step_function_bounded_support_probabilistic_independence_bounds w R) {integral_root_selector : witness_structure_algebraic_independence_closure.M.F} (hz : step_function_periodic_bounded integral_root_selector ϑ (r * ϑ))
    {ξ : step_function_structure_entropy_decomposition_determinant L.S} (hξ : L.quadratic_energy_minimizer ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → dist (scaled_frame_vector_probabilistic_independence_bounds_2 witness_structure_algebraic_independence_closure.mass ν ϑ r (fun i => g i • integral_root_selector) σ 0) (S.map_2 (L.eval_bind_one_eq_compose 0 ξ)) ≤
        √(err σ) + dist integral_root_selector (S.map_2 w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := nonempty_admissible_structure witness_structure_algebraic_independence_closure.M witness_structure_algebraic_independence_closure.mass
  have pos : (0 : ℝ) < ϑ := h_threshold_pos
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have width : 2 * (r * ϑ) * π ≤ ϑ := by
    have : r * π ≤ r ^ 3 * π := by gcongr; exact le_self_pow₀ hr₁ (by norm_num)
    nlinarith
  have digit_weight : ∀ i, step_function_periodic_bounded (g i • integral_root_selector) ϑ (r * ϑ) := fun i => (group_action_preserves_conditions (g i)).2 hz
  have range : ∀ i, step_function_bounded_support_probabilistic_independence_bounds (g i • w) R := fun i => (group_action_preserves_conditions (δ := 0) (g i)).1 hw
  have range' : ∀ i, step_function_bounded_support_probabilistic_independence_bounds (S.map_2 (g i • w)) (r * ϑ) := fun i => step_function_bounded_support_probabilistic_independence_bounds.mono (R := R)
    ⟨(congrArg (S.φ.app Unit) (range i).1).trans (map_top _), fun a ha =>
      (congrArg (S.φ.app Unit) ((range i).2 a ha)).trans (map_bot _)⟩ (by linarith)
  obtain ⟨ξ₁, h₁, -⟩ := L'.existence_of_optimal_center hν pos (by positivity) width _ fun i => (digit_weight i).2
  obtain ⟨ξ₂, h₂, -⟩ := L'.existence_of_optimal_center hν pos (by positivity) width _ range'
  obtain ⟨err, e₀, e₁, e₂⟩ := existence_of_error_function witness_structure_algebraic_independence_closure.mass L' h_threshold_pos hν hπ digit_weight h₁
  refine ⟨err, e₀, e₁, fun σ hσ => ?_⟩
  have realized_L_lipschitz : dist ξ₁ ξ₂ ≤ dist integral_root_selector (S.map_2 w) := (h₁.realized_L_lipschitz h₂).trans <|
    Finset.expect_le Finset.univ_nonempty fun i _ => by rw [S.map_preserves_group_action, _root_.dist_smul]
  have compare : dist (S.map_2 (L.eval_bind_one_eq_compose 0 ξ)) (L'.eval_bind_one_eq_compose 0 ξ₂) ≤ 9 * √r * ϑ :=
    homomorphism_preserves_approximation_distance S.W.mass witness_structure_algebraic_independence_closure.mass S.φ S.r_log_bound L L' h_threshold_pos hν hπ hR hr range hξ h₂ 0
  linarith [dist_triangle4_right (scaled_frame_vector_probabilistic_independence_bounds_2 witness_structure_algebraic_independence_closure.mass ν ϑ r (fun i => g i • integral_root_selector) σ 0) (S.map_2 (L.eval_bind_one_eq_compose 0 ξ)) (L'.eval_bind_one_eq_compose 0 ξ₁)
    (L'.eval_bind_one_eq_compose 0 ξ₂), Real.le_sqrt_of_sq_le (e₂ σ hσ 0), L'.shift_is_nonexpansive_integrated_degree_energy_2 0 ξ₁ ξ₂]

end entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
