module

public import Proofs.equidistribution_independence_2
public import Proofs.equidistribution_bounds
public import Proofs.perm_group_action_bounds
import Proofs.modular_lintegral_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure (span_depends_on)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Loc
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Loc (pair_relation_base)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Loc
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds (zmod_lift_abs_le_q array_satisfies_property_with_shift indep_of_measurable_left)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (step_function_periodic_bounded c_lam_pow_b_w_succ_le_w nonempty_adic_completion_module independent_extension_with_bound scaled_frame_vector_probabilistic_independence_bounds_3 dist_bound_via_homomorphism_general)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (existence_error_function order_iso_preserves_truncation_and)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms (depends_on_projection add_subadditive_norm)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
open normed_smul_metric_space

section zmod_equidistribution_main
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

omit [NeZero q] [NeZero q'] in
theorem exists_independent_extension_with_invariance {s : Sc} (B : Box q q') {E₀ : saturation_set → ZMod m} (h₀ : zmod_equidistribution_main s E₀ (inv_apply_2 B.Y)) :
    ∃ E : saturation_set → ZMod m, zmod_equidistribution_main s E (inv_apply_2 B.Y) ∧ Indep B.X (pair_height_add B.Y E) ∧ ∀ v, loc_action (B.g v) E = E := by
  obtain ⟨E, U, hd, hu, -, hp, hf⟩ := independent_extension_with_bound (Z := fun _ => ()) (V := real_span_lie m (inv_apply_2 B.Y))
    (Loc.pair_relation_base (Z := B.Y) ⟨_, depends_on_singleton_modular_update_probability_3 _ _⟩ fun ω ω' h => by simp [real_span_lie, inv_apply_2, h]) h₀.1
    ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun _ _ => by simp [probability_x]⟩ B.I
  have hF : measurable_wrt E (pair_height_add B.Y (coordinate_projection_probabilistic_independence_bounds U)) := fun ω ω' h => hf ω ω' (by simp_all [real_span_lie, inv_apply_2, Prod.ext_iff])
  have h_deriv_continuous : Disjoint {trace_JAJA q B.box_dim} ({trace_JAJA q' B.box_nat} ∪ U) := Finset.disjoint_union_right.2
    ⟨Finset.disjoint_singleton.2 B.ne, Finset.disjoint_of_subset_left (by simp) hd⟩
  refine ⟨E, ⟨hu, hp.trans h₀.2⟩, sieve_projection_bounds.indep_of_measurable_left (indep_of_disjoint_index_sets (depends_on_singleton_modular_update_probability_3 _ _)
    (independent_family_measure.span_depends_on (depends_on_singleton_modular_update_probability_3 _ _) (depends_on_projection U)) h_deriv_continuous)
    (indep_pair_transitivity (sieve_projection_bounds.array_satisfies_property_with_shift _ _) hF), fun v => weighted_triple_approximation.stabilizer_preserves_compatible ?_ hF⟩
  show pair_height_add (loc_action (B.g v) B.Y) (loc_action (B.g v) (coordinate_projection_probabilistic_independence_bounds U)) = _
  rw [B.shifted_power_bound, Renaming.renaming_fixes_independent_probabilistic_independence_bounds (B.project_all v) hd (depends_on_projection U)]

theorem measure_subadditivity_union {A B C : saturation_set → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : probability_x A ≤ probability_x B + probability_x C :=
  (measureReal_mono fun ω hω => h ω hω).trans (measureReal_union_le _ _)

omit [NeZero m] in
theorem bound_on_noncollision_probability {X : saturation_set → ZMod q} {Y : saturation_set → ZMod q'} {E : saturation_set → ZMod m} (hX : proper_analytic_action_data X)
    (hi : Indep X Y) (v : ℕ) :
    probability_x (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠
      ((coprimality_of_Z_up X (fun ω => v * inv_apply_2 Y ω) ω).val : ZMod m)) ≤
      probability_x (fun ω => E ω ≠ real_span_lie m (inv_apply_2 Y) ω) + v * q' / q := by
  refine (measure_subadditivity_union fun ω h => ?_).trans (add_le_add le_rfl
    (exceptional_set_degree_bound (V := fun ω => (v : ℤ) * inv_apply_2 Y ω) hX (sieve_projection_bounds.indep_of_measurable_left hi fun ω ω' h => by
      simp [inv_apply_2, h]) fun ω => ?_))
  · by_contra! hc
    have h2 := congrArg (fun z : ℤ => (z : ZMod m)) hc.2
    simp only [inv_apply_2, real_span_lie] at h2 hc ⊢
    push_cast at h2
    exact h (by rw [hc.1]; exact_mod_cast h2.symm)
  · rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (sieve_projection_bounds.zmod_lift_abs_le_q Y ω) (Nat.cast_nonneg v)

end zmod_equidistribution_main

theorem exists_good_extension_with_small_error (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ (p : product_dimension_structure C₀ s.J) (k : ℕ),
    k ≠ 0 → ∀ B : Box (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1)) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k), ∃ E : saturation_set → ZMod ((p.1 : ℕ) ^ n),
      zmod_equidistribution_main s E (inv_apply_2 B.Y) ∧ Indep B.X (pair_height_add B.Y E) ∧ (∀ v, loc_action (B.g v) E = E) ∧ ∀ v ≤ s.sc_J_pow_floor C₀ + 1,
      probability_x (fun ω => lift_zmod_equidistribution_approximation p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠
        lift_zmod_equidistribution_approximation p.1 n (coprimality_of_Z_up B.X (fun ω => v * inv_apply_2 B.Y ω) ω)) ≤ s.J⁻¹ ^ 3 := by
  filter_upwards [eventually_X_satisfies_property n (C₀ := C₀) (by omega), parameter_size_constraints_complexity_degree_bounds.hat, eventually_ratio_le_J_inv_pow4 n h₀, eventually_c_le_J 2]
    with s h_good_regime apply_extension hw left_kernel_of_one_minus_eps p k hk B
  have : ∀ k, NeZero (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) := fun k => ⟨by have := s.sc_field_size_at_least_two n C₀ k; omega⟩
  obtain ⟨hX, hY, hXY⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (B.equiv_extension_preserves_injectivity (s.sc_field_size_at_least_two ..) (s.sc_field_size_at_least_two ..))
  obtain ⟨E₀, h_disjoint_surj_3⟩ := apply_extension (h_good_regime _ B.Y (Nat.le_add_right_of_le (Nat.le_self_pow hk _)) hY) p
  obtain ⟨E, hE, hi, hg⟩ := exists_independent_extension_with_invariance B h_disjoint_surj_3
  refine ⟨E, hE, hi, hg, fun v boolean_component_weight => (bound_on_noncollision_probability hX hXY v).trans ?_⟩
  have hx : s.J⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact left_kernel_of_one_minus_eps)
  have := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 boolean_component_weight)
    (Nat.cast_nonneg (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k))) (Nat.cast_nonneg _)).trans (hw k)
  nlinarith [hE.2, mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ s.J⁻¹ ^ 3)]

theorem closeness_of_dense_maps_under_small_disagreement (n C₀ : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ (p : product_dimension_structure C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense]
    (T : flat_sequence W n s.lam s.inv_sq), ∀ j < n, ∀ L L', proper_analytic_action_data L → proper_analytic_action_data L' →
    probability_x (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 → dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [eventually_entropy_bound 1, eventually_log_pow_le_J n C₀, eventually_sqrt_two_pow_j_inv_le_inv_hundred_and_epsilon_bound, eventually_c_le_J 2, eventually_c_le_lam 8]
    with s hf nonvanishing_log_representation hw left_kernel_of_one_minus_eps hl p W _ T j hj L L' hL hL' hτ
  have hJ' : s.J⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact left_kernel_of_one_minus_eps)
  have hd := equidistribution_distance_bound_probabilistic_independence_bounds (T.h_eqv_measurable j hj).eqv (ϱ := epsilon_bound_v2 s.inv_sq s.lam)
    (fun E E' hE => by rw [T.Q_leq_hom_subgroup j hj E E' hE, dist_self]) hL hL' hτ
    ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans hJ')
  have h1 := hf _ _ (by positivity) le_rfl (nonvanishing_log_representation p)
  have hR := mul_le_mul_of_nonneg_right hw.2 (Real.sqrt_nonneg
    (Real.binEntropy (s.J⁻¹ ^ 3) + s.J⁻¹ ^ 3 * Real.log (((p.1 : ℕ) ^ n : ℕ))))
  have hi : s.lam⁻¹ ≤ 1 / 8 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact hl)
  push_cast [ZMod.card, Sc.sc_inv_lam_pow_c, pow_one] at hd hR h1 ⊢
  nlinarith

theorem dist_bound_for_truncated_map (n C₀ : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ (p : product_dimension_structure C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense]
    (T : flat_sequence W n s.lam s.inv_sq), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 →
    ∀ E₁ E₂ c, proper_analytic_action_data (pair_height_add E₁ E₂) →
    dist (epsilon_lift T j E₁ E₂ c) ((epsilon_lift T j E₁ E₂ c).is_rat_trunc a) ≤ s.sc_inv_lam_pow_c 17 := by
  filter_upwards [eventually_dist_bound 17, eventually_sqrt_two_pow_j_inv_le_inv_hundred_and_epsilon_bound, eventually_c_le_t (1600 * ((n : ℝ) + 1)), eventually_c_le_lam 0, eventually_c_le_t 0]
    with s hc hw alternative_bound_from_bundle_holds hl ht p W _ T j hj a ha ha' E₁ E₂ c h
  have hE := indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair h c)
  have h_gap_strict : p_adic_norm_formula (T.G j E₂) ≤ √(n + 1) := (Real.le_sqrt (norm_nonneg_normed_cone_structure_3 _) (by positivity)).2 (by
    rw [(T.norm_moment_bound j hj.le E₂ hE.2.1).1]
    nlinarith [mul_le_mul_of_nonneg_left hw.1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
      (Nat.cast_le.2 hj.le : (j : ℝ) ≤ n)])
  have hn : p_adic_norm_formula (epsilon_lift T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := (add_subadditive_norm _ _).trans (by
    rw [norm_smul_nnreal]
    nlinarith [T.cocycle_norm_bound j hj _ hE.1, mul_le_mul hw.2 h_gap_strict (norm_nonneg_normed_cone_structure_3 _) (by linarith)])
  have hs : 40 * √(n + 1 : ℝ) ≤ √s.t :=
    (Real.le_sqrt (by positivity) ht).2 (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  have h3 : s.lam * (√s.t * √s.t) = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]
  exact hc _ a (T.moment_bound j hj _ _ (uniformity_scaled_pair h c)) ha' (by
    nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 10 * √s.t),
      mul_le_mul_of_nonneg_left hs (mul_nonneg (by linarith : 0 ≤ s.lam) (Real.sqrt_nonneg s.t))])

theorem dist_bound_for_small_scale : ∀ᶠ s : Sc in good_filter, ∀ {L : Type} [valued_complete_lattice L] (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ≥0), subgaussian_moment_bound x →
    (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * p_adic_norm_formula x ^ 2 ≤ a ^ 2 → epsilon_bound_v2 s.inv_sq s.lam * dist x (x.is_rat_trunc a) ≤ s.sc_inv_lam_pow_c 17 := by
  filter_upwards [eventually_dist_bound 19, eventually_sqrt_two_pow_j_inv_le_inv_hundred_and_epsilon_bound, c_lam_pow_b_w_succ_le_w 2 1 17, eventually_c_le_t 0, eventually_c_le_lam 1]
    with s hc hw hti ht hl L _ x a hx ha h
  have := norm_nonneg_normed_cone_structure_3 x
  have hd := hc x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (pow_le_pow_iff_left₀ (by positivity) a.2 two_ne_zero).1 (by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; norm_num; exact h)
  calc (epsilon_bound_v2 s.inv_sq s.lam : ℝ) * dist x (x.is_rat_trunc a) ≤ 2 * s.lam * s.sc_inv_lam_pow_c 19 :=
        mul_le_mul hw.2 hd dist_nonneg (by linarith)
    _ ≤ s.sc_inv_lam_pow_c 17 := by simpa using hti

theorem error_bound_for_injective_evaluation {p : ℕ} [Fact p.Prime] [NeZero p] {analytic_continuation_data : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {lam η : ℝ}
    (S : dense_embedding_data analytic_continuation_data n lam η) (L : term_znkbkc S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι]
    {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0} {r : ℕ} {π R : ℝ} (h_threshold_pos : 0 < ϑ) (hν : ultraproduct_transfer_framework ν π)
    (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ) (g : ι → equiv_relabeling_as_monodromy_matrix)
    {w : S.W.M.F} (hw : step_function_threshold_probabilistic_independence_bounds w R) {map_to_V : analytic_continuation_data.M.F} (hz : step_function_periodic_bounded map_to_V ϑ (r * ϑ)) {ξ : step_function_structure_entropy_decomposition_determinant L.S}
    (hξ : L.quadratic_energy_minimizer ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) →
        dist (scaled_frame_vector_probabilistic_independence_bounds_3 analytic_continuation_data.mass ν ϑ r (fun i => g i • map_to_V) σ 0) (S.core_morphism_map (L.eval_at_point_integrated_degree_energy 0 ξ)) ≤
        √(err σ) + dist map_to_V (S.core_morphism_map w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := nonempty_adic_completion_module analytic_continuation_data.M analytic_continuation_data.mass
  have h_eval_split_def : (0 : ℝ) < ϑ := h_threshold_pos
  have h_cubic_identity : (r : ℝ) ≤ r ^ 3 := by exact_mod_cast Nat.le_self_pow (by norm_num) r
  have h_two_r_pi : 2 * r * π ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right h_cubic_identity hπ₀]
  have h2 : 2 * (r * (ϑ : ℝ)) * π ≤ ϑ := by nlinarith [mul_le_mul_of_nonneg_left h_two_r_pi h_eval_split_def.le]
  have h2' : 2 * R * π ≤ ϑ := by nlinarith [mul_le_mul_of_nonneg_right hr hπ₀]
  have obtain_decomp : ∀ i, step_function_periodic_bounded (g i • map_to_V) ϑ (r * ϑ) := fun i => (smul_preserves_truncation_and (g i)).2 hz
  have hwr : ∀ i, step_function_threshold_probabilistic_independence_bounds (g i • w) R := fun i => (smul_preserves_truncation_and (g i) (δ := 0)).1 hw
  obtain ⟨w_val_2, ha, -⟩ := L'.chain_has_minimum hν h_eval_split_def (by positivity) h2 _ fun i => (obtain_decomp i).2
  obtain ⟨h_fin_map, hb, -⟩ := L'.chain_has_minimum hν h_eval_split_def hR h2' (fun i => finite_strict_complete_distance.lift_filter_from_submodule S.φ S.theta_log_map (g i • w))
    fun i => (order_iso_preserves_truncation_and _ S.theta_log_map (S.φ.app Unit).map_top' (δ := 0)).1 (hwr i)
  obtain ⟨err, e0, exponential_bound_k_bounded_field_degree_framework, def_adjoint_commutator⟩ := existence_error_function analytic_continuation_data.mass L' h_threshold_pos hν hπ obtain_decomp ha
  refine ⟨err, e0, exponential_bound_k_bounded_field_degree_framework, fun σ hσ => (dist_triangle4 _ (L'.eval_at_point_integrated_degree_energy 0 w_val_2) (L'.eval_at_point_integrated_degree_energy 0 h_fin_map) _).trans ?_⟩
  have d2 : dist (L'.eval_at_point_integrated_degree_energy 0 w_val_2) (L'.eval_at_point_integrated_degree_energy 0 h_fin_map) ≤ dist map_to_V (S.core_morphism_map w) :=
    (L'.shift_is_nonexpansive_integrated_degree_energy_3 0 w_val_2 h_fin_map).trans <| (ha.minimizer_stability hb).trans_eq <| by
      simp only [S.map_preserves_group_smul, _root_.dist_smul]; exact Finset.expect_const Finset.univ_nonempty _
  have d3 : dist (L'.eval_at_point_integrated_degree_energy 0 h_fin_map) (S.core_morphism_map (L.eval_at_point_integrated_degree_energy 0 ξ)) ≤ 9 * √r * ϑ := (dist_comm _ _).trans_le
    (dist_bound_via_homomorphism_general S.W.mass analytic_continuation_data.mass S.φ S.theta_log_map L L' h_threshold_pos hν hπ hR hr hwr hξ hb 0)
  linarith [(le_abs_self _).trans (Real.abs_le_sqrt (def_adjoint_commutator σ hσ 0))]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
