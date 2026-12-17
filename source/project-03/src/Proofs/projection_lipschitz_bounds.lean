module

public import Proofs.box_approximation_existence
public import Proofs.outer_measure_properties

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
open normed_smul_metric_space

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ Θ : Type}

theorem boxop_contractive_left (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using shift_isometry x y x y'
theorem boxop_contractive_right (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by simpa using shift_isometry x y x' y
theorem norm_subadditive_sieve_projection_bounds (x y : W.M.F) : norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by simpa [norm_from_origin] using shift_isometry x y 0 0
theorem config_range_convex (Z : product_finite_type → Γ) : katet_metric_space.closed_convex_nonempty {y : W.M.F | stabilizer_of_fixed_point Z y} := (config_range_nonempty_closed Z).1.cone_is_star_convex (config_range_nonempty_closed Z).2
theorem projection_lipschitz_sieve_projection_bounds (Z : product_finite_type → Γ) (u u' : W.M.F) : dist (proj_onto_config_range Z u) (proj_onto_config_range Z u') ≤ dist u u' := by
  simpa [proj_onto_config_range] using (katet_metric_space.proj_lipschitz_one_convex_geometry_busemann (config_range_convex Z)).dist_le_mul u u'
theorem projection_is_fixed_point (Z : product_finite_type → Γ) (u : W.M.F) : stabilizer_of_fixed_point Z (proj_onto_config_range Z u) := katet_metric_space.proj_mem (config_range_convex Z) u
theorem proj_fix_on_measurable {Z : product_finite_type → Γ} {u : W.M.F} (h : stabilizer_of_fixed_point Z u) : proj_onto_config_range Z u = u := katet_metric_space.proj_of_mem_eq_self (config_range_convex Z) h
theorem projection_error_bound (Z : product_finite_type → Γ) (u : W.M.F) : dist u (proj_onto_config_range Z u) ≤ norm_from_origin u :=
  katet_metric_space.proj_le_any_point_in_set (config_range_convex Z) u (config_range_nonempty_closed Z).1.zero
theorem norm_of_map_bounded (u u' : W.M.F) : norm_from_origin (proj_onto_special_set u) ≤ norm_from_origin (proj_onto_special_set u') + dist u u' := by
  have realized_L_lipschitz : dist (proj_onto_special_set u) (proj_onto_special_set u') ≤ dist u u' := by
    simpa [proj_onto_special_set] using (katet_metric_space.proj_lipschitz_one_convex_geometry_busemann (special_set_nonempty_closed_probabilistic_independence_bounds_2.1.cone_is_star_convex special_set_nonempty_closed_probabilistic_independence_bounds_2.2)).dist_le_mul u u'
  have := dist_triangle (proj_onto_special_set u) (proj_onto_special_set u') 0
  unfold norm_from_origin
  linarith
theorem cond_set_closed_add {Z : product_finite_type → Γ} {x y : W.M.F} (hx : stabilizer_of_fixed_point Z x) (hy : stabilizer_of_fixed_point Z y) : stabilizer_of_fixed_point Z (x ⊞₂ y) :=
  (config_range_nonempty_closed Z).1.box x hx y hy
theorem cond_set_closed_smul {Z : product_finite_type → Γ} {x : W.M.F} (hx : stabilizer_of_fixed_point Z x) (c : ℝ≥0) : stabilizer_of_fixed_point Z (c • x) := (config_range_nonempty_closed Z).1.smul c x hx
theorem scaled_element_satisfies_predicate [Fintype Γ] {x : (product_finite_type → Γ) → W.M.F} (h : Eqv x) {E : product_finite_type → Γ} (hE : uniform_random_variable E) {Z : product_finite_type → Δ}
    (morphism_evaluation_at_points : measurable_wrt E Z) (c : ℝ≥0) : stabilizer_of_fixed_point Z (c • x E) := cond_set_closed_smul ((h.holds_operator_norm_indicator_properties hE).mono morphism_evaluation_at_points) c
theorem equivalence_preserved_under_scaling [Fintype Γ] {x : (product_finite_type → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E :=
  fun g E hE => by rw [smul_comm, h g E hE]
theorem le_relation_trivial_bound [Fintype Γ] [AddCommGroup Γ] {x : (product_finite_type → Γ) → W.M.F} (h : Le x (kernel_quotient_path_construction W)) :
    pairwise_approximate_independence 0 x fun E => (1 : ℝ≥0) • kernel_quotient_path_construction W E := by simpa only [one_smul] using instance_size_le_iff.1 h

theorem projection_independent_of_choice {A : product_finite_type → Γ} {B : product_finite_type → Δ} {E : product_finite_type → Θ} (h : Indep B A) (hE : measurable_wrt E A) {u : W.M.F}
    (hu : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B E) u) : proj_onto_config_range A u = proj_onto_config_range E u := cond_exp_invariant_under_equivalence (indep_preserves_equidistribution_under_shift h hE) hE hu

def sum_lo_sq_times (s : Sc) : ℝ := √(Real.binEntropy (s.J⁻¹ ^ 3) + s.J⁻¹ ^ 3 * s.J)
theorem entropy_bound_nonneg (s : Sc) : 0 ≤ sum_lo_sq_times s := Real.sqrt_nonneg _
theorem inverse_j_cubed_upper_bound {s : Sc} (left_kernel_of_one_minus_eps : 2 ≤ s.J) : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
  calc s.J⁻¹ ^ 3 ≤ (2 : ℝ)⁻¹ ^ 3 := by gcongr
    _ ≤ 1 / 2 := by norm_num
theorem dist_localized_maps_bound {s : Sc} (left_kernel_of_one_minus_eps : 2 ≤ s.J) {Z Z' : product_finite_type → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ}
    (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) (hl : Real.log N ≤ s.J)
    (hpr : probability_x (fun ω => Z ω ≠ Z' ω) ≤ s.J⁻¹ ^ 3) : dist (kernel_quotient_path_construction W Z) (kernel_quotient_path_construction W Z') ≤ 2 * sum_lo_sq_times s := by
  have pair_of_fin2 := inverse_j_cubed_upper_bound left_kernel_of_one_minus_eps
  have mutual_info_fano_bound_fintype : ∀ τ : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → √(Real.binEntropy τ + τ * Real.log N) ≤ sum_lo_sq_times s := fun τ h0 hτ => by
    refine Real.sqrt_le_sqrt (add_le_add ?_ (mul_le_mul hτ hl (Real.log_natCast_nonneg N) (h0.trans hτ)))
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hτ, by linarith⟩ hτ
  have swap : H (computable_pair_computable_function_closure_5_2 Z Z') ≤ H (computable_pair_computable_function_closure_5_2 Z' Z) := entropy_monotone_deterministic_map (h'.computable_pair_computable_function_closure_5_2 h) (indep_pair_projection (relation_right_projection _ _) (relation_left_projection _ _))
  have e₁ := (Real.sqrt_le_sqrt (entropy_joint_bound_disagreement h h' hN)).trans (mutual_info_fano_bound_fintype _ (density_nonneg_equidistribution_zeta_properties_2 _) hpr)
  have e₂ := (Real.sqrt_le_sqrt ((sub_le_sub_right swap _).trans (entropy_joint_bound_disagreement h' h hN'))).trans
    (mutual_info_fano_bound_fintype _ (density_nonneg_equidistribution_zeta_properties_2 _) (outer_measure_neq_symmetric Z Z' ▸ hpr))
  linarith [dist_bound_via_join_entropy (W := W) h h']

section Res
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] [Fintype Γ] [AddCommGroup Γ] {s : Sc}
  (left_kernel_of_one_minus_eps : 2 ≤ s.J) (hl : Real.log (Fintype.card Γ) ≤ s.J) {δ : ℝ} {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
  (h : pairwise_approximate_independence δ x fun E => ϱ • kernel_quotient_path_construction W E)
include left_kernel_of_one_minus_eps hl hx h
theorem of_target {E E' : product_finite_type → Γ} (hE : uniform_random_variable E) (h_k_exists_2 : uniform_random_variable E') (hpr : probability_x (fun ω => E ω ≠ E' ω) ≤ s.J⁻¹ ^ 3) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * sum_lo_sq_times s := by
  refine (equicontinuous_dist_bound hx h hE h_k_exists_2 hpr (inverse_j_cubed_upper_bound left_kernel_of_one_minus_eps)).trans ?_
  have : 0 < s.J := by linarith
  unfold sum_lo_sq_times
  gcongr
theorem dist_x_to_projection_bound {E f : product_finite_type → Γ} {V : product_finite_type → Δ} (hE : uniform_random_variable E) (hV : Loc V) (hf : measurable_wrt f V) {τ : ℝ}
    (hpr : probability_x (fun ω => E ω ≠ f ω) ≤ τ) (hτ : τ + τ ≤ s.J⁻¹ ^ 3) :
    dist (x E) (proj_onto_config_range V (x E)) ≤ 2 * δ + 4 * ϱ * sum_lo_sq_times s := by
  refine dist_bound_via_group_action V (x E) fun g hg => ?_
  have normalized_aeval : probability_x (fun ω => loc_rename g E ω ≠ f ω) ≤ τ := by
    have loc : Loc fun ω => E ω ≠ f ω := (hE.1.computable_pair_computable_function_closure_5_2 (hV.pair_is_dependent hf)).comp fun a => a.1 ≠ a.2
    refine le_trans (le_of_eq ?_) ((measure_invariant_under_reindexing g loc).trans_le hpr)
    exact prob_congr_modular_update_probability_2 fun ω => by rw [hf ω (g.1.symm ω) (congrFun hg ω).symm]; rfl
  rw [hx g E hE]
  refine of_target left_kernel_of_one_minus_eps hl hx h (hE.loc_rename g) hE ((prob_union_bound_modular_update_probability_2 normalized_aeval hpr fun ω h₁ h₂ => ?_).trans hτ)
  exact not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)
end Res

variable [W.IsDense]
theorem indep_addition_commute {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') {a y b : W.M.F} (hN : is_nonpositive_on_special_set a) (ha : stabilizer_of_fixed_point Z a)
    (hy : stabilizer_of_fixed_point Z' y) (hb : stabilizer_of_fixed_point Z' b) : a ⊞₂ (y ⊞₂ b) = y ⊞₂ (a ⊞₂ b) := by
  rw [add2_comm y b, (isometry_and_assoc_independent h hN ha hb hy).2, add2_comm]
theorem indep_addition_approx_dist {Γ' : Type} {Z₁ : product_finite_type → Γ'} {Z₂ : product_finite_type → Θ} (h : Indep Z₁ Z₂) {Z : product_finite_type → Γ} {E : product_finite_type → Δ} (morphism_evaluation_at_points : measurable_wrt Z Z₁)
    (hE : measurable_wrt E Z₂) {x y : W.M.F} (hx : stabilizer_of_fixed_point Z₁ x) (hy : stabilizer_of_fixed_point Z₂ y) (hN : is_nonpositive_on_special_set x) (hN₀ : is_nonpositive_on_special_set (proj_onto_config_range Z x)) {D ν : ℝ}
    (hD : norm_from_origin x ≤ D) (hν : norm_from_origin (proj_onto_special_set (proj_onto_config_range E y)) ≤ ν) :
    dist (proj_onto_config_range (computable_pair_computable_function_closure_5_2 Z E) (x ⊞₂ y)) (proj_onto_config_range Z x ⊞₂ proj_onto_config_range E y) ≤ √(2 * D * ν) := by
  refine Real.le_sqrt_of_sq_le ((conditional_expectation_commutation_independent h morphism_evaluation_at_points hE hx hy hN hN₀).trans ?_)
  have := (projection_error_bound Z x).trans hD
  have := (norm_nonneg_normed_cone_structure_2 x).trans hD
  have := norm_nonneg_normed_cone_structure_2 (proj_onto_special_set (proj_onto_config_range E y))
  gcongr

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
