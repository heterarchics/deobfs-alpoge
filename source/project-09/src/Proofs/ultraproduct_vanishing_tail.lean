module

public import Proofs.weight_compatible_extension
import Proofs.quotient_norm_measure
import Proofs.ultrafilter_limit_section

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {Γ : Type} [Group Γ]

def good_sequence_properties (V x : ℕ → M.F) : Prop :=
  ∀ ε > 0, ∃ A : ℝ, ∀ᶠ d in atTop, ∫ t, (max (|t| - A) 0) ^ 2 ∂difference_measure (x d) (V d) ≤ ε

structure ultraproduct_structure_probabilistic_independence_bounds (a : group_action_on_matroid Γ M) (V : ℕ → M.F) where
  N : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
  mass : N.top_val = 1
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  full_step_window_sub : finite_strict_complete_distance.submodule_morphism M N
  low : (ℕ → M.F) → N.F
  dist_eq_limit_cost : ∀ x y, good_sequence_properties V x → good_sequence_properties V y → dist (low x) (low y) = ultrafilter_limit_ennreal U fun d => transport_cost_probabilistic_independence_bounds (V d) (x d) (y d)
  homogeneous_system_logHeight_bound : ∀ u, full_step_window_sub.to_module_map u = low fun d => u ⊞₂ V d
  b : group_action_on_matroid Γ N
  h_module_map_compat : ∀ g x, good_sequence_properties V x → b.to_module_map g (low x) = low fun d => a.to_module_map g (x d)
  app_window_comm : ∀ g (ι : Type) [Fintype ι] (S : M.Sub ι), (b.hom g).app ι (full_step_window_sub.full_step_window_sub ι S) = full_step_window_sub.full_step_window_sub ι ((a.hom g).app ι S)
  bot : ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
    (∀ᶠ d in atTop, inner_product_form (V d) (map_fiber_function p C z s) ≤ ∑ v ∈ C, inner_product_form (V d) (z v)) →
    full_step_window_sub.to_module_map (map_fiber_function p C z s) = map_fiber_function p C (fun v => full_step_window_sub.to_module_map (z v)) s

private theorem good_sequence_properties.membership_implies_cauchy {V x : ℕ → M.F} (hx : good_sequence_properties V x) {N : ℕ → finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {full_step_window_sub : ∀ d, finite_strict_complete_distance.submodule_morphism M (N d)}
    {V' : ∀ d, (N d).F} (h : ∀ d, finite_strict_complete_distance.isometric_submodule_morphism (full_step_window_sub d) (V d) (V' d)) {𝒰 : Ultrafilter ℕ}
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 fun d => (full_step_window_sub d).to_module_map (x d) ⊞₂ V' d := fun ε hε => by
  obtain ⟨A, hA⟩ := hx (ε ^ 2) (by positivity)
  exact ⟨A.toNNReal, h𝒰 <| hA.mono fun d hd =>
    (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ((quotient_measure_bounds.quotient_truncation_bound (h d) (x d) A).trans hd)⟩

theorem nonempty_ultraproduct_structure (hM : M.top_val = 1) (a : group_action_on_matroid Γ M) (V : ℕ → M.F) (h : ∀ g, ∀ᶠ d in atTop, a.to_module_map g (V d) = V d) :
    Nonempty (ultraproduct_structure_probabilistic_independence_bounds a V) := by
  let H : ℕ → Subgroup Γ := fun d => @MulAction.stabilizer Γ M.F _ (quotient_measure_bounds.toF a).mul_action_instance_group_action_on_points (V d)
  choose N full_step_window_sub V' b edge_point fix r_equivariance_under_sl2z bot using fun d => fixed_point_free_extension_with_weight_compatibility (a.comp (H d).subtype) (V d) fun g => g.2
  have h𝒰 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Ω, ⟨U⟩⟩ := finite_strict_complete_distance.exists_nonempty_module_structure (hyperfilter ℕ) N M.top_val fun d => (full_step_window_sub d).top_val.le
  obtain ⟨B, π, hπ, hB⟩ := quotient_measure_bounds.ultraproduct_subgroup_coherence U H (fun g => h𝒰 (h g)) fun d => quotient_measure_bounds.toF (b d)
  have h_eventually : ∀ g, ∀ᶠ d in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι] (S : M.Sub ι),
      ((b d).hom (π g d)).app ι ((full_step_window_sub d).full_step_window_sub ι S) = (full_step_window_sub d).full_step_window_sub ι ((a.hom g).app ι S) :=
    fun g => (hπ g).mono fun d hd ι _ S =>
      (r_equivariance_under_sl2z d (π g d) ι S).trans (congrArg (fun γ => (full_step_window_sub d).full_step_window_sub ι ((a.hom γ).app ι S)) hd)
  refine ⟨{
    N := Ω
    mass := (U.map_gen_x full_step_window_sub).top_val.trans hM
    U := hyperfilter ℕ
    hU := h𝒰
    full_step_window_sub := U.map_gen_x full_step_window_sub
    low := fun x => U.limit_of_bounded_antitone fun d => (full_step_window_sub d).to_module_map (x d) ⊞₂ V' d
    dist_eq_limit_cost := fun x y hx hy => ?_
    homogeneous_system_logHeight_bound := fun u => ?_
    b := quotient_measure_bounds.mk_pair_from_sigma B
    h_module_map_compat := fun g x hx => ?_
    app_window_comm := fun g ι _ S => (hB g ι _).trans (U.mk_word_eq_of_eq ((h_eventually g).mono fun d hd => hd ι S))
    bot := fun C z s hz => quotient_measure_bounds.ultrafilter_limit_commutes_with_section C z s U full_step_window_sub (h𝒰 (hz.mono fun d hd => bot d C z s hd)) }⟩
  · refine (ultrafilter_val_eq_of_equiv ?_).symm
    simpa only [quotient_measure_bounds.quotient_distance_formula (edge_point _)] using (U.limit_submodule_lattice_hom Unit).distance_tendsto (hx.membership_implies_cauchy edge_point h𝒰) (hy.membership_implies_cauchy edge_point h𝒰)
  · simp only [quotient_measure_bounds.low_additive_on_V (edge_point _), U.to_submodule_morphism_coe]
  · refine (U.map_commutes_with_ultrafilter_limit (b := B) (fun d => (b d).log_cubed_bound (π g d)) (hB g Unit) (hx.membership_implies_cauchy edge_point h𝒰)).trans ?_
    refine (U.limit_submodule_lattice_hom Unit).ultrafilter_limit_congr_ultraproduct_limit_completeness_2 ((h_eventually g).mono fun d hd => ?_)
    rw [finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation]
    exact congrArg₂ _ (step_function_structure_entropy_decomposition_determinant.ext (funext fun c => hd Unit _)) (fix d (π g d))

theorem eventually_constant_vanishing {V x : ℕ → M.F} {y y' : M.F} (h : ∀ᶠ d in atTop, difference_measure (x d) (V d) = difference_measure y y') :
    good_sequence_properties V x := fun ε hε => by
  obtain ⟨A, hA⟩ := ((quotient_measure_bounds.tendsto_distance_truncation (quotient_measure_bounds.identity_is_Lp2_gaussian y y')).eventually_le_const hε).exists
  exact ⟨A, h.mono fun d hd => by rwa [hd]⟩
theorem shifted_sequence_vanishing (V : ℕ → M.F) (u : M.F) : good_sequence_properties V fun d => u ⊞₂ V d :=
  eventually_constant_vanishing (.of_forall fun d => quotient_measure_bounds.measure_shift_eq_measure_zero (V d) u)
theorem good_sequence_properties.congr {V x y : ℕ → M.F} (h : good_sequence_properties V x) (e : ∀ᶠ d in atTop, x d = y d) : good_sequence_properties V y := fun ε hε => by
  obtain ⟨A, hA⟩ := h ε hε
  exact ⟨A, (hA.and e).mono fun d hd => hd.2 ▸ hd.1⟩

private theorem cauchy_sequence_exists (V : ℕ → M.F) : good_sequence_properties V V := by simpa only [midpoint_zero_left] using shifted_sequence_vanishing V 0

private theorem good_sequence_properties.cauchy_bounded_distance {V x : ℕ → M.F} (h : good_sequence_properties V x) : ∃ C, ∀ᶠ d in atTop, dist (x d) (V d) ≤ C := by
  obtain ⟨A, hA⟩ := h 1 one_pos
  refine ⟨√(2 * 1 + 2 * A ^ 2 * M.top_val), hA.mono fun d hd => Real.le_sqrt_of_sq_le ?_⟩
  linarith [quotient_measure_bounds.dist_sq_upper_bound_via_tail (x d) (V d) A]

namespace ultraproduct_structure_probabilistic_independence_bounds
variable {a : group_action_on_matroid Γ M} {V : ℕ → M.F} (T : ultraproduct_structure_probabilistic_independence_bounds a V)

private theorem distance_tendsto {x y : ℕ → M.F} (hx : good_sequence_properties V x) (hy : good_sequence_properties V y) :
    Tendsto (fun d => transport_cost_probabilistic_independence_bounds (V d) (x d) (y d)) T.U (𝓝 (dist (T.low x) (T.low y))) := by
  obtain ⟨C, hC⟩ := hx.cauchy_bounded_distance
  obtain ⟨D, hD⟩ := hy.cauchy_bounded_distance
  rw [T.dist_eq_limit_cost x y hx hy]
  refine ultrafilter_limit_tendsto_ultrafilter_limit_completeness (C := C + D) _ (T.hU ((hC.and hD).mono fun d hd => ?_))
  rw [abs_of_nonneg (seminorm_nonneg_probabilistic_independence_bounds _ _ _)]
  linarith [seminorm_le_dist (V d) (x d) (y d), dist_triangle_right (x d) (y d) (V d), hd.1, hd.2]

private theorem limit_of_eventually_constant {f : ℕ → ℝ} {r s : ℝ} (h : Tendsto f T.U (𝓝 s)) (e : ∀ᶠ d in atTop, f d = r) : s = r :=
  tendsto_nhds_unique h (tendsto_const_nhds.congr' (T.hU (e.mono fun _ hd => hd.symm)))

private theorem limit_preserves_inequality_limit_map_properties {f g : ℕ → ℝ} {r s : ℝ} (h : Tendsto f T.U (𝓝 r)) (h' : Tendsto g T.U (𝓝 s))
    (e : ∀ᶠ d in atTop, f d ≤ g d) : r ≤ s := le_of_tendsto_of_tendsto h h' (T.hU e)

theorem low_respects_eventual_equality {x y : ℕ → M.F} (h : good_sequence_properties V x) (e : ∀ᶠ d in atTop, x d = y d) : T.low x = T.low y :=
  dist_eq_zero.1 <| T.limit_of_eventually_constant (T.distance_tendsto h (h.congr e)) <| e.mono fun d hd =>
    le_antisymm (by simpa only [hd, dist_self] using seminorm_le_dist (V d) (y d) (y d)) (seminorm_nonneg_probabilistic_independence_bounds _ _ _)
theorem low_of_V_is_zero : T.low V = 0 := by simpa only [midpoint_zero_left, finite_strict_complete_distance.submodule_morphism.smul_preserves_zero] using (T.homogeneous_system_logHeight_bound 0).symm
theorem action_commutes_with_limit (g : Γ) (u : M.F) : T.b.to_module_map g (T.full_step_window_sub.to_module_map u) = T.full_step_window_sub.to_module_map (a.to_module_map g u) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun c => T.app_window_comm g Unit (u.step c))

private theorem tendsto_evaluation_at_limit {x : ℕ → M.F} (h : good_sequence_properties V x) :
    Tendsto (fun d => dist (x d) (V d)) T.U (𝓝 (norm_from_origin (T.low x))) := by
  simpa only [quotient_measure_bounds.V_x_V_eq_dist, T.low_of_V_is_zero, norm_from_origin] using T.distance_tendsto h (cauchy_sequence_exists V)

theorem shifted_vector_norm_formula {x : ℕ → M.F} (h : good_sequence_properties V x) {r : ℝ} (e : ∀ᶠ d in atTop, dist (x d) (V d) = r) :
    norm_from_origin (T.low x) = r := T.limit_of_eventually_constant (T.tendsto_evaluation_at_limit h) e

private theorem inner_product_tendsto {x : ℕ → M.F} (hx : good_sequence_properties V x) (u : M.F) :
    Tendsto (fun d => (dist (x d) (V d) ^ 2 + norm_from_origin u ^ 2 - transport_cost_probabilistic_independence_bounds (V d) (x d) (u ⊞₂ V d) ^ 2) / 2) T.U
      (𝓝 (inner_product_form (T.low x) (T.full_step_window_sub.to_module_map u))) := by
  rw [inner_product_form, finite_strict_complete_distance.submodule_morphism.norm_preserved_under_partial_spectral_sum, T.homogeneous_system_logHeight_bound]
  exact ((((T.tendsto_evaluation_at_limit hx).pow 2).add_const _).sub ((T.distance_tendsto hx (shifted_sequence_vanishing V u)).pow 2)).div_const 2

theorem inner_product_inequality_limit_limit_map_properties_2 {x : ℕ → M.F} (hx : good_sequence_properties V x) (u : M.F) {r : ℝ}
    (h : ∀ᶠ d in atTop, r ≤ inner_product_form (x d) u - inner_product_form (V d) u) : r ≤ inner_product_form (T.low x) (T.full_step_window_sub.to_module_map u) :=
  T.limit_preserves_inequality_limit_map_properties tendsto_const_nhds (T.inner_product_tendsto hx u) (h.mono fun _ hd => hd.trans (quotient_measure_bounds.difference_bound_quotient_measure_bounds _ _ _))
theorem eventually_constant_limit {x : ℕ → M.F} (h : good_sequence_properties V x) {r : ℝ} (e : ∀ᶠ d in atTop, (x d).step_mean - (V d).step_mean = r) :
    (T.low x).step_mean = r := by
  have key : ∀ c : ℝ, c * r ≤ c * (T.low x).step_mean := fun c => by
    have := T.inner_product_inequality_limit_limit_map_properties_2 h (step_function_structure_entropy_decomposition_determinant.const c) (r := c * r) <| e.mono fun d hd => by
      rw [dist_symm_normed_cone_structure, dist_symm_normed_cone_structure (V d), step_function_structure_entropy_decomposition_determinant.pairing_const_left, step_function_structure_entropy_decomposition_determinant.pairing_const_left, ← hd, mul_sub]
    rwa [finite_strict_complete_distance.submodule_morphism.to_module_map, step_function_structure_entropy_decomposition_determinant.map_const_is_const, dist_symm_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.pairing_const_left] at this
  linarith [key 1, key (-1)]
theorem additive_norm_implies_isometry {u u' : M.F} (h : ∀ᶠ d in atTop, inner_product_form (V d) (u ⊞₂ u') = inner_product_form (V d) u + inner_product_form (V d) u') :
    dist (T.full_step_window_sub.to_module_map u) (T.full_step_window_sub.to_module_map u') = dist u u' ∧ T.full_step_window_sub.to_module_map (u ⊞₂ u') = T.full_step_window_sub.to_module_map u ⊞₂ T.full_step_window_sub.to_module_map u' := by
  have iso : dist (T.full_step_window_sub.to_module_map u) (T.full_step_window_sub.to_module_map u') = dist u u' := by
    rw [T.homogeneous_system_logHeight_bound, T.homogeneous_system_logHeight_bound]
    exact T.limit_of_eventually_constant (T.distance_tendsto (shifted_sequence_vanishing V u) (shifted_sequence_vanishing V u')) (h.mono fun _ => quotient_measure_bounds.shifted_eq_dist)
  exact ⟨iso, step_function_structure_entropy_decomposition_determinant.dist_preserving_implies_add_hom _ _ _ iso⟩
theorem limit_map_preserves_smul (c : ℝ≥0) (u : M.F) : T.full_step_window_sub.to_module_map (c • u) = c • T.full_step_window_sub.to_module_map u := T.full_step_window_sub.group_action_smul_linear c u
theorem quotient_distance_formula {x y : ℕ → M.F} (hx : good_sequence_properties V x) (hy : good_sequence_properties V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, inner_product_form (V d) (x d ⊞₂ y d) = inner_product_form (V d) (x d) + inner_product_form (V d) (y d) ∧ dist (x d) (y d) = r) :
    dist (T.low x) (T.low y) = r :=
  T.limit_of_eventually_constant (T.distance_tendsto hx hy) (h.mono fun _ hd => (quotient_measure_bounds.eq_dist_under_additivity hd.1).trans hd.2)
theorem low_preserves_dist_bound {x y : ℕ → M.F} (hx : good_sequence_properties V x) (hy : good_sequence_properties V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, dist (x d) (y d) ≤ r) : dist (T.low x) (T.low y) ≤ r :=
  T.limit_preserves_inequality_limit_map_properties (T.distance_tendsto hx hy) tendsto_const_nhds (h.mono fun _ hd => (seminorm_le_dist _ _ _).trans hd)
theorem low_additive_on_V {x y z : ℕ → M.F} (hx : good_sequence_properties V x) (hy : good_sequence_properties V y) (hz : good_sequence_properties V z)
    (h : ∀ᶠ d in atTop, inner_product_form (V d) (x d ⊞₂ y d) = inner_product_form (V d) (x d) + inner_product_form (V d) (y d) ∧ x d ⊞₂ y d = z d ⊞₂ V d) :
    T.low x ⊞₂ T.low y = T.low z := by
  have norm : norm_from_origin (T.low z) ^ 2 = norm_from_origin (T.low x ⊞₂ T.low y) ^ 2 := by
    have lim := ((((T.tendsto_evaluation_at_limit hx).pow 2).const_mul 2).add (((T.tendsto_evaluation_at_limit hy).pow 2).const_mul 2)).sub
      ((T.distance_tendsto hx hy).pow 2)
    have := tendsto_nhds_unique_of_eventuallyEq ((T.tendsto_evaluation_at_limit hz).pow 2) lim <| T.hU <| h.mono fun d hd => by
      simp only [quotient_measure_bounds.eq_dist_under_additivity hd.1]
      exact quotient_measure_bounds.parallelogram_law_under_decomposition hd.1 hd.2
    rw [this, norm_add_sq_x, dist_sq_formula_geodesic_square_embedding]
    ring
  have h₁ : dist (T.low z) (T.low x) ≤ norm_from_origin (T.low y) :=
    T.limit_preserves_inequality_limit_map_properties (T.distance_tendsto hz hx) (T.tendsto_evaluation_at_limit hy) (h.mono fun _ hd => quotient_measure_bounds.z_x_le_dist_y_V hd.2)
  have h₂ : dist (T.low z) (T.low y) ≤ norm_from_origin (T.low x) :=
    T.limit_preserves_inequality_limit_map_properties (T.distance_tendsto hz hy) (T.tendsto_evaluation_at_limit hx)
      (h.mono fun _ hd => quotient_measure_bounds.z_x_le_dist_y_V ((add2_comm _ _).trans hd.2))
  refine (midpoint_eq_of_diam_bound ?_ ?_).symm
  · exact (pow_left_inj₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _) two_ne_zero).1 norm |>.le
  · have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
    have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
    rw [dist_sq_formula_geodesic_square_embedding] at h₃ h₄
    linarith
theorem low_adds_constant {x : ℕ → M.F} {u : M.F} (hx : good_sequence_properties V x) (hz : good_sequence_properties V fun d => x d ⊞₂ u)
    (h : ∀ᶠ d in atTop, inner_product_form (V d) (x d ⊞₂ u) = inner_product_form (V d) (x d) + inner_product_form (V d) u) :
    T.low x ⊞₂ T.full_step_window_sub.to_module_map u = T.low fun d => x d ⊞₂ u := by
  rw [T.homogeneous_system_logHeight_bound]
  refine T.low_additive_on_V hx (shifted_sequence_vanishing V u) hz (h.mono fun d hd => ?_)
  have e : x d ⊞₂ (u ⊞₂ V d) = x d ⊞₂ u ⊞₂ V d := by
    simpa only [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, infop_zero_right, zero_add, one_smul] using translation_composition (V d) (x d) u hd 0 1
  exact ⟨by rw [e, quotient_measure_bounds.inner_infop_first_arg, quotient_measure_bounds.inner_infop_first_arg, hd, add_assoc], e⟩
theorem constant_preserves_relation {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ᶠ d in atTop, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (V d)) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (T.full_step_window_sub.to_module_map n) (T.full_step_window_sub.to_module_map n') ∧ (∀ u, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' u → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (T.full_step_window_sub.to_module_map n) (T.full_step_window_sub.to_module_map n') (T.full_step_window_sub.to_module_map u)) ∧
    ∀ x, good_sequence_properties V x → (∀ᶠ d in atTop, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (x d)) → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (T.full_step_window_sub.to_module_map n) (T.full_step_window_sub.to_module_map n') (T.low x) := by
  have zero : n ⊞₂ n' = 0 := h
  have H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (T.full_step_window_sub.to_module_map n) (T.full_step_window_sub.to_module_map n') := by
    have := (T.additive_norm_implies_isometry (u := n) (u' := n') <| hk.mono fun d hd => by
      rw [zero, inner_zero_left_normed_cone_structure_2, (h.step_decomposition_iff _).1 hd]).2
    rw [zero, finite_strict_complete_distance.submodule_morphism.smul_preserves_zero] at this
    exact this.symm
  refine ⟨H_dominates_image, fun u hu => (H_dominates_image.step_decomposition_iff _).2 (le_antisymm (H_dominates_image.mirror_inner_product_nonpos _) ?_),
    fun x hx hx' => (H_dominates_image.step_decomposition_iff _).2 (le_antisymm (H_dominates_image.mirror_inner_product_nonpos _) ?_)⟩
  · linarith [(h.step_decomposition_iff _).1 hu, T.full_step_window_sub.mirror_inner_product_nonpos u n, T.full_step_window_sub.mirror_inner_product_nonpos u n']
  · refine T.limit_preserves_inequality_limit_map_properties tendsto_const_nhds ((T.inner_product_tendsto hx n).add (T.inner_product_tendsto hx n')) ?_
    filter_upwards [hk, hx'] with d h₁ h₂
    linarith [(h.step_decomposition_iff _).1 h₁, (h.step_decomposition_iff _).1 h₂, quotient_measure_bounds.difference_bound_quotient_measure_bounds (V d) (x d) n, quotient_measure_bounds.difference_bound_quotient_measure_bounds (V d) (x d) n']
end ultraproduct_structure_probabilistic_independence_bounds

end entropy_decomposition_determinant.probabilistic_independence_bounds
