module

public import Proofs.equivariant_embedding_sum
import Proofs.shifted_measure_distance
import Proofs.filtration_limit_evaluation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} {Γ : Type} [Group Γ]

def good_sequence_properties (V x : ℕ → M.F) : Prop :=
  ∀ ε > 0, ∃ A : ℝ, ∀ᶠ d in atTop, ∫ t, (max (|t| - A) 0) ^ 2 ∂difference_measure (x d) (V d) ≤ ε

structure ultrapower_structure (a : group_action_on_matroid Γ M) (V : ℕ → M.F) where
  N : finite_strict_complete_distance.{0} (positive_valuation_set p)
  mass : N.lift_sum_formula = 1
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  to_onnf_abbrev : finite_strict_complete_distance.chain_transfer_class M N
  low : (ℕ → M.F) → N.F
  dist_eq_limit_cost : ∀ x y, good_sequence_properties V x → good_sequence_properties V y →
    dist (low x) (low y) = ultrafilter_limit_ennreal U fun d => shifted_distance_infimum (V d) (x d) (y d)
  nonzero_determinant_implies_nonzero_low_vector : ∀ u, to_onnf_abbrev.to_module_map u = low fun d => u ⊞₂ V d
  b : group_action_on_matroid Γ N
  h_module_map_compat : ∀ g x, good_sequence_properties V x → b.to_module_map g (low x) = low fun d => a.to_module_map g (x d)
  app_window_comm : ∀ g (ι : Type) [Fintype ι] (S : M.Sub ι),
    (b.hom g).app ι (to_onnf_abbrev.to_onnf_abbrev ι S) = to_onnf_abbrev.to_onnf_abbrev ι ((a.hom g).app ι S)
  bot : ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
    (∀ᶠ d in atTop, fin_sum_inclusion (V d) (fibonacci_map_zmod_p p C z s) ≤ ∑ v ∈ C, fin_sum_inclusion (V d) (z v)) →
    to_onnf_abbrev.to_module_map (fibonacci_map_zmod_p p C z s) = fibonacci_map_zmod_p p C (fun v => to_onnf_abbrev.to_module_map (z v)) s

theorem ultrapower_existence (hM : M.lift_sum_formula = 1) (a : group_action_on_matroid Γ M) (V : ℕ → M.F)
    (h : ∀ g, ∀ᶠ d in atTop, a.to_module_map g (V d) = V d) : Nonempty (ultrapower_structure a V) := by
  let H : ℕ → Subgroup Γ := fun d =>
    @MulAction.stabilizer Γ M.F _ (quotient_measure_bounds.toF a).mul_action_instance_group_action_on_points (V d)
  choose N to_onnf_abbrev V' b edge_point fix r_equivariance_under_sl2z bot using fun d =>
    equivariant_embedding_preserves_sum (a.comp (H d).subtype) (V d) fun g => g.2
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Ω, ⟨U⟩⟩ := finite_strict_complete_distance.ultraproduct_existence 𝒰 N M.lift_sum_formula fun d => (to_onnf_abbrev d).lift_sum_formula.le
  obtain ⟨B, π, hπ, hB⟩ :=
    quotient_measure_bounds.ultrafilter_group_extension U H (fun g => h𝒰 (h g)) fun d => quotient_measure_bounds.toF (b d)
  have scaled_sequence_is_cauchy : ∀ x, good_sequence_properties V x → step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 fun d => (to_onnf_abbrev d).to_module_map (x d) ⊞₂ V' d := fun x hx ε hε => by
    obtain ⟨A, hA⟩ := hx (ε ^ 2) (by positivity)
    refine ⟨A.toNNReal,
      h𝒰 (hA.mono fun d hd => (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_)⟩
    rw [step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared, quotient_measure_bounds.of_shifted_measure (edge_point d)]
    exact (integral_mono (quotient_measure_bounds.integrability_of_shifted_cdf_minus_indicator (quotient_measure_bounds.identity_mem_lp2_geodesic_measure _ _) _)
      (quotient_measure_bounds.integrability_of_shifted_cdf_minus_indicator (quotient_measure_bounds.identity_mem_lp2_geodesic_measure _ _) A) fun t =>
        pow_le_pow_left₀ (le_max_right _ _)
          (max_le_max (by linarith [Real.le_coe_toNNReal A]) le_rfl) 2).trans hd
  refine ⟨{ N := Ω
            mass := tendsto_nhds_unique U.ultraproduct_tendsto
              (tendsto_const_nhds.congr fun d => ((to_onnf_abbrev d).lift_sum_formula.trans hM).symm)
            U := 𝒰, hU := h𝒰, to_onnf_abbrev := U.map_gen_x to_onnf_abbrev
            low := fun x => U.ultralimit fun d => (to_onnf_abbrev d).to_module_map (x d) ⊞₂ V' d
            dist_eq_limit_cost := fun x y hx hy => ((((U.ultraproduct_submodule_lattice_hom Unit).lift_distance_convergence (scaled_sequence_is_cauchy x hx) (scaled_sequence_is_cauchy y hy)).congr
              fun d => quotient_measure_bounds.dist_low_squared_formula (edge_point d) (x d) (y d)).limUnder_eq).symm
            nonzero_determinant_implies_nonzero_low_vector := fun u => (U.cone_map_eq_cofinite_map to_onnf_abbrev u).trans
              (congrArg U.ultralimit (funext fun d => (quotient_measure_bounds.double_quotient_identity (edge_point d) u).symm))
            b := ⟨B.togroup_action_on_matroid, B.theta_log_map⟩
            h_module_map_compat := fun g x hx => ?_
            app_window_comm := fun g ι _ S => ?_
            bot := fun C z s hV => quotient_measure_bounds.filter_limit_commutes_with_evaluation C z s U to_onnf_abbrev
              (h𝒰 (hV.mono fun d hd => bot d C z s hd)) }⟩
  · refine (U.ultra_limit_torsion_action_formula (b := B) (φ := fun d => (b d).hom (π g d)) (fun d => (b d).theta_log_map _)
      (hB g Unit) (scaled_sequence_is_cauchy x hx)).trans
        ((U.ultraproduct_submodule_lattice_hom Unit).ultralimit_respects_ae_equality ((hπ g).mono fun d hd => ?_))
    generalize π g d = k at hd ⊢; subst hd
    rw [finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation]
    exact congrArg₂ (· ⊞₂ ·) (step_function_structure_entropy_decomposition_determinant.ext (funext fun c => r_equivariance_under_sl2z d k Unit _)) (fix d k)
  · rw [U.product_module_hom_apply, U.product_module_hom_apply]
    refine (hB g ι _).trans (U.quotient_congruence ((hπ g).mono fun d hd => ?_))
    generalize π g d = k at hd ⊢; subst hd
    exact r_equivariance_under_sl2z d k ι S

theorem eventually_constant_implies_membership {V x : ℕ → M.F} {y y' : M.F}
    (h : ∀ᶠ d in atTop, difference_measure (x d) (V d) = difference_measure y y') : good_sequence_properties V x := fun ε hε => by
  obtain ⟨A, hA⟩ := ((quotient_measure_bounds.tendsto_dist_to_ball (quotient_measure_bounds.identity_mem_lp2_geodesic_measure y y')).eventually
    (ge_mem_nhds hε)).exists
  exact ⟨A, h.mono fun d hd => hd ▸ hA⟩

theorem box_sum_membership (V : ℕ → M.F) (u : M.F) : good_sequence_properties V fun d => u ⊞₂ V d :=
  eventually_constant_implies_membership (Eventually.of_forall fun d => quotient_measure_bounds.geodesic_measure_translation_invariance (V d) u)

theorem good_sequence_properties.congr {V x y : ℕ → M.F} (h : good_sequence_properties V x) (e : ∀ᶠ d in atTop, x d = y d) : good_sequence_properties V y :=
  fun ε hε => (h ε hε).imp fun _ hA => (hA.and e).mono fun _ ⟨hd, hxy⟩ => hxy ▸ hd

namespace ultrapower_structure

variable {a : group_action_on_matroid Γ M} {V : ℕ → M.F} (T : ultrapower_structure a V)

private theorem asymptotic_bounded_distance {x : ℕ → M.F} (hx : good_sequence_properties V x) :
    ∃ C : ℝ, ∀ᶠ d in atTop, dist (x d) (V d) ≤ C := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨3 + 2 * A ^ 2 * M.lift_sum_formula, hA.mono fun d hd => ?_⟩
  nlinarith [quotient_measure_bounds.dist_sq_bound_via_truncated_integral (x d) (V d) A, sq_nonneg (dist (x d) (V d) - 1)]

private theorem angle_converges_to_limit_angle {x y : ℕ → M.F} (hx : good_sequence_properties V x) (hy : good_sequence_properties V y) :
    Tendsto (fun d => shifted_distance_infimum (V d) (x d) (y d)) T.U (𝓝 (dist (T.low x) (T.low y))) := by
  obtain ⟨C, hC⟩ := asymptotic_bounded_distance hx
  obtain ⟨C', hC'⟩ := asymptotic_bounded_distance hy
  rw [T.dist_eq_limit_cost x y hx hy]
  refine tendsto_to_supremum T.U (C := C + C') (T.hU ((hC.and hC').mono fun d hd => ?_))
  rw [abs_of_nonneg (busemann_nonneg _ _ _)]
  exact (busemann_triangle_ineq _ _ _ _).trans (add_le_add ((busemann_le_dist _ _ _).trans hd.1)
    ((busemann_le_dist _ _ _).trans (by rw [dist_comm]; exact hd.2)))

theorem limit_of_reference_is_zero : T.low V = 0 := by
  simpa only [midpoint_zero_left, finite_strict_complete_distance.chain_transfer_class.determinant_zero] using (T.nonzero_determinant_implies_nonzero_low_vector 0).symm

private theorem distance_converges_to_limit_distance {x : ℕ → M.F} (hx : good_sequence_properties V x) :
    Tendsto (fun d => dist (x d) (V d)) T.U (𝓝 (p_adic_norm_formula (T.low x))) := by
  have e := angle_converges_to_limit_angle T hx
    ((box_sum_membership V 0).congr (.of_forall fun d => midpoint_zero_left (V d)))
  rw [T.limit_of_reference_is_zero] at e
  simpa only [quotient_measure_bounds.busemann_eq_dist_under_additivity (quotient_measure_bounds.inner_op_left _ _), p_adic_norm_formula] using e

private theorem law_of_cosines_limit {x : ℕ → M.F} (hx : good_sequence_properties V x) (u : M.F) :
    Tendsto (fun d => (dist (x d) (V d) ^ 2 + p_adic_norm_formula u ^ 2 - shifted_distance_infimum (V d) (x d) (u ⊞₂ V d) ^ 2) / 2)
      T.U (𝓝 (fin_sum_inclusion (T.low x) (T.to_onnf_abbrev.to_module_map u))) := by
  rw [fin_sum_inclusion, finite_strict_complete_distance.chain_transfer_class.determinant_preserves_norm, T.nonzero_determinant_implies_nonzero_low_vector u]
  exact ((((distance_converges_to_limit_distance T hx).pow 2).add_const _).sub
    ((angle_converges_to_limit_angle T hx (box_sum_membership V u)).pow 2)).div_const 2

theorem group_action_commutes_with_limit (g : Γ) (u : M.F) : T.b.to_module_map g (T.to_onnf_abbrev.to_module_map u) = T.to_onnf_abbrev.to_module_map (a.to_module_map g u) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun t => T.app_window_comm g Unit (u.step t))

theorem norm_sq_of_shifted_projection {x : ℕ → M.F} (h : good_sequence_properties V x) {r : ℝ} (e : ∀ᶠ d in atTop, dist (x d) (V d) = r) :
    p_adic_norm_formula (T.low x) = r :=
  tendsto_nhds_unique (distance_converges_to_limit_distance T h)
    (tendsto_const_nhds.congr' ((e.filter_mono T.hU).mono fun _ hd => hd.symm))

theorem inner_product_inequality_limit_limit_map_properties_3 {x : ℕ → M.F} (hx : good_sequence_properties V x) (u : M.F) {r : ℝ}
    (h : ∀ᶠ d in atTop, r ≤ fin_sum_inclusion (x d) u - fin_sum_inclusion (V d) u) : r ≤ fin_sum_inclusion (T.low x) (T.to_onnf_abbrev.to_module_map u) :=
  ge_of_tendsto (law_of_cosines_limit T hx u)
    ((h.filter_mono T.hU).mono fun d hd => hd.trans (quotient_measure_bounds.busemann_difference_inequality (V d) (x d) u))

theorem preserved_under_asymptotic {x : ℕ → M.F} (h : good_sequence_properties V x) {r : ℝ}
    (e : ∀ᶠ d in atTop, (x d).step_mean - (V d).step_mean = r) : (T.low x).step_mean = r := by
  have k : ∀ c : ℝ, T.to_onnf_abbrev.to_module_map (step_function_structure_entropy_decomposition_determinant.const c) = step_function_structure_entropy_decomposition_determinant.const c := fun c => step_function_structure_entropy_decomposition_determinant.f_preserves_const _ _ _ c
  have analytic_bilinear_contdiff : ∀ (z : M.F) (c : ℝ), fin_sum_inclusion z (step_function_structure_entropy_decomposition_determinant.const c) = c * z.step_mean := fun z c => by
    rw [hermitian_trace_form_symmetric, step_function_structure_entropy_decomposition_determinant.pairing_const_left]
  have a1 := T.inner_product_inequality_limit_limit_map_properties_3 h (step_function_structure_entropy_decomposition_determinant.const 1) (r := r) (e.mono fun d hd => by rw [analytic_bilinear_contdiff, analytic_bilinear_contdiff]; linarith)
  have a2 :=
    T.inner_product_inequality_limit_limit_map_properties_3 h (step_function_structure_entropy_decomposition_determinant.const (-1)) (r := -r) (e.mono fun d hd => by rw [analytic_bilinear_contdiff, analytic_bilinear_contdiff]; linarith)
  rw [k, hermitian_trace_form_symmetric, step_function_structure_entropy_decomposition_determinant.pairing_const_left] at a1 a2
  linarith

theorem additive_inner_product_preserves_metric_and_group {u u' : M.F} (h : ∀ᶠ d in atTop, fin_sum_inclusion (V d) (u ⊞₂ u') = fin_sum_inclusion (V d) u + fin_sum_inclusion (V d) u') :
    dist (T.to_onnf_abbrev.to_module_map u) (T.to_onnf_abbrev.to_module_map u') = dist u u' ∧
      T.to_onnf_abbrev.to_module_map (u ⊞₂ u') = T.to_onnf_abbrev.to_module_map u ⊞₂ T.to_onnf_abbrev.to_module_map u' := by
  have d1 : dist (T.to_onnf_abbrev.to_module_map u) (T.to_onnf_abbrev.to_module_map u') = dist u u' := by
    rw [T.nonzero_determinant_implies_nonzero_low_vector u, T.nonzero_determinant_implies_nonzero_low_vector u']
    exact tendsto_nhds_unique (angle_converges_to_limit_angle T (box_sum_membership V u) (box_sum_membership V u'))
      (tendsto_const_nhds.congr'
        ((h.filter_mono T.hU).mono fun d hd => (quotient_measure_bounds.busemann_shift_eq_dist_under_additivity hd).symm))
  exact ⟨d1, T.to_onnf_abbrev.equivariant_map_additive (by simp only [fin_sum_inclusion, finite_strict_complete_distance.chain_transfer_class.determinant_preserves_norm, d1])⟩

theorem O_map_smul (c : ℝ≥0) (u : M.F) : T.to_onnf_abbrev.to_module_map (c • u) = c • T.to_onnf_abbrev.to_module_map u := T.to_onnf_abbrev.equivariant_map_smul c u

theorem dist_low_squared_formula {x y : ℕ → M.F} (hx : good_sequence_properties V x) (hy : good_sequence_properties V y) {r : ℝ}
    (h : ∀ᶠ d in atTop,
      fin_sum_inclusion (V d) (x d ⊞₂ y d) = fin_sum_inclusion (V d) (x d) + fin_sum_inclusion (V d) (y d) ∧ dist (x d) (y d) = r) :
    dist (T.low x) (T.low y) = r :=
  tendsto_nhds_unique (angle_converges_to_limit_angle T hx hy) (tendsto_const_nhds.congr'
    ((h.filter_mono T.hU).mono fun _ hd => ((quotient_measure_bounds.busemann_eq_dist_under_additivity hd.1).trans hd.2).symm))

theorem distance_inequality_preserved_in_limit {x y : ℕ → M.F} (hx : good_sequence_properties V x) (hy : good_sequence_properties V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, dist (x d) (y d) ≤ r) : dist (T.low x) (T.low y) ≤ r :=
  le_of_tendsto (angle_converges_to_limit_angle T hx hy)
    ((h.filter_mono T.hU).mono fun _ hd => (busemann_le_dist _ _ _).trans hd)

theorem limit_respects_eventual_equality {x y : ℕ → M.F} (h : good_sequence_properties V x) (e : ∀ᶠ d in atTop, x d = y d) :
    T.low x = T.low y :=
  dist_le_zero.1 (T.distance_inequality_preserved_in_limit h (h.congr e) (e.mono fun d hd => by rw [hd, dist_self]))

theorem double_quotient_identity {x y z : ℕ → M.F} (hx : good_sequence_properties V x) (hy : good_sequence_properties V y) (hz : good_sequence_properties V z)
    (h : ∀ᶠ d in atTop,
      fin_sum_inclusion (V d) (x d ⊞₂ y d) = fin_sum_inclusion (V d) (x d) + fin_sum_inclusion (V d) (y d) ∧ x d ⊞₂ y d = z d ⊞₂ V d) :
    T.low x ⊞₂ T.low y = T.low z := by
  have ta := distance_converges_to_limit_distance T hx
  have tb := distance_converges_to_limit_distance T hy
  have ev := h.filter_mono T.hU
  have hz2 : p_adic_norm_formula (T.low z) ^ 2 =
      2 * p_adic_norm_formula (T.low x) ^ 2 + 2 * p_adic_norm_formula (T.low y) ^ 2 - dist (T.low x) (T.low y) ^ 2 :=
    tendsto_nhds_unique ((distance_converges_to_limit_distance T hz).pow 2)
      ((((ta.pow 2).const_mul 2).add ((tb.pow 2).const_mul 2)).sub
        ((angle_converges_to_limit_angle T hx hy).pow 2) |>.congr' (ev.mono fun d hd => by
          dsimp only; rw [quotient_measure_bounds.busemann_eq_dist_under_additivity hd.1, quotient_measure_bounds.parallelogram_law_busemann hd.1 hd.2]))
  have hn : p_adic_norm_formula (T.low x ⊞₂ T.low y) ^ 2 = p_adic_norm_formula (T.low z) ^ 2 := by rw [norm_sq_expansion, hz2, fin_sum_inclusion]; ring
  have d1 : dist (T.low z) (T.low x) ≤ p_adic_norm_formula (T.low y) :=
    le_of_tendsto_of_tendsto (angle_converges_to_limit_angle T hz hx) tb
      (ev.mono fun d hd => quotient_measure_bounds.busemann_bound_under_decomposition hd.2)
  have d2 : dist (T.low z) (T.low y) ≤ p_adic_norm_formula (T.low x) :=
    le_of_tendsto_of_tendsto (angle_converges_to_limit_angle T hz hy) ta
      (ev.mono fun d hd => quotient_measure_bounds.busemann_bound_under_decomposition ((op_commutativity _ _).trans hd.2))
  refine (op_characterization ((pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 hn).ge ?_).symm
  rw [hn, fin_sum_inclusion, fin_sum_inclusion]
  nlinarith [hn, pow_le_pow_left₀ dist_nonneg d1 2, pow_le_pow_left₀ dist_nonneg d2 2]

theorem low_add_eq_add_low {x : ℕ → M.F} {u : M.F} (hx : good_sequence_properties V x) (hz : good_sequence_properties V fun d => x d ⊞₂ u)
    (h : ∀ᶠ d in atTop, fin_sum_inclusion (V d) (x d ⊞₂ u) = fin_sum_inclusion (V d) (x d) + fin_sum_inclusion (V d) u) :
    T.low x ⊞₂ T.to_onnf_abbrev.to_module_map u = T.low fun d => x d ⊞₂ u := by
  rw [T.nonzero_determinant_implies_nonzero_low_vector u]
  refine T.double_quotient_identity hx (box_sum_membership V u) hz (h.mono fun d hd => ?_)
  have r := add_smul_combine (V d) (x d) u hd 0 1
  simp only [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, one_smul, op_zero_right, zero_add] at r
  refine ⟨?_, r⟩
  rw [r, quotient_measure_bounds.inner_op_left, hd, quotient_measure_bounds.inner_op_left]
  ring

theorem near_standard_preserves_order_and_limit {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ᶠ d in atTop, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (V d)) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (T.to_onnf_abbrev.to_module_map n) (T.to_onnf_abbrev.to_module_map n') ∧
    (∀ u, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' u → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (T.to_onnf_abbrev.to_module_map n) (T.to_onnf_abbrev.to_module_map n') (T.to_onnf_abbrev.to_module_map u)) ∧
    ∀ x, good_sequence_properties V x → (∀ᶠ d in atTop, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (x d)) →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (T.to_onnf_abbrev.to_module_map n) (T.to_onnf_abbrev.to_module_map n') (T.low x) := by
  have h0 : n ⊞₂ n' = 0 := h
  have weight_inverse_exists : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (T.to_onnf_abbrev.to_module_map n) (T.to_onnf_abbrev.to_module_map n') := by
    have g := (T.additive_inner_product_preserves_metric_and_group (u := n) (u' := n') (hk.mono fun d hd => ?_)).2
    · show T.to_onnf_abbrev.to_module_map n ⊞₂ T.to_onnf_abbrev.to_module_map n' = 0
      rw [← g, h0, finite_strict_complete_distance.chain_transfer_class.determinant_zero]
    · rw [h0, (h.bilinear_form_tau_equivalence (V d)).1 hd]; simp [fin_sum_inclusion, p_adic_norm_formula]
  have low : ∀ x, good_sequence_properties V x → (∀ᶠ d in atTop, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (x d)) →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (T.to_onnf_abbrev.to_module_map n) (T.to_onnf_abbrev.to_module_map n') (T.low x) := fun x hx hxk => by
    rw [weight_inverse_exists.bilinear_form_tau_equivalence]
    refine le_antisymm (antipodal_inner_product_nonpos weight_inverse_exists _)
      (ge_of_tendsto ((law_of_cosines_limit T hx n).add (law_of_cosines_limit T hx n'))
        (((hxk.filter_mono T.hU).and (hk.filter_mono T.hU)).mono fun d hd => ?_))
    linarith [quotient_measure_bounds.busemann_difference_inequality (V d) (x d) n, quotient_measure_bounds.busemann_difference_inequality (V d) (x d) n',
      (h.bilinear_form_tau_equivalence _).1 hd.1, (h.bilinear_form_tau_equivalence _).1 hd.2]
  refine ⟨weight_inverse_exists, fun u hu => ?_, low⟩
  rw [T.nonzero_determinant_implies_nonzero_low_vector u]
  exact low _ (box_sum_membership V u) (hk.mono fun d hd => h.between_add_closed hu hd)

end ultrapower_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
