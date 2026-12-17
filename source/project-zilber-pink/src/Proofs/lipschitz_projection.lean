module

public import Proofs.equidistribution_box_approx
public import Proofs.outer_measure_properties

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (entropy_deterministic_map pythagorean_indep_families mapped_G_satisfies_condition entropy_difference_bound_probabilistic_independence_bounds special_set_nonempty_closed_probabilistic_independence_bounds_3 dist_W_triangle_bound)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (dist_bound_independent_pair_projection prob_action_invariant)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds (indep_triple_condition array_satisfies_property_with_shift indep_pair_transitivity Z_satisfies_property_with_shift measure_subadditivity_union outer_measure_neq_symm)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds (density_nonneg_equidistribution_zeta_properties_3)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
open normed_smul_metric_space

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ Θ : Type}

theorem add_right_lipschitz_sieve_projection_bounds (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using shift_preserves_distance_orthogonal_shift_algebra x y x y'
theorem add_left_lipschitz (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using shift_preserves_distance_orthogonal_shift_algebra x y x' y
theorem add_subadditive_norm (x y : W.M.F) : p_adic_norm_formula (x ⊞₂ y) ≤ p_adic_norm_formula x + p_adic_norm_formula y := by
  simpa [p_adic_norm_formula] using shift_preserves_distance_orthogonal_shift_algebra x y 0 0
theorem fiber_measurable_sieve_projection_bounds (Z : saturation_set → Γ) : katet_metric_space.closed_convex_nonempty {y : W.M.F | stabilizer_of_coloring Z y} :=
  (fixed_set_of_cocycle_nonempty_closed Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2
theorem conditional_expectation_is_contraction (Z : saturation_set → Γ) (u u' : W.M.F) : dist (preserves_truncation Z u) (preserves_truncation Z u') ≤ dist u u' := by
  simpa [preserves_truncation] using (katet_metric_space.proj_is_lipschitz_one (fiber_measurable_sieve_projection_bounds (W := W) Z)).dist_le_mul u u'
theorem holds_for_shifted (Z : saturation_set → Γ) (u : W.M.F) : stabilizer_of_coloring Z (preserves_truncation Z u) := katet_metric_space.proj_mem (fiber_measurable_sieve_projection_bounds Z) u
theorem conditional_expectation_fixpoint {Z : saturation_set → Γ} {u : W.M.F} (h : stabilizer_of_coloring Z u) : preserves_truncation Z u = u :=
  katet_metric_space.proj_of_mem_eq_self (fiber_measurable_sieve_projection_bounds Z) h
theorem projection_error_bound (Z : saturation_set → Γ) (u : W.M.F) : dist u (preserves_truncation Z u) ≤ p_adic_norm_formula u :=
  katet_metric_space.proj_minimizes_distance_convex_geometry_busemann (fiber_measurable_sieve_projection_bounds Z) u (fixed_set_of_cocycle_nonempty_closed Z).1.zero
theorem norm_triangle_inequality_via_projection (u u' : W.M.F) : p_adic_norm_formula (proj_onto_set u) ≤ p_adic_norm_formula (proj_onto_set u') + dist u u' := by
  have minimizer_stability : dist (proj_onto_set u) (proj_onto_set u') ≤ dist u u' := by
    simpa [proj_onto_set] using
      (katet_metric_space.proj_is_lipschitz_one ((special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := W.M.F)).1.closed_convex_cone_implies_closed_convex_nonempty special_set_nonempty_closed_probabilistic_independence_bounds_3.2)).dist_le_mul u u'
  exact (dist_triangle _ (proj_onto_set u') 0).trans ((add_comm _ _).trans_le (add_le_add le_rfl minimizer_stability))
theorem predicate_closed_under_addition_sieve_projection_bounds {Z : saturation_set → Γ} {x y : W.M.F} (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z y) : stabilizer_of_coloring Z (x ⊞₂ y) :=
  (fixed_set_of_cocycle_nonempty_closed Z).1.box x hx y hy
theorem measurable_smul_closed {Z : saturation_set → Γ} {x : W.M.F} (hx : stabilizer_of_coloring Z x) (c : ℝ≥0) : stabilizer_of_coloring Z (c • x) :=
  (fixed_set_of_cocycle_nonempty_closed Z).1.smul c x hx
theorem equivariant_smul_measurable [Fintype Γ] {x : (saturation_set → Γ) → W.M.F} (h : Eqv x) {E : saturation_set → Γ} (hE : proper_analytic_action_data E)
    {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt E Z) (c : ℝ≥0) : stabilizer_of_coloring Z (c • x E) :=
  measurable_smul_closed ((h.span_implies hE).mono one_point_weighted_sum_probabilistic_independence_bounds) c
theorem equivariant_smul_preserves_equivariance [Fintype Γ] {x : (saturation_set → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) :
    Eqv fun E => c • x E := fun g E hE => by rw [smul_comm, h g E hE]
theorem le_implies_zero_bound [Fintype Γ] [AddCommGroup Γ] {x : (saturation_set → Γ) → W.M.F} (h : Le x (gamma_condition W)) :
    approx_pair_shift_probabilistic_independence_bounds_2 0 x fun E => (1 : ℝ≥0) • gamma_condition W E := fun E E' hE => by
  simp only [one_smul, h E E' hE, dist_self, le_refl]
theorem independent_conditional_expectation_coincides {A : saturation_set → Γ} {B : saturation_set → Δ} {E : saturation_set → Θ} (h : Indep B A) (hE : measurable_wrt E A)
    {u : W.M.F} (hu : stabilizer_of_coloring (pair_height_add B E) u) : preserves_truncation A u = preserves_truncation E u := mapped_G_satisfies_condition (indep_triple_condition h hE) hE hu

def entropy_bound_function (s : Sc) : ℝ := √(Real.binEntropy (s.J⁻¹ ^ 3) + s.J⁻¹ ^ 3 * s.J)
theorem entropy_bound_nonneg (s : Sc) : 0 ≤ entropy_bound_function s := Real.sqrt_nonneg _
theorem inverse_cubed_bound {s : Sc} (left_kernel_of_one_minus_eps : 2 ≤ s.J) : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
  (pow_le_of_le_one (inv_nonneg.2 (by linarith)) ((inv_anti₀ two_pos left_kernel_of_one_minus_eps).trans (by norm_num))
    (by norm_num)).trans ((inv_anti₀ two_pos left_kernel_of_one_minus_eps).trans_eq (one_div 2).symm)

private theorem entropy_plus_rate_bound {s : Sc} (left_kernel_of_one_minus_eps : 2 ≤ s.J) {q L : ℝ} (h0 : 0 ≤ q) (hq : q ≤ s.J⁻¹ ^ 3)
    (l_pos : 0 ≤ L) (hL : L ≤ s.J) : √(Real.binEntropy q + q * L) ≤ entropy_bound_function s := by
  have h2 := inverse_cubed_bound left_kernel_of_one_minus_eps
  refine Real.sqrt_le_sqrt (add_le_add (Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩
    ⟨h0.trans hq, by linarith⟩ hq) ?_)
  exact (mul_le_mul_of_nonneg_right hq l_pos).trans (mul_le_mul_of_nonneg_left hL (h0.trans hq))
theorem close_local_families_distance_bound {s : Sc} (left_kernel_of_one_minus_eps : 2 ≤ s.J) {Z Z' : saturation_set → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ}
    (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) (hl : Real.log N ≤ s.J)
    (hpr : probability_x (fun ω => Z ω ≠ Z' ω) ≤ s.J⁻¹ ^ 3) : dist (gamma_condition W Z) (gamma_condition W Z') ≤ 2 * entropy_bound_function s := by
  have swap : H (pair_height_add Z Z') ≤ H (pair_height_add Z' Z) :=
    entropy_deterministic_map (h'.pair_height_add h) (indep_pair_transitivity (Z_satisfies_property_with_shift _ _) (array_satisfies_property_with_shift _ _))
  have f := entropy_difference_bound_probabilistic_independence_bounds h h' hN
  have f' := entropy_difference_bound_probabilistic_independence_bounds h' h hN'
  rw [outer_measure_neq_symm] at f'
  have k := fun T (hT : T ≤ _) => (Real.sqrt_le_sqrt hT).trans (entropy_plus_rate_bound left_kernel_of_one_minus_eps (density_nonneg_equidistribution_zeta_properties_3 _) hpr
    (Real.log_natCast_nonneg N) hl)
  linarith [dist_W_triangle_bound (W := W) h h', k _ f, k (H (pair_height_add Z Z') - H Z) (by linarith)]
section Res
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] [Fintype Γ] [AddCommGroup Γ]
  {s : Sc} (left_kernel_of_one_minus_eps : 2 ≤ s.J) (hl : Real.log (Fintype.card Γ) ≤ s.J) {δ : ℝ} {x : (saturation_set → Γ) → W.M.F}
  (hx : Eqv x) {ϱ : ℝ≥0} (h : approx_pair_shift_probabilistic_independence_bounds_2 δ x fun E => ϱ • gamma_condition W E)
include left_kernel_of_one_minus_eps hl hx h
theorem Z_satisfies_relation {E E' : saturation_set → Γ} (hE : proper_analytic_action_data E) (h_k_exists_3 : proper_analytic_action_data E')
    (hpr : probability_x (fun ω => E ω ≠ E' ω) ≤ s.J⁻¹ ^ 3) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * entropy_bound_function s := by
  refine (equidistribution_distance_bound_probabilistic_independence_bounds hx h hE h_k_exists_3 hpr (inverse_cubed_bound left_kernel_of_one_minus_eps)).trans ?_
  gcongr
  exact entropy_plus_rate_bound left_kernel_of_one_minus_eps (pow_nonneg (inv_nonneg.2 (by linarith)) 3) le_rfl
    (Real.log_natCast_nonneg _) hl
theorem close_to_local_projection_bound {E f : saturation_set → Γ} {V : saturation_set → Δ} (hE : proper_analytic_action_data E) (hV : Loc V) (hf : measurable_wrt f V) {τ : ℝ}
    (hpr : probability_x (fun ω => E ω ≠ f ω) ≤ τ) (hτ : τ + τ ≤ s.J⁻¹ ^ 3) :
    dist (x E) (preserves_truncation V (x E)) ≤ 2 * δ + 4 * ϱ * entropy_bound_function s := by
  refine probabilistic_independence_bounds.fixed_point_projection_bound_probabilistic_independence_bounds V (x E) fun g hg => ?_
  have loc : Loc fun ω => E ω ≠ f ω := (hE.1.pair_height_add (hV.pair_relation_base hf)).pair_relation_base (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  have exists_structure_with_range_property : probability_x (fun ω => loc_action g E ω ≠ f ω) ≤ τ := by
    rw [← show loc_action g f = f from funext fun ω => hf _ _ (congrFun hg ω)]
    exact (prob_action_invariant g loc).le.trans hpr
  rw [hx g E hE]
  exact Z_satisfies_relation left_kernel_of_one_minus_eps hl hx h (hE.loc_action g) hE ((measure_subadditivity_union exists_structure_with_range_property hpr fun ω h₁ h₂ h₃ =>
    h₃ ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans hτ)
end Res

variable [W.IsDense]
theorem independent_free_convolution_associativity {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : Indep Z Z') {a y b : W.M.F} (hN : is_nonpositive_on_special_set a)
    (ha : stabilizer_of_coloring Z a) (hy : stabilizer_of_coloring Z' y) (hb : stabilizer_of_coloring Z' b) : a ⊞₂ (y ⊞₂ b) = y ⊞₂ (a ⊞₂ b) := by
  have zero : is_nonpositive_on_special_set (0 : W.M.F) := fun q _ => (zero_cone_shift_subtraction_properties q).le
  simpa using ((pythagorean_indep_families h zero hN (by simpa using hN) (fixed_set_of_cocycle_nonempty_closed Z).1.zero ha hy hb).2.2).symm
theorem convolution_projection_error_bound {Γ' : Type} {Z₁ : saturation_set → Γ'} {Z₂ : saturation_set → Θ} (h : Indep Z₁ Z₂) {Z : saturation_set → Γ}
    {E : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z Z₁) (hE : measurable_wrt E Z₂) {x y : W.M.F} (hx : stabilizer_of_coloring Z₁ x) (hy : stabilizer_of_coloring Z₂ y)
    (hN : is_nonpositive_on_special_set x) (hN₀ : is_nonpositive_on_special_set (preserves_truncation Z x)) {D ν : ℝ} (hD : p_adic_norm_formula x ≤ D) (hν : p_adic_norm_formula (proj_onto_set (preserves_truncation E y)) ≤ ν) :
    dist (preserves_truncation (pair_height_add Z E) (x ⊞₂ y)) (preserves_truncation Z x ⊞₂ preserves_truncation E y) ≤ √(2 * D * ν) := by
  have sq := dist_bound_independent_pair_projection h one_point_weighted_sum_probabilistic_independence_bounds hE hx hy hN hN₀
  refine (le_abs_self _).trans (Real.abs_le_sqrt (sq.trans ?_))
  nlinarith [dist_nonneg (x := x) (y := preserves_truncation Z x), norm_nonneg_normed_cone_structure_3 (proj_onto_set (preserves_truncation E y)), projection_error_bound Z x]
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
