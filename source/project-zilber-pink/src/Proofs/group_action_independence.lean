module

public import Proofs.convolution_measurable_entropy
public import Proofs.outer_measure_properties

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space sieve_projection_bounds
variable {Γ Δ Θ Λ : Type}
theorem fixed_point_projection_bound_probabilistic_independence_bounds {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (Z : saturation_set → Γ) (x : W.M.F) {δ : ℝ}
    (h : ∀ g : equiv_relabeling_as_monodromy_matrix, loc_action g Z = Z → dist (g • x) x ≤ δ) :
    dist x (preserves_truncation Z x) ≤ δ := by
  let S := lift_matrix_invariance (Setoid.ker Z)
  have : IsIsometricSMul S W.M.F := ⟨fun s => isometry_smul W.M.F s.1⟩
  obtain ⟨p, hp, hd⟩ := exists_fixed_point_near_orbit (G := S) x δ fun g => h g.1 (action_fix_iff_stabilizer.2 g.2)
  have cc := (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2
  exact (proj_minimizes_distance_convex_geometry_busemann cc x fun g hg => hp ⟨g, action_fix_iff_stabilizer.1 hg⟩).trans (dist_comm x p ▸ hd)

namespace weighted_triple_approximation
theorem stabilizer_preserves_compatible {g : equiv_relabeling_as_monodromy_matrix} {Z : saturation_set → Γ} {V : saturation_set → Δ} (h : loc_action g Z = Z) (hV : measurable_wrt V Z) :
    loc_action g V = V := funext fun ω => hV _ _ (congrFun h ω)
theorem stabilizer_double_action_identity (g : equiv_relabeling_as_monodromy_matrix) (Z : saturation_set → Γ) : loc_action g (loc_action g⁻¹ Z) = Z :=
  independent_family_measure.rename_involutive g Z
theorem action_inverse_cancel_weighted_triple_approximation (g : equiv_relabeling_as_monodromy_matrix) (Z : saturation_set → Γ) : loc_action g⁻¹ (loc_action g Z) = Z := by
  simpa only [inv_inv] using stabilizer_double_action_identity g⁻¹ Z
theorem exists_shift_fixing_independent [Fintype Γ] [AddCommGroup Γ] {E f : saturation_set → Γ} {Z : saturation_set → Δ} (hE : proper_analytic_action_data E)
    (h : Indep E Z) (hf : measurable_wrt f Z) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g E = (fun ω => E ω + f ω) ∧ loc_action g Z = Z := by
  obtain ⟨κ, hκ⟩ := nonzero_additive_map_some_homogeneous_component hf
  obtain ⟨g, hg, keep⟩ := exists_adjusted_element hE h fun z => Equiv.addRight (κ z)
  exact ⟨g, hg.trans (funext fun ω => by simp [hκ]), keep⟩
theorem exists_simultaneous_shift_two [Fintype Γ] [AddCommGroup Γ] {E₁ E₂ f₁ f₂ : saturation_set → Γ} {Z : saturation_set → Δ}
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (h : Indep (pair_height_add E₁ E₂) Z) (h₁ : measurable_wrt f₁ Z) (h₂ : measurable_wrt f₂ Z) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g E₁ = (fun ω => E₁ ω + f₁ ω) ∧ loc_action g E₂ = (fun ω => E₂ ω + f₂ ω) ∧
      loc_action g Z = Z := by
  obtain ⟨g, hg, keep⟩ := exists_shift_fixing_independent hE h (indep_pair_transitivity h₁ h₂)
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω),
    funext fun ω => congrArg Prod.snd (congrFun hg ω), keep⟩
theorem equiv_basis_exists [Fintype Γ] {E E' : saturation_set → Γ} (h : proper_analytic_action_data E) (h' : proper_analytic_action_data E') :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g E = E' := conj' h.1 h'.1 (independent_implies h h')
theorem pairwise_indep_sum [Fintype Γ] [AddCommGroup Γ] {E E' : saturation_set → Γ} (h : proper_analytic_action_data (pair_height_add E E')) :
    proper_analytic_action_data fun ω => E ω + E' ω := by
  obtain ⟨-, u', i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  simpa only [add_comm] using (shift u' i.symm (Z_independent_of_itself E)).1
theorem indep_of_finite_family {A : saturation_set → Γ} {B : saturation_set → Δ} {Z : saturation_set → Θ} (hAB : Indep A B)
    (h : Indep (pair_height_add A B) Z) : Indep A (pair_height_add B Z) :=
  (h.symm.shift_associativity hAB).2.mono (Z_independent_of_itself A) (indep_pair_transitivity (Z_satisfies_property_with_shift Z B) (array_satisfies_property_with_shift Z B))

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K}
theorem equivariant_smul_preserves_equivariance [Fintype Γ] {x : (saturation_set → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) :
    Eqv fun E => c • x E := fun g E hE => by rw [smul_comm, h g E hE]
theorem predicate_closed_under_addition_sieve_projection_bounds {Z : saturation_set → Γ} {x y : W.M.F} (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z y) : stabilizer_of_coloring Z (x ⊞₂ y) :=
  (fixed_set_of_cocycle_nonempty_closed Z).1.box _ hx _ hy
theorem measurable_smul_closed {Z : saturation_set → Γ} {x : W.M.F} (hx : stabilizer_of_coloring Z x) (c : ℝ≥0) : stabilizer_of_coloring Z (c • x) :=
  (fixed_set_of_cocycle_nonempty_closed Z).1.smul c _ hx
theorem holds_for_shifted (Z : saturation_set → Γ) (u : W.M.F) : stabilizer_of_coloring Z (preserves_truncation Z u) :=
  proj_mem ((fixed_set_of_cocycle_nonempty_closed Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2) u
theorem conditional_expectation_is_contraction (Z : saturation_set → Γ) (u u' : W.M.F) : dist (preserves_truncation Z u) (preserves_truncation Z u') ≤ dist u u' := by
  have := (proj_is_lipschitz_one ((fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2)).dist_le_mul u u'
  rwa [NNReal.coe_one, one_mul] at this
theorem norm_triangle_inequality_via_projection (u u' : W.M.F) : p_adic_norm_formula (proj_onto_set u) ≤ p_adic_norm_formula (proj_onto_set u') + dist u u' := by
  have minimizer_stability := (proj_is_lipschitz_one ((special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := W.M.F)).1.closed_convex_cone_implies_closed_convex_nonempty special_set_nonempty_closed_probabilistic_independence_bounds_3.2)).dist_le_mul u u'
  rw [NNReal.coe_one, one_mul] at minimizer_stability
  have three_way_shifted_sum := dist_triangle (proj_onto_set u) (proj_onto_set u') 0
  change p_adic_norm_formula (proj_onto_set u) ≤ dist (proj_onto_set u) (proj_onto_set u') + p_adic_norm_formula (proj_onto_set u') at three_way_shifted_sum
  change dist (proj_onto_set u) (proj_onto_set u') ≤ _ at minimizer_stability
  linarith
theorem add_right_lipschitz_sieve_projection_bounds (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using shift_preserves_distance_orthogonal_shift_algebra x y x' y
theorem add_left_lipschitz (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using shift_preserves_distance_orthogonal_shift_algebra x y x y'
theorem add_subadditive_norm (x y : W.M.F) : p_adic_norm_formula (x ⊞₂ y) ≤ p_adic_norm_formula x + p_adic_norm_formula y := by
  have := shift_preserves_distance_orthogonal_shift_algebra x y 0 0
  rwa [op_zero_right] at this
theorem group_action_projection_contraction {g : equiv_relabeling_as_monodromy_matrix} {Z : saturation_set → Γ} (h : measurable_wrt (loc_action g Z) Z) (h' : measurable_wrt Z (loc_action g Z))
    (u : W.M.F) : dist (g • preserves_truncation Z u) (preserves_truncation Z u) ≤ dist (g • u) u := by
  rw [barycenter_equivariance_probabilistic_independence_bounds_3, barycenter_eq_of_equivalent h h']; exact conditional_expectation_is_contraction Z _ _
theorem projection_coincidence_under_independence {Z : saturation_set → Γ} {V : saturation_set → Δ} {E : saturation_set → Θ} (h : Indep V Z) (hE : measurable_wrt E Z)
    {u : W.M.F} (hu : stabilizer_of_coloring (pair_height_add V E) u) : preserves_truncation Z u = preserves_truncation E u := mapped_G_satisfies_condition (indep_triple_condition h hE) hE hu

section Order
variable [Fintype Γ]
theorem equiv_distance_independent_of_process {x y : (saturation_set → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : saturation_set → Γ}
    (hE : proper_analytic_action_data E) (h_k_exists_3 : proper_analytic_action_data E') : dist (x E') (y E') = dist (x E) (y E) := by
  obtain ⟨g, rfl⟩ := equiv_basis_exists hE h_k_exists_3
  rw [← hx g E hE, ← hy g E hE, _root_.dist_smul]
variable [AddCommGroup Γ]
theorem equiv_dist_bound_under_addition {δ : ℝ} {x y : (saturation_set → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : saturation_set → Γ}
    (hE : proper_analytic_action_data (pair_height_add E E'))
    (h : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : approx_pair_shift_probabilistic_independence_bounds_2 δ x y := by
  intro F F' hF
  obtain ⟨g, hg⟩ := equiv_basis_exists hE hF
  obtain ⟨u, u', -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  have e₁ : F = loc_action g E := funext fun ω => (congrArg Prod.fst (congrFun hg ω)).symm
  have e₂ : F' = loc_action g E' := funext fun ω => (congrArg Prod.snd (congrFun hg ω)).symm
  subst e₁ e₂
  rwa [show (fun ω => loc_action g E ω + loc_action g E' ω) = loc_action g fun ω => E ω + E' ω from rfl,
    ← hx g _ (pairwise_indep_sum hE), ← hx g E u, ← hy g E' u', ← smul_add_distributive, ← smul_add_distributive, _root_.dist_smul]
theorem equiv_invariance_under_group_action {δ : ℝ} {x : (saturation_set → Γ) → W.M.F} (hx : Eqv x) {Z : saturation_set → Δ} {f : Δ → Γ}
    {y : W.M.F} (h : approx_shift_invariance δ x Z f y) (g : equiv_relabeling_as_monodromy_matrix) : approx_shift_invariance δ x (loc_action g Z) f (g • y) := by
  intro E hE hi
  have u := hE.loc_action g⁻¹
  have i := hi.loc_action g⁻¹
  rw [action_inverse_cancel_weighted_triple_approximation] at i
  have e : loc_action g (fun ω => loc_action g⁻¹ E ω + f (Z ω)) = fun ω => E ω + f (loc_action g Z ω) :=
    funext fun ω => congrArg (· + f (loc_action g Z ω)) (congrFun (stabilizer_double_action_identity g E) ω)
  have := h _ u i
  have s := (shift u i fun _ _ e => congrArg f e).1
  rwa [← _root_.dist_smul g, smul_add_distributive, smul_add_distributive, hx g _ u,
    hx g (fun ω => loc_action g⁻¹ E ω + f (Z ω)) s, e, stabilizer_double_action_identity] at this
variable [W.IsDense]
theorem equiv_distance_entropy_bound {δ τ : ℝ} {x : (saturation_set → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : approx_pair_shift_probabilistic_independence_bounds_2 δ x fun E => ϱ • gamma_condition W E) {E E' : saturation_set → Γ} (hE : proper_analytic_action_data E) (h_k_exists_3 : proper_analytic_action_data E')
    (hτ : probability_x (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤
      2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) := by
  have mutual_info_fano_fintype := entropy_bound_by_cardinality ((hE.1.pair_height_add h_k_exists_3.1).comp fun p : Γ × Γ => p.1 - p.2) 0
  have joint_condition_transfer : (probability_x fun ω => ((fun p : Γ × Γ => p.1 - p.2) ∘ pair_height_add E E') ω ≠ 0) =
      probability_x fun ω => E ω ≠ E' ω := probability_congr fun ω => sub_ne_zero
  rw [joint_condition_transfer] at mutual_info_fano_fintype
  have p0 := independent_family_measure.density_nonneg_equidistribution_zeta_properties_3 fun ω => E ω ≠ E' ω
  have mono := Real.binEntropy_strictMonoOn.monotoneOn ⟨p0, by linarith⟩
    ⟨p0.trans hτ, by linarith⟩ hτ
  have log := Real.log_natCast_nonneg (Fintype.card Γ)
  have bound : √(H fun ω => E ω - E' ω) ≤
      √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
    Real.sqrt_le_sqrt (mutual_info_fano_fintype.trans (by nlinarith))
  have := cell_lifting_data hx h hE h_k_exists_3
  nlinarith [ϱ.2]
theorem le_variance_entropy_bound {x : (saturation_set → Γ) → W.M.F} (hx : eqv_and_measurable_structure x) (h : Le x (gamma_condition W)) {E : saturation_set → Γ}
    (hE : proper_analytic_action_data E) : p_adic_norm_formula (x E) ≤ √(Real.log (Fintype.card Γ)) := by
  have := energy_inequality_under_approximation hx.eqv (constant_map_is_equimeasurable (W := W)) (iff_not_succ.1 h) hE
  rw [(zero_iff_projection_zero (x E)).1 (hx.valid_implies_well_formed E hE), norm_zero_normed_cone_structure_3, add_zero, add_zero] at this
  rwa [← hE.H, ← norm_sq_W_eq_H (W := W) hE.1, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
end Order
def entropy_threshold_condition (Γ : Type) [Fintype Γ] (τ κ : ℝ) : Prop :=
  τ ≤ 1 / 2 ∧ 4 * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) ≤ κ
variable [W.IsDense]
theorem entropy_threshold_condition.Z_satisfies_relation [Fintype Γ] [AddCommGroup Γ] {τ κ δ : ℝ} (hF : entropy_threshold_condition Γ τ κ)
    {x : (saturation_set → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : approx_pair_shift_probabilistic_independence_bounds_2 δ x fun E => ϱ • gamma_condition W E)
    {E E' : saturation_set → Γ} (hE : proper_analytic_action_data E) (h_k_exists_3 : proper_analytic_action_data E') (hτ : probability_x (fun ω => E ω ≠ E' ω) ≤ τ) :
    dist (x E) (x E') ≤ 2 * δ + ϱ * κ := by
  linarith [equiv_distance_entropy_bound hx h hE h_k_exists_3 hτ hF.1, mul_le_mul_of_nonneg_left hF.2 ϱ.coe_nonneg]
theorem entropy_threshold_condition.le_distance_bound_with_threshold [Fintype Γ] [AddCommGroup Γ] {τ κ : ℝ} (hF : entropy_threshold_condition Γ τ κ)
    {x : (saturation_set → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • gamma_condition W E)
    {E E' : saturation_set → Γ} (hE : proper_analytic_action_data E) (h_k_exists_3 : proper_analytic_action_data E') (hτ : probability_x (fun ω => E ω ≠ E' ω) ≤ τ) :
    dist (x E) (x E') ≤ ϱ * κ := by
  simpa using hF.Z_satisfies_relation hx (iff_not_succ.1 h) hE h_k_exists_3 hτ

theorem independent_free_convolution_associativity {A : saturation_set → Γ} {B : saturation_set → Δ} {Z : saturation_set → Θ} (hAB : Indep A B)
    (h : Indep (pair_height_add A B) Z) {a b c d : W.M.F} (le_add_dup : is_nonpositive_on_special_set a) (fa : stabilizer_of_coloring A a) (nb : is_nonpositive_on_special_set b)
    (fb : stabilizer_of_coloring B b) (A_factorial_bound : stabilizer_of_coloring Z c) (fd : stabilizer_of_coloring Z d) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := by
  have iA := indep_of_finite_family hAB h
  have gb := fb.mono (array_satisfies_property_with_shift B Z)
  have gc := A_factorial_bound.mono (Z_satisfies_property_with_shift B Z)
  have h_mu_property := fd.mono (Z_satisfies_property_with_shift B Z)
  rw [← (dist_add_indep_eq iA le_add_dup fa gb (predicate_closed_under_addition_sieve_projection_bounds gc h_mu_property)).2, op_commutativity (b ⊞₂ d),
    ← (dist_add_indep_eq iA le_add_dup fa gc (predicate_closed_under_addition_sieve_projection_bounds gb h_mu_property)).2, op_commutativity c d,
    (dist_add_indep_eq (indep_of_measurable_right h (Z_satisfies_property_with_shift A B)) nb fb fd A_factorial_bound).2, op_commutativity _ c]
theorem indep_mixture_marginalization {A : saturation_set → Γ} {B : saturation_set → Δ} {Z : saturation_set → Θ} {C : saturation_set → Λ}
    (hAB : Indep A B) (h : Indep (pair_height_add A B) Z) (hC : measurable_wrt C Z) {a b u : W.M.F} (le_add_dup : is_nonpositive_on_special_set a)
    (fa : stabilizer_of_coloring A a) (nb : is_nonpositive_on_special_set b) (fb : stabilizer_of_coloring B b) (hu : stabilizer_of_coloring Z u) :
    preserves_truncation (pair_height_add A C) ((a ⊞₂ b) ⊞₂ u) = a ⊞₂ preserves_truncation C u := by
  have iA := indep_of_finite_family hAB h
  rw [← (dist_add_indep_eq iA le_add_dup fa (fb.mono (array_satisfies_property_with_shift B Z)) (hu.mono (Z_satisfies_property_with_shift B Z))).2]
  exact double_projection_simplification iA (indep_of_measurable_right h (Z_satisfies_property_with_shift A B)) hC le_add_dup fa nb fb hu
end weighted_triple_approximation
end entropy_decomposition_determinant.probabilistic_independence_bounds
