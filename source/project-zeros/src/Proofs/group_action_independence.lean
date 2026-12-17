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
theorem is_lipschitz_uniform_random_variable_action_projections {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (Z : product_finite_type → Γ) (x : W.M.F) {δ : ℝ}
    (h : ∀ g : equiv_relabeling_as_monodromy_matrix, loc_action g Z = Z → dist (g • x) x ≤ δ) :
    dist x (preserves_truncation Z x) ≤ δ := by
  let S := stab_u_alpha (Setoid.ker Z)
  have : IsIsometricSMul S W.M.F := ⟨fun s => isometry_smul W.M.F s.1⟩
  obtain ⟨p, hp, hd⟩ := exists_fixed_point_near_orbit (G := S) x δ fun g => h g.1 (action_fix_iff_stabilizer.2 g.2)
  have cc := (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2
  exact (proj_minimizes_distance_convex_geometry_busemann cc x fun g hg => hp ⟨g, action_fix_iff_stabilizer.1 hg⟩).trans (dist_comm x p ▸ hd)

namespace weighted_triple_approximation
theorem stabilizer_preserves_compatible {g : equiv_relabeling_as_monodromy_matrix} {Z : product_finite_type → Γ} {V : product_finite_type → Δ} (h : loc_action g Z = Z) (hV : measurable_wrt V Z) :
    loc_action g V = V := funext fun ω => hV _ _ (congrFun h ω)
theorem stabilizer_double_action_identity (g : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : loc_action g (loc_action g⁻¹ Z) = Z :=
  independent_family_measure.rename_involutive g Z
theorem action_inverse_cancel_weighted_triple_approximation (g : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : loc_action g⁻¹ (loc_action g Z) = Z := by
  simpa only [inv_inv] using stabilizer_double_action_identity g⁻¹ Z
theorem exists_shift_fixing_independent [Fintype Γ] [AddCommGroup Γ] {E f : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : uniform_random_variable E)
    (h : Indep E Z) (hf : measurable_wrt f Z) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g E = (fun ω => E ω + f ω) ∧ loc_action g Z = Z := by
  obtain ⟨κ, hκ⟩ := measurable_factorization_sieve_projection_bounds_3 hf
  obtain ⟨g, hg, keep⟩ := exists_adjusted_element hE h fun z => Equiv.addRight (κ z)
  exact ⟨g, hg.trans (funext fun ω => by simp [hκ]), keep⟩
theorem exists_simultaneous_shift_two [Fintype Γ] [AddCommGroup Γ] {E₁ E₂ f₁ f₂ : product_finite_type → Γ} {Z : product_finite_type → Δ}
    (hE : uniform_random_variable (shifted_pair E₁ E₂)) (h : Indep (shifted_pair E₁ E₂) Z) (h₁ : measurable_wrt f₁ Z) (h₂ : measurable_wrt f₂ Z) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g E₁ = (fun ω => E₁ ω + f₁ ω) ∧ loc_action g E₂ = (fun ω => E₂ ω + f₂ ω) ∧
      loc_action g Z = Z := by
  obtain ⟨g, hg, keep⟩ := exists_shift_fixing_independent hE h (weak_dependence_of_pair h₁ h₂)
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω),
    funext fun ω => congrArg Prod.snd (congrFun hg ω), keep⟩
theorem equiv_basis_exists [Fintype Γ] {E E' : product_finite_type → Γ} (h : uniform_random_variable E) (h' : uniform_random_variable E') :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g E = E' := conj' h.1 h'.1 (independent_implies_2 h h')
theorem pairwise_indep_sum [Fintype Γ] [AddCommGroup Γ] {E E' : product_finite_type → Γ} (h : uniform_random_variable (shifted_pair E E')) :
    uniform_random_variable fun ω => E ω + E' ω := by
  obtain ⟨-, u', i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  simpa only [add_comm] using (shift u' i.symm (indep_self E)).1
theorem indep_of_finite_family {A : product_finite_type → Γ} {B : product_finite_type → Δ} {Z : product_finite_type → Θ} (hAB : Indep A B)
    (h : Indep (shifted_pair A B) Z) : Indep A (shifted_pair B Z) :=
  (h.symm.associativity_x hAB).2.mono (indep_self A) (weak_dependence_of_pair (indep_right Z B) (indep_left Z B))

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K}
theorem equivariant_smul_preserves_equivariance [Fintype Γ] {x : (product_finite_type → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) :
    Eqv fun E => c • x E := fun g E hE => by rw [smul_comm, h g E hE]
theorem indep_add_mem {Z : product_finite_type → Γ} {x y : W.M.F} (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z y) : stabilizer_of_coloring Z (x ⊞₂ y) :=
  (fixed_set_of_cocycle_nonempty_closed Z).1.box _ hx _ hy
theorem scalar_mul_preserves_vanishing {Z : product_finite_type → Γ} {x : W.M.F} (hx : stabilizer_of_coloring Z x) (c : ℝ≥0) : stabilizer_of_coloring Z (c • x) :=
  (fixed_set_of_cocycle_nonempty_closed Z).1.smul c _ hx
theorem holds_for_shifted (Z : product_finite_type → Γ) (u : W.M.F) : stabilizer_of_coloring Z (preserves_truncation Z u) :=
  proj_mem ((fixed_set_of_cocycle_nonempty_closed Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2) u
theorem conditional_expectation_is_contraction (Z : product_finite_type → Γ) (u u' : W.M.F) : dist (preserves_truncation Z u) (preserves_truncation Z u') ≤ dist u u' := by
  have := (proj_is_lipschitz_one ((fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2)).dist_le_mul u u'
  rwa [NNReal.coe_one, one_mul] at this
theorem norm_of_projection_le_self (u u' : W.M.F) : norm_from_origin (proj_onto_set u) ≤ norm_from_origin (proj_onto_set u') + dist u u' := by
  have minimizer_stability := (proj_is_lipschitz_one ((special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := W.M.F)).1.closed_convex_cone_implies_closed_convex_nonempty special_set_nonempty_closed_probabilistic_independence_bounds_3.2)).dist_le_mul u u'
  rw [NNReal.coe_one, one_mul] at minimizer_stability
  have partial_unit_update := dist_triangle (proj_onto_set u) (proj_onto_set u') 0
  change norm_from_origin (proj_onto_set u) ≤ dist (proj_onto_set u) (proj_onto_set u') + norm_from_origin (proj_onto_set u') at partial_unit_update
  change dist (proj_onto_set u) (proj_onto_set u') ≤ _ at minimizer_stability
  linarith
theorem binary_op_lipschitz_left (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using op_lipschitz x y x' y
theorem add_left_lipschitz (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using op_lipschitz x y x y'
theorem norm_subadditive_norm_group_action_properties (x y : W.M.F) : norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  have := op_lipschitz x y 0 0
  rwa [op_zero_right] at this
theorem group_action_projection_contraction {g : equiv_relabeling_as_monodromy_matrix} {Z : product_finite_type → Γ} (h : measurable_wrt (loc_action g Z) Z) (h' : measurable_wrt Z (loc_action g Z))
    (u : W.M.F) : dist (g • preserves_truncation Z u) (preserves_truncation Z u) ≤ dist (g • u) u := by
  rw [barycenter_equivariance_probabilistic_independence_bounds_3, barycenter_eq_of_equivalent h h']; exact conditional_expectation_is_contraction Z _ _
theorem projection_coincidence_under_independence {Z : product_finite_type → Γ} {V : product_finite_type → Δ} {E : product_finite_type → Θ} (h : Indep V Z) (hE : measurable_wrt E Z)
    {u : W.M.F} (hu : stabilizer_of_coloring (shifted_pair V E) u) : preserves_truncation Z u = preserves_truncation E u := averaging_transitivity (indep_triple_condition h hE) hE hu

section Order
variable [Fintype Γ]
theorem equiv_distance_independent_of_process {x y : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : product_finite_type → Γ}
    (hE : uniform_random_variable E) (h_k_exists_2 : uniform_random_variable E') : dist (x E') (y E') = dist (x E) (y E) := by
  obtain ⟨g, rfl⟩ := equiv_basis_exists hE h_k_exists_2
  rw [← hx g E hE, ← hy g E hE, _root_.dist_smul]
variable [AddCommGroup Γ]
theorem equiv_dist_bound_under_addition {δ : ℝ} {x y : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : product_finite_type → Γ}
    (hE : uniform_random_variable (shifted_pair E E'))
    (h : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : approx_pair_shift_probabilistic_independence_bounds_2 δ x y := by
  intro F F' hF
  obtain ⟨g, hg⟩ := equiv_basis_exists hE hF
  obtain ⟨u, u', -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  have e₁ : F = loc_action g E := funext fun ω => (congrArg Prod.fst (congrFun hg ω)).symm
  have e₂ : F' = loc_action g E' := funext fun ω => (congrArg Prod.snd (congrFun hg ω)).symm
  subst e₁ e₂
  rwa [show (fun ω => loc_action g E ω + loc_action g E' ω) = loc_action g fun ω => E ω + E' ω from rfl,
    ← hx g _ (pairwise_indep_sum hE), ← hx g E u, ← hy g E' u', ← smul_add_distributive, ← smul_add_distributive, _root_.dist_smul]
theorem equiv_invariance_under_group_action {δ : ℝ} {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) {Z : product_finite_type → Δ} {f : Δ → Γ}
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
theorem equiv_distance_entropy_bound {δ τ : ℝ} {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : approx_pair_shift_probabilistic_independence_bounds_2 δ x fun E => ϱ • kernel_quotient_path_construction W E) {E E' : product_finite_type → Γ} (hE : uniform_random_variable E) (h_k_exists_2 : uniform_random_variable E')
    (hτ : probability_x (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤
      2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) := by
  have entropy_growth_bound := entropy_bound_by_cardinality ((hE.1.shifted_pair h_k_exists_2.1).comp fun p : Γ × Γ => p.1 - p.2) 0
  have T_r_injective : (probability_x fun ω => ((fun p : Γ × Γ => p.1 - p.2) ∘ shifted_pair E E') ω ≠ 0) =
      probability_x fun ω => E ω ≠ E' ω := probability_congr fun ω => sub_ne_zero
  rw [T_r_injective] at entropy_growth_bound
  have p0 := independent_family_measure.nonneg_modular_update_probability fun ω => E ω ≠ E' ω
  have mono := Real.binEntropy_strictMonoOn.monotoneOn ⟨p0, by linarith⟩
    ⟨p0.trans hτ, by linarith⟩ hτ
  have log := Real.log_natCast_nonneg (Fintype.card Γ)
  have bound : √(H fun ω => E ω - E' ω) ≤
      √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
    Real.sqrt_le_sqrt (entropy_growth_bound.trans (by nlinarith))
  have := valuation_ordering_property hx h hE h_k_exists_2
  nlinarith [ϱ.2]
theorem le_variance_entropy_bound {x : (product_finite_type → Γ) → W.M.F} (hx : eqv_and_measurable_structure x) (h : Le x (kernel_quotient_path_construction W)) {E : product_finite_type → Γ}
    (hE : uniform_random_variable E) : norm_from_origin (x E) ≤ √(Real.log (Fintype.card Γ)) := by
  have := energy_inequality_under_approximation hx.eqv (constant_map_is_equimeasurable (W := W)) (phi_app_le_iff.1 h) hE
  rw [(zero_iff_projection_zero (x E)).1 (hx.apply_satisfies E hE), norm_zero_normed_cone_structure_3, add_zero, add_zero] at this
  rwa [← hE.H, ← norm_sq_W_eq_H (W := W) hE.1, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
end Order
def entropy_threshold_condition (Γ : Type) [Fintype Γ] (τ κ : ℝ) : Prop :=
  τ ≤ 1 / 2 ∧ 4 * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) ≤ κ
variable [W.IsDense]
theorem entropy_threshold_condition.Z_satisfies_relation [Fintype Γ] [AddCommGroup Γ] {τ κ δ : ℝ} (hF : entropy_threshold_condition Γ τ κ)
    {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : approx_pair_shift_probabilistic_independence_bounds_2 δ x fun E => ϱ • kernel_quotient_path_construction W E)
    {E E' : product_finite_type → Γ} (hE : uniform_random_variable E) (h_k_exists_2 : uniform_random_variable E') (hτ : probability_x (fun ω => E ω ≠ E' ω) ≤ τ) :
    dist (x E) (x E') ≤ 2 * δ + ϱ * κ := by
  linarith [equiv_distance_entropy_bound hx h hE h_k_exists_2 hτ hF.1, mul_le_mul_of_nonneg_left hF.2 ϱ.coe_nonneg]
theorem entropy_threshold_condition.le_distance_bound_with_threshold [Fintype Γ] [AddCommGroup Γ] {τ κ : ℝ} (hF : entropy_threshold_condition Γ τ κ)
    {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • kernel_quotient_path_construction W E)
    {E E' : product_finite_type → Γ} (hE : uniform_random_variable E) (h_k_exists_2 : uniform_random_variable E') (hτ : probability_x (fun ω => E ω ≠ E' ω) ≤ τ) :
    dist (x E) (x E') ≤ ϱ * κ := by
  simpa using hF.Z_satisfies_relation hx (phi_app_le_iff.1 h) hE h_k_exists_2 hτ

theorem indep_mixture_commutativity {A : product_finite_type → Γ} {B : product_finite_type → Δ} {Z : product_finite_type → Θ} (hAB : Indep A B)
    (h : Indep (shifted_pair A B) Z) {a b c d : W.M.F} (le_add_dup : is_nonpositive_on_special_set a) (fa : stabilizer_of_coloring A a) (nb : is_nonpositive_on_special_set b)
    (fb : stabilizer_of_coloring B b) (lattice_relation_polynomial_family : stabilizer_of_coloring Z c) (fd : stabilizer_of_coloring Z d) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := by
  have iA := indep_of_finite_family hAB h
  have gb := fb.mono (indep_left B Z)
  have gc := lattice_relation_polynomial_family.mono (indep_right B Z)
  have kernel_induced_distance := fd.mono (indep_right B Z)
  rw [← (dist_add_indep_eq iA le_add_dup fa gb (indep_add_mem gc kernel_induced_distance)).2, op_commutativity (b ⊞₂ d),
    ← (dist_add_indep_eq iA le_add_dup fa gc (indep_add_mem gb kernel_induced_distance)).2, op_commutativity c d,
    (dist_add_indep_eq (indep_of_measurable_right h (indep_right A B)) nb fb fd lattice_relation_polynomial_family).2, op_commutativity _ c]
theorem indep_mixture_marginalization {A : product_finite_type → Γ} {B : product_finite_type → Δ} {Z : product_finite_type → Θ} {C : product_finite_type → Λ}
    (hAB : Indep A B) (h : Indep (shifted_pair A B) Z) (hC : measurable_wrt C Z) {a b u : W.M.F} (le_add_dup : is_nonpositive_on_special_set a)
    (fa : stabilizer_of_coloring A a) (nb : is_nonpositive_on_special_set b) (fb : stabilizer_of_coloring B b) (hu : stabilizer_of_coloring Z u) :
    preserves_truncation (shifted_pair A C) ((a ⊞₂ b) ⊞₂ u) = a ⊞₂ preserves_truncation C u := by
  have iA := indep_of_finite_family hAB h
  rw [← (dist_add_indep_eq iA le_add_dup fa (fb.mono (indep_left B Z)) (hu.mono (indep_right B Z))).2]
  exact double_projection_simplification iA (indep_of_measurable_right h (indep_right A B)) hC le_add_dup fa nb fb hu
end weighted_triple_approximation
end entropy_decomposition_determinant.probabilistic_independence_bounds
