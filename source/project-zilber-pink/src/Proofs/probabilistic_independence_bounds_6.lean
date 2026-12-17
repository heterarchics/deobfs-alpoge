module

public import Proofs.probabilistic_independence_bounds_5

import Proofs.projection_renaming_subgroup

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space renaming_stabilizer_and_projections

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ Θ Γ' Δ' : Type}

def approx_shift_invariance [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x : (saturation_set → Γ) → W.M.F) (Z : saturation_set → Δ) (f : Δ → Γ)
    (y : W.M.F) : Prop :=
  ∀ E, proper_analytic_action_data E → Indep E Z → dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ

def approx_pair_shift_probabilistic_independence_bounds_2 [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x y : (saturation_set → Γ) → W.M.F) : Prop :=
  ∀ E E', proper_analytic_action_data (pair_height_add E E') → dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ

def Le [Fintype Γ] [AddCommGroup Γ] (x y : (saturation_set → Γ) → W.M.F) : Prop :=
  ∀ E E', proper_analytic_action_data (pair_height_add E E') → x (fun ω => E ω + E' ω) ⊞₂ y E' = x E ⊞₂ y E'

structure eqv_and_measurable_structure [Fintype Γ] (x : (saturation_set → Γ) → W.M.F) : Prop where
  eqv : Eqv x
  valid_implies_well_formed : ∀ E, proper_analytic_action_data E → is_nonpositive_on_special_set (x E)

private theorem dist_convolution_triangle (x y x' y' : W.M.F) :
    fin_sum_inclusion x x' + fin_sum_inclusion x y' + (fin_sum_inclusion y x' + fin_sum_inclusion y y') ≤ fin_sum_inclusion (x ⊞₂ y) (x' ⊞₂ y') := by
  have h1 := additive_pairing (x ⊞₂ y) x' y'
  have h2 := additive_pairing x' x y
  have h3 := additive_pairing y' x y
  rw [hermitian_trace_form_symmetric (x ⊞₂ y) x', hermitian_trace_form_symmetric (x ⊞₂ y) y'] at h1
  linarith [hermitian_trace_form_symmetric x' x, hermitian_trace_form_symmetric x' y, hermitian_trace_form_symmetric y' x, hermitian_trace_form_symmetric y' y]

private theorem zero_is_null : is_nonpositive_on_special_set (0 : W.M.F) := fun p _ => by simp [fin_sum_inclusion, p_adic_norm_formula, dist_comm]

private theorem renaming_disjoint_fixes {Γ : Type} {Z : saturation_set → Γ} {I I' : Finset pair_index_type_entropy_decomposition_determinant} {g : equiv_relabeling_as_monodromy_matrix}
    (one_point_weighted_sum_probabilistic_independence_bounds : DependsOn Z ↑I) (hg : Renaming (↑g) I') (h_param : Disjoint I I') : loc_action g Z = Z := by
  funext ω
  refine one_point_weighted_sum_probabilistic_independence_bounds fun i hi => ?_
  have h := hg.1 ((g : Equiv.Perm saturation_set).symm ω)
  simp only [Equiv.apply_symm_apply] at h
  exact (congrFun h ⟨i, Finset.disjoint_left.mp h_param hi⟩).symm

private theorem projection_decomposition_probabilistic_independence_bounds {Γ : Type} (Z : saturation_set → Γ) (y : W.M.F) : stabilizer_of_coloring Z (preserves_truncation Z y) ∧ fin_sum_inclusion y
    (preserves_truncation Z y) = p_adic_norm_formula (preserves_truncation Z y) ^ 2 ∧ p_adic_norm_formula y ^ 2 = p_adic_norm_formula (preserves_truncation Z y) ^ 2 + dist y (preserves_truncation Z y) ^ 2 :=
  have h := projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z).1 (fixed_set_of_cocycle_nonempty_closed Z).2 y
  ⟨h.1, h.2.1, renaming_stabilizer_and_projections.projection_pythagorean (fixed_set_of_cocycle_nonempty_closed Z).1 (fixed_set_of_cocycle_nonempty_closed Z).2 y⟩

private theorem fiber_measurable_sieve_projection_bounds {Γ : Type} (Z : saturation_set → Γ) : katet_metric_space.closed_convex_nonempty {p : W.M.F | stabilizer_of_coloring Z p} :=
  convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).1 (fixed_set_of_cocycle_nonempty_closed Z).2

private theorem measurable_map_cone {α β : Type} {X : saturation_set → α} {Y : saturation_set → β} (F : β → α)
    (h : ∀ ω, X ω = F (Y ω)) : measurable_wrt X Y := fun ω ω' e => by rw [h, h, e]

private theorem commutativity_under_conditions [W.IsDense] [Fintype Γ] {x y : (saturation_set → Γ) → W.M.F}
    (hx : Eqv x) (hy : eqv_and_measurable_structure y)
    {A D : saturation_set → Γ} {Z : saturation_set → Δ} (h : renaming_stabilizer_and_projections.independent_pair_structure A D Z) {z : W.M.F} (hz : stabilizer_of_coloring Z z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = x A ⊞₂ (y D ⊞₂ z) := by
  have hind := (Indep.shift_associativity h.indA h.derivation_poly_independence_multi).2
  have hxA := stabilizer_of_coloring.mono (Eqv.span_implies hx h.proper_action_data) (renaming_stabilizer_and_projections.array_satisfies_property_with_shift A Z)
  have h_z_in_analytic := stabilizer_of_coloring.mono hz (renaming_stabilizer_and_projections.Z_satisfies_property_with_shift A Z)
  have c := fun {u v : W.M.F} (hu : stabilizer_of_coloring (pair_height_add A Z) u) (boolean_component_weight : stabilizer_of_coloring (pair_height_add A Z) v) =>
    (dist_add_indep_eq hind (hy.valid_implies_well_formed D h.proper_action_data_3) (Eqv.span_implies hy.eqv h.proper_action_data_3) hu boolean_component_weight).2
  exact ⟨by rw [c hxA h_z_in_analytic, op_commutativity (y D)], by rw [op_commutativity (x A) z, c h_z_in_analytic hxA, op_commutativity _ (x A)]⟩

private theorem approx_shift_composition [W.IsDense] [Fintype Γ] [AddCommGroup Γ] {a b : ℝ}
    {x y : (saturation_set → Γ) → W.M.F} (hx : Eqv x) (hy : eqv_and_measurable_structure y) (hxy : approx_pair_shift_probabilistic_independence_bounds_2 a x y) {Z : saturation_set → Δ} {f : Δ → Γ}
    {z : W.M.F} (hz : stabilizer_of_coloring Z z) (hyz : approx_shift_invariance b y Z f z) : approx_shift_invariance (2 * a + 2 * b) x Z f z := by
  intro E hE h_indep_15
  obtain ⟨D, hD⟩ := renaming_stabilizer_and_projections.noetherian_nullstellensatz_transfer hE h_indep_15
  have h_approx_growth := hyz D hD.proper_action_data_3 hD.derivation_poly_independence_multi
  have hm := renaming_stabilizer_and_projections.independent_pair_structure.left hD fun p => -p.1
  have hp := renaming_stabilizer_and_projections.independent_pair_structure.left hD fun p => f p.2
  dsimp only at hm hp
  have hm' := renaming_stabilizer_and_projections.independent_pair_structure.right hm f
  have hp' := renaming_stabilizer_and_projections.independent_pair_structure.right hp f
  have s1 := hxy _ D (renaming_stabilizer_and_projections.independent_pair_structure.equiv_extension_preserves_injectivity hm)
  have cancellation_mod_three := hxy _ _ (renaming_stabilizer_and_projections.independent_pair_structure.equiv_extension_preserves_injectivity hm')
  simp only [add_assoc, neg_add_cancel, add_zero, neg_add_cancel_left] at s1 cancellation_mod_three
  set intertwining_data_cone_pullback_descent : saturation_set → Γ := fun ω => E ω + -D ω
  set central_idempotent_structure : saturation_set → Γ := fun ω => E ω + f (Z ω)
  set D' : saturation_set → Γ := fun ω => D ω + f (Z ω)
  have reg := fun {A D''} (h : renaming_stabilizer_and_projections.independent_pair_structure A D'' Z) => commutativity_under_conditions hx hy h hz
  have d1 := shift_preserves_distance_orthogonal_shift_algebra (x central_idempotent_structure) (y D ⊞₂ z) (x central_idempotent_structure) (y D' ⊞₂ z)
  have d2 := shift_preserves_distance_orthogonal_shift_algebra (x central_idempotent_structure ⊞₂ y D') z (x intertwining_data_cone_pullback_descent ⊞₂ y D') z
  have d3 := shift_preserves_distance_orthogonal_shift_algebra (x intertwining_data_cone_pullback_descent) (y D' ⊞₂ z) (x intertwining_data_cone_pullback_descent) (y D ⊞₂ z)
  have D4_vec_mul_injective := shift_preserves_distance_orthogonal_shift_algebra (x intertwining_data_cone_pullback_descent ⊞₂ y D) z (x E ⊞₂ y D) z
  rw [← (reg hp).2, ← (reg hp').2] at d1
  rw [← (reg hp').1, ← (reg hm').1] at d2
  rw [← (reg hm').2, ← (reg hm).2] at d3
  rw [← (reg hm).1, ← (reg hD).1] at D4_vec_mul_injective
  simp only [dist_self, add_zero, zero_add] at d1 d2 d3 D4_vec_mul_injective
  have h_z_bounded := stabilizer_of_coloring.mono hz (renaming_stabilizer_and_projections.Z_satisfies_property_with_shift E Z)
  have hxE := stabilizer_of_coloring.mono (Eqv.span_implies hx hE) (renaming_stabilizer_and_projections.array_satisfies_property_with_shift E Z)
  have hxF := stabilizer_of_coloring.mono (Eqv.span_implies hx hp.proper_action_data)
    (renaming_stabilizer_and_projections.measurable_function_is_renaming (fun p : Γ × Δ => p.1 + f p.2) (pair_height_add E Z))
  rw [← (dist_add_indep_eq (Indep.shift_associativity hD.indA hD.derivation_poly_independence_multi).2 (hy.valid_implies_well_formed D hD.proper_action_data_3)
    (Eqv.span_implies hy.eqv hD.proper_action_data_3) (fun g hg => by rw [smul_add_distributive, hxF g hg, h_z_bounded g hg])
    (fun g hg => by rw [smul_add_distributive, hxE g hg, h_z_bounded g hg])).1]
  linarith [dist_triangle4 (y D' ⊞₂ (x central_idempotent_structure ⊞₂ z)) (y D' ⊞₂ (x intertwining_data_cone_pullback_descent ⊞₂ z)) (y D ⊞₂ (x intertwining_data_cone_pullback_descent ⊞₂ z))
    (y D ⊞₂ (x E ⊞₂ z)), dist_triangle (y D ⊞₂ (x central_idempotent_structure ⊞₂ z)) (y D' ⊞₂ (x central_idempotent_structure ⊞₂ z))
    (y D ⊞₂ (x E ⊞₂ z)), dist_comm (y D ⊞₂ z) (y D' ⊞₂ z), dist_comm (x intertwining_data_cone_pullback_descent ⊞₂ y D) (x E ⊞₂ y D)]

private theorem scaled_function_is [Fintype Γ] (ϱ : NNReal) : eqv_and_measurable_structure fun E : saturation_set → Γ => ϱ • gamma_condition W E :=
  ⟨fun g E hE => by rw [smul_comm, W_is_equiv g E hE], fun E hE p hp => by
    rw [inner_smul_left_nnreal]
    exact mul_nonpos_of_nonneg_of_nonpos ϱ.coe_nonneg (loc_implies_of_construction hE.1 p hp)⟩

private theorem scaled_exact_shift_invariance [Fintype Γ] [AddCommGroup Γ] (ϱ : NNReal) {Z : saturation_set → Δ} (κ : Δ → Γ) :
    approx_shift_invariance 0 (fun E : saturation_set → Γ => ϱ • gamma_condition W E) Z κ (ϱ • gamma_condition W Z) := by
  intro D hD analytic_const_impl
  have h_sum_elim_eq := renaming_stabilizer_and_projections.measurable_function_is_renaming (fun p : Γ × Δ => (p.1 + κ p.2, p.2)) (pair_height_add D Z)
  have h_option_elim_eq := renaming_stabilizer_and_projections.measurable_function_is_renaming (fun p : Γ × Δ => (p.1 - κ p.2, p.2))
    (pair_height_add (fun ω => D ω + κ (Z ω)) Z)
  simp only [add_sub_cancel_right] at h_sum_elim_eq h_option_elim_eq
  rw [← normed_smul_metric_space.box_equivariant, ← normed_smul_metric_space.box_equivariant, ← (indep_pair_map_add_and_orthogonal (renaming_stabilizer_and_projections.shift hD analytic_const_impl κ).2).1,
    ← (indep_pair_map_add_and_orthogonal analytic_const_impl).1, W_eq_of_mutual_equiv (W := W) h_sum_elim_eq h_option_elim_eq, dist_self]

variable [W.IsDense]

theorem projection_convolution_bound {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I') {Z : saturation_set → Γ} {Z' : saturation_set → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) (hZ' : DependsOn Z' (I' : Set pair_index_type_entropy_decomposition_determinant)) {x y : W.M.F}
    (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x) (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' y) (hN : is_nonpositive_on_special_set x) (hN₀ : is_nonpositive_on_special_set (preserves_truncation Z x)) :
    dist (preserves_truncation (pair_height_add Z Z') (x ⊞₂ y)) (preserves_truncation Z x ⊞₂ preserves_truncation Z' y) ^ 2 ≤
      2 * dist x (preserves_truncation Z x) * p_adic_norm_formula (proj_onto_set (preserves_truncation Z' y)) := by
  obtain ⟨hxF, projection_decomp_bound, hxn⟩ := projection_decomposition_probabilistic_independence_bounds Z x
  obtain ⟨primitive_recursive_primitive_recursive_approximation_3, indep_bound, -⟩ := projection_decomposition_probabilistic_independence_bounds Z' y
  set x₀ := preserves_truncation Z x
  set y₀ := preserves_truncation Z' y
  set p := preserves_truncation (pair_height_add Z Z') (x ⊞₂ y₀)
  have h_renaming_prob_indep : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x₀ := averaging_satisfies_support one_point_weighted_sum_probabilistic_independence_bounds x
  have h_cond_exp_measurable : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' y₀ := averaging_satisfies_support hZ' y
  have e1 : fin_sum_inclusion x y₀ = 0 := inner_disjoint_support_zero hd hN hx h_cond_exp_measurable
  have e2 : fin_sum_inclusion x₀ y₀ = 0 := inner_disjoint_support_zero hd hN₀ h_renaming_prob_indep h_cond_exp_measurable
  have g_inverse_lipschitz : fin_sum_inclusion y x₀ = 0 := by rw [hermitian_trace_form_symmetric]; exact inner_disjoint_support_zero hd hN₀ h_renaming_prob_indep hy
  obtain ⟨hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation⟩ := fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (pair_height_add Z Z')
  have hu : stabilizer_of_coloring (pair_height_add Z Z') (x₀ ⊞₂ y₀) := hc.box _ (stabilizer_of_coloring.mono hxF fun _ _ h => congrArg Prod.fst h) _
    (stabilizer_of_coloring.mono primitive_recursive_primitive_recursive_approximation_3 fun _ _ h => congrArg Prod.snd h)
  have hA : p_adic_norm_formula (preserves_truncation (pair_height_add Z Z') (x ⊞₂ y)) ≤ p_adic_norm_formula p :=
    renaming_stabilizer_and_projections.proj_norm_monotone hc nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation fun v boolean_component_weight => renaming_stabilizer_and_projections.canonicalization_reduces_distance hd hZ' hN hx hy
      fun g J hg' hg left_kernel_of_one_minus_eps => boolean_component_weight g (by
        show (fun ω => (loc_action g Z ω, loc_action g Z' ω)) = pair_height_add Z Z'
        rw [renaming_disjoint_fixes one_point_weighted_sum_probabilistic_independence_bounds hg left_kernel_of_one_minus_eps.symm, hg'])
  have hC : dist x x₀ - p_adic_norm_formula (proj_onto_set y₀) ≤ dist (x ⊞₂ y₀) p := by
    obtain ⟨h_is_integral_20, h_closed⟩ := indexed_fixed_set_nonempty_closed (X := W.M.F) I
    have h1 : dist (proj_onto_indexed_set_probabilistic_independence_bounds_3 I (x ⊞₂ y₀)) (proj_onto_indexed_set_probabilistic_independence_bounds_3 I p) ≤ dist (x ⊞₂ y₀) p := by
      simpa [proj_onto_indexed_set_probabilistic_independence_bounds_3] using (katet_metric_space.proj_is_lipschitz_one (convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty h_is_integral_20 h_closed)).dist_le_mul _ p
    have uniformizer_prop : stabilizer_of_coloring (pair_height_add Z Z') p := (projection_properties_probabilistic_independence_bounds_3 hc nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation _).1
    rw [renaming_stabilizer_and_projections.support_decomposition_under_disjointness hd hN hx h_cond_exp_measurable, proj_disjoint_decomposition_eq_averaging hd one_point_weighted_sum_probabilistic_independence_bounds hZ' uniformizer_prop] at h1
    obtain ⟨h_intro_33, config_range_nonempty_2⟩ := fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z
    have exists_orthogonal_nilpotent_element : dist x x₀ ^ 2 + dist x₀ (preserves_truncation Z p) ^ 2 ≤ dist x (preserves_truncation Z p) ^ 2 :=
      (katet_metric_space.proj_decomposition (convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty h_intro_33 config_range_nonempty_2) x).2 _ (projection_decomposition_probabilistic_independence_bounds Z p).1
    have distance_triangle_ineq := dist_triangle x (x ⊞₂ proj_onto_set y₀) (preserves_truncation Z p)
    rw [normed_smul_metric_space.dist_op_right] at distance_triangle_ineq
    nlinarith [sq_nonneg (dist x₀ (preserves_truncation Z p)), dist_nonneg (x := x) (y := x₀),
      dist_nonneg (x := x) (y := preserves_truncation Z p)]
  have hB : p_adic_norm_formula p ^ 2 ≤ p_adic_norm_formula x₀ ^ 2 + p_adic_norm_formula y₀ ^ 2 + 2 * dist x x₀ * p_adic_norm_formula (proj_onto_set y₀) := by
    have hw : p_adic_norm_formula (x ⊞₂ y₀) ^ 2 = p_adic_norm_formula p ^ 2 + dist (x ⊞₂ y₀) p ^ 2 :=
      renaming_stabilizer_and_projections.projection_pythagorean hc nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation _
    rw [norm_sq_expansion, e1, hxn] at hw
    rcases le_total (dist x x₀) (p_adic_norm_formula (proj_onto_set y₀)) with h | h <;>
      nlinarith [dist_nonneg (x := x) (y := x₀), norm_nonneg_normed_cone_structure_3 (proj_onto_set y₀),
        dist_nonneg (x := x ⊞₂ y₀) (y := p)]
  have hz : dist (x₀ ⊞₂ y₀) (preserves_truncation (pair_height_add Z Z') (x ⊞₂ y)) ^ 2 ≤ p_adic_norm_formula (preserves_truncation (pair_height_add Z Z') (x ⊞₂ y)) ^ 2 -
      (2 * fin_sum_inclusion (x ⊞₂ y) (x₀ ⊞₂ y₀) - p_adic_norm_formula (x₀ ⊞₂ y₀) ^ 2) :=
    (projection_properties_probabilistic_independence_bounds_3 hc nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation (x ⊞₂ y)).2.2.2.2 _ hu
  have hip := dist_convolution_triangle x y x₀ y₀
  rw [projection_decomp_bound, e1, g_inverse_lipschitz, indep_bound] at hip
  have h_product_bound_7 : p_adic_norm_formula (x₀ ⊞₂ y₀) ^ 2 = p_adic_norm_formula x₀ ^ 2 + p_adic_norm_formula y₀ ^ 2 := by rw [norm_sq_expansion, e2]; ring
  have hA2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) hA 2
  rw [dist_comm]
  nlinarith

theorem dist_bound_independent_pair_projection {Z₁ : saturation_set → Γ'} {Z₂ : saturation_set → Δ'} (h : Indep Z₁ Z₂) {Z : saturation_set → Γ} {Z' : saturation_set → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z Z₁) (hZ' : measurable_wrt Z' Z₂) {x y : W.M.F} (hx : stabilizer_of_coloring Z₁ x) (hy : stabilizer_of_coloring Z₂ y) (hN : is_nonpositive_on_special_set x)
    (hN₀ : is_nonpositive_on_special_set (preserves_truncation Z x)) : dist (preserves_truncation (pair_height_add Z Z') (x ⊞₂ y)) (preserves_truncation Z x ⊞₂ preserves_truncation Z' y) ^ 2 ≤ 2 * dist x
    (preserves_truncation Z x) * p_adic_norm_formula (proj_onto_set (preserves_truncation Z' y)) := by
  obtain ⟨g, I, I', h_param, hI, hI'⟩ := renaming_stabilizer_and_projections.exists_disjoint_pair h
  have e : ∀ {Γ : Type} (Z : saturation_set → Γ) (u : W.M.F), preserves_truncation (loc_action g Z) (g • u) = g • preserves_truncation Z u :=
    fun Z u => (barycenter_equivariance_probabilistic_independence_bounds_3 g Z u).symm
  have h := projection_convolution_bound (Z := loc_action g Z) (Z' := loc_action g Z') h_param
    (renaming_stabilizer_and_projections.independent_preserves_dependence hI fun _ _ h => one_point_weighted_sum_probabilistic_independence_bounds _ _ h)
    (renaming_stabilizer_and_projections.independent_preserves_dependence hI' fun _ _ h => hZ' _ _ h)
    ((stabilizer_of_coloring.smul hx g).indep_implies_determined hI) ((stabilizer_of_coloring.smul hy g).indep_implies_determined hI')
    (hN.g g) (e Z x ▸ hN₀.g g)
  rw [← smul_add_distributive, show pair_height_add (loc_action g Z) (loc_action g Z') = loc_action g (pair_height_add Z Z') from rfl, e, e, e, ← smul_add_distributive,
    (projection_idempotent_invariant _ _).1] at h
  simpa only [_root_.dist_smul] using h

theorem projection_commutes_with_addition {Z₁ : saturation_set → Γ} {Z₃ : saturation_set → Θ} {Z : saturation_set → Γ'} (h : Indep Z₁ Z₃)
    (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z Z₃) {x₁ u : W.M.F}
    (n₁ : is_nonpositive_on_special_set x₁) (f₁ : stabilizer_of_coloring Z₁ x₁) (hu : stabilizer_of_coloring Z₃ u) : preserves_truncation (pair_height_add Z₁ Z) (x₁ ⊞₂ u) = x₁ ⊞₂ preserves_truncation Z u := by
  have homogeneous_component_id : preserves_truncation Z₁ x₁ = x₁ := katet_metric_space.proj_of_mem_eq_self
      (convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z₁).1 (fixed_set_of_cocycle_nonempty_closed Z₁).2) f₁
  have h := dist_bound_independent_pair_projection h (fun _ _ h => h) one_point_weighted_sum_probabilistic_independence_bounds f₁ hu n₁ (by rw [homogeneous_component_id]; exact n₁)
  rw [homogeneous_component_id, dist_self, mul_zero, zero_mul] at h
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

theorem projection_ignores_independent_summand {Z₂ : saturation_set → Δ} {Z₃ : saturation_set → Θ} {Z : saturation_set → Γ'} (h : Indep Z₂ Z₃) (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z Z₃)
    {x₂ u : W.M.F} (n₂ : is_nonpositive_on_special_set x₂) (f₂ : stabilizer_of_coloring Z₂ x₂) (hu : stabilizer_of_coloring Z₃ u) : preserves_truncation Z (x₂ ⊞₂ u) = preserves_truncation Z u := by
  refine projection_depends_only_on_inner_products (fixed_set_of_cocycle_nonempty_closed Z).1 (fixed_set_of_cocycle_nonempty_closed Z).2 fun v boolean_component_weight => ?_
  have h' := (pythagorean_indep_families h n₂ zero_is_null (by rw [op_zero_right]; exact n₂) f₂ (fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g) hu
    (stabilizer_of_coloring.mono boolean_component_weight one_point_weighted_sum_probabilistic_independence_bounds)).2.1
  rwa [midpoint_zero_left, show fin_sum_inclusion x₂ (0 : W.M.F) = 0 by simp [fin_sum_inclusion, p_adic_norm_formula], zero_add] at h'

theorem double_projection_simplification {Z₁ : saturation_set → Γ} {Z₂ : saturation_set → Δ} {Z₃ : saturation_set → Θ} {Z : saturation_set → Γ'}
    (h₁ : Indep Z₁ (pair_height_add Z₂ Z₃)) (h₂ : Indep Z₂ Z₃) (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z Z₃) {x₁ x₂ u : W.M.F}
    (n₁ : is_nonpositive_on_special_set x₁) (f₁ : stabilizer_of_coloring Z₁ x₁) (n₂ : is_nonpositive_on_special_set x₂) (f₂ : stabilizer_of_coloring Z₂ x₂) (hu : stabilizer_of_coloring Z₃ u) : preserves_truncation (pair_height_add Z₁ Z)
    (x₁ ⊞₂ (x₂ ⊞₂ u)) = x₁ ⊞₂ preserves_truncation Z u := by
  have hfix : stabilizer_of_coloring (pair_height_add Z₂ Z₃) (x₂ ⊞₂ u) :=
    (fixed_set_of_cocycle_nonempty_closed (pair_height_add Z₂ Z₃)).1.box _ (stabilizer_of_coloring.mono f₂ fun _ _ h => congrArg Prod.fst h) _
      (stabilizer_of_coloring.mono hu fun _ _ h => congrArg Prod.snd h)
  rw [projection_commutes_with_addition h₁ (fun _ _ h => one_point_weighted_sum_probabilistic_independence_bounds _ _ (congrArg Prod.snd h)) n₁ f₁ hfix,
    projection_ignores_independent_summand h₂ one_point_weighted_sum_probabilistic_independence_bounds n₂ f₂ hu]

variable [Fintype Γ] [AddCommGroup Γ]

omit [W.IsDense] in
theorem iff_not_succ {x y : (saturation_set → Γ) → W.M.F} : Le x y ↔ approx_pair_shift_probabilistic_independence_bounds_2 0 x y := by
  unfold Le approx_pair_shift_probabilistic_independence_bounds_2; simp only [dist_le_zero]

omit [W.IsDense] in
theorem delta_approx_iff_pointwise {δ : ℝ} {x y : (saturation_set → Γ) → W.M.F} : approx_pair_shift_probabilistic_independence_bounds_2 δ x y ↔ ∀ E', proper_analytic_action_data E' → approx_shift_invariance δ x E'
    id (y E') := by
  exact ⟨fun h E' h_k_exists_3 E hE hind => h E E' (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, h_k_exists_3, hind⟩), fun h E E' h_idempotent =>
    have ⟨hE, h_k_exists_3, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_idempotent
    h E' h_k_exists_3 E hE hind⟩

omit [W.IsDense] in
theorem delta_approx_from_dist_bound {δ : ℝ} {x : (saturation_set → Γ) → W.M.F} (hx : Eqv x) {Z : saturation_set → Δ} {f : Δ → Γ}
    {y : W.M.F} (hy : stabilizer_of_coloring Z y) {E : saturation_set → Γ} (hE : proper_analytic_action_data E) (hi : Indep E Z)
    (h : dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ) : approx_shift_invariance δ x Z f y := by
  intro E' h_k_exists_3 h_surj_5
  obtain ⟨g, rfl, h_u_mem_2⟩ := renaming_stabilizer_and_projections.equiv_basis_exists hE h_k_exists_3 hi h_surj_5
  have boolean_component_weight : loc_action g (fun ω => E ω + f (Z ω)) = fun ω => loc_action g E ω + f (Z ω) := by
    conv_rhs => rw [← h_u_mem_2]
    rfl
  rwa [← boolean_component_weight, ← hx g _ (renaming_stabilizer_and_projections.shift hE hi f).1, ← hx g E hE, ← hy g h_u_mem_2,
    ← smul_add_distributive, ← smul_add_distributive, _root_.dist_smul]

omit [W.IsDense] in
theorem Le.smul {x y : (saturation_set → Γ) → W.M.F} (h : Le x y) (c : ℝ≥0) : Le
    (fun E => c • x E) fun E => c • y E := by
  intro E E' hu
  show (c • x _) ⊞₂ (c • y E') = (c • x E) ⊞₂ (c • y E')
  rw [← normed_smul_metric_space.box_equivariant, ← normed_smul_metric_space.box_equivariant, h E E' hu]

omit [W.IsDense] in
theorem le_constant_map : Le (gamma_condition W : (saturation_set → Γ) → W.M.F) (gamma_condition W) := by
  intro E E' hu
  obtain ⟨hE, -, h_mem_span_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  have hs : Indep (fun ω => E ω + E' ω) E' := (renaming_stabilizer_and_projections.shift hE h_mem_span_2 id).2
  rw [← (indep_pair_map_add_and_orthogonal hs).1, ← (indep_pair_map_add_and_orthogonal h_mem_span_2).1]
  refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) (fun ω ω' h => ?_) <;> simp only [pair_height_add, Prod.mk.injEq] at h ⊢
  · exact ⟨by rw [h.1, h.2], h.2⟩
  · exact ⟨add_right_cancel (b := E' ω) (by rw [h.1, h.2]), h.2⟩

set_option linter.unusedSectionVars false in
omit [W.IsDense] in
theorem constant_map_is_equimeasurable : eqv_and_measurable_structure (gamma_condition W : (saturation_set → Γ) → W.M.F) := by
  exact ⟨W_is_equiv, fun _ hE => loc_implies_of_construction hE.1⟩

set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.entropy_scalar_mult {x y : (saturation_set → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) (h : Le x y) (m : ℕ)
    {E E' : saturation_set → Γ}
    (hE : proper_analytic_action_data (pair_height_add E E')) : x (fun ω => E ω + m • E' ω) ⊞₂ y E' = x E ⊞₂ y E' := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hE, h_k_exists_3, h_mem_span_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
    have hs := renaming_stabilizer_and_projections.shift hE h_mem_span_2 fun e => m • e
    rw [← ih, ← h (fun ω => E ω + m • E' ω) E' (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hs.1, h_k_exists_3, hs.2⟩)]
    simp only [succ_nsmul, add_assoc]

theorem approx_shift_invariance.box {δ : ℝ} {x : (saturation_set → Γ) → W.M.F} (hx : eqv_and_measurable_structure x) {Z : saturation_set → Δ} {f : Δ → Γ}
    {y y' : W.M.F}
    (hy : stabilizer_of_coloring Z y) (hy' : stabilizer_of_coloring Z y') (h : approx_shift_invariance δ x Z f y) : approx_shift_invariance δ x Z f (y ⊞₂ y') := by
  intro E hE h_indep_15
  have hs := renaming_stabilizer_and_projections.shift hE h_indep_15 f
  rw [(dist_add_indep_eq hs.2 (hx.valid_implies_well_formed _ hs.1) (Eqv.span_implies hx.eqv hs.1) hy hy').2,
    (dist_add_indep_eq h_indep_15 (hx.valid_implies_well_formed E hE) (Eqv.span_implies hx.eqv hE) hy hy').2]
  exact (normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (by rw [dist_self, add_zero]; exact h E hE h_indep_15)

set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.le_scalar_monotone_probabilistic_independence_bounds_3 {x : (saturation_set → Γ) → W.M.F} (hx : Eqv x) {ϱ bound_3 : ℝ≥0} (h : Le x fun E => ϱ • gamma_condition W E)
    (h_kernel_cond : ϱ ≤ bound_3) : Le x fun E => bound_3 • gamma_condition W E := by
  intro E E' hu
  obtain ⟨t, rfl⟩ : ∃ t, bound_3 = ϱ + t := ⟨bound_3 - ϱ, (add_tsub_cancel_of_le h_kernel_cond).symm⟩
  rw [← add_smul_iterate, ← add_smul_iterate]
  exact congrArg (· ⊞₂ (t • gamma_condition W E')) (h E E' hu)

theorem nonneg_pairing_probabilistic_independence_bounds_3 {x : (saturation_set → Γ) → W.M.F} (hx : eqv_and_measurable_structure x) (hf : Le x x) {E : saturation_set → Γ}
    (hE : proper_analytic_action_data E) {u : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u) : 0 ≤ fin_sum_inclusion (x E) u := by
  obtain ⟨I, hI⟩ := hu
  obtain ⟨D, hD, d_is_integral⟩ := integer_module_rank_bound Γ (Loc.pair_height_add hE.1 (independent_family_measure.reindex_is_local I))
  have hs := renaming_stabilizer_and_projections.shift hD d_is_integral fun p => p.1
  have hle := hf E D (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, hD, Indep.symm (renaming_stabilizer_and_projections.indep_of_indep_pair_fst d_is_integral)⟩)
  rw [show (fun ω => E ω + D ω) = fun ω => D ω + E ω from funext fun ω => add_comm _ _] at hle
  have diag_conjugator_low_eigenvalue := normed_smul_metric_space.additive_pairing u (x fun ω => D ω + E ω) (x D)
  rw [normed_smul_metric_space.hermitian_trace_form_symmetric u, normed_smul_metric_space.hermitian_trace_form_symmetric u, inner_indep_families_zero (renaming_stabilizer_and_projections.indep_of_indep_pair_snd hs.2)
      (hx.valid_implies_well_formed _ hs.1) (Eqv.span_implies hx.eqv hs.1) hI, inner_indep_families_zero
      (renaming_stabilizer_and_projections.indep_of_indep_pair_snd d_is_integral) (hx.valid_implies_well_formed D hD) (Eqv.span_implies hx.eqv hD) hI, hle,
    normed_smul_metric_space.op_commutativity] at diag_conjugator_low_eigenvalue
  have H_product_rule := (pythagorean_indep_families d_is_integral (hx.valid_implies_well_formed D hD) zero_is_null
    (by rw [normed_smul_metric_space.op_zero_right]; exact hx.valid_implies_well_formed D hD) (Eqv.span_implies hx.eqv hD)
    (fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g)
    (stabilizer_of_coloring.mono (Eqv.span_implies hx.eqv hE) (renaming_stabilizer_and_projections.array_satisfies_property_with_shift E (coordinate_projection_probabilistic_independence_bounds I)))
    (stabilizer_of_coloring.mono hI (renaming_stabilizer_and_projections.Z_satisfies_property_with_shift E (coordinate_projection_probabilistic_independence_bounds I)))).2.1
  rw [normed_smul_metric_space.midpoint_zero_left, normed_smul_metric_space.inner_zero_right_normed_cone_structure_3, zero_add, normed_smul_metric_space.hermitian_trace_form_symmetric] at H_product_rule
  linarith [normed_smul_metric_space.hermitian_trace_form_symmetric ((x D) ⊞₂ (x E)) u]

theorem delta_approx_doubled {δ : ℝ} {x : (saturation_set → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : approx_pair_shift_probabilistic_independence_bounds_2 δ x fun E => ϱ • gamma_condition W E)
    {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (κ : Δ → Γ) : approx_shift_invariance (2 * δ) x Z κ (ϱ • gamma_condition W Z) := by
  simpa using approx_shift_composition hx (scaled_function_is ϱ) h
    (fun g hg => by rw [smul_comm, W_Z_satisfies_predicate one_point_weighted_sum_probabilistic_independence_bounds g hg]) (scaled_exact_shift_invariance ϱ κ)

theorem le_implies_shift_invariance {x : (saturation_set → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • gamma_condition W E)
    {E : saturation_set → Γ} {Z : saturation_set → Δ} (hE : proper_analytic_action_data E) (hi : Indep E Z) (κ : Δ → Γ) : x
    (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • gamma_condition W Z = x E ⊞₂ ϱ • gamma_condition W Z := by
  simpa using delta_approx_doubled hx (iff_not_succ.1 h) hi.2.1 κ E hE hi

set_option linter.unusedVariables false in
theorem structure_morphism_data {x y : (saturation_set → Γ) → W.M.F} (hx : Eqv x) (hy : eqv_and_measurable_structure y) (h : Le x y) {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    {f : Δ → Γ} {z : W.M.F} (hz : stabilizer_of_coloring Z z) (h' : approx_shift_invariance 0 y Z f z) : approx_shift_invariance 0 x Z f z := by
  simpa using approx_shift_composition hx hy (iff_not_succ.1 h) hz h'

theorem Le.trans {x y z : (saturation_set → Γ) → W.M.F} (hx : Eqv x) (hy : eqv_and_measurable_structure y) (hz : Eqv z) (h : Le x y)
    (h' : Le y z) : Le x z := by
  refine iff_not_succ.2 (delta_approx_iff_pointwise.2 fun E hE => ?_)
  simpa using approx_shift_composition hx hy (iff_not_succ.1 h) (Eqv.span_implies hz hE) (delta_approx_iff_pointwise.1 (iff_not_succ.1 h') E hE)

theorem cell_lifting_data {δ : ℝ} {x : (saturation_set → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : approx_pair_shift_probabilistic_independence_bounds_2 δ x fun E => ϱ • gamma_condition W E)
    {E₁ E₂ : saturation_set → Γ} (h₁ : proper_analytic_action_data E₁) (h₂ : proper_analytic_action_data E₂) :
    dist (x E₁) (x E₂) ≤ 2 * δ + 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  have : Nonempty Γ := ⟨0⟩
  have hPl : Loc (pair_height_add E₁ E₂) := Loc.pair_height_add h₁.1 h₂.1
  obtain ⟨A, hA, h_sigma_3⟩ := integer_module_rank_bound Γ hPl
  have uniform_independent_approx := Indep.apply_equiv_x hA h_sigma_3 fun p => Equiv.subLeft p.1
  have obtain_extra_2 : proper_analytic_action_data fun ω => E₁ ω - A ω := uniform_independent_approx.1
  have d_bound : proper_analytic_action_data fun ω => E₂ ω - A ω := (Indep.apply_equiv_x hA h_sigma_3 fun p => Equiv.subLeft p.2).1
  have reduce_polynomial_identity_to_S : ∀ {E : saturation_set → Γ}, proper_analytic_action_data E → Indep A E →
      dist (x E ⊞₂ ϱ • gamma_condition W fun ω => E ω - A ω) (x A ⊞₂ ϱ • gamma_condition W fun ω => E ω - A ω) ≤ δ := by
    intro E hE h_le_sup_left
    have h := h A (fun ω => E ω - A ω) <| proper_analytic_action_data.comp (indep_pair_iff_probabilistic_independence_bounds_3.2
      ⟨hA, hE, h_le_sup_left⟩) (equiv_is_measurable ((Equiv.refl Γ).prodShear Equiv.subRight))
    rwa [show (fun ω => A ω + (E ω - A ω)) = E from funext fun ω => by abel] at h
  set c₁ := ϱ • gamma_condition W fun ω => E₁ ω - A ω
  set c₂ := ϱ • gamma_condition W fun ω => E₂ ω - A ω
  have left_cancellation_x : dist (x E₁ ⊞₂ c₁) (x E₂ ⊞₂ c₁) = dist (x E₁) (x E₂) := by
    rw [op_commutativity (x E₁), op_commutativity (x E₂)]
    exact (dist_add_indep_eq uniform_independent_approx.2 ((scaled_function_is ϱ).valid_implies_well_formed _ obtain_extra_2)
      (fun g hg => by rw [smul_comm, W_Z_satisfies_predicate obtain_extra_2.1 g hg]) (stabilizer_of_coloring.mono (Eqv.span_implies hx h₁)
      (renaming_stabilizer_and_projections.array_satisfies_property_with_shift E₁ E₂)) (stabilizer_of_coloring.mono (Eqv.span_implies hx h₂) (renaming_stabilizer_and_projections.Z_satisfies_property_with_shift E₁ E₂))).1
  have hVl : Loc fun ω => E₁ ω - E₂ ω := Loc.comp hPl fun p : Γ × Γ => p.1 - p.2
  have hbound : ∀ {Y : saturation_set → Γ}, Loc Y →
      measurable_wrt (pair_height_add (fun ω => E₁ ω - A ω) fun ω => E₂ ω - A ω) (pair_height_add Y fun ω => E₁ ω - E₂ ω) →
      H (pair_height_add (fun ω => E₁ ω - A ω) fun ω => E₂ ω - A ω) ≤ H Y + H fun ω => E₁ ω - E₂ ω :=
    fun hY hf => (entropy_deterministic_map (Loc.pair_height_add hY hVl) hf).trans (entropy_pair_subadditivity hY hVl)
  have hb₁ := hbound d_bound.1 <| measurable_map_cone (fun p => (p.1 + p.2, p.1)) fun ω =>
    Prod.ext (by dsimp only; abel) rfl
  have hb₂ := hbound obtain_extra_2.1 <| measurable_map_cone (fun p => (p.1, p.1 - p.2)) fun ω =>
    Prod.ext rfl (by dsimp only; abel)
  have hc : dist c₁ c₂ ≤ ϱ * (2 * √(H fun ω => E₁ ω - E₂ ω)) := by
    rw [dist_smul_eq_mul_dist_v2]
    refine mul_le_mul_of_nonneg_left ?_ ϱ.coe_nonneg
    linarith [dist_W_triangle_bound (W := W) obtain_extra_2.1 d_bound.1, Real.sqrt_le_sqrt (sub_le_iff_le_add'.2 hb₁),
      Real.sqrt_le_sqrt (sub_le_iff_le_add'.2 hb₂)]
  linarith [dist_triangle4 (x E₁ ⊞₂ c₁) (x A ⊞₂ c₁) (x A ⊞₂ c₂) (x E₂ ⊞₂ c₂),
    dist_triangle (x E₁ ⊞₂ c₁) (x E₂ ⊞₂ c₂) (x E₂ ⊞₂ c₁), dist_comm (x A ⊞₂ c₂) (x E₂ ⊞₂ c₂),
    dist_comm c₂ c₁, shift_preserves_distance_orthogonal_shift_algebra (x A) c₁ (x A) c₂, shift_preserves_distance_orthogonal_shift_algebra (x E₂) c₂ (x E₂) c₁, dist_self (x A),
    dist_self (x E₂), reduce_polynomial_identity_to_S h₁ (renaming_stabilizer_and_projections.indep_of_indep_pair_fst h_sigma_3),
    reduce_polynomial_identity_to_S h₂ (renaming_stabilizer_and_projections.indep_of_indep_pair_snd h_sigma_3)]

theorem quadratic_bound_via_local_section {δ : ℝ} {q : (saturation_set → Γ) → W.M.F} (hq : eqv_and_measurable_structure q) {ϱ : ℝ≥0}
    (h : Le q fun E => ϱ • gamma_condition W E) {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {f : Δ → Γ} (hf : proper_analytic_action_data (f ∘ Z))
    {y : W.M.F} (hy : stabilizer_of_coloring Z y) (h' : approx_shift_invariance δ q Z f y) : p_adic_norm_formula (q (f ∘ Z)) ^ 2 - δ * p_adic_norm_formula
    (q (f ∘ Z)) ≤ fin_sum_inclusion (q (f ∘ Z)) y := by
  have : Nonempty Γ := ⟨0⟩
  obtain ⟨I, hI⟩ := one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨E, J, hIJ, hE, hB⟩ := setup_instance_with_nezero_nat Γ I
  have h_nonneg_product_32 := independent_family_measure.is_implies_depends_on_independent_family_measure_3 hB
  have h_indep_15 : Indep E Z := indep_of_disjoint_index_sets h_nonneg_product_32 hI hIJ.symm
  have hS := renaming_stabilizer_and_projections.shift hE h_indep_15 f
  have hqV := stabilizer_of_coloring.mono (Eqv.span_implies hq.eqv hf) (renaming_stabilizer_and_projections.measurable_function_is_renaming f Z)
  have h₁ := (inner_lipschitz_in_second_arg (q fun ω => E ω + f (Z ω)) _ _).trans
    (mul_le_mul_of_nonneg_left (h' E hE h_indep_15) (norm_nonneg_normed_cone_structure_3 _))
  have h₂ := additive_pairing (q fun ω => E ω + f (Z ω)) (q fun ω => E ω + f (Z ω)) y
  rw [norm_sq_eq_sq_norm, inner_indep_families_zero hS.2 (hq.valid_implies_well_formed _ hS.1) (Eqv.span_implies hq.eqv hS.1) hy, add_zero] at h₂
  have h_norm_bound_31 : Indep (f ∘ Z) E := Indep.symm (Indep.mono h_indep_15
    (renaming_stabilizer_and_projections.Z_independent_of_itself E) (renaming_stabilizer_and_projections.measurable_function_is_renaming f Z))
  have hshift := h (f ∘ Z) E (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hf, hE, h_norm_bound_31⟩)
  simp only [Function.comp_apply, add_comm (f (Z _))] at hshift
  have hO := partition_block.weight_inverse_exists (W := W) (partition_block.image_finset_under_embedding_dense_module_evaluation J)
  have top_relation := partition_block.predicate_implies_measure_equality (W := W) (B := partition_block.image_finset_under_embedding_dense_module_evaluation J) (show renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J ((1 : equiv_relabeling_as_monodromy_matrix)⁻¹ • q E)
    by rw [inv_one, one_smul]; exact (Eqv.span_implies hq.eqv hE).indep_implies_determined h_nonneg_product_32)
  have h_box_sum : ∀ {w : W.M.F}, stabilizer_of_coloring Z w → (partition_block.top W (partition_block.image_finset_under_embedding_dense_module_evaluation J)).good_matrix_predicate
      (partition_block.neg_2 W (partition_block.image_finset_under_embedding_dense_module_evaluation J)) w :=
    fun hw => partition_block.implies_block_move_decomposition (show all_steps_in_complement_family W J ((1 : equiv_relabeling_as_monodromy_matrix)⁻¹ • _) by
      rw [inv_one, one_smul]; exact renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.identity_lift_in_equivalence_class (hw.indep_implies_determined hI) hIJ.symm)
  have bound_add_diophantine_approximation_bounds_7 := (hO.smul ϱ).additive_pairing
    ((hO.smul ϱ).witness_equivalence_under_condition.2 ((hO.witness_equivalence_under_condition.1 (h_box_sum hqV)).relation_smul_left ϱ))
    ((hO.smul ϱ).witness_equivalence_under_condition.2 ((hO.witness_equivalence_under_condition.1
        (hO.between_add_closed top_relation (h_box_sum hy))).relation_smul_left ϱ))
  rw [partition_block.Is.top hB] at bound_add_diophantine_approximation_bounds_7
  have h₃ := additive_pairing (q E ⊞₂ y) (q fun ω => E ω + f (Z ω)) (ϱ • gamma_condition W E)
  rw [hshift, bound_add_diophantine_approximation_bounds_7] at h₃
  have H_product_rule := (pythagorean_indep_families h_indep_15 (hq.valid_implies_well_formed E hE) (fun p _ => by simp [fin_sum_inclusion, p_adic_norm_formula, dist_comm])
    (by rw [op_zero_right]; exact hq.valid_implies_well_formed E hE) (Eqv.span_implies hq.eqv hE)
    (common_fixed_set_nonempty_closed (X := W.M.F) {g | loc_action g E = E}).1.zero hy hqV).2.1
  rw [midpoint_zero_left, show fin_sum_inclusion (q E) (0 : W.M.F) = 0 by simp [fin_sum_inclusion, p_adic_norm_formula]] at H_product_rule
  rw [renaming_stabilizer_and_projections.equiv_map_invariant_on_independent hq.eqv hS.1 hf, hermitian_trace_form_symmetric _ (q E ⊞₂ y)] at *
  rw [hermitian_trace_form_symmetric (q (f ∘ Z))]
  linarith

theorem energy_inequality_under_approximation {δ : ℝ} {y q : (saturation_set → Γ) → W.M.F} (hy : Eqv y) (hq : eqv_and_measurable_structure q) (h : approx_pair_shift_probabilistic_independence_bounds_2 δ y q)
    {E : saturation_set → Γ} (hE : proper_analytic_action_data E) : p_adic_norm_formula (y E) ≤ p_adic_norm_formula (q E) + p_adic_norm_formula (proj_onto_set (y E)) + δ := by
  have : Nonempty Γ := ⟨0⟩
  obtain ⟨E', h_k_exists_3, extended_family⟩ := integer_module_rank_bound Γ hE.1
  have h_mem_span_2 := Indep.symm extended_family
  have hS := renaming_stabilizer_and_projections.shift hE h_mem_span_2 fun c => c
  have hS' : Indep (fun ω => E ω + E' ω) E := by
    simpa only [add_comm (E' _)] using (renaming_stabilizer_and_projections.shift h_k_exists_3 extended_family fun c => c).2
  have hd := h E E' (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, h_k_exists_3, h_mem_span_2⟩)
  set F : saturation_set → Γ := fun ω => E ω + E' ω
  have h_rat_between := hq.valid_implies_well_formed E' h_k_exists_3
  have lie_basis_def := Eqv.span_implies hq.eqv h_k_exists_3
  have h_annulus_bound : ∀ {G : saturation_set → Γ}, Indep E' G → stabilizer_of_coloring G (y G) → preserves_truncation G (y G ⊞₂ q E') = y G :=
    fun hG h_y_property_3 => by
      rw [op_commutativity, projection_ignores_independent_summand hG (renaming_stabilizer_and_projections.Z_independent_of_itself _) h_rat_between lie_basis_def h_y_property_3]
      exact katet_metric_space.proj_of_mem_eq_self (fiber_measurable_sieve_projection_bounds _) h_y_property_3
  have hK₀ : convex_cone_with_addition {p : W.M.F | global_stabilizer p} ∧ IsClosed {p : W.M.F | global_stabilizer p} := by
    simpa [global_stabilizer] using common_fixed_set_nonempty_closed (X := W.M.F) Set.univ
  have hK₁ := common_fixed_set_nonempty_closed (X := W.M.F) {g | loc_action g E = E}
  have hK₂ := common_fixed_set_nonempty_closed (X := W.M.F) {g | loc_action g F = F}
  have h_three_le_iterate := iterate_R_ge_two hK₀.1 hK₀.2 hK₁.1 hK₁.2 hK₂.1 hK₂.2 (fun v boolean_component_weight => by
      change preserves_truncation E v ∈ {p : W.M.F | global_stabilizer p}
      rw [independent_averaging_eq_base (Z' := F) (Indep.symm hS') boolean_component_weight]
      exact katet_metric_space.proj_mem (convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty hK₀.1 hK₀.2) v) (y E ⊞₂ q E')
  change p_adic_norm_formula (preserves_truncation E (y E ⊞₂ q E')) ^ 2 + p_adic_norm_formula (preserves_truncation F (y E ⊞₂ q E')) ^ 2 ≤
    p_adic_norm_formula (y E ⊞₂ q E') ^ 2 + p_adic_norm_formula (proj_onto_set (y E ⊞₂ q E')) ^ 2 at h_three_le_iterate
  have hp₀ : proj_onto_set (y E ⊞₂ q E') = proj_onto_set (y E) := by
    rw [op_commutativity]; exact (indep_box_projection_eq extended_family h_rat_between lie_basis_def (Eqv.span_implies hy hE)).1
  have hn : p_adic_norm_formula (y E ⊞₂ q E') ^ 2 = p_adic_norm_formula (y E) ^ 2 + p_adic_norm_formula (q E') ^ 2 := by
    rw [norm_sq_expansion, hermitian_trace_form_symmetric, inner_indep_families_zero extended_family h_rat_between lie_basis_def (Eqv.span_implies hy hE)]; ring
  rw [h_annulus_bound extended_family (Eqv.span_implies hy hE), hp₀, hn, renaming_stabilizer_and_projections.equiv_map_invariant_on_independent hq.eqv h_k_exists_3 hE] at h_three_le_iterate
  have hlip := (katet_metric_space.proj_is_lipschitz_one (fiber_measurable_sieve_projection_bounds (W := W) F)).dist_le_mul (y F ⊞₂ q E') (y E ⊞₂ q E')
  change dist (preserves_truncation F (y F ⊞₂ q E')) (preserves_truncation F (y E ⊞₂ q E')) ≤ 1 * _ at hlip
  rw [one_mul, h_annulus_bound (Indep.symm hS.2) (Eqv.span_implies hy hS.1)] at hlip
  have distance_triangle_ineq : p_adic_norm_formula (y F) ≤ p_adic_norm_formula (preserves_truncation F (y E ⊞₂ q E')) + δ := by
    unfold p_adic_norm_formula; linarith [dist_triangle (y F) (preserves_truncation F (y E ⊞₂ q E')) 0]
  rw [renaming_stabilizer_and_projections.equiv_map_invariant_on_independent hy hS.1 hE] at distance_triangle_ineq
  nlinarith [norm_nonneg_normed_cone_structure_3 (preserves_truncation F (y E ⊞₂ q E')), norm_nonneg_normed_cone_structure_3 (q E), norm_nonneg_normed_cone_structure_3 (proj_onto_set (y E)),
    mul_nonneg (norm_nonneg_normed_cone_structure_3 (q E)) (norm_nonneg_normed_cone_structure_3 (proj_onto_set (y E)))]

end entropy_decomposition_determinant.probabilistic_independence_bounds
