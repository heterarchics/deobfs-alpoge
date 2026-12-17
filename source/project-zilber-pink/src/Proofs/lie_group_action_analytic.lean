import Proofs.galois_descent_twist_analytic
import Proofs.bounded_function_subalgebra
import Proofs.uniformly_expressible_decomp
import Proofs.analytic_matrix_valued_functions
import Proofs.equivariant_homomorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.K
open Matrix Complex Filter Topology
open almost_complex_lattice_automorphic.L (gl_int_to_matrix_R gl_int_to_matrix_R_mul gl_int_to_matrix_R_inv rat_det_mul coe_matrix_one hom_equivariance_of_ad equiv_implies_bijective_and_image_containment)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family image_density_property integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition analytic_on_chart_iff membership_preserved_on_X evaluation_map_well_defined unit_element_one zero_mem_V)
open group_action_analytic_solution (chart_data_structure)
open group_action_analytic_solution.analytic_matrix_valued_functions (linear_combination_of_evaluations analytic_at_coe_map auxiliary_analytic_bound)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g : sq_matrix D.n ℝ} {f : function_fin_to_complex D} {y : vec_2 D.n ℝ} {k M : ℕ} {γ : gl_int D.n}

theorem fixed_under_composed_action (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (c : chart_data_structure D) (h : uniformly_expressible_family D g) :
    DifferentiableOn ℂ (fun v => c.cd (g *ᵥ c.pt v)) c.Ω := fun v boolean_component_weight => by
  obtain ⟨l, e⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have e' : ∀ y ∈ D.X, c.cd y = l (D.co D.y₀ y) := fun y hy =>
    (LinearMap.congr_fun e _).symm.trans (congrArg l (c.bij.2 y hy).2.2)
  have a2 : ∀ y ∈ D.X, DifferentiableAt ℝ (fun y => l (D.co D.y₀ y)) y := fun y h =>
    ((linear_combination_of_evaluations (l.restrictScalars ℝ) _).comp (analytic_at_coe_map hc ce zero_mem_V h)).differentiableAt
  have n := c.op.1.mem_nhds boolean_component_weight
  have m := fun x (hx : x ∈ c.Ω) => h.2 _ (c.bij.1 x hx).1
  obtain ⟨m1, double_poly_map, -⟩ := c.bij.2 _ (m v boolean_component_weight)
  have d1 : HasFDerivAt (fun v => g *ᵥ c.pt v) _ v :=
    g.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp v (c.analytic.1 v boolean_component_weight).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c.cd (g *ᵥ c.pt v)) v := (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v
    (a2 _ (m v boolean_component_weight)) d1.differentiableAt).congr_of_eventuallyEq (mem_of_superset n fun x hx => e' _ (m x hx))
  have d3 := (c.analytic.1 _ m1).differentiableAt.hasFDerivAt
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (g *ᵥ c.pt v)) v d3 d2.hasFDerivAt).unique
    (d1.congr_of_eventuallyEq (mem_of_superset n fun x hx => (c.bij.2 _ (m x hx)).2.1))
  have e2 := (HasFDerivAt.comp (f := c.pt) _ (a2 _ (c.bij.1 _ m1).1).hasFDerivAt d3).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq (mem_of_superset (c.op.1.mem_nhds m1) fun x hx =>
      (e' _ (c.bij.1 x hx).1).symm.trans (c.bij.1 x hx).2))
  have g_inverse_lipschitz : ∀ w, fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w) =
      g *ᵥ fderiv ℝ c.pt v w := fun w => congrArg (· w) e1
  refine (auxiliary_analytic_bound d2 fun w => Function.LeftInverse.injective (f := fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)))
    (g := fderiv ℝ (fun y => l (D.co D.y₀ y)) (c.pt (c.cd (g *ᵥ c.pt v)))) (fun w => congrArg (· w) e2)
      ?_).differentiableWithinAt
  rw [g_inverse_lipschitz, c.cr v boolean_component_weight, c.cr _ m1, g_inverse_lipschitz, double_poly_map, mulVec_neg, mulVec_mulVec, mulVec_mulVec, h.1.2]

theorem action_preserves_function_space (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (c : chart_data_structure D) (h : uniformly_expressible_family D g) (m : f ∈ D.tempered_analytic_functions) :
    (fun y => f (g *ᵥ y)) ∈ D.tempered_analytic_functions := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (boolean_component_weight : v ∈ c.Ω) => c.bij.2 _ (h.2 _ (c.bij.1 v boolean_component_weight).1)
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(analytic_on_chart_iff c).2 ((((analytic_on_chart_iff c).1 a).comp (fixed_under_composed_action hc ce c h) fun v boolean_component_weight => (mm v boolean_component_weight).1).congr
    fun v boolean_component_weight => congrArg f (mm v boolean_component_weight).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (h.2 _ hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

theorem vanishing_on_domain_implies_global (c : chart_data_structure D) (h : ∀ y ∈ D.X, analytic_at_point_galois_descent_framework D f y) : D.smooth_decay_condition f := (analytic_on_chart_iff c).2 fun v boolean_component_weight => by
  obtain ⟨φ, a, b⟩ := h _ (c.bij.1 v boolean_component_weight).1
  have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v boolean_component_weight => by
    rw [← (c.bij.2 _ (c.bij.1 v boolean_component_weight).1).2.2, (c.bij.1 v boolean_component_weight).2]
  rw [e v boolean_component_weight] at a
  exact (DifferentiableAt.comp (f := c.B.mulVec) v a.differentiableAt
    c.B.mulVecLin.toContinuousLinearMap.differentiableAt).differentiableWithinAt.congr_of_eventuallyEq_of_mem
      (((((c.analytic.1.continuousOn v boolean_component_weight).tendsto_nhdsWithin fun x hx => (c.bij.1 x hx).1).eventually b).and
        self_mem_nhdsWithin).mono fun x h => h.1.trans (congrArg φ (e x h.2))) boolean_component_weight

theorem coercion_commutes (γ : gl_int D.n) : matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f = fiber_set_bounded_dependence_structure D (gl_int_to_matrix_R ℝ γ) k f :=
  funext fun y => congrArg (f (multiplicative_action_instance γ y) / D.twisted_determinant · y ^ k) (Matrix.ext fun _ _ => (ofReal_intCast _).symm)

theorem rational_matrix_to_real_group {g : sq_matrix D.n ℚ} (h : D.matroid_isomorphism D g) : uniformly_expressible_family D (map_to_real_x g) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (equiv_implies_bijective_and_image_containment h).1.2), hom_equivariance_of_ad h.2.2⟩, h.2.2.2⟩

theorem rational_matrix_inverse_product {g : sq_matrix D.n ℚ} (h : D.matroid_isomorphism D g) : map_to_real_x g * map_to_real_x g⁻¹ = 1 :=
  (rat_det_mul _ _).symm.trans ((congrArg map_to_real_x (mul_nonsing_inv g (Ne.isUnit fun z => (rational_matrix_to_real_group h).1.1.ne_zero
    (((Rat.castHom ℝ).map_det g).symm.trans ((congrArg _ z).trans (map_zero _)))))).trans coe_matrix_one)

theorem den {n : ℕ} (A : sq_matrix n ℚ) : (Int.castRingHom ℝ).mapMatrix A.num = (A.den : ℝ) • map_to_real_x A := Matrix.ext fun i j => by
  simpa [map_to_real_x, mul_comm] using
    congrArg (Rat.cast : ℚ → ℝ) ((div_eq_iff (Nat.cast_ne_zero.2 A.den_ne_zero)).1 (A.num_div_den i j))

theorem finite_transversal {G : Type} [Group G] {Γ Λ : Subgroup G} (h : Γ.relIndex Λ ≠ 0) :
    ∃ Δ : Set G, Δ.Finite ∧ Δ ⊆ Λ ∧ ∀ γ ∈ Λ, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ Γ := by
  have := Subgroup.index_ne_zero_iff_finite.1 h
  refine ⟨Set.range fun q : Λ ⧸ Γ.subgroupOf Λ => (q.out⁻¹).1, Set.finite_range _,
    Set.range_subset_iff.2 fun q => (q.out⁻¹).2, fun γ a => ⟨_, ⟨QuotientGroup.mk ⟨γ, a⟩⁻¹, rfl⟩, ?_⟩⟩
  simpa [Subgroup.mem_subgroupOf] using
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Γ.subgroupOf Λ) ⟨γ, a⟩⁻¹)).symm

variable (cn : image_density_property)
include cn
theorem cocycle_property (h : uniformly_expressible_family D g) (hy : y ∈ D.X) : D.twisted_determinant (g.map ofReal) y ≠ 0 ∧
    ∀ G, D.twisted_determinant (G * g.map ofReal) y = D.twisted_determinant G (g *ᵥ y) * D.twisted_determinant (g.map ofReal) y :=
  ((cn D).1 _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.G.uniformly_expressible_family.c h) y hy _ (((cn D).2.1 g h).2 y hy)).imp_right And.left

theorem composition_law_group_action_invariance_and_polynomial_algebra (g' : sq_matrix D.n ℝ) (h : uniformly_expressible_family D g) (hy : y ∈ D.X) : fiber_set_bounded_dependence_structure D g k (fiber_set_bounded_dependence_structure D g' k f) y = fiber_set_bounded_dependence_structure D (g' * g) k f y := by
  unfold fiber_set_bounded_dependence_structure
  rw [mulVec_mulVec, div_div, ← mul_pow, ← (cocycle_property cn h hy).2]
  exact congrArg (_ / D.twisted_determinant · y ^ k) (Matrix.map_mul (f := ofRealHom)).symm

theorem identity_group_action_invariance_and_polynomial_algebra (hy : y ∈ D.X) : fiber_set_bounded_dependence_structure D 1 k f y = f y := by
  unfold fiber_set_bounded_dependence_structure
  rw [one_mulVec, Matrix.map_one _ ofReal_zero ofReal_one, unit_element_one cn hy, one_pow, div_one]

theorem preserves_function_space (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (c : chart_data_structure D) (h : uniformly_expressible_family D g) (m : f ∈ D.tempered_analytic_functions) : fiber_set_bounded_dependence_structure D g k f ∈ D.tempered_analytic_functions :=
  membership_preserved_on_X (action_preserves_function_space hc ce c h ((symplectic_family_condition D).mul_mem m ((symplectic_family_condition D).pow_mem (evaluation_map_well_defined cn (g⁻¹.map ofReal)) k))) fun y hy => by
    have e := (cocycle_property cn h hy).2 (g⁻¹.map ofReal)
    rw [show g⁻¹.map ofReal * g.map ofReal = 1 from matrix_entrywise_analytic_complex_structure_analytic_matrices.G.phi_galois_inverse (nonsing_inv_mul g h.1.1), unit_element_one cn hy] at e
    unfold fiber_set_bounded_dependence_structure
    rw [div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl

theorem congruence_element_maps_to_group (h : γ ∈ D.tag_of M) : uniformly_expressible_family D (gl_int_to_matrix_R ℝ γ) := (cn D).2.2.1 γ (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition h)

theorem lifted_composition (β : gl_int D.n) (h : γ ∈ D.tag_of M) (hy : y ∈ D.X) : matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β k f) y = matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D (β * γ) k f y := by
  rw [coercion_commutes, coercion_commutes, coercion_commutes, composition_law_group_action_invariance_and_polynomial_algebra cn _ (congruence_element_maps_to_group cn h) hy, gl_int_to_matrix_R_mul]

theorem unit_norm_lift (h : uniformly_expressible_family D (gl_int_to_matrix_R ℝ γ)) : preserves_structure D.L D.y₀ γ :=
  have mp : ∀ y : vec_2 D.n ℤ, (ad D.L ℤ y).map (Int.castRingHom ℝ) = ad D.L ℝ fun i => y i := fun y =>
    Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply, -zsmul_eq_mul]
  ⟨fun x => Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective (Matrix.map_mul.trans ((congrArg _ (mp x)).trans
    ((h.1.2 _).trans ((congrArg (· * _) ((congrArg (ad D.L ℝ) (funext fun i =>
      ((Int.castRingHom ℝ).map_mulVec γ.1 x i).symm)).trans (mp _).symm)).trans Matrix.map_mul.symm)))),
    (Set.image_subset_iff.2 h.2).antisymm fun y hy => ⟨_, ((cn D).2.1 _ h).1.2 y hy,
      (mulVec_mulVec _ _ _).trans (by rw [mul_nonsing_inv _ h.1.1, one_mulVec])⟩⟩

theorem conj (lv : F.theta_abelian_variety_heights) {g : sq_matrix D.n ℚ} (h : D.matroid_isomorphism D g) : ∃ d, 0 < d ∧ ∀ M, ∀ β ∈ D.tag_of (M * d), ∃ β' ∈ D.tag_of M,
    gl_int_to_matrix_R ℝ β' * map_to_real_x g = map_to_real_x g * gl_int_to_matrix_R ℝ β := by
  have u := rational_matrix_inverse_product h
  have u' := mul_eq_one_comm.1 u
  refine ⟨g.den * g⁻¹.den, Nat.pos_of_ne_zero (mul_ne_zero g.den_ne_zero g⁻¹.den_ne_zero), fun M β b => ?_⟩
  have key : ∀ β ∈ D.tag_of (M * (g.den * g⁻¹.den)), ∃ T : sq_matrix D.n ℤ, congruent_mod_n M T 1 ∧
      (Int.castRingHom ℝ).mapMatrix T = map_to_real_x g * gl_int_to_matrix_R ℝ β * map_to_real_x g⁻¹ := fun β b => by
    choose S hS using (((lv D _).1 β).1 b).2
    refine ⟨1 + M • (g.num * of S * g⁻¹.num), fun i j => ⟨_, by rw [add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩, ?_⟩
    rw [show gl_int_to_matrix_R ℝ β = 1 + ((M : ℝ) * (g.den * g⁻¹.den)) • (Int.castRingHom ℝ).mapMatrix (of S) from Matrix.ext fun i j =>
      (congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hS i j))).trans (by simp [one_apply]), map_add, map_one, map_nsmul,
      map_mul, map_mul, den, den, mul_add, add_mul, mul_one, u]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨T, t1, t2⟩ := key β b
  obtain ⟨T', -, sum_bounded_by_next_growth⟩ := key _ (inv_mem b)
  have e : T * T' = 1 := Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective
    (show (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix 1 by
      rw [map_mul, t2, sum_bounded_by_next_growth, map_one]
      simp only [mul_assoc]
      rw [← mul_assoc (map_to_real_x g⁻¹), u', one_mul, ← mul_assoc (gl_int_to_matrix_R ℝ β), (gl_int_to_matrix_R_inv β).1, one_mul, u])
  exact ⟨⟨T, T', e, mul_eq_one_comm.1 e⟩, ((lv D M).1 _).2 ⟨unit_norm_lift cn ((congrArg (uniformly_expressible_family D) t2).mpr (matrix_entrywise_analytic_complex_structure_analytic_matrices.G.uniformly_expressible_family.mul (matrix_entrywise_analytic_complex_structure_analytic_matrices.G.uniformly_expressible_family.mul
    (rational_matrix_to_real_group h) (congruence_element_maps_to_group cn b)) (inv_eq_right_inv u ▸ ((cn D).2.1 _ (rational_matrix_to_real_group h)).1))), t1⟩,
    (congrArg (· * map_to_real_x g) t2).trans (by simp only [mul_assoc, u', mul_one])⟩

end almost_complex_lattice_automorphic.galois_descent_framework.K
