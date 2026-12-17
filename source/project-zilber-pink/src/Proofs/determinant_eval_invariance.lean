import Proofs.derivation_flatness
import Proofs.polynomial_vanishing_transfer
import Proofs.projection_intertwining
import Proofs.modular_form_trace_identity
import Proofs.bounded_lattice_approximation_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.P
open Matrix Complex Filter Topology automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab almost_complex_lattice_automorphic.H
open almost_complex_lattice_automorphic.transfer_structure_congruence (taylor_determinant SL)
open almost_complex_lattice_automorphic.transfer_structure_congruence.polynomial_vanishing_transfer (cons_vector_def)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.group_action_analytic_solution.bordered_matrix_and_killing_form (fromBlocks_2 fixed_subfield_def det_border_extension bilinear_form_pm_conjugate bilinear_form_ad_antisymmetry bilinear_form_matrix_repr mulvec_KB_eq_neg_I_smul)
variable {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (cn : image_density_property) {x y : vec_2 D.n ℝ} {g : sq_matrix D.n ℝ} {α β : sq_matrix D.n ℚ} {k : ℕ}
  {f f' : vec_2 D.n ℝ → ℂ} {F F' : Fin (c.N + 1) → vec_2 D.n ℝ → ℂ}

theorem function_agreement_preserves_evaluation (e : ∀ x ∈ D.X, f x = f' x) (hy : y ∈ D.X) : cons_vector_def c f y = cons_vector_def c f' y := by
  have : (fun v => f (c.pt v)) =ᶠ[𝓝 (c.cd y)] fun v => f' (c.pt v) :=
    (c.op.1.eventually_mem (c.bij.2 y hy).1).mono fun v h => e _ (c.bij.1 v h).1
  rw [cons_vector_def, cons_vector_def, e y hy, this.fderiv_eq]
theorem wronskian_det_formula (F : Fin (c.N + 1) → vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) : taylor_determinant c F y = (of fun i => cons_vector_def c (F i) y).det := rfl
theorem sum_family_eventually_eq (e : ∀ i, ∀ x ∈ D.X, F i x = F' i x) (hy : y ∈ D.X) : taylor_determinant c F y = taylor_determinant c F' y :=
  congrArg det (congrArg of (funext fun i => function_agreement_preserves_evaluation c (e i) hy))
theorem submonoid_element_is_nonsingular (h : D.matroid_isomorphism D α) : uniformly_expressible_family D (map_to_real_x α) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.equiv_implies_bijective_and_image_containment h).1.1), L.hom_equivariance_of_ad h.2.2⟩, h.2.2.2⟩
theorem map_of_real_equals_embedding (α : sq_matrix D.n ℚ) : (map_to_real_x α).map ofReal = le_pow_base_bound α := Matrix.ext fun _ _ => ofReal_ratCast _
theorem eval_preserves_domain (h : D.matroid_isomorphism D α) (hx : x ∈ D.X) : map_submodule_by_linear D α x ∈ D.X := h.2.2.2 x hx
theorem transitivity_of (α β : sq_matrix D.n ℚ) (x : vec_2 D.n ℝ) : map_submodule_by_linear D (α * β) x = map_submodule_by_linear D α (map_submodule_by_linear D β x) :=
  (congrArg (· *ᵥ x) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem mul_integral_extension_automorphism_4 (α β : sq_matrix D.n ℚ) : le_pow_base_bound (α * β) = le_pow_base_bound α * le_pow_base_bound β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem eval_equiv_construction (γ : gl_int D.n) : e_is_idempotent (int_vec_to_rat γ) k f = matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f := funext fun x =>
  congrArg₂ (fun a b => f a / D.twisted_determinant b x ^ k) (congrFun (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ) x) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem componentwise_preserves_property {M : ℕ} {κ : Type} {θ : vec_2 D.n ℝ → κ → ℂ} (w : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M θ k) (i : κ) : D.symplectic_change_of_basis M k fun x => θ x i :=
  mul_one k ▸ (w.2 1 _).2 ⟨.X i, MvPolynomial.isHomogeneous_X ℂ i, fun _ _ => (MvPolynomial.eval_X _).symm⟩
theorem power_preserves_property_diagonalization_polynomial_relations {M : ℕ} (h : D.symplectic_change_of_basis M k f) (n : ℕ) : D.symplectic_change_of_basis M (n * k) fun x => f x ^ n :=
  ⟨(symplectic_family_condition D).pow_mem h.1 n, fun γ i y hy => by simp only [h.2 γ i y hy]; ring⟩
theorem product_update_split {ι β : Type} [DecidableEq ι] (P : β → Prop) {F : ι → β} {f : β} (h : ∀ i, P (F i)) (h' : P f) (j i : ι) :
    P (Function.update F j f i) := (Function.forall_update_iff _ fun _ f => P f).2 ⟨h', fun _ _ => h _⟩ i
theorem mul_decompose_succ {k j : ℕ} (h : 0 < k) : k * j = j + (k - 1) * j := by
  rw [← one_add_mul, Nat.add_sub_cancel' (show 1 ≤ k from h)]
theorem iterated_product_property (wo : group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution) {M : ℕ} (h : ∀ i, D.symplectic_change_of_basis M k (F i)) : D.symplectic_change_of_basis M ((c.N + 1) * k + 1) (taylor_determinant c F) := wo D c M k F h

section
include cn
theorem cocycle_property (a : uniformly_expressible_family D g) (hy : y ∈ D.X) : D.twisted_determinant (g.map ofReal) y ≠ 0 ∧
    ∀ g', D.twisted_determinant (g' * g.map ofReal) y = D.twisted_determinant g' (g *ᵥ y) * D.twisted_determinant (g.map ofReal) y :=
  ((cn D).1 _ (map_ofReal_preserves_property a.1) y hy _ (((cn D).2.1 _ a).2 y hy)).imp_right And.left
theorem eval_nonvanishing (h : D.matroid_isomorphism D α) (hy : y ∈ D.X) : D.twisted_determinant (le_pow_base_bound α) y ≠ 0 := map_of_real_equals_embedding α ▸ (cocycle_property cn (submonoid_element_is_nonsingular h) hy).1
theorem eval_product_decomposition (h : D.matroid_isomorphism D β) (hx : x ∈ D.X) : e_is_idempotent (α * β) k f x = e_is_idempotent β k (e_is_idempotent α k f) x := by
  have := (cocycle_property cn (submonoid_element_is_nonsingular h) hx).2 (le_pow_base_bound α)
  rw [map_of_real_equals_embedding] at this
  rw [e_is_idempotent, e_is_idempotent, e_is_idempotent, transitivity_of, mul_integral_extension_automorphism_4, this, mul_pow, div_div]; rfl
theorem twist_trivial_on_invariant {M : ℕ} {γ : gl_int D.n} (h : D.symplectic_change_of_basis M k f) (i : γ ∈ D.tag_of M) (hx : x ∈ D.X) : matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f x = f x := by
  rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, h.2 γ i x hx]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (vector_x cn (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition i) hx).1)
end

include hc ce
theorem twisted_discriminant (a : uniformly_expressible_family D g) (hy : y ∈ D.X) {A : sq_matrix c.N ℂ} (e : D.pm (g *ᵥ y) * c.B * A = g.map ofReal * (D.pm y * c.B)) :
    D.twisted_determinant (g.map ofReal) y * A.det = 1 := by
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  have u := map_ofReal_preserves_property a.1
  have ga := commutation_map_vector a.1 (c.pt v)
  generalize g.map ofReal = g' at *
  have g_inverse_lipschitz : ∀ η w, D.embed_right_real D.y₀ *ᵥ η = I • η →
      fixed_subfield_def D (g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = fixed_subfield_def D η (c.B *ᵥ w) := fun η w e0 => by
    have f := group_action_analytic_solution.bordered_matrix_and_killing_form.param_matrix c hc ce h e0
    have f' : D.embed_right_real (g *ᵥ c.pt v) *ᵥ g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η = I • g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η := by
      rw [mulVec_mulVec, ← ga, ← mulVec_mulVec, f, mulVec_smul]
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := group_action_analytic_solution.polynomial_data_structure.w_is_grade_zero (E := (D.embed_right_real D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) group_action_analytic_solution.polynomial_data_structure.neg_I_squared
      (group_action_analytic_solution.polynomial_data_structure.uniform_ball D.mem) (group_action_analytic_solution.polynomial_data_structure.shift (mulvec_KB_eq_neg_I_smul c v)) (mulvec_KB_eq_neg_I_smul c w)
    have z' : ∀ x, fixed_subfield_def D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← bilinear_form_ad_antisymmetry, z, map_zero]
    have h1 : D.pm (g *ᵥ c.pt v) *ᵥ c.B *ᵥ A *ᵥ w = g' *ᵥ D.pm (c.pt v) *ᵥ c.B *ᵥ w := by
      rw [mulVec_mulVec, mulVec_mulVec, e]; simp only [← mulVec_mulVec]
    have h2 : ∀ s t, fixed_subfield_def D (g' *ᵥ s) (g' *ᵥ t) = fixed_subfield_def D s t := fun s t => by
      rw [bilinear_form_matrix_repr, L.parabolic_automorphism_structure.transpose_relation u.2 (mul_nonsing_inv _ u.1)]; exact (toBilin'_apply' _ _ _).symm
    rw [← group_action_analytic_solution.polynomial_data_structure.fixes_I_eigenvector f', ← bilinear_form_pm_conjugate, h1, h2, bilinear_form_pm_conjugate, group_action_analytic_solution.polynomial_data_structure.fixes_I_eigenvector f]
    simp only [data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨G, g2, g1⟩ := apply_group_element_at_index c hc ce zero_mem_V
  rw [c.op.2.2.2.2] at g1 g2
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.filter_add_step D.y₀ * g' * D.e2 (c.B *ᵥ v) * D.filter_add_step D.y₀ + (1 - D.filter_add_step D.y₀))ᵀ * transpose_relation D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = transpose_relation D.L ℂ := matrix_bilinear_form_injective fun u x => by
    have b : ∀ s w, fixed_subfield_def D (D.filter_add_step D.y₀ *ᵥ s) (c.B *ᵥ w) = fixed_subfield_def D s (c.B *ᵥ w) := fun s w => by
      rw [← bilinear_form_pm_conjugate, group_action_analytic_solution.polynomial_data_structure.pm_fixes_neg_I_eigenvector (mulvec_KB_eq_neg_I_smul c w)]
    have a := g_inverse_lipschitz _ (G *ᵥ x) (group_action_analytic_solution.polynomial_data_structure.J_eigenvalue D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← bilinear_form_matrix_repr, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = fixed_subfield_def D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, bilinear_form_pm_conjugate, group_action_analytic_solution.polynomial_data_structure.fixes_I_eigenvector (group_action_analytic_solution.polynomial_data_structure.J_eigenvalue D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [data_bundle_almost_complex_lattice_automorphic.twisted_determinant, group_action_analytic_solution.bilinear_symplectic_bounds.co_composition_eq_B_mul c h]
  exact mul_right_cancel₀ (M_nonsingular D.mem) (this.trans (one_mul _).symm)

theorem existence_of_transform_matrix_diagonalization_polynomial_relations (a : uniformly_expressible_family D g) (hy : y ∈ D.X) : ∃ T : sq_matrix c.N ℂ, D.twisted_determinant (g.map ofReal) y * T.det = 1 ∧
    D.pm (g *ᵥ y) * c.B * T = g.map ofReal * (D.pm y * c.B) ∧ ∀ h, D.smooth_decay_condition h → ∃ r, ∀ f, D.smooth_decay_condition f →
      cons_vector_def c (fun x => h x * f (g *ᵥ x)) y = cons_vector_def c f (g *ᵥ y) ᵥ* fromBlocks_2 (h y) r (h y • T) := by
  obtain ⟨G, g1, g2⟩ := apply_group_element_at_index c hc ce (a.2 y hy)
  obtain ⟨m1, double_poly_map, -⟩ := c.bij.2 y hy
  have formal_derivative_coeffwise := shift_deriv c hc ce a m1 (G := G) (by rw [double_poly_map]; exact g1)
  rw [double_poly_map] at formal_derivative_coeffwise
  have e : D.pm (g *ᵥ y) * c.B * (G * (g.map ofReal * (D.pm y * c.B))) = g.map ofReal * (D.pm y * c.B) := by
    rw [← Matrix.mul_assoc, g2, ← Matrix.mul_assoc, ← pm_intertwining_relation a.1]
    exact ext_iff_mulVec.2 fun w => by simp only [← mulVec_mulVec, pm_y0_idempotent hy]
  generalize G * (g.map ofReal * (D.pm y * c.B)) = T at formal_derivative_coeffwise e
  have d := fun f (a : D.smooth_decay_condition f) y hy => (((analytic_on_chart_iff c).1 a).differentiableAt (c.op.1.mem_nhds (c.bij.2 y hy).1)).hasFDerivAt
  refine ⟨T, twisted_discriminant c hc ce a hy e, e, fun h o => ⟨fun q => fderiv ℂ (fun v => h (c.pt v)) (c.cd y) (Pi.single q 1), fun f o' => ?_⟩⟩
  refine Eq.trans ?_ (congrFun (group_action_analytic_solution.bordered_matrix_and_killing_form.bordered_matrix_mul_extension (fun _ => f (g *ᵥ y))
    (fun _ => fderiv ℂ (fun v => f (c.pt v)) (c.cd (g *ᵥ y))) _ _ _) 0).symm
  have b := (d h o y hy).mul (HasFDerivAt.comp (g := fun v => f (c.pt v)) (c.cd y)
    (by rw [double_poly_map]; exact d f o' _ (a.2 y hy)) formal_derivative_coeffwise)
  rw [cons_vector_def, (b.congr_of_eventuallyEq (f₁ := fun v => h (c.pt v) * f (g *ᵥ c.pt v)) ((c.op.1.eventually_mem m1).mono fun v boolean_component_weight => by
    simp only [Pi.mul_apply, Function.comp, (c.bij.2 _ (a.2 _ (c.bij.1 v boolean_component_weight).1)).2.1])).fderiv, mul_comm]
  refine congrArg (Fin.cons _) (funext fun q => ?_)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Function.comp, double_poly_map, (c.bij.2 _ (a.2 y hy)).2.1, smul_mulVec, map_smul]
  exact add_comm _ _

theorem product_eval_with_scaling (a : uniformly_expressible_family D g) (hy : y ∈ D.X) (o : D.smooth_decay_condition f) (o' : ∀ i, D.smooth_decay_condition (F i)) :
    taylor_determinant c (fun i x => f x * F i (g *ᵥ x)) y * D.twisted_determinant (g.map ofReal) y = f y ^ (c.N + 1) * taylor_determinant c F (g *ᵥ y) := by
  obtain ⟨T, j, -, h⟩ := existence_of_transform_matrix_diagonalization_polynomial_relations c hc ce a hy
  obtain ⟨r, h⟩ := h f o
  rw [wronskian_det_formula, wronskian_det_formula, show (of fun i => cons_vector_def c (fun x => f x * F i (g *ᵥ x)) y) =
    (of fun i => cons_vector_def c (F i) (g *ᵥ y)) * fromBlocks_2 (f y) r (f y • T) from funext fun i => h _ (o' i), det_mul, det_border_extension, det_smul,
    Fintype.card_fin]
  linear_combination f y ^ (c.N + 1) * (of fun i => cons_vector_def c (F i) (g *ᵥ y)).det * j

include cn
theorem scalar_factor_pulls_from_vandermonde (hy : y ∈ D.X) (o : D.smooth_decay_condition f) (o' : ∀ i, D.smooth_decay_condition (F i)) :
    taylor_determinant c (fun i x => f x * F i x) y = f y ^ (c.N + 1) * taylor_determinant c F y := by
  have := product_eval_with_scaling c hc ce (g := 1) ⟨⟨by simp, by simp⟩, by simp⟩ hy o o'
  rw [Matrix.map_one _ ofReal_zero ofReal_one, unit_element_one cn hy, mul_one] at this
  simpa only [one_mulVec] using this
omit hc ce in
theorem reciprocal_power_integrability_on_matrix_domain (h : D.matroid_isomorphism D α) (k : ℕ) : D.smooth_decay_condition fun x => 1 / D.twisted_determinant (le_pow_base_bound α) x ^ k :=
  division_preserves_membership (f := fun _ => 1) ((symplectic_family_condition D).one_mem).1 (evaluation_map_well_defined cn _).1 (fun _ => eval_nonvanishing cn h) k
theorem composition_evaluation_identity (h : D.matroid_isomorphism D α) (hy : y ∈ D.X) (o : ∀ i, D.smooth_decay_condition (F i)) :
    taylor_determinant c (fun i => e_is_idempotent α k (F i)) y = e_is_idempotent α ((c.N + 1) * k + 1) (taylor_determinant c F) y := by
  have := product_eval_with_scaling c hc ce (submonoid_element_is_nonsingular h) hy (reciprocal_power_integrability_on_matrix_domain cn h k) o
  have j := eval_nonvanishing cn h hy
  rw [map_of_real_equals_embedding] at this
  rw [sum_family_eventually_eq c (F := fun i => e_is_idempotent α k (F i)) (F' := fun i x => 1 / D.twisted_determinant (le_pow_base_bound α) x ^ k * F i (map_to_real_x α *ᵥ x))
    (fun i x _ => (one_div_mul_eq_div _ _).symm) hy,
    eq_div_of_mul_eq j this, e_is_idempotent, pow_succ _ (_ * k), pow_mul', _root_.one_div_pow, one_div_mul_eq_div, div_div]
  rfl

omit hc ce cn in
theorem existence_of_divisibility_bound (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (wo : group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution) (sl : SL) {C : D.galois_descent_data_approximation_admissibility} (w : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 (C.θ 3) k) (h : D.matroid_isomorphism D α) : ∃ M, 0 < M ∧ 3 ∣ M ∧
    (∀ i, D.symplectic_change_of_basis M k (e_is_idempotent α k (coefficient_true_branch C i))) ∧ ∀ a, D.symplectic_change_of_basis M (k * ((c.N + 1) * k + 1)) (sign_form C c k α a) := by
  obtain ⟨M, p, s⟩ := (sl D α h).1 3 three_pos
  have a1 : ∀ i, D.symplectic_change_of_basis (3 * M) k (coefficient_true_branch C i) := fun i => divisibility_preserves_modular_property lv (dvd_mul_right _ _) (componentwise_preserves_property w i)
  have a2 : ∀ i, D.symplectic_change_of_basis (3 * M) k (e_is_idempotent α k (coefficient_true_branch C i)) := fun i => divisibility_preserves_modular_property lv (dvd_mul_left _ _) (s k (coefficient_true_branch C i) (componentwise_preserves_property w i))
  refine ⟨3 * M, by positivity, dvd_mul_right _ _, a2, fun a => ?_⟩
  have a3 : ∀ i, D.symplectic_change_of_basis (3 * M) k ((coefficient_true_branch C ∘ a.1) i) := fun i => a1 (a.1 i)
  have := bounded_fn_mul (iterated_product_property c wo (product_update_split _ a3 (a2 a.2.2) a.2.1)) (power_preserves_property_diagonalization_polynomial_relations (iterated_product_property c wo a3) (k - 1))
  rw [mul_decompose_succ w.1]
  unfold sign_form
  exact this

omit c in
theorem main_result_diagonalization_polynomial_relations (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (wo : group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution) (sl : SL) : measurable_bounded_measurable_bounded_integrals := fun D C c k w α h a => by
  obtain ⟨M, -, -, a1, a2⟩ := existence_of_divisibility_bound c lv wo sl w h
  refine ⟨(a2 a).1, fun γ i x hx => ⟨?_, ?_⟩⟩
  · refine congrArg (· * _) (sum_family_eventually_eq c (fun j y hy => ?_) hx)
    rcases eq_or_ne j a.2.1 with rfl | n
    · rw [Function.update_self, Function.update_self, eval_product_decomposition cn h hy, eval_equiv_construction, e_is_idempotent, e_is_idempotent, 
        twist_trivial_on_invariant cn (f := coefficient_true_branch C a.2.2) (componentwise_preserves_property w _) i (eval_preserves_domain h hy)]
    · rw [Function.update_of_ne n, Function.update_of_ne n]
  have g := (lv D 3).2 γ (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition i)
  have t : ∀ i, ∀ y ∈ D.X, coefficient_true_branch C i y = e_is_idempotent (int_vec_to_rat γ) k (coefficient_true_branch C i) y := fun j y hy => by
    rw [eval_equiv_construction]; exact (twist_trivial_on_invariant cn (componentwise_preserves_property w j) i hy).symm
  have e1 := composition_evaluation_identity c hc ce cn (k := k) (F := coefficient_true_branch C ∘ a.1) g hx fun _ => (componentwise_preserves_property w _).1.1
  have e2 := composition_evaluation_identity c hc ce cn (k := k) (F := Function.update (coefficient_true_branch C ∘ a.1) a.2.1 (e_is_idempotent α k (coefficient_true_branch C a.2.2))) g hx
    ((Function.forall_update_iff _ fun _ f => D.smooth_decay_condition f).2 ⟨(a1 _).1.1, fun _ _ => (componentwise_preserves_property w _).1.1⟩)
  rw [sign_form, (sum_family_eventually_eq c (F := coefficient_true_branch C ∘ a.1) (fun j => t (a.1 j)) hx).trans e1, (sum_family_eventually_eq c (F := Function.update (coefficient_true_branch C ∘ a.1) a.2.1
    (e_is_idempotent (α * int_vec_to_rat γ) k (coefficient_true_branch C a.2.2))) (fun j y hy => ?_) hx).trans e2, eval_equiv_construction, eval_equiv_construction, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure,
    matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, sign_form, div_pow, div_mul_div_comm, ← pow_mul, ← pow_add, ← mul_one_add, Nat.add_sub_cancel' (show 1 ≤ k from w.1), mul_comm k]
  rcases eq_or_ne j a.2.1 with rfl | n
  · rw [Function.update_self, Function.update_self, eval_product_decomposition cn g hy]
  · rw [Function.update_of_ne n, Function.update_of_ne n]; exact t _ y hy

end almost_complex_lattice_automorphic.transcendence_flatness_framework.P
