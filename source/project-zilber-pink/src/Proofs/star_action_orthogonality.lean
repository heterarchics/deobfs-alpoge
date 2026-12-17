import Proofs.eigenvector_basis_expansion
import Proofs.analytic_chart_zero_product
import Proofs.adjoint_invariant_subspace

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace.P
open Matrix Finset Complex Filter Topology almost_complex_lattice_automorphic.L
open galois_descent_framework (matrix_inverse_data analytic_at_point_galois_descent_framework)
open galois_descent_framework.Ab (analyticity_chart_equivalence eigenvalue_iff_charpoly_root)
open group_action_analytic_solution.polynomial_data_structure (pm_commutes_with_group_action decomposition_anticommutation_and_eigenvalue_decomposition X_subset_of_L)
open scoped ComplexOrder
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {x : vec_2 D.n ℂ}

theorem ad_map_star (Z a : vec_2 D.n ℂ) : star (ad D.L ℂ Z *ᵥ a) = ad D.L ℂ (star Z) *ᵥ star a :=
  (ring_hom_map_matVec_mul (starRingEnd ℂ) _ a).trans (congrArg (· *ᵥ _) (map_ad_map _ Z))
theorem star_real_scalar_mul (y : vec_2 D.n ℝ) (a : vec_2 D.n ℂ) : star (D.embed_right_real y *ᵥ a) = D.embed_right_real y *ᵥ star a := by rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_map_star, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.star_eq_self_x]
theorem star_conj_scalar_mul (y : vec_2 D.n ℝ) (a : vec_2 D.n ℂ) : star (D.filter_add_step y *ᵥ a) = D.pm y *ᵥ star a := by
  simp only [decomposition_anticommutation_and_eigenvalue_decomposition, pm_commutes_with_group_action, star_neg, star_smul, star_add, star_real_scalar_mul, star_inv₀, star_ofNat, RCLike.star_def, conj_I, map_inv₀, map_ofNat]
  module
theorem star_e2_mul_commutes (Z a : vec_2 D.n ℂ) : star (D.e2 Z *ᵥ a) = D.e2 (star Z) *ᵥ star a := by
  simp only [data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, star_add, star_smul, ad_map_star, star_inv₀, star_ofNat]
theorem star_preserves_property_evaluation_lift_propagation (h : power_bound_property D x) : power_bound_property D (star x) := fun y hy => by rw [← star_real_scalar_mul, h y hy, star_zero]
theorem star_orthogonality_implies_zero (h : power_bound_property D x) (e : star x ⬝ᵥ transpose_relation D.L ℂ *ᵥ x = 0) : x = 0 := by_contra fun z => by
  have := (one_over_E_positive D.mem.2).dotProduct_mulVec_pos z
  have q : ofRealHom.mapMatrix (D.real_quadratic_operator D.y₀) = -(transpose_relation D.L ℂ * (1 + (D.embed_right_real D.y₀ ^ 2 + D.embed_right_real D.y₀ ^ 2))) := by
    rw [data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, two_smul, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real, complex_set_is_real_embedding]
    simp only [map_neg, map_mul, map_add, map_one, map_pow]; rfl
  replace this := this.trans_eq (congrArg (star x ⬝ᵥ · *ᵥ x) q)
  simp [neg_mulVec, ← mulVec_mulVec, add_mulVec, sq, h _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V, e] at this

theorem scaled_sum_in_span : subvariety_rank_equivalence := fun D x h => by
  obtain ⟨e, i_e_anticommutation⟩ := galois_descent_framework.adjoint_action_invariant_subspace.ex D
  have k : ∀ x, (∀ y ∈ D.X, D.pm y *ᵥ x = 0) → power_bound_property D x := fun x h y hy => by
    have := galois_descent_framework.adjoint_action_invariant_subspace.witt_ideal i_e_anticommutation matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V (neg_ne_zero.2 I_ne_zero) galois_descent_framework.adjoint_action_invariant_subspace.invariant_subspace_closed_under_ad (fun w m => m.self_of_nhdsWithin matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V) x
      (eventually_mem_nhdsWithin.mono fun z m => by
        have := h z m
        rw [pm_commutes_with_group_action, smul_eq_zero_iff_right (by simp), sub_eq_zero] at this
        exact (congrArg (· + _) (neg_smul I _)).trans (neg_add_eq_zero.2 this))
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ← galois_descent_framework.adjoint_action_invariant_subspace.e_fixes_tangent_vector i_e_anticommutation hy, ← ((galois_descent_framework.adjoint_action_invariant_subspace.central_idempotent_axioms_conclusion D e i_e_anticommutation).2.1 _).2, ← mulVec_mulVec, this, mulVec_zero]
  exact h.elim (k x) fun h => star_star x ▸ star_preserves_property_evaluation_lift_propagation (k _ fun y hy => by rw [← star_conj_scalar_mul, h y hy, star_zero])

theorem matrix_to_complex (c : group_action_analytic_solution.chart_data_structure D) (h : y ∈ D.X) {f : galois_descent_framework.function_fin_to_complex D} (a : analytic_at_point_galois_descent_framework D f y) : ContinuousWithinAt f D.X y :=
  (((analyticity_chart_equivalence c h).1 a).continuousAt.comp_continuousWithinAt (c.analytic.2 y h)).congr
    (fun x e => congrArg f (c.bij.2 x e).2.1.symm) (congrArg f (c.bij.2 y h).2.1.symm)
theorem integrand (field_special_element_in_closure : F.special_element_in_closure) {f : galois_descent_framework.function_fin_to_complex D} (h : ∀ᶠ x in 𝓝[D.X] y, ContinuousWithinAt f D.X x ∧ (D.matrix_entrywise_bounded_analytic x → f x = 0)) :
    ∀ᶠ x in 𝓝[D.X] y, f x = 0 := ((eventually_eventually_nhdsWithin.2 h).and self_mem_nhdsWithin).mono fun x ⟨e, m⟩ => by
  have := mem_closure_iff_nhdsWithin_neBot.1 ((field_special_element_in_closure D).2.2 ⊤ x ⟨m, fun _ _ _ _ => trivial, mem_real_span_top⟩)
  have s : {x' ∈ D.shifted_set ⊤ x | D.matrix_entrywise_bounded_analytic x'} ⊆ D.X := fun _ p => p.1.1
  exact tendsto_nhds_unique_of_eventuallyEq ((e.self_of_nhdsWithin m).1.mono s) tendsto_const_nhds
    (((e.filter_mono (nhdsWithin_mono _ s)).and self_mem_nhdsWithin).mono fun z p => p.1.2 p.2.2)

theorem frame_component_formula (ch : N.arc_relation_property) (property_N : N.structural_axioms) (field_special_element_in_closure : F.special_element_in_closure) (proj_omega_action : ranking_property) : vector_vanishing_condition := fun D K μ r k y hy o h => by
  have e1 : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧ ∀ k, r k ∈ μ.O x :=
    .and self_mem_nhdsWithin (eventually_all.2 fun k => ((μ.hom y hy).2.2.2 _ (o k)).2.2.1)
  have cp : Continuous D.pm := (((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.ad_D_L_continuous.comp matrix_entrywise_analytic_complex_structure_analytic_matrices.P.eq_real_to_complex).const_smul I).sub ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.ad_D_L_continuous.comp matrix_entrywise_analytic_complex_structure_analytic_matrices.P.eq_real_to_complex).pow 2)).const_smul (2 : ℂ)⁻¹
  have e2 := eventually_all.2 fun j => integrand field_special_element_in_closure (f := fun x => ((μ.val x ∘ r) ᵥ* D.pm x) j) ((e1.and h).mono fun x p =>
    ⟨tendsto_finset_sum univ fun k _ => (matrix_to_complex K.tochart_data_structure p.1.1 ((μ.hom x p.1.1).2.2.2 _ (p.1.2 k)).2.2.2.1).mul
      (cp.matrix_elem k j).continuousWithinAt, fun m => congrFun (p.2 m) j⟩)
  refine funext fun j => ((μ.hom y hy).2.2.2 _ (o j)).2.2.2.2.1 ((e1.and (eventually_eventually_nhdsWithin.2 e2)).mono
    fun x ⟨⟨m, o⟩, e⟩ => congrFun (?_ : μ.val x ∘ r = 0) j)
  have q : ∀ z, ∀ x' ∈ D.X, D.e2 (K.B.map star *ᵥ star (K.cd x')) *ᵥ star z = star (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D x' *ᵥ z) := fun z x' p => by
    rw [star_e2_mul_commutes, ← (K.bij.2 x' p).2.2]
    exact congrArg (D.e2 · *ᵥ _) (ring_hom_map_matVec_mul (starRingEnd ℂ) _ _).symm
  have z := fun z => proj_omega_action _ _ (fun v => μ.val (K.pt v) ∘ r) (fun u => D.e2 (K.B.map star *ᵥ u) *ᵥ star (D.filter_add_step D.y₀ *ᵥ z)) (K.cd x)
    (AnalyticAt.pi fun k => (analyticity_chart_equivalence K.tochart_data_structure m).1 ((μ.hom x m).2.2.2 _ (o k)).2.2.2.1)
    (fun u => have a : group_action_analytic_solution.analytic_matrix_valued_functions.matrix_entry_analytic_analytic_matrix_valued_functions ℂ (fun u => ad D.L ℂ (K.B.map star *ᵥ u)) u := .ad D.L (group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations (K.B.map star).mulVecLin u)
      ((((group_action_analytic_solution.analytic_matrix_valued_functions.matrix_entry_analytic_analytic_matrix_valued_functions.const 1).add a).add (a.e_is_idempotent.smul (2 : ℂ)⁻¹)).map_submodule_by_linear analyticAt_const).differentiableAt)
    ((((eigenvalue_iff_charpoly_root K.tochart_data_structure m).1 e).and (K.op.1.eventually_mem (K.bij.2 x m).1)).mono fun v p => by
      have := q (D.filter_add_step D.y₀ *ᵥ z) _ (K.bij.1 v p.2).1
      rw [(K.bij.1 v p.2).2] at this
      beta_reduce
      rw [this, mulVec_mulVec, ← (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E_relates_diag_y0_diag_y ch property_N (K.bij.1 v p.2).1).a, ← mulVec_mulVec, star_conj_scalar_mul, dotProduct_mulVec,
        funext p.1]
      exact zero_dotProduct _)
  simp only [(K.bij.2 x m).2.1] at z
  have k' : ∀ W, power_bound_property D W → (μ.val x ∘ r) ⬝ᵥ W = 0 := fun W p => (set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 m (fun i => set_indicator_representation.mul m ⟨o i, rfl⟩ (set_indicator_representation.const m (W i)))
    univ).2.symm.trans ((congrArg _ (k W p)).trans (set_indicator_representation.integrable_zero_2 m).2)
  obtain ⟨W, hW⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.metric_det_is_unit (D := D))) (μ.val x ∘ r)
  simp only [← hW, ← dotProduct_mulVec] at z k' ⊢
  have w : power_bound_property D W := scaled_sum_in_span D W (.inr fun x' p => eq_zero_of_vecMul_eq_zero (M_nonsingular D.mem) (dotProduct_eq_zero _ fun u => by
    have i := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E_relates_diag_y0_diag_y ch property_N p
    have := z ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D x')⁻¹ *ᵥ D.filter_add_step x' *ᵥ star u) (star (K.cd x'))
    rw [q _ _ p, mulVec_mulVec (star u), mulVec_mulVec, mulVec_mulVec, mul_assoc, i.b, mul_nonsing_inv_cancel_left _ _ i.u,
      star_conj_scalar_mul, star_star, ← toBilin'_apply'] at this
    rw [← dotProduct_mulVec, ← toBilin'_apply']
    exact (group_action_analytic_solution.bordered_matrix_and_killing_form.bilinear_form_pm_conjugate x' W u).symm.trans this))
  rw [star_orthogonality_implies_zero w ((dot_product_symmetry _ _).trans (k' _ (star_preserves_property_evaluation_lift_propagation w))), zero_vecMul]

end almost_complex_lattice_automorphic.evaluation_subspace.P
