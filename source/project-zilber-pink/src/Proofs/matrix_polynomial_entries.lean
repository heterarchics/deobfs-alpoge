import Proofs.group_action_analytic_solution

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses

section Closure
variable {d : Type} {D : Set (d → ℂ)}

private def matrix_entries_are_polynomial {n p : Type} (D : Set (d → ℂ)) (M : (d → ℂ) → Matrix n p ℂ) : Prop :=
  ∀ i j, algebraic_dependence_identity D fun w => M w i j

private theorem analytic_sum (h0 : triangular_action_conditions) {φ ψ : (d → ℂ) → ℂ} (hφ : algebraic_dependence_identity D φ) (hψ : algebraic_dependence_identity D ψ) :
    algebraic_dependence_identity D fun w => φ w + ψ w :=
  ((h0 _ d D id).2.2.1 φ ψ hφ hψ).1

private theorem analytic_product_symmetric_matrix_foundation (h0 : triangular_action_conditions) {φ ψ : (d → ℂ) → ℂ} (hφ : algebraic_dependence_identity D φ) (hψ : algebraic_dependence_identity D ψ) :
    algebraic_dependence_identity D fun w => φ w * ψ w :=
  ((h0 _ d D id).2.2.1 φ ψ hφ hψ).2

private theorem constant_function_is_polynomial (h0 : triangular_action_conditions) (z : ℂ) : algebraic_dependence_identity D fun _ => z := by
  have h := (h0 _ d D id).2.1 (MvPolynomial.C z)
  simp only [MvPolynomial.eval_C] at h
  exact h

private theorem analytic_finite_sum_symmetric_matrix_foundation (h0 : triangular_action_conditions) {κ : Type} (s : Finset κ) {f : κ → (d → ℂ) → ℂ}
    (hf : ∀ k, algebraic_dependence_identity D (f k)) : algebraic_dependence_identity D fun w => ∑ k ∈ s, f k w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant_function_is_polynomial h0 (D := D) 0
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact analytic_sum h0 (hf k) ih

private theorem det_and_adjugate_via_mv_polynomial_eval {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    A.det = MvPolynomial.eval (fun e : n × n => A e.1 e.2) (mvPolynomialX n n ℂ).det ∧
      ∀ i j, A.adjugate i j =
        MvPolynomial.eval (fun e : n × n => A e.1 e.2) ((mvPolynomialX n n ℂ).adjugate i j) := by
  have hX : (MvPolynomial.eval fun e : n × n => A e.1 e.2).mapMatrix (mvPolynomialX n n ℂ) = A := by
    ext i j
    simp [mvPolynomialX]
  refine ⟨?_, fun i j => ?_⟩
  · rw [RingHom.map_det, hX]
  · have h := congrFun (congrFun (RingHom.map_adjugate
      (MvPolynomial.eval fun e : n × n => A e.1 e.2) (mvPolynomialX n n ℂ)) i) j
    rw [hX] at h
    rw [← h]
    rfl

private theorem matrix_product_preserves_polynomial_entries (h0 : triangular_action_conditions) {n p q : Type} [Fintype p] {A : (d → ℂ) → Matrix n p ℂ}
    {B : (d → ℂ) → Matrix p q ℂ} (hA : matrix_entries_are_polynomial D A) (hB : matrix_entries_are_polynomial D B) :
    matrix_entries_are_polynomial D fun w => A w * B w := by
  intro i j
  simp only [Matrix.mul_apply]
  exact analytic_finite_sum_symmetric_matrix_foundation h0 _ fun k => analytic_product_symmetric_matrix_foundation h0 (hA i k) (hB k j)

private theorem matrix_difference_preserves_polynomial_entries (h0 : triangular_action_conditions) {n p : Type} {A B : (d → ℂ) → Matrix n p ℂ}
    (hA : matrix_entries_are_polynomial D A) (hB : matrix_entries_are_polynomial D B) : matrix_entries_are_polynomial D fun w => A w - B w := by
  intro i j
  have h := analytic_sum h0 (hA i j) (analytic_product_symmetric_matrix_foundation h0 (constant_function_is_polynomial h0 (-1)) (hB i j))
  simpa [sub_eq_add_neg] using h

private theorem scalar_weighted_matrix_sum_preserves_polynomial_entries (h0 : triangular_action_conditions) {κ n p : Type} [Fintype κ] {φ : κ → (d → ℂ) → ℂ}
    {B : κ → (d → ℂ) → Matrix n p ℂ} (hφ : ∀ k, algebraic_dependence_identity D (φ k)) (hB : ∀ k, matrix_entries_are_polynomial D (B k)) :
    matrix_entries_are_polynomial D fun w => ∑ k, φ k w • B k w := by
  intro i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact analytic_finite_sum_symmetric_matrix_foundation h0 _ fun k => analytic_product_symmetric_matrix_foundation h0 (hφ k) (hB k i j)

private theorem matrix_inverse_preserves_polynomial_entries (h0 : triangular_action_conditions) {n : Type} [Fintype n] [DecidableEq n]
    {A : (d → ℂ) → Matrix n n ℂ} (hA : matrix_entries_are_polynomial D A) (differentiability_of_matrix_determinant : ∀ w ∈ D, (A w).det ≠ 0) :
    matrix_entries_are_polynomial D fun w => (A w)⁻¹ := by
  intro i j
  have hφ : ∀ e : n × n, algebraic_dependence_identity D fun w => A w e.1 e.2 := fun e => hA e.1 e.2
  have hd : algebraic_dependence_identity D fun w => (A w).det := by
    simp only [fun w => (det_and_adjugate_via_mv_polynomial_eval (A w)).1]
    exact (h0 _ d D id).1 _ _ _ hφ
  have hadj : algebraic_dependence_identity D fun w => (A w).adjugate i j := by
    simp only [fun w => (det_and_adjugate_via_mv_polynomial_eval (A w)).2 i j]
    exact (h0 _ d D id).1 _ _ _ hφ
  have hinv := (h0 _ d D id).2.2.2.1 _ hd differentiability_of_matrix_determinant
  have h := analytic_product_symmetric_matrix_foundation h0 hinv hadj
  simpa [Matrix.inv_def, Ring.inverse_eq_inv] using h

end Closure

section refined_local_solution_data
variable {g : main_structure_unitary_approximation_setup} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : proper_analytic_action_data g m} {v1 : upper_triangle_function g}
  {C : analytic_connection_data U v1} {α : ℂ → upper_triangle_function g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ}

private theorem C_G_W_property_and_invertibility :
    matrix_analytic_on ℂ C.G C.W ∧ ∀ v ∈ C.W, (C.G v).det ≠ 0 := by
  refine ⟨fun i j v boolean_component_weight => ?_, fun v boolean_component_weight => ?_⟩
  · have h := ((C.analytic_on_nhd_2 v boolean_component_weight).inv (C.ne v boolean_component_weight).1).mul (C.matrix_analytic i j v (C.sub boolean_component_weight))
    exact h
  · simp [analytic_connection_data.G, (C.ne v boolean_component_weight).1, (C.ne v boolean_component_weight).2]

private theorem g_det_nonzero_on_domain (X : refined_local_solution_data C α ρ a) :
    matrix_analytic_on ℂ (fun w => C.G (X.s w)) X.D ∧ ∀ w ∈ X.D, (C.G (X.s w)).det ≠ 0 := by
  refine ⟨fun i j w hw => ?_, fun w hw => C_G_W_property_and_invertibility.2 _ (X.eventually_finite_set_in_reduction w hw).1⟩
  exact (C_G_W_property_and_invertibility.1 i j _ (X.eventually_finite_set_in_reduction w hw).1).comp (X.integer_nullstellensatz_bound w hw)

private theorem derivative_of_g_composed_s (X : refined_local_solution_data C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D)
    (v : d1 ⊕ d2 → ℂ) :
    matrix_fderiv ℂ (fun y => C.G (X.s y)) w v = C.G (X.s w) *
      ∑ k, fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w v) • C.B k (X.s w) := by
  have h_log_sum_bound_2 := (X.eventually_finite_set_in_reduction w hw).1
  have hchain : matrix_fderiv ℂ (fun y => C.G (X.s y)) w v = matrix_fderiv ℂ C.G (X.s w) (fderiv ℂ X.s w v) := by
    ext i j
    have hG := (C_G_W_property_and_invertibility.1 i j _ h_log_sum_bound_2).differentiableAt
    have hs := (X.integer_nullstellensatz_bound w hw).differentiableAt
    simp only [matrix_fderiv, of_apply]
    rw [show (fun y => C.G (X.s y) i j) = (fun v => C.G v i j) ∘ X.s from rfl,
      fderiv_comp w hG hs, ContinuousLinearMap.comp_apply]
  rw [hchain]
  exact C.conn _ h_log_sum_bound_2 _

private theorem fderiv_xi_eq_fderiv_Ux (X : refined_local_solution_data C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D)
    (v : d1 ⊕ d2 → ℂ) (k : finset_inr_univ g) :
    fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w v) =
      fderiv ℂ (fun y => X.ξ y (C.f k)) w v := by
  have h_log_sum_bound_2 := (X.eventually_finite_set_in_reduction w hw).1
  have hx : DifferentiableAt ℂ (fun y => U.x y (C.f k)) (X.s w) :=
    (analyticAt_pi_iff.mp (U.analytic _ (C.sub h_log_sum_bound_2)) (C.f k)).differentiableAt
  have hs := (X.integer_nullstellensatz_bound w hw).differentiableAt
  have heq : (fun y => U.x (X.s y) (C.f k)) =ᶠ[𝓝 w] fun y => X.ξ y (C.f k) :=
    Filter.eventually_of_mem (X.perturbed_matrix.h_domain_open.mem_nhds hw) fun y hy => (X.eventually_finite_set_in_reduction y hy).2.2 k
  rw [← heq.fderiv_eq, show (fun y => U.x (X.s y) (C.f k)) = (fun y => U.x y (C.f k)) ∘ X.s from rfl,
    fderiv_comp w hx hs, ContinuousLinearMap.comp_apply]

private theorem expansion_symmetric_matrix_foundation (h1 : beta_representation_prop) (h2 : derivation_integrality) [DecidableEq d1] [DecidableEq d2] (X : refined_local_solution_data C α ρ a)
    (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (i : d1 ⊕ d2) :
    alternating_bilinear_form_siegel_parabolic_covering X.c i w = matrix_fderiv ℂ X.gl_int_to_matrix_R w (Pi.single i 1) * (X.gl_int_to_matrix_R w)⁻¹ - X.gl_int_to_matrix_R w *
      (∑ k, fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w (Pi.single i 1)) •
        C.B k (X.s w)) * (X.gl_int_to_matrix_R w)⁻¹ := by
  obtain ⟨hK, h_det_nonzero_2⟩ := g_det_nonzero_on_domain X
  have hunit : IsUnit (C.G (X.s w)).det := isUnit_iff_ne_zero.mpr (h_det_nonzero_2 w hw)
  have h_matrix_analytic : matrix_analytic_on ℂ (fun y => (C.G (X.s y))⁻¹) X.D :=
    ((h1 ℂ _ X.D).2.2 _ (fun y => C.G (X.s y)) hK).2.2 h_det_nonzero_2
  have H_product_rule := ((h1 ℂ _ X.D).1 _ _ _ X.gl_int_to_matrix_R _ X.triple_near_orthogonality_bound h_matrix_analytic).2 w hw (Pi.single i 1)
  have hinv := (h2 ℂ _ _ (fun y => C.G (X.s y)) w (Pi.single i 1)
    (fun p q => (hK p q).mono (Set.singleton_subset_iff.mpr hw)) (h_det_nonzero_2 w hw)).1
  have h_rk_apply : (C.G (X.s w))⁻¹ * C.G (X.s w) = 1 := Matrix.nonsing_inv_mul _ hunit
  unfold alternating_bilinear_form_siegel_parabolic_covering refined_local_solution_data.c
  rw [H_product_rule, hinv, derivative_of_g_composed_s X w hw, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ hunit]
  simp only [add_mul, mul_neg, neg_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc, h_rk_apply, Matrix.one_mul, sub_eq_add_neg]

private theorem xi_holomorphic_and_holomorphic (X : refined_local_solution_data C α ρ a) :
    (∀ j, algebraic_dependence_identity X.D fun w => X.ξ w j) ∧ matrix_entries_are_polynomial X.D X.gl_int_to_matrix_R := by
  have kernel_nonzero : ∀ j, X.Q.P j ≠ 0 := by
    intro j hj
    have hlc := X.Q.lc j
    rw [hj, Polynomial.leadingCoeff_zero, zero_dvd_iff] at hlc
    exact X.Q.ne hlc
  exact ⟨fun j => ⟨X.Q.P (.inl j), kernel_nonzero _, fun w hw => (X.lt_def_2 w hw).2 (.inl j)⟩,
    fun p q => ⟨X.Q.P (.inr (p, q)), kernel_nonzero _, fun w hw => (X.lt_def_2 w hw).2 (.inr (p, q))⟩⟩

private theorem B_k_holomorphic_on_domain (h_abs_bound_3 : poincare_function_statement) (h2b : algebraic_dependence_criterion_symmetric_matrix_foundation) (X : refined_local_solution_data C α ρ a) (k : finset_inr_univ g) :
    matrix_entries_are_polynomial X.D fun w => C.B k (X.s w) := by
  intro i j
  have h_analytic_at_12 : AnalyticOnNhd ℂ (fun y p => U.x y (C.f p)) C.W := fun v boolean_component_weight =>
    analyticAt_pi_iff.mpr fun p => analyticAt_pi_iff.mp (U.analytic v (C.sub boolean_component_weight)) (C.f p)
  have hT : X.s '' X.D ⊆ C.W := by
    rintro _ ⟨w, hw, rfl⟩
    exact (X.eventually_finite_set_in_reduction w hw).1
  have type_nonempty : (X.s '' X.D).Nonempty := by
    obtain ⟨u, hu⟩ := X.perturbed_matrix.ne
    exact ⟨_, _, X.perturbed_matrix.maps hu, rfl⟩
  obtain ⟨R, ⟨_, ⟨w_is_grade_zero, hw0, rfl⟩, r_nonneg⟩, hRT⟩ := h_abs_bound_3 (finset_inr_univ g) C.W (X.s '' X.D)
    (fun y p => U.x y (C.f p)) (fun v => C.B k v i j) C.isOpen h_analytic_at_12 C.p_adic_lift_bound
    (C.matrix_analytic_on_2 k i j).continuousOn (C.alg_dependence k i j) hT type_nonempty
  have hx : ∀ w ∈ X.D, (fun p => U.x (X.s w) (C.f p)) = fun p => X.ξ w (C.f p) :=
    fun w hw => funext fun p => (X.eventually_finite_set_in_reduction w hw).2.2 p
  have h_xi_holomorphic := (xi_holomorphic_and_holomorphic X).1
  refine h2b (d1 ⊕ d2 → ℂ) (d1 ⊕ d2) (finset_inr_univ g) X.D id (fun w p => X.ξ w (C.f p))
    (fun w => C.B k (X.s w) i j) R X.perturbed_matrix.h_domain_open X.perturbed_matrix.conv.isPreconnected
    (fun l => analyticOnNhd_pi_iff.mp (analyticOnNhd_id (𝕜 := ℂ)) l)
    (fun p => ⟨analyticOnNhd_pi_iff.mp X.analytic_on_domain (C.f p), h_xi_holomorphic (C.f p)⟩) ⟨w_is_grade_zero, hw0, ?_⟩ ?_
  · rw [← hx w_is_grade_zero hw0]
    exact r_nonneg
  · intro w hw
    have h := hRT (X.s w) ⟨w, hw, rfl⟩
    show eval_mod_p R (fun p => X.ξ w (C.f p)) (C.B k (X.s w) i j) = 0
    rw [← hx w hw]
    exact h

end refined_local_solution_data

theorem main_result_symmetric_matrix_foundation_3 : main_hypotheses_chain_one := by
  intro h1 h2 h0 h_abs_bound_3 h2b h4 g m d1 d2 _ _ _ _ _ U v1 C α ρ a X
  obtain ⟨hK, h_det_nonzero_2⟩ := g_det_nonzero_on_domain X
  have h_det_ne_zero_all : ∀ w ∈ X.D, (X.gl_int_to_matrix_R w).det ≠ 0 := fun w hw => (X.eventually_finite_set_in_reduction w hw).2.1
  have h_matrix_analytic : matrix_analytic_on ℂ (fun w => (C.G (X.s w))⁻¹) X.D :=
    ((h1 ℂ _ X.D).2.2 _ (fun w => C.G (X.s w)) hK).2.2 h_det_nonzero_2
  obtain ⟨h_xi_holomorphic, xi_holomorphic_pair⟩ := xi_holomorphic_and_holomorphic X
  have hopen : IsOpen X.D := X.perturbed_matrix.h_domain_open
  refine ⟨((h1 ℂ _ X.D).1 _ _ _ X.gl_int_to_matrix_R _ X.triple_near_orthogonality_bound h_matrix_analytic).1, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp [refined_local_solution_data.c, h_det_ne_zero_all w hw, h_det_nonzero_2 w hw]
  · intro u hu
    have hmem := X.perturbed_matrix.maps hu
    have differentiability_of_matrix_determinant := h_det_nonzero_2 _ hmem
    rw [X.fiber_image_set_finite_branch_covering u hu] at differentiability_of_matrix_determinant
    simp only [refined_local_solution_data.c, (X.val u hu).2.2, X.fiber_image_set_finite_branch_covering u hu]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr differentiability_of_matrix_determinant)
  · intro i p q
    have matrix_entries_polynomial : matrix_entries_are_polynomial X.D fun w => matrix_fderiv ℂ X.gl_int_to_matrix_R w (Pi.single i 1) := fun p q =>
      h4.1 _ X.D (fun w => X.gl_int_to_matrix_R w p q) _ hopen (X.triple_near_orthogonality_bound p q) (xi_holomorphic_pair p q)
    have h_log_bound_35 : ∀ k, algebraic_dependence_identity X.D fun w => fderiv ℂ (fun y => X.ξ y (C.f k)) w (Pi.single i 1) :=
      fun k => h4.1 _ X.D (fun w => X.ξ w (C.f k)) _ hopen (analyticOnNhd_pi_iff.mp X.analytic_on_domain _)
        (h_xi_holomorphic _)
    have key := matrix_difference_preserves_polynomial_entries h0 (matrix_product_preserves_polynomial_entries h0 matrix_entries_polynomial (matrix_inverse_preserves_polynomial_entries h0 xi_holomorphic_pair h_det_ne_zero_all))
      (matrix_product_preserves_polynomial_entries h0 (matrix_product_preserves_polynomial_entries h0 xi_holomorphic_pair
        (scalar_weighted_matrix_sum_preserves_polynomial_entries h0 h_log_bound_35 fun k => B_k_holomorphic_on_domain h_abs_bound_3 h2b X k))
        (matrix_inverse_preserves_polynomial_entries h0 xi_holomorphic_pair h_det_ne_zero_all))
    obtain ⟨P, hP, h_product_bound_6⟩ := key p q
    refine ⟨P, hP, fun w hw => ?_⟩
    have h := expansion_symmetric_matrix_foundation h1 h2 X w hw i
    simp only [fderiv_xi_eq_fderiv_Ux X w hw] at h
    show eval_mod_p P (id w) (alternating_bilinear_form_siegel_parabolic_covering X.c i w p q) = 0
    rw [h]
    exact h_product_bound_6 w hw
  · intro w hw i hi
    rw [expansion_symmetric_matrix_foundation h1 h2 X w hw i, hi]
    simp

end almost_complex_lattice_automorphic.group_action_analytic_solution
