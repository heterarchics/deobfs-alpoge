import Proofs.viscosity_solution_equiv
import Proofs.unit_ball_function_class
import Proofs.dual_basis_determinant

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix

namespace bounded_height_framework.main_multivariable_approximation

open unit_ball_function_class dual_basis_determinant

variable {N n : ℕ}

private lemma cone_relation_additive_main_multivariable_approximation (C : Cone N n) {y V W : complex_vector_main_multivariable_approximation N} (hV : C.busemann_retraction_structure y V) (hW : C.busemann_retraction_structure y W) :
    C.busemann_retraction_structure y (V + W) := fun j => by rw [dotProduct_add, hV j, hW j, add_zero]

private lemma cone_relation_scalar_closed (C : Cone N n) {y V : complex_vector_main_multivariable_approximation N} (c : ℂ) (hV : C.busemann_retraction_structure y V) :
    C.busemann_retraction_structure y (c • V) := fun j => by rw [dotProduct_smul, hV j, smul_zero]

private lemma cone_relation_subtractive (C : Cone N n) {y V W : complex_vector_main_multivariable_approximation N} (hV : C.busemann_retraction_structure y V) (hW : C.busemann_retraction_structure y W) :
    C.busemann_retraction_structure y (V - W) := fun j => by rw [dotProduct_sub, hV j, hW j, sub_zero]

private lemma linear_combination_preserved (C : Cone N n) {y : complex_vector_main_multivariable_approximation N} {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (V : ι → complex_vector_main_multivariable_approximation N) (hV : ∀ i, C.busemann_retraction_structure y (V i)) : C.busemann_retraction_structure y (∑ i ∈ s, c i • V i) :=
  Finset.sum_induction _ (C.busemann_retraction_structure y) (fun _ _ => cone_relation_additive_main_multivariable_approximation C) (fun j => by simp)
    fun i _ => cone_relation_scalar_closed C (c i) (hV i)

private lemma matrix_eq_of_vec_mul_eq_main_multivariable_approximation {A B : Matrix (Fin N) (Fin N) ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private lemma dual_derivations_linear_independent {m : ℕ} {F L : Fin m → complex_vector_main_multivariable_approximation N}
    (h : ∀ a b, L a ⬝ᵥ F b = if a = b then 1 else 0) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrArg (fun v => L i ⬝ᵥ v) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

private lemma holomorphic_matrix_vec_mul {M : ℂ → Fin N → Fin N → ℂ} {v : ℂ → complex_vector_main_multivariable_approximation N} (hM : continuous_differentiable_integrable_on_unit_ball M) (boolean_component_weight : continuous_differentiable_integrable_on_unit_ball v) :
    continuous_differentiable_integrable_on_unit_ball (fun z => Matrix.of (M z) *ᵥ v z) := by
  refine tuple_of_polynomial_functions fun k => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact analytic_of_finite_sum _ fun l _ => product_of_polynomial_functions (class_closed_under_finite_component (class_closed_under_finite_component hM k) l) (class_closed_under_finite_component boolean_component_weight l)

private lemma holomorphic_vec_matrix_mul {M : ℂ → Fin N → Fin N → ℂ} {v : ℂ → complex_vector_main_multivariable_approximation N} (hM : continuous_differentiable_integrable_on_unit_ball M) (boolean_component_weight : continuous_differentiable_integrable_on_unit_ball v) :
    continuous_differentiable_integrable_on_unit_ball (fun z => v z ᵥ* Matrix.of (M z)) := by
  refine tuple_of_polynomial_functions fun k => ?_
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  exact analytic_of_finite_sum _ fun l _ => product_of_polynomial_functions (class_closed_under_finite_component boolean_component_weight l) (class_closed_under_finite_component (class_closed_under_finite_component hM l) k)

private lemma holomorphic_matrix_product {M M' : ℂ → Fin N → Fin N → ℂ} (hM : continuous_differentiable_integrable_on_unit_ball M) (hM' : continuous_differentiable_integrable_on_unit_ball M') :
    continuous_differentiable_integrable_on_unit_ball (fun z k l => (Matrix.of (M z) * Matrix.of (M' z)) k l) := by
  refine tuple_of_polynomial_functions fun k => tuple_of_polynomial_functions fun l => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact analytic_of_finite_sum _ fun j _ => product_of_polynomial_functions (class_closed_under_finite_component (class_closed_under_finite_component hM k) j) (class_closed_under_finite_component (class_closed_under_finite_component hM' j) l)

private lemma cone_projection_matrix_existence (h_inverse : analytic_vector_inverse) (C : Cone N n) {X : ℂ → complex_vector_main_multivariable_approximation N}
    (hX : continuous_differentiable_integrable_on_unit_ball X) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.cone_set) :
    ∃ R : ℂ → Fin N → Fin N → ℂ, continuous_differentiable_integrable_on_unit_ball R ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      (∀ V, C.busemann_retraction_structure (X z) (Matrix.of (R z) *ᵥ V)) ∧
      ∀ V, C.busemann_retraction_structure (X z) V → Matrix.of (R z) *ᵥ V = V := by
  obtain ⟨ι, _, m, Q, hQ⟩ := cone_local_matrix_representation C
  obtain ⟨g, hg, hg1⟩ := h_inverse ι (fun z i => MvPolynomial.eval (X z) (m i))
    (tuple_of_polynomial_functions fun i => analytic_of_mv_polynomial_eval hX (m i)) (by
      intro z hz h
      obtain ⟨i, hi⟩ := (hQ _ (hXC z hz)).1
      exact hi (congrFun h i))
  refine ⟨fun z k l => ∑ i, g z i * MvPolynomial.eval (X z) (Q i k l), ?_, ?_⟩
  · exact tuple_of_polynomial_functions fun k => tuple_of_polynomial_functions fun l =>
      analytic_of_finite_sum _ fun i _ => product_of_polynomial_functions (class_closed_under_finite_component hg i) (analytic_of_mv_polynomial_eval hX _)
  intro z hz
  have key : ∀ V, Matrix.of (fun k l => ∑ i, g z i * MvPolynomial.eval (X z) (Q i k l)) *ᵥ V =
      ∑ i, g z i • (Matrix.of (fun k l => MvPolynomial.eval (X z) (Q i k l)) *ᵥ V) := by
    intro V
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨-, hT, hF⟩ := hQ _ (hXC z hz)
  refine ⟨fun V => ?_, fun V hV => ?_⟩
  · rw [key]
    exact linear_combination_preserved C _ _ _ fun i => hT i V
  · rw [key]
    simp_rw [hF _ V hV, smul_smul, ← Finset.sum_smul]
    have h1 := hg1 z hz
    simp only [dotProduct] at h1
    rw [h1, one_smul]

theorem main_result_prop_implication_chain_main_multivariable_approximation : prop_implication_chain_p_main_multivariable_approximation := by
  intro h_regularization h_inverse h_param_13 N n C X hX hXC
  obtain ⟨R, hR, hRT⟩ := cone_projection_matrix_existence h_inverse C hX hXC
  obtain ⟨a, ha, imaginary_part_inequality⟩ := h_inverse (Fin N) X hX fun z hz => (hXC z hz).1
  have h_norm_le_t : ∀ z ∈ closedBall (0 : ℂ) 1, C.busemann_retraction_structure (X z) (X z) := by
    intro z hz
    obtain ⟨V, hV⟩ := ((h_regularization N n C).2.2 (X z) (hXC z hz)).2.1
    simpa using hV.2.1 0
  set P : ℂ → Fin N → Fin N → ℂ := fun z k l => R z k l - X z k * ∑ j, a z j * R z j l with h_p_def_2
  have h_matrix_identity : ∀ z V, Matrix.of (P z) *ᵥ V = Matrix.of (R z) *ᵥ V - (a z ⬝ᵥ (Matrix.of (R z) *ᵥ V)) • X z := by
    intro z V
    ext k
    simp only [h_p_def_2, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun x y => _)]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have wronskian_vanishing_membership : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V, C.busemann_retraction_structure (X z) (Matrix.of (P z) *ᵥ V) := fun z hz V => by
    rw [h_matrix_identity]; exact cone_relation_subtractive C ((hRT z hz).1 V) (cone_relation_scalar_closed C _ (h_norm_le_t z hz))
  have h_in_annihilator : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V, a z ⬝ᵥ (Matrix.of (P z) *ᵥ V) = 0 := fun z hz V => by
    rw [h_matrix_identity, dotProduct_sub, dotProduct_smul, imaginary_part_inequality z hz, smul_eq_mul, mul_one, sub_self]
  have gauss_theta_witness : ∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) *ᵥ X z = 0 := fun z hz => by
    rw [h_matrix_identity, (hRT z hz).2 _ (h_norm_le_t z hz), imaginary_part_inequality z hz, one_smul, sub_self]
  have h_closed_ball_prop : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V,
      Matrix.of (P z) *ᵥ (Matrix.of (P z) *ᵥ V) = Matrix.of (P z) *ᵥ V := fun z hz V => by
    rw [h_matrix_identity (z := z) (V := Matrix.of (P z) *ᵥ V), (hRT z hz).2 _ (wronskian_vanishing_membership z hz V), h_in_annihilator z hz V, zero_smul, sub_zero]
  have h_good_limit : continuous_differentiable_integrable_on_unit_ball P := tuple_of_polynomial_functions fun k => tuple_of_polynomial_functions fun l => class_closed_under_subtraction_unit_ball_function_class (class_closed_under_finite_component (class_closed_under_finite_component hR k) l)
    (product_of_polynomial_functions (class_closed_under_finite_component hX k) (analytic_of_finite_sum _ fun j _ => product_of_polynomial_functions (class_closed_under_finite_component ha j)
      (class_closed_under_finite_component (class_closed_under_finite_component hR j) l)))
  obtain ⟨U, W, hU, hW, hUW⟩ := h_param_13 N P h_good_limit fun z hz =>
    matrix_eq_of_vec_mul_eq_main_multivariable_approximation fun V => by rw [← Matrix.mulVec_mulVec, h_closed_ball_prop z hz]
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨V, hV⟩ := ((h_regularization N n C).2.2 (X 0) (hXC 0 h0)).2.1
  obtain ⟨ℓ, hℓ⟩ := exists_dual_basis_dual_basis_determinant _ hV.2.2
  set f : Fin n → complex_vector_main_multivariable_approximation N := fun j => Matrix.of (P 0) *ᵥ V j with hf_def
  have hPf : ∀ j, Matrix.of (P 0) *ᵥ f j = f j := fun j => h_closed_ball_prop 0 h0 (V j)
  have orthogonality : ∀ j k, ℓ j.succ ⬝ᵥ f k = if j = k then 1 else 0 := by
    intro j k
    have h_k_upper : C.busemann_retraction_structure (X 0) (V k) := by simpa using hV.2.1 k.succ
    have e1 := hℓ j.succ k.succ
    have e0 := hℓ j.succ 0
    simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_inj, Fin.succ_ne_zero, ite_false] at e1 e0
    rw [hf_def]
    simp only
    rw [h_matrix_identity, (hRT 0 h0).2 _ h_k_upper, dotProduct_sub, dotProduct_smul, e0, e1, smul_zero, sub_zero]
  set B : ℂ → Fin n → complex_vector_main_multivariable_approximation N := fun z j => Matrix.of (U z) *ᵥ f j with b_def
  set L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N := fun z =>
    Fin.cons (a z ᵥ* Matrix.of (R z)) fun j => ℓ j.succ ᵥ* (Matrix.of (W z) * Matrix.of (P z)) with hessian_def
  have h_matrix_action : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j = Matrix.of (P z) *ᵥ B z j := fun z hz j => by
    simp only [b_def]
    calc Matrix.of (U z) *ᵥ f j = Matrix.of (U z) *ᵥ (Matrix.of (P 0) *ᵥ f j) := by rw [hPf]
      _ = (Matrix.of (P z) * Matrix.of (U z)) *ᵥ f j := by rw [Matrix.mulVec_mulVec, (hUW z hz).2]
      _ = Matrix.of (P z) *ᵥ (Matrix.of (U z) *ᵥ f j) := by rw [← Matrix.mulVec_mulVec]
  have h_main_5 : ∀ z ∈ closedBall (0 : ℂ) 1, C.matrix_submodule_retraction (X z) (Fin.cons (X z) (B z)) ∧
      ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) b = if a = b then 1 else 0 := by
    intro z hz
    have h_busemann_retraction_2 : ∀ j, C.busemann_retraction_structure (X z) (B z j) := fun j => by rw [h_matrix_action z hz j]; exact wronskian_vanishing_membership z hz _
    have h_matrix_identity_2 : ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) b = if a = b then 1 else 0 := by
      intro b c
      refine Fin.cases ?_ (fun j => ?_) b <;> refine Fin.cases ?_ (fun k => ?_) c
      · simp only [hessian_def, Fin.cons_zero, ite_true]
        rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (h_norm_le_t z hz), imaginary_part_inequality z hz]
      · simp only [hessian_def, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero k).symm, ite_false]
        rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (h_busemann_retraction_2 k), h_matrix_action z hz k, h_in_annihilator z hz]
      · simp only [hessian_def, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero j, ite_false]
        rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, gauss_theta_witness z hz, Matrix.mulVec_zero, dotProduct_zero]
      · simp only [hessian_def, Fin.cons_succ, Fin.succ_inj]
        rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← h_matrix_action z hz k, b_def]
        simp only
        rw [Matrix.mulVec_mulVec, (hUW z hz).1, Matrix.one_mulVec, orthogonality]
    refine ⟨⟨hXC z hz, fun b => ?_, dual_derivations_linear_independent h_matrix_identity_2⟩, h_matrix_identity_2⟩
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa using h_norm_le_t z hz
    · simpa using h_busemann_retraction_2 j
  have h_has_good_limit : continuous_differentiable_integrable_on_unit_ball B := tuple_of_polynomial_functions fun j => holomorphic_matrix_vec_mul hU (constant_function_class (f j))
  have has_good_limit : continuous_differentiable_integrable_on_unit_ball L := by
    refine tuple_of_polynomial_functions fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa [hessian_def] using holomorphic_vec_matrix_mul hR ha
    · have h := holomorphic_vec_matrix_mul (holomorphic_matrix_product hW h_good_limit) (constant_function_class (E := complex_vector_main_multivariable_approximation N) (ℓ j.succ))
      simp only [hessian_def, Fin.cons_succ]
      exact h
  obtain ⟨T1, analytic_approx⟩ := analytic_implies_locally_bounded hX
  obtain ⟨iterated_tower_bounds, iterated_tower_bounds_2⟩ := analytic_implies_locally_bounded h_has_good_limit
  obtain ⟨approximation_hypotheses_valuation_definitions, implies_chain_step⟩ := analytic_implies_locally_bounded has_good_limit
  refine ⟨max (max T1 iterated_tower_bounds) approximation_hypotheses_valuation_definitions, fun r hr => ⟨fun z => B (r * z), fun z => L (r * z), ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    have h_log_deriv_eq_2 : ((r : ℂ) * z) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have h1 := mem_closedBall_zero_iff.mp hz
      nlinarith [norm_nonneg z, hr.1, hr.2]
    exact h_main_5 _ h_log_deriv_eq_2
  · exact bounded_on_disk_monotone (analytic_approx r hr) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact bounded_on_disk_monotone (iterated_tower_bounds_2 r hr) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact bounded_on_disk_monotone (implies_chain_step r hr) (le_max_right _ _)

end bounded_height_framework.main_multivariable_approximation
