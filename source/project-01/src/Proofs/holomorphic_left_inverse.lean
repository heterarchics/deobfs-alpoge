import Proofs.cone_bound_implication_chain
import Proofs.unit_ball_function_class
import Proofs.dual_basis_determinant
import Proofs.determinant_cofactor_expansion
import Proofs.basis_orthogonal_complement

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain

open bounded_height_framework_2.main_multivariable_approximation bounded_height_framework_2.main_multivariable_approximation.unit_ball_function_class bounded_height_framework_2.main_multivariable_approximation.dual_basis_determinant determinant_cofactor_expansion basis_existence_and_orthogonal_complement

variable {N n : ℕ}

private lemma pair_value_in_span (C : Pair N n) (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation C.R) :
    eval_polynomial_family C.value y c ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l)) :=
  (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨c, by ext l; simp [eval_polynomial_family]⟩

private lemma euler_eval_in_span (C : Pair N n) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) :
    (fun a => MvPolynomial.eval y (C.euler a)) ∈
      Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l)) := by
  obtain ⟨c, -, hc⟩ := (C.fibre y hy).2.2.2.1
  rw [← hc]
  exact pair_value_in_span C y c

private lemma euler_eval_nonzero (C : Pair N n) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) :
    (fun a => MvPolynomial.eval y (C.euler a)) ≠ 0 := by
  intro h0
  obtain ⟨c, hf, hc⟩ := (C.fibre y hy).2.2.2.1
  have := (C.fibre y hy).2.2.1 c (hc.trans h0)
  exact hy.1 (hf.symm.trans this)

private lemma product_preserves_opaque_property {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, continuous_differentiable_integrable_on_unit_ball (f i)) :
    continuous_differentiable_integrable_on_unit_ball (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant_function_class (1 : ℂ)
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact product_of_polynomial_functions (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma det_of_holomorphic_matrix {m : ℕ} {M : ℂ → Matrix (Fin m) (Fin m) ℂ} (hM : ∀ i j, continuous_differentiable_integrable_on_unit_ball fun z => M z i j) :
    continuous_differentiable_integrable_on_unit_ball fun z => (M z).det := by
  simp only [Matrix.det_apply']
  exact analytic_of_finite_sum _ fun σ _ => product_of_polynomial_functions (constant_function_class _) (product_preserves_opaque_property _ fun i _ => hM _ _)

private lemma pair_span_finrank_eq_n_plus_one (C : Pair N n) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l))) = n + 1 := by
  have h := (C.fibre y hy).2.1
  rw [Matrix.rank_eq_finrank_span_row] at h
  exact h

private lemma evaluate_multilinear_map (C : Pair N n) (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation C.R) :
    eval_polynomial_family C.value y c = ∑ i, c i • fun l => MvPolynomial.eval y (C.value i l) := by
  ext l; simp [eval_polynomial_family]

private lemma exists_holomorphic_left_inverse (h_inverse : analytic_vector_inverse) (C : Pair N n) {X : ℂ → complex_vector_main_multivariable_approximation N} (hX : continuous_differentiable_integrable_on_unit_ball X)
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.matrix_factorization_consequence) :
    ∃ S : ℂ → Fin C.R → Fin C.P → ℂ, continuous_differentiable_integrable_on_unit_ball S ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      ∀ w ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (C.value i l)),
        eval_polynomial_family C.value (X z) (Matrix.of (S z) *ᵥ w) = w := by
  classical
  set V : ℂ → Fin C.R → complex_vector_main_multivariable_approximation C.P := fun z i l => MvPolynomial.eval (X z) (C.value i l) with h_eval_3
  have h_good_limit_2 : ∀ i l, continuous_differentiable_integrable_on_unit_ball fun z => V z i l := fun i l => analytic_of_mv_polynomial_eval hX _
  set mollified_bound : (Fin (n + 1) → Fin C.R) × (Fin (n + 1) → Fin C.P) → ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation C.P → ℂ :=
    fun p z a w => (bordered_matrix_def (fun a' => V z (p.1 (a.succAbove a'))) p.2 w).det with homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have h_triangle_good_limit : ∀ p a w, continuous_differentiable_integrable_on_unit_ball fun z => mollified_bound p z a w := by
    intro p a w
    refine det_of_holomorphic_matrix fun i j => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [bordered_matrix_def] using constant_function_class (w (p.2 j))
    · simpa [bordered_matrix_def] using h_good_limit_2 (p.1 (a.succAbove i)) (p.2 j)
  set m : ℂ → (Fin (n + 1) → Fin C.R) × (Fin (n + 1) → Fin C.P) → ℂ :=
    fun z p => (Matrix.of fun a b => V z (p.1 a) (p.2 b)).det with hm
  have hmt : continuous_differentiable_integrable_on_unit_ball m := tuple_of_polynomial_functions fun p => det_of_holomorphic_matrix fun a b => h_good_limit_2 _ _
  obtain ⟨g, hg, hg1⟩ := h_inverse _ m hmt fun z hz h => by
    obtain ⟨p, hp⟩ := exists_nonsingular_submatrix_basis_existence_and_orthogonal_complement (V z) (pair_span_finrank_eq_n_plus_one C (hXC z hz))
    exact hp (congrFun h p)
  refine ⟨fun z i k => ∑ p, g z p * ∑ a : Fin (n + 1), (if p.1 a = i then (-1 : ℂ) ^ (a : ℕ) else 0) *
    mollified_bound p z a (Pi.single k 1), ?_, ?_⟩
  · exact tuple_of_polynomial_functions fun i => tuple_of_polynomial_functions fun k => analytic_of_finite_sum _ fun p _ => product_of_polynomial_functions (class_closed_under_finite_component hg p)
      (analytic_of_finite_sum _ fun a _ => product_of_polynomial_functions (constant_function_class _) (h_triangle_good_limit p a _))
  intro z hz w hw
  obtain ⟨s, hs⟩ := exists_spanning_set_of_finrank_eq _ (pair_span_finrank_eq_n_plus_one C (hXC z hz))
  have key : ∀ p, m z p • w = ∑ a : Fin (n + 1), ((-1) ^ (a : ℕ) * mollified_bound p z a w) • V z (p.1 a) := fun p =>
    minor_scalar_vector_decomposition (fun a => V z (p.1 a)) p.2 s w
      (fun a => hs ▸ Submodule.subset_span ⟨p.1 a, rfl⟩) (hs ▸ hw)
  have h_linear_map : ∀ p a, mollified_bound p z a w = ∑ k, w k * mollified_bound p z a (Pi.single k 1) := fun p a => by
    simp only [homogeneous_poly_eval_bound_galois_valuation_analytic_structure]
    rw [bordered_matrix_det_expansion]
    rfl
  have hS : eval_polynomial_family C.value (X z) (Matrix.of (fun i k => ∑ p, g z p * ∑ a : Fin (n + 1),
      (if p.1 a = i then (-1 : ℂ) ^ (a : ℕ) else 0) * mollified_bound p z a (Pi.single k 1)) *ᵥ w) =
      ∑ p, g z p • ∑ a : Fin (n + 1), ((-1) ^ (a : ℕ) * mollified_bound p z a w) • V z (p.1 a) := by
    rw [evaluate_multilinear_map]
    ext l
    simp only [h_linear_map, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]
    conv_lhs => rw [Finset.sum_comm]; arg 2; ext k; rw [Finset.sum_comm]; arg 2; ext p; rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [h_eval_3]
    ring
  rw [hS]
  simp_rw [← key, smul_smul, ← Finset.sum_smul]
  have := hg1 z hz
  simp only [dotProduct] at this
  rw [this, one_smul]

private lemma orthonormal_implies_linear_independent {m P : ℕ} {F L : Fin m → complex_vector_main_multivariable_approximation P}
    (h : ∀ a b, L a ⬝ᵥ F b = if a = b then 1 else 0) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrArg (fun v => L i ⬝ᵥ v) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

private lemma matrix_eq_of_mul_vec_eq {P : ℕ} {A B : Matrix (Fin P) (Fin P) ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private lemma holomorphic_mat_mul_vec {m k : ℕ} {M : ℂ → Fin m → Fin k → ℂ} {v : ℂ → complex_vector_main_multivariable_approximation k} (hM : continuous_differentiable_integrable_on_unit_ball M)
    (ratio_le_sum_cross : continuous_differentiable_integrable_on_unit_ball v) : continuous_differentiable_integrable_on_unit_ball (fun z => Matrix.of (M z) *ᵥ v z) := by
  refine tuple_of_polynomial_functions fun i => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact analytic_of_finite_sum _ fun l _ => product_of_polynomial_functions (class_closed_under_finite_component (class_closed_under_finite_component hM i) l) (class_closed_under_finite_component ratio_le_sum_cross l)

private lemma holomorphic_vec_mul_mat {m k : ℕ} {M : ℂ → Fin m → Fin k → ℂ} {v : ℂ → complex_vector_main_multivariable_approximation m} (hM : continuous_differentiable_integrable_on_unit_ball M)
    (ratio_le_sum_cross : continuous_differentiable_integrable_on_unit_ball v) : continuous_differentiable_integrable_on_unit_ball (fun z => v z ᵥ* Matrix.of (M z)) := by
  refine tuple_of_polynomial_functions fun i => ?_
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  exact analytic_of_finite_sum _ fun l _ => product_of_polynomial_functions (class_closed_under_finite_component ratio_le_sum_cross l) (class_closed_under_finite_component (class_closed_under_finite_component hM l) i)

private lemma holomorphic_mat_mul {P : ℕ} {M M' : ℂ → Fin P → Fin P → ℂ} (hM : continuous_differentiable_integrable_on_unit_ball M) (hM' : continuous_differentiable_integrable_on_unit_ball M') :
    continuous_differentiable_integrable_on_unit_ball (fun z k l => (Matrix.of (M z) * Matrix.of (M' z)) k l) := by
  refine tuple_of_polynomial_functions fun k => tuple_of_polynomial_functions fun l => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact analytic_of_finite_sum _ fun j _ => product_of_polynomial_functions (class_closed_under_finite_component (class_closed_under_finite_component hM k) j) (class_closed_under_finite_component (class_closed_under_finite_component hM' j) l)

theorem scaling_limit_existence_main : prop_e_cone_bound_implication_chain := by
  intro h_inverse h_param_24 N n C X hX hXC
  set wronskian_vanishing_order : ℂ → Submodule ℂ (complex_vector_main_multivariable_approximation C.P) := fun z =>
    Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (C.value i l)) with h_span_2
  obtain ⟨S, hS, h_holomorphic_inv⟩ := exists_holomorphic_left_inverse h_inverse C hX hXC
  set e : ℂ → complex_vector_main_multivariable_approximation C.P := fun z l => MvPolynomial.eval (X z) (C.euler l) with euler_eval_def
  have he : continuous_differentiable_integrable_on_unit_ball e := tuple_of_polynomial_functions fun l => analytic_of_mv_polynomial_eval hX _
  have euler_eval_in_span_2 : ∀ z ∈ closedBall (0 : ℂ) 1, e z ∈ wronskian_vanishing_order z := fun z hz => euler_eval_in_span C (hXC z hz)
  obtain ⟨a, ha, imaginary_part_inequality⟩ := h_inverse (Fin C.P) e he fun z hz => euler_eval_nonzero C (hXC z hz)
  set R : ℂ → Fin C.P → Fin C.P → ℂ := fun z l k => ∑ i, MvPolynomial.eval (X z) (C.value i l) * S z i k
    with r_def
  have mul_inv_cancel_3 : ∀ z w, Matrix.of (R z) *ᵥ w = eval_polynomial_family C.value (X z) (Matrix.of (S z) *ᵥ w) := by
    intro z w
    ext l
    simp only [r_def, eval_polynomial_family, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_has_good_limit_2 : continuous_differentiable_integrable_on_unit_ball R := tuple_of_polynomial_functions fun l => tuple_of_polynomial_functions fun k =>
    analytic_of_finite_sum _ fun i _ => product_of_polynomial_functions (analytic_of_mv_polynomial_eval hX _) (class_closed_under_finite_component (class_closed_under_finite_component hS i) k)
  have hRT : ∀ z ∈ closedBall (0 : ℂ) 1, (∀ w, Matrix.of (R z) *ᵥ w ∈ wronskian_vanishing_order z) ∧
      ∀ w ∈ wronskian_vanishing_order z, Matrix.of (R z) *ᵥ w = w := fun z hz =>
    ⟨fun w => by rw [mul_inv_cancel_3]; exact pair_value_in_span C _ _, fun w hw => by rw [mul_inv_cancel_3]; exact h_holomorphic_inv z hz w hw⟩
  set P : ℂ → Fin C.P → Fin C.P → ℂ := fun z k l => R z k l - e z k * ∑ j, a z j * R z j l with h_p_def_4
  have h_matrix_identity : ∀ z w, Matrix.of (P z) *ᵥ w = Matrix.of (R z) *ᵥ w - (a z ⬝ᵥ (Matrix.of (R z) *ᵥ w)) • e z := by
    intro z w
    ext k
    simp only [h_p_def_4, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun x y => _)]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have wronskian_vanishing_membership : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w, Matrix.of (P z) *ᵥ w ∈ wronskian_vanishing_order z := fun z hz w => by
    rw [h_matrix_identity]; exact Submodule.sub_mem _ ((hRT z hz).1 w) (Submodule.smul_mem _ _ (euler_eval_in_span_2 z hz))
  have h_in_annihilator : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w, a z ⬝ᵥ (Matrix.of (P z) *ᵥ w) = 0 := fun z hz w => by
    rw [h_matrix_identity, dotProduct_sub, dotProduct_smul, imaginary_part_inequality z hz, smul_eq_mul, mul_one, sub_self]
  have hPe : ∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) *ᵥ e z = 0 := fun z hz => by
    rw [h_matrix_identity, (hRT z hz).2 _ (euler_eval_in_span_2 z hz), imaginary_part_inequality z hz, one_smul, sub_self]
  have h_closed_ball_prop : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
      Matrix.of (P z) *ᵥ (Matrix.of (P z) *ᵥ w) = Matrix.of (P z) *ᵥ w := fun z hz w => by
    rw [h_matrix_identity (z := z) (w := Matrix.of (P z) *ᵥ w), (hRT z hz).2 _ (wronskian_vanishing_membership z hz w), h_in_annihilator z hz w, zero_smul, sub_zero]
  have h_good_limit : continuous_differentiable_integrable_on_unit_ball P := tuple_of_polynomial_functions fun k => tuple_of_polynomial_functions fun l => class_closed_under_subtraction_unit_ball_function_class (class_closed_under_finite_component (class_closed_under_finite_component h_has_good_limit_2 k) l)
    (product_of_polynomial_functions (class_closed_under_finite_component he k) (analytic_of_finite_sum _ fun j _ => product_of_polynomial_functions (class_closed_under_finite_component ha j)
      (class_closed_under_finite_component (class_closed_under_finite_component h_has_good_limit_2 j) l)))
  obtain ⟨U, W, hU, hW, hUW⟩ := h_param_24 C.P P h_good_limit fun z hz =>
    matrix_eq_of_mul_vec_eq fun w => by rw [← Matrix.mulVec_mulVec, h_closed_ball_prop z hz]
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨f, h_indep_complement, h_orthogonal_6⟩ := exists_indep_orthogonal_complement (wronskian_vanishing_order 0) (pair_span_finrank_eq_n_plus_one C (hXC 0 h0)) (a 0) (e 0)
    (euler_eval_in_span_2 0 h0) (imaginary_part_inequality 0 h0)
  obtain ⟨ℓ, hℓ⟩ := exists_dual_basis_dual_basis_determinant f h_indep_complement
  have hPf : ∀ j, Matrix.of (P 0) *ᵥ f j = f j := fun j => by
    rw [h_matrix_identity, (hRT 0 h0).2 _ (h_orthogonal_6 j).1, (h_orthogonal_6 j).2, zero_smul, sub_zero]
  set B : ℂ → Fin n → complex_vector_main_multivariable_approximation C.P := fun z j => Matrix.of (U z) *ᵥ f j with b_def
  set L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation C.P := fun z =>
    Fin.cons (a z ᵥ* Matrix.of (R z)) fun j => ℓ j ᵥ* (Matrix.of (W z) * Matrix.of (P z)) with hessian_def
  set c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R := fun z j => Matrix.of (S z) *ᵥ B z j with h_c_def_4
  have h_matrix_action : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j = Matrix.of (P z) *ᵥ B z j := fun z hz j => by
    simp only [b_def]
    calc Matrix.of (U z) *ᵥ f j = Matrix.of (U z) *ᵥ (Matrix.of (P 0) *ᵥ f j) := by rw [hPf]
      _ = (Matrix.of (P z) * Matrix.of (U z)) *ᵥ f j := by rw [Matrix.mulVec_mulVec, (hUW z hz).2]
      _ = Matrix.of (P z) *ᵥ (Matrix.of (U z) *ᵥ f j) := by rw [← Matrix.mulVec_mulVec]
  have h_wronskian_vanish : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j ∈ wronskian_vanishing_order z := fun z hz j => by
    rw [h_matrix_action z hz j]; exact wronskian_vanishing_membership z hz _
  have eval_cons_eq_x : ∀ z ∈ closedBall (0 : ℂ) 1, C.eval_variable_type (X z) (c z) = Fin.cons (e z) (B z) := by
    intro z hz
    refine funext fun b => Fin.cases ?_ (fun j => ?_) b
    · rfl
    · simp only [Pair.eval_variable_type, Fin.cons_succ, h_c_def_4]
      rw [h_holomorphic_inv z hz _ (h_wronskian_vanish z hz j)]
  have h_matrix_identity_2 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ b d,
      L z b ⬝ᵥ C.eval_variable_type (X z) (c z) d = if b = d then 1 else 0 := by
    intro z hz b d
    rw [eval_cons_eq_x z hz]
    refine Fin.cases ?_ (fun j => ?_) b <;> refine Fin.cases ?_ (fun k => ?_) d
    · simp only [hessian_def, Fin.cons_zero, ite_true]
      rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (euler_eval_in_span_2 z hz), imaginary_part_inequality z hz]
    · simp only [hessian_def, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero k).symm, ite_false]
      rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (h_wronskian_vanish z hz k), h_matrix_action z hz k, h_in_annihilator z hz]
    · simp only [hessian_def, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero j, ite_false]
      rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, hPe z hz, Matrix.mulVec_zero, dotProduct_zero]
    · simp only [hessian_def, Fin.cons_succ, Fin.succ_inj]
      rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← h_matrix_action z hz k, b_def]
      simp only
      rw [Matrix.mulVec_mulVec, (hUW z hz).1, Matrix.one_mulVec, hℓ]
  have h_has_good_limit : continuous_differentiable_integrable_on_unit_ball B := tuple_of_polynomial_functions fun j => holomorphic_mat_mul_vec hU (constant_function_class (f j))
  have has_good_limit : continuous_differentiable_integrable_on_unit_ball c := tuple_of_polynomial_functions fun j => holomorphic_mat_mul_vec hS (class_closed_under_finite_component h_has_good_limit j)
  have has_good_limit_2 : continuous_differentiable_integrable_on_unit_ball L := by
    refine tuple_of_polynomial_functions fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa [hessian_def] using holomorphic_vec_mul_mat h_has_good_limit_2 ha
    · have h := holomorphic_vec_mul_mat (holomorphic_mat_mul hW h_good_limit) (constant_function_class (E := complex_vector_main_multivariable_approximation C.P) (ℓ j))
      simp only [hessian_def, Fin.cons_succ]
      exact h
  obtain ⟨T1, analytic_approx_2⟩ := analytic_implies_locally_bounded hX
  obtain ⟨iterated_tower_bounds, iterated_tower_bounds_3⟩ := analytic_implies_locally_bounded has_good_limit
  obtain ⟨approximation_hypotheses_valuation_definitions, implies_chain_step⟩ := analytic_implies_locally_bounded has_good_limit_2
  refine ⟨max (max T1 iterated_tower_bounds) approximation_hypotheses_valuation_definitions, fun r hr => ⟨fun z => c (r * z), fun z => L (r * z), ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    have h_log_deriv_eq : ((r : ℂ) * z) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have h1 := mem_closedBall_zero_iff.mp hz
      nlinarith [norm_nonneg z, hr.1, hr.2]
    exact ⟨hXC _ h_log_deriv_eq, h_matrix_identity_2 _ h_log_deriv_eq⟩
  · exact monotonicity_in_T (analytic_approx_2 r hr) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact monotonicity_in_T (iterated_tower_bounds_3 r hr) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact monotonicity_in_T (implies_chain_step r hr) (le_max_right _ _)

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain
