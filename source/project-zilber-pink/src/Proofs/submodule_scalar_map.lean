import Proofs.local_height_descent_bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

private theorem const_matrix_mul_eq_smul {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R) (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => c) * t = c • t := by
  ext x i
  simp [Matrix.mul_apply]

private theorem const_matrix_mul_const {R : Type} [CommRing R] (c d : R) :
    (Matrix.of fun _ _ : Unit => c * d) = (Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => d := by
  ext x y
  simp [Matrix.mul_apply]

private theorem frobenius_pull_formula {R : Type} [CommRing R] (u w : R) (e : ℕ) :
    matrix_step_filtration_foundations.row_vector_from_pair (u, w) e = ∑ i : Fin e, (u ^ (i : ℕ) * w ^ (e - 1 - i)) • matrix_step_filtration_foundations.submodule_finite_support_basis R e i := by
  ext x c
  simp [matrix_step_filtration_foundations.row_vector_from_pair, matrix_step_filtration_foundations.submodule_finite_support_basis, Matrix.sum_apply, Fin.val_inj]

private theorem map_of_span_le_submodule {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit) (i : Fin e) :
    (matrix_step_filtration_foundations.singletons_iInf V).map (matrix_step_filtration_foundations.submodule_finite_support_basis K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (matrix_step_filtration_foundations.pi_mem_iff_forall V x).1 hx i
  convert hx' using 1
  funext k
  simp [mulVec_apply_x, matrix_step_filtration_foundations.submodule_finite_support_basis, Fin.val_inj]

variable (A : masking_structure) (ℓ : Nat.Primes)

private theorem op_monotone_x {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.main_hypotheses_bundle_automorphic_transfer_framework_2) {S S' : (A.filter_add_step ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem op_image_le_total {ι : Type} [Fintype ι] (t : Matrix Unit ι A.main_hypotheses_bundle_automorphic_transfer_framework_2) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.conjugate_tau ℓ S) ≤ (A.filter_add_step ℓ).T.o := by
  refine (A.B.tate_data ℓ t S).trans ?_
  rw [← (A.filter_add_step ℓ).matrix_sub_top_eq_pow, ← A.B.uniform_avg_eq]
  exact (A.B.conjugate_tau ℓ).mono le_top

private theorem map_single_matrix_le_self (c : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (V : A.M.Sub Unit) : V.map (quotient_alg_hom_cyclotomic_quotient_ring_construction (Matrix.of fun _ _ : Unit => c)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : multiplicative_action_instance A.M.W (quotient_alg_hom_cyclotomic_quotient_ring_construction (Matrix.of fun _ _ : Unit => c)) x = (c : A.F) • x := by
    funext k
    simp [mulVec_apply_x]
  rw [e]
  exact V.1.smul_mem _ hx

private theorem op_preimage_scalar_le_self (c : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.conjugate_tau ℓ V) ≤ A.B.conjugate_tau ℓ V :=
  (A.B.tate_data ℓ _ _).trans ((A.B.conjugate_tau ℓ).mono (map_single_matrix_le_self A _ _))

private theorem op_scalar_coprime_eq_id {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (A.B.conjugate_tau ℓ V) = A.B.conjugate_tau ℓ V := by
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by simp [Int.natCast_eq_zero.1 h])
  have hc : (Matrix.of fun _ _ : Unit => (m : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) = matrix_map_int_to_ring A.main_hypotheses_bundle_automorphic_transfer_framework_2 ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext x y
    simp only [matrix_map_int_to_ring, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply]
    push_cast
    rfl
  have boolean_component_weight : padicValInt ℓ (m : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    exact padicValNat.eq_zero_of_not_dvd hm
  rw [hc, A.B.op_matrix_map_eq, A.B.cross_rel ℓ _ (A.B.approx_dual_basis ℓ V).1.1 _ hm0, boolean_component_weight, Nat.cast_zero,
    ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (A.B.approx_dual_basis ℓ V).1.1]

private theorem op_scalar_equiv_mod (c d : A.main_hypotheses_bundle_automorphic_transfer_framework_2) {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (h : (m : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * c = d)
    (V : A.M.Sub Unit) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.conjugate_tau ℓ V) =
      A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.conjugate_tau ℓ V) :=
  calc A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.conjugate_tau ℓ V)
      = A.B.op ℓ (Matrix.of fun _ _ : Unit => c)
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (A.B.conjugate_tau ℓ V)) := by rw [op_scalar_coprime_eq_id A ℓ hm V]
    _ = A.B.op ℓ ((Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => (m : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (A.B.conjugate_tau ℓ V) :=
        (A.B.op_mul ℓ _ _ _).symm
    _ = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.conjugate_tau ℓ V) := by rw [← const_matrix_mul_const, mul_comm, h]

theorem operator_lattice_bound_main : operator_lattice_bound := by
  intro A k R H N z C ℓ s a Q e v hdvd
  obtain ⟨m, hm, b, hb⟩ := hdvd
  set u : A.main_hypotheses_bundle_automorphic_transfer_framework_2 := s - N v * Q with hu
  set Z : ℕ → A.M.Sub Unit := fun i => (z v).step ((R : ℝ) - i) with one_point_weighted_sum_probabilistic_independence_bounds
  set g : Matrix (Fin 2) (Fin 2) A.main_hypotheses_bundle_automorphic_transfer_framework_2 := !![1, (N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2); 0, 1] with hg
  set LT_condition_structure : Fin e → Matrix Unit (Fin e) A.main_hypotheses_bundle_automorphic_transfer_framework_2 := fun i => matrix_step_filtration_foundations.submodule_finite_support_basis A.main_hypotheses_bundle_automorphic_transfer_framework_2 e i * matrix_step_filtration_foundations.left_J_negation g e with hCf
  have hG : C.E.atom_collection e ≤ (matrix_step_filtration_foundations.singletons_iInf fun j : Fin e => Z j).map (matrix_step_filtration_foundations.left_J_negation (matrix_map_int_to_ring A.F (shear_update_and_product_bounds.negated_fin_embedding (N v))) e) := by
    have h0 : C.E.atom_collection e ≤ (matrix_step_filtration_foundations.singletons_iInf fun j : Fin e => (C.E.z v).step (C.E.R v - j)).map (matrix_step_filtration_foundations.left_J_negation (C.E.g v) e) :=
      iInf_le (fun w => (matrix_step_filtration_foundations.singletons_iInf fun j : Fin e => (C.E.z w).step (C.E.R w - j)).map (matrix_step_filtration_foundations.left_J_negation (C.E.g w) e)) v
    rwa [C.E.cast v, C.parameterized_level_map v, C.scaled_ker_projection v, C.range v] at h0
  have coef : ∀ i, A.B.op ℓ (LT_condition_structure i) (A.B.conjugate_tau ℓ (C.E.atom_collection e)) ≤ A.B.conjugate_tau ℓ (Z i) := by
    intro i
    refine (A.B.tate_data ℓ _ _).trans ((A.B.conjugate_tau ℓ).mono ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ hG).trans ?_))
    have hgn : matrix_map_int_to_ring A.F (shear_update_and_product_bounds.negated_fin_embedding (N v)) * g.map (algebraMap A.main_hypotheses_bundle_automorphic_transfer_framework_2 A.F) = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [g, matrix_map_int_to_ring, shear_update_and_product_bounds.negated_fin_embedding, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (matrix_step_filtration_foundations.submodule_finite_support_basis A.main_hypotheses_bundle_automorphic_transfer_framework_2 e i).map (algebraMap A.main_hypotheses_bundle_automorphic_transfer_framework_2 A.F) = matrix_step_filtration_foundations.submodule_finite_support_basis A.F e i := by
      ext x c
      simp [matrix_step_filtration_foundations.submodule_finite_support_basis, apply_ite (algebraMap A.main_hypotheses_bundle_automorphic_transfer_framework_2 A.F)]
    have ht : quotient_alg_hom_cyclotomic_quotient_ring_construction (LT_condition_structure i) * matrix_step_filtration_foundations.left_J_negation (matrix_map_int_to_ring A.F (shear_update_and_product_bounds.negated_fin_embedding (N v))) e = matrix_step_filtration_foundations.submodule_finite_support_basis A.F e i := by
      rw [quotient_alg_hom_cyclotomic_quotient_ring_construction, Matrix.map_mul, hc, matrix_step_filtration_foundations.matrix_fn_commutes_with_map, Matrix.mul_assoc, ← matrix_step_filtration_foundations.mul_anti, hgn, matrix_step_filtration_foundations.matrix_fn_identity,
        Matrix.mul_one]
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ht]
    exact map_of_span_le_submodule _ i
  have homogeneous_form_eval_diophantine_approximation_main_2 : matrix_step_filtration_foundations.row_vector_from_pair (s, (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) e =
      ∑ i : Fin e, (Matrix.of fun _ _ : Unit => u ^ (i : ℕ) * (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ^ (e - 1 - i)) * LT_condition_structure i := by
    have h1 : matrix_step_filtration_foundations.left_J_negation !![1, -(N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2); 0, 1] e * matrix_step_filtration_foundations.left_J_negation g e = 1 := by
      rw [← matrix_step_filtration_foundations.mul_anti]
      have : g * !![1, -(N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2); 0, 1] = 1 := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, matrix_step_filtration_foundations.matrix_fn_identity]
    calc matrix_step_filtration_foundations.row_vector_from_pair (s, (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) e
        = matrix_step_filtration_foundations.row_vector_from_pair (s, (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) e * matrix_step_filtration_foundations.left_J_negation !![1, -(N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2); 0, 1] e * matrix_step_filtration_foundations.left_J_negation g e := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = matrix_step_filtration_foundations.row_vector_from_pair (u, (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) e * matrix_step_filtration_foundations.left_J_negation g e := by
          rw [matrix_step_filtration_foundations.matrix_map_vec_mul]
          congr 3 <;> simp [hu, sub_eq_add_neg]
      _ = _ := by
          rw [frobenius_pull_formula, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, const_matrix_mul_eq_smul]
  have hm' : ∀ i : ℕ, ¬ (ℓ : ℕ) ∣ m ^ i := fun i h => hm (ℓ.2.dvd_of_dvd_pow h)
  have preservation : ∀ i : ℕ, ((m ^ i : ℕ) : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * (u ^ i * (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ^ (e - 1 - i)) = a ^ i * (b ^ i * (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ^ (e - 1 - i)) := by
    intro i
    rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, hb, mul_pow, mul_assoc]
  rw [homogeneous_form_eval_diophantine_approximation_main_2]
  refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.conjugate_tau ℓ (C.E.atom_collection e)) ≤ _)
    (fun t t' ht ht' => (A.B.op_add ℓ t t' _).trans (sup_le ht ht')) ?_ fun i _ => ?_
  · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => a ^ (2 * R) : Matrix Unit Unit A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (o := Fin e),
      A.B.op_mul]
    exact le_sup_of_le_right (op_monotone_x A ℓ _ (op_image_le_total A ℓ _ _))
  rw [A.B.op_mul]
  refine (op_monotone_x A ℓ _ (coef i)).trans ?_
  rw [op_scalar_equiv_mod A ℓ _ _ (hm' i) (preservation i)]
  rcases lt_or_ge (i : ℕ) (2 * R) with hi | hi
  · rw [const_matrix_mul_const, A.B.op_mul]
    refine le_sup_of_le_left ((op_monotone_x A ℓ _ (op_preimage_scalar_le_self A ℓ _ _)).trans ?_)
    exact Finset.le_sup (f := fun j => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ j) (A.B.conjugate_tau ℓ (Z j)))
      (Finset.mem_range.2 hi)
  · obtain ⟨c, hc⟩ : a ^ (2 * R) ∣ a ^ (i : ℕ) * (b ^ (i : ℕ) * (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ^ (e - 1 - i)) :=
      (pow_dvd_pow a hi).mul_right _
    rw [hc, const_matrix_mul_const, A.B.op_mul]
    exact le_sup_of_le_right (op_monotone_x A ℓ _ (op_image_le_total A ℓ _ _))

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
