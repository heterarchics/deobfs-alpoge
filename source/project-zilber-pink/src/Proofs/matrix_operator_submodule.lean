import Proofs.step_relation_bound_property

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace relation_bound_property

theorem const_matrix_mul_eq_smul {R : Type} [CommRing R] {ι : Type} [Fintype ι] (a : R) (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => a) * t = a • t := by
  ext x i
  simp [Matrix.mul_apply]

theorem const_matrix_mul_const {R : Type} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Unit => a * b) = (Matrix.of fun _ _ : Unit => a) * Matrix.of fun _ _ : Unit => b := by
  ext x y
  simp [Matrix.mul_apply]

theorem frobenius_pull_formula {R : Type} [CommRing R] (a : R) (e : ℕ) :
    matrix_step_filtration_foundations.row_vector_from_pair (a, 1) e = ∑ i : Fin e, a ^ (i : ℕ) • matrix_step_filtration_foundations.submodule_finite_support_basis R e i := by
  ext x c
  simp [matrix_step_filtration_foundations.row_vector_from_pair, matrix_step_filtration_foundations.submodule_finite_support_basis, Matrix.sum_apply, Fin.val_inj]

theorem map_of_span_le_submodule {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit) (i : Fin e) :
    (matrix_step_filtration_foundations.singletons_iInf V).map (matrix_step_filtration_foundations.submodule_finite_support_basis K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (matrix_step_filtration_foundations.pi_mem_iff_forall V x).1 hx i
  convert hx' using 1
  funext k
  simp [mulVec_apply_x, matrix_step_filtration_foundations.submodule_finite_support_basis, Fin.val_inj]

variable (A : masking_structure) (ℓ : Nat.Primes)

theorem op_monotone_x {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.main_hypotheses_bundle_automorphic_transfer_framework_2) {S S' : (A.filter_add_step ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

theorem op_image_le_total {ι : Type} [Fintype ι] (t : Matrix Unit ι A.main_hypotheses_bundle_automorphic_transfer_framework_2) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.conjugate_tau ℓ S) ≤ (A.filter_add_step ℓ).T.o := by
  refine (A.B.tate_data ℓ t S).trans ?_
  rw [← (A.filter_add_step ℓ).matrix_sub_top_eq_pow, ← A.B.uniform_avg_eq]
  exact (A.B.conjugate_tau ℓ).mono le_top

theorem map_single_matrix_le_self (a : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (V : A.M.Sub Unit) : V.map (quotient_alg_hom_cyclotomic_quotient_ring_construction (Matrix.of fun _ _ : Unit => a)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : multiplicative_action_instance A.M.W (quotient_alg_hom_cyclotomic_quotient_ring_construction (Matrix.of fun _ _ : Unit => a)) x = (a : A.F) • x := by
    funext k
    simp [mulVec_apply_x]
  rw [e]
  exact V.1.smul_mem _ hx

end relation_bound_property

open relation_bound_property in
theorem main_result_placeholder_degree_bound_main_theorems : ∀ (h : step_bound_property_degree_bound_main_theorems_2), relation_bound_property := by
  intro h A k E ℓ s u j G hk hs hus h₀ hs'
  set V : Fin (j + 1) → A.M.Sub Unit := fun i => (E.box_sum_over_finite_set ((s : A.F), 1)).step ((E.is_real_vector : ℝ) - j - (i : ℕ) * k)
  set Y := A.B.conjugate_tau ℓ ((E.box_sum_over_finite_set ((s : A.F), 1)).step ((E.is_real_vector : ℝ) - j - G * k)) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.filter_add_step ℓ).T.o
  set g : Matrix (Fin 2) (Fin 2) A.main_hypotheses_bundle_automorphic_transfer_framework_2 := !![1, s; 0, 1]
  set C : Fin (j + 1) → Matrix Unit (Fin (j + 1)) A.main_hypotheses_bundle_automorphic_transfer_framework_2 := fun i => matrix_step_filtration_foundations.submodule_finite_support_basis A.main_hypotheses_bundle_automorphic_transfer_framework_2 (j + 1) i * matrix_step_filtration_foundations.left_J_negation g (j + 1)
  have hΓ := h A E (s : A.F) j hk hs'
  have coef : ∀ i, A.B.op ℓ (C i) (A.B.conjugate_tau ℓ (E.atom_collection (j + 1))) ≤ A.B.conjugate_tau ℓ (V i) := by
    intro i
    refine (A.B.tate_data ℓ _ _).trans ((A.B.conjugate_tau ℓ).mono ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ hΓ).trans ?_))
    have hg : (!![1, -(s : A.F); 0, 1] : Matrix (Fin 2) (Fin 2) A.F) * g.map (algebraMap A.main_hypotheses_bundle_automorphic_transfer_framework_2 A.F) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (matrix_step_filtration_foundations.submodule_finite_support_basis A.main_hypotheses_bundle_automorphic_transfer_framework_2 (j + 1) i).map (algebraMap A.main_hypotheses_bundle_automorphic_transfer_framework_2 A.F) = matrix_step_filtration_foundations.submodule_finite_support_basis A.F (j + 1) i := by
      ext x c
      simp [matrix_step_filtration_foundations.submodule_finite_support_basis, apply_ite (algebraMap A.main_hypotheses_bundle_automorphic_transfer_framework_2 A.F)]
    have ht : quotient_alg_hom_cyclotomic_quotient_ring_construction (C i) * matrix_step_filtration_foundations.left_J_negation !![1, -(s : A.F); 0, 1] (j + 1) = matrix_step_filtration_foundations.submodule_finite_support_basis A.F (j + 1) i := by
      rw [quotient_alg_hom_cyclotomic_quotient_ring_construction, Matrix.map_mul, hc, matrix_step_filtration_foundations.matrix_fn_commutes_with_map, Matrix.mul_assoc, ← matrix_step_filtration_foundations.mul_anti, hg, matrix_step_filtration_foundations.matrix_fn_identity,
        Matrix.mul_one]
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ht]
    exact map_of_span_le_submodule _ i
  have homogeneous_form_eval_diophantine_approximation_main_2 : matrix_map_int_to_ring A.main_hypotheses_bundle_automorphic_transfer_framework_2 (padic_matrix_height_bounds.ev 0 (j + 1)) =
      ∑ i : Fin (j + 1), (Matrix.of fun _ _ : Unit => (-s) ^ (i : ℕ)) * C i := by
    have h1 : matrix_step_filtration_foundations.left_J_negation !![1, -s; 0, 1] (j + 1) * matrix_step_filtration_foundations.left_J_negation g (j + 1) = 1 := by
      rw [← matrix_step_filtration_foundations.mul_anti]
      have : g * !![1, -s; 0, 1] = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, matrix_step_filtration_foundations.matrix_fn_identity]
    have h0 : matrix_map_int_to_ring A.main_hypotheses_bundle_automorphic_transfer_framework_2 (padic_matrix_height_bounds.ev 0 (j + 1)) = matrix_step_filtration_foundations.row_vector_from_pair ((0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2), 1) (j + 1) := by
      simpa [matrix_map_int_to_ring] using matrix_step_filtration_foundations.pair_operation_commutes_with_ring_map (Int.castRingHom A.main_hypotheses_bundle_automorphic_transfer_framework_2) ((0 : ℤ), (1 : ℤ)) (j + 1)
    calc matrix_map_int_to_ring A.main_hypotheses_bundle_automorphic_transfer_framework_2 (padic_matrix_height_bounds.ev 0 (j + 1))
        = matrix_step_filtration_foundations.row_vector_from_pair ((0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2), 1) (j + 1) * matrix_step_filtration_foundations.left_J_negation !![1, -s; 0, 1] (j + 1) * matrix_step_filtration_foundations.left_J_negation g (j + 1) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one, h0]
      _ = matrix_step_filtration_foundations.row_vector_from_pair (-s, 1) (j + 1) * matrix_step_filtration_foundations.left_J_negation g (j + 1) := by
          rw [matrix_step_filtration_foundations.matrix_map_vec_mul]
          simp
      _ = _ := by
          rw [frobenius_pull_formula, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, const_matrix_mul_eq_smul]
  have key : (A.B.conjugate_tau ℓ (E.atom_collection (j + 1))).map (padic_matrix_height_bounds.ev 0 (j + 1)) ≤ Y := by
    rw [← A.B.op_matrix_map_eq, homogeneous_form_eval_diophantine_approximation_main_2]
    refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.conjugate_tau ℓ (E.atom_collection (j + 1))) ≤ Y)
      (fun a b ha hb => (A.B.op_add ℓ a b _).trans (sup_le ha hb)) ?_ fun i _ => ?_
    · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => u ^ G : Matrix Unit Unit A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (o := Fin (j + 1)),
        A.B.op_mul]
      exact le_sup_of_le_right (op_monotone_x A ℓ _ (op_image_le_total A ℓ _ _))
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · rw [A.B.op_mul]
      refine le_sup_of_le_left ((op_monotone_x A ℓ _ (coef i)).trans ((A.B.tate_data ℓ _ _).trans
        ((A.B.conjugate_tau ℓ).mono ((map_single_matrix_le_self A _ _).trans (step_function_structure_entropy_decomposition_determinant.anti _ ?_)))))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨b, hb⟩ : u ^ G ∣ (-s) ^ (i : ℕ) :=
        (pow_dvd_pow_of_dvd (dvd_neg.2 hus) G).trans (pow_dvd_pow _ hi)
      rw [hb, const_matrix_mul_const, Matrix.mul_assoc, A.B.op_mul, A.B.op_mul]
      refine le_sup_of_le_right (op_monotone_x A ℓ _ ?_)
      rw [← A.B.op_mul]
      exact op_image_le_total A ℓ _ _
  have e0 : (E.box_sum_over_finite_set (0, 1)).step ((E.is_real_vector : ℝ) - j) = (E.atom_collection (j + 1)).map (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.ev 0 (j + 1))) := by
    rw [matrix_submodule_construction.step_as_level_map E.tomatrix_step_function_data_structure h₀ j]
    congr 1
    simpa [matrix_map_int_to_ring] using (matrix_step_filtration_foundations.pair_operation_commutes_with_ring_map (Int.castRingHom A.F) ((0 : ℤ), (1 : ℤ)) (j + 1)).symm
  calc (A.filter_add_step ℓ).T.rel (A.B.conjugate_tau ℓ ((E.box_sum_over_finite_set (0, 1)).step ((E.is_real_vector : ℝ) - j))) Y
      ≤ (A.filter_add_step ℓ).T.rel (A.B.conjugate_tau ℓ ((E.box_sum_over_finite_set (0, 1)).step ((E.is_real_vector : ℝ) - j)))
          ((A.B.conjugate_tau ℓ (E.atom_collection (j + 1))).map (padic_matrix_height_bounds.ev 0 (j + 1))) +
        (A.filter_add_step ℓ).T.rel ((A.B.conjugate_tau ℓ (E.atom_collection (j + 1))).map (padic_matrix_height_bounds.ev 0 (j + 1))) Y :=
        distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _
    _ = A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (j + 1)) (E.atom_collection (j + 1)) := by
        rw [(A.filter_add_step ℓ).T.rel_zero_of_le key, add_zero, e0]
        rfl

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
