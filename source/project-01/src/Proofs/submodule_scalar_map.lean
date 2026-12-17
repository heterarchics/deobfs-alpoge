import Proofs.local_height_descent_bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

private theorem const_matrix_mul_eq_smul {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R) (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => c) * t = c • t := by
  ext x i
  simp [Matrix.mul_apply]

private theorem const_matrix_mul_const {R : Type} [CommRing R] (c d : R) :
    (Matrix.of fun _ _ : Unit => c * d) = (Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => d := by
  ext x y
  simp [Matrix.mul_apply]

private theorem binomial_expansion_of_power {R : Type} [CommRing R] (u w : R) (e : ℕ) :
    matrix_step_filtration_foundations.pair_to_monomial_matrix (u, w) e = ∑ i : Fin e, (u ^ (i : ℕ) * w ^ (e - 1 - i)) • matrix_step_filtration_foundations.coeff_in_W_of_sum_mem R e i := by
  ext x c
  simp [matrix_step_filtration_foundations.pair_to_monomial_matrix, matrix_step_filtration_foundations.coeff_in_W_of_sum_mem, Matrix.sum_apply, Fin.val_inj]

private theorem map_of_span_le_submodule {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit) (i : Fin e) :
    (matrix_step_filtration_foundations.singletons_iInf V).map (matrix_step_filtration_foundations.coeff_in_W_of_sum_mem K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (matrix_step_filtration_foundations.pi_sub_mem_iff V x).1 hx i
  convert hx' using 1
  funext k
  simp [mulVec_apply_x, matrix_step_filtration_foundations.coeff_in_W_of_sum_mem, Fin.val_inj]

variable (A : masking_structure) (ℓ : Nat.Primes)

private theorem op_monotone_x {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.computable_with_exp_bound) {S S' : (A.prime_subgroup ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem op_image_le_total {ι : Type} [Fintype ι] (t : Matrix Unit ι A.computable_with_exp_bound) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.d_minus ℓ S) ≤ (A.prime_subgroup ℓ).T.o := by
  refine (A.B.tate_data ℓ t S).trans ?_
  rw [← (A.prime_subgroup ℓ).colon_top_eq_top, ← A.B.uniform_avg_eq_2]
  exact (A.B.d_minus ℓ).mono le_top

private theorem map_single_matrix_le_self (c : A.computable_with_exp_bound) (V : A.M.Sub Unit) : V.map (quotient_alg_hom_cyclotomic_quotient_ring_construction (Matrix.of fun _ _ : Unit => c)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : H_det_one A.M.W (quotient_alg_hom_cyclotomic_quotient_ring_construction (Matrix.of fun _ _ : Unit => c)) x = (c : A.F) • x := by
    funext k
    simp [mulVec_apply_x]
  rw [e]
  exact V.1.smul_mem _ hx

private theorem op_preimage_scalar_le_self (c : A.computable_with_exp_bound) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.d_minus ℓ V) ≤ A.B.d_minus ℓ V :=
  (A.B.tate_data ℓ _ _).trans ((A.B.d_minus ℓ).mono (map_single_matrix_le_self A _ _))

private theorem op_scalar_coprime_eq_id {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.computable_with_exp_bound)) (A.B.d_minus ℓ V) = A.B.d_minus ℓ V := by
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by simp [Int.natCast_eq_zero.1 h])
  have hc : (Matrix.of fun _ _ : Unit => (m : A.computable_with_exp_bound)) = matrix_map_int_to_ring A.computable_with_exp_bound ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext x y
    simp only [matrix_map_int_to_ring, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply]
    push_cast
    rfl
  have ratio_le_sum_cross : padicValInt ℓ (m : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    exact padicValNat.eq_zero_of_not_dvd hm
  rw [hc, A.B.op_matrix_map_eq, A.B.cross_rel ℓ _ (A.B.approx_dual_basis ℓ V).1.1 _ hm0, ratio_le_sum_cross, Nat.cast_zero,
    ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (A.B.approx_dual_basis ℓ V).1.1]

private theorem op_scalar_equiv_mod (c d : A.computable_with_exp_bound) {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (h : (m : A.computable_with_exp_bound) * c = d)
    (V : A.M.Sub Unit) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.d_minus ℓ V) =
      A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.d_minus ℓ V) :=
  calc A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.d_minus ℓ V)
      = A.B.op ℓ (Matrix.of fun _ _ : Unit => c)
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.computable_with_exp_bound)) (A.B.d_minus ℓ V)) := by rw [op_scalar_coprime_eq_id A ℓ hm V]
    _ = A.B.op ℓ ((Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => (m : A.computable_with_exp_bound)) (A.B.d_minus ℓ V) :=
        (A.B.op_mul ℓ _ _ _).symm
    _ = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.d_minus ℓ V) := by rw [← const_matrix_mul_const, mul_comm, h]

theorem operator_lattice_bound_main : operator_lattice_bound := by
  intro A k R H N z C ℓ s a Q e v hdvd
  obtain ⟨m, hm, b, hb⟩ := hdvd
  set u : A.computable_with_exp_bound := s - N v * Q with hu
  set Z : ℕ → A.M.Sub Unit := fun i => (z v).step ((R : ℝ) - i) with morphism_evaluation_at_points
  set g : Matrix (Fin 2) (Fin 2) A.computable_with_exp_bound := !![1, (N v : A.computable_with_exp_bound); 0, 1] with hg
  set main_construction_polynomial_degree_height_tower : Fin e → Matrix Unit (Fin e) A.computable_with_exp_bound := fun i => matrix_step_filtration_foundations.coeff_in_W_of_sum_mem A.computable_with_exp_bound e i * matrix_step_filtration_foundations.left_J_negation g e with hCf
  have hG : C.E.atom_collection e ≤ (matrix_step_filtration_foundations.singletons_iInf fun j : Fin e => Z j).map (matrix_step_filtration_foundations.left_J_negation (matrix_map_int_to_ring A.F (shear_update_and_product_bounds.pair_index_to_nat (N v))) e) := by
    have h0 : C.E.atom_collection e ≤ (matrix_step_filtration_foundations.singletons_iInf fun j : Fin e => (C.E.z v).step (C.E.R v - j)).map (matrix_step_filtration_foundations.left_J_negation (C.E.g v) e) :=
      iInf_le (fun w => (matrix_step_filtration_foundations.singletons_iInf fun j : Fin e => (C.E.z w).step (C.E.R w - j)).map (matrix_step_filtration_foundations.left_J_negation (C.E.g w) e)) v
    rwa [C.E.cast v, C.degree_shifted_map v, C.approximation_step_frobenius_approximation_convergence v, C.range v] at h0
  have coef : ∀ i, A.B.op ℓ (main_construction_polynomial_degree_height_tower i) (A.B.d_minus ℓ (C.E.atom_collection e)) ≤ A.B.d_minus ℓ (Z i) := by
    intro i
    refine (A.B.tate_data ℓ _ _).trans ((A.B.d_minus ℓ).mono ((matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ hG).trans ?_))
    have hgn : matrix_map_int_to_ring A.F (shear_update_and_product_bounds.pair_index_to_nat (N v)) * g.map (algebraMap A.computable_with_exp_bound A.F) = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [g, matrix_map_int_to_ring, shear_update_and_product_bounds.pair_index_to_nat, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (matrix_step_filtration_foundations.coeff_in_W_of_sum_mem A.computable_with_exp_bound e i).map (algebraMap A.computable_with_exp_bound A.F) = matrix_step_filtration_foundations.coeff_in_W_of_sum_mem A.F e i := by
      ext x c
      simp [matrix_step_filtration_foundations.coeff_in_W_of_sum_mem, apply_ite (algebraMap A.computable_with_exp_bound A.F)]
    have ht : quotient_alg_hom_cyclotomic_quotient_ring_construction (main_construction_polynomial_degree_height_tower i) * matrix_step_filtration_foundations.left_J_negation (matrix_map_int_to_ring A.F (shear_update_and_product_bounds.pair_index_to_nat (N v))) e = matrix_step_filtration_foundations.coeff_in_W_of_sum_mem A.F e i := by
      rw [quotient_alg_hom_cyclotomic_quotient_ring_construction, Matrix.map_mul, hc, matrix_step_filtration_foundations.charpoly_map_commute, Matrix.mul_assoc, ← matrix_step_filtration_foundations.charpoly_mul_reversal, hgn, matrix_step_filtration_foundations.charpoly_one_x,
        Matrix.mul_one]
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ht]
    exact map_of_span_le_submodule _ i
  have aeval_homogeneous_scaling_independence_valuation : matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) e =
      ∑ i : Fin e, (Matrix.of fun _ _ : Unit => u ^ (i : ℕ) * (Q : A.computable_with_exp_bound) ^ (e - 1 - i)) * main_construction_polynomial_degree_height_tower i := by
    have h1 : matrix_step_filtration_foundations.left_J_negation !![1, -(N v : A.computable_with_exp_bound); 0, 1] e * matrix_step_filtration_foundations.left_J_negation g e = 1 := by
      rw [← matrix_step_filtration_foundations.charpoly_mul_reversal]
      have : g * !![1, -(N v : A.computable_with_exp_bound); 0, 1] = 1 := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, matrix_step_filtration_foundations.charpoly_one_x]
    calc matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) e
        = matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) e * matrix_step_filtration_foundations.left_J_negation !![1, -(N v : A.computable_with_exp_bound); 0, 1] e * matrix_step_filtration_foundations.left_J_negation g e := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = matrix_step_filtration_foundations.pair_to_monomial_matrix (u, (Q : A.computable_with_exp_bound)) e * matrix_step_filtration_foundations.left_J_negation g e := by
          rw [matrix_step_filtration_foundations.matrix_map_vec_mul]
          congr 3 <;> simp [hu, sub_eq_add_neg]
      _ = _ := by
          rw [binomial_expansion_of_power, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, const_matrix_mul_eq_smul]
  have hm' : ∀ i : ℕ, ¬ (ℓ : ℕ) ∣ m ^ i := fun i h => hm (ℓ.2.dvd_of_dvd_pow h)
  have homogeneous_component_mul_of_homogeneous : ∀ i : ℕ, ((m ^ i : ℕ) : A.computable_with_exp_bound) * (u ^ i * (Q : A.computable_with_exp_bound) ^ (e - 1 - i)) = a ^ i * (b ^ i * (Q : A.computable_with_exp_bound) ^ (e - 1 - i)) := by
    intro i
    rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, hb, mul_pow, mul_assoc]
  rw [aeval_homogeneous_scaling_independence_valuation]
  refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.d_minus ℓ (C.E.atom_collection e)) ≤ _)
    (fun t t' ht ht' => (A.B.op_add ℓ t t' _).trans (sup_le ht ht')) ?_ fun i _ => ?_
  · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => a ^ (2 * R) : Matrix Unit Unit A.computable_with_exp_bound)) (o := Fin e),
      A.B.op_mul]
    exact le_sup_of_le_right (op_monotone_x A ℓ _ (op_image_le_total A ℓ _ _))
  rw [A.B.op_mul]
  refine (op_monotone_x A ℓ _ (coef i)).trans ?_
  rw [op_scalar_equiv_mod A ℓ _ _ (hm' i) (homogeneous_component_mul_of_homogeneous i)]
  rcases lt_or_ge (i : ℕ) (2 * R) with hi | hi
  · rw [const_matrix_mul_const, A.B.op_mul]
    refine le_sup_of_le_left ((op_monotone_x A ℓ _ (op_preimage_scalar_le_self A ℓ _ _)).trans ?_)
    exact Finset.le_sup (f := fun j => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ j) (A.B.d_minus ℓ (Z j)))
      (Finset.mem_range.2 hi)
  · obtain ⟨c, hc⟩ : a ^ (2 * R) ∣ a ^ (i : ℕ) * (b ^ (i : ℕ) * (Q : A.computable_with_exp_bound) ^ (e - 1 - i)) :=
      (pow_dvd_pow a hi).mul_right _
    rw [hc, const_matrix_mul_const, A.B.op_mul]
    exact le_sup_of_le_right (op_monotone_x A ℓ _ (op_image_le_total A ℓ _ _))

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
