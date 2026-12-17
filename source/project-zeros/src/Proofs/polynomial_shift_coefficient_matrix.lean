module

public import Proofs.node_separation_polynomial
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.indicator_matrix_lattice_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

def diagonal_low_cutoff (m : ℕ) : Matrix (Fin (2 * F.pair_relation_def) × Fin k) (Fin (2 * F.pair_relation_def) × Fin k) ℤ :=
  Matrix.diagonal fun p => if (p.1 : ℕ) < m then 1 else 0

def diagonal_high_cutoff (m : ℕ) : Matrix (Fin (2 * F.pair_relation_def) × Fin k) (Fin (2 * F.pair_relation_def) × Fin k) ℤ :=
  Matrix.diagonal fun p => if m ≤ (p.1 : ℕ) then 1 else 0

def polynomial_coefficient_matrix_indicator_matrix_lattice_bounds (b m : ℕ) : Matrix (Fin b × Fin k) (Fin (2 * F.pair_relation_def) × Fin k) ℤ :=
  Matrix.of fun alg_hom_rename term_kyxtyl => if alg_hom_rename.2 = term_kyxtyl.2 ∧ m ≤ (term_kyxtyl.1 : ℕ) then
    (((F.node_polynomial_product_step_function_and_node_energy alg_hom_rename.2).comp (Polynomial.X + Polynomial.C (F.node alg_hom_rename.2))) ^ (2 * F.pair_relation_def - m) *
      (Polynomial.X : ℤ[X]) ^ ((term_kyxtyl.1 : ℕ) - m)).coeff alg_hom_rename.1 else 0

def linear_map_aeval_div_lcoeff (Q : ℤ[X]) (a : ℤ) (j : ℕ) : ℤ[X] →ₗ[ℤ] ℤ :=
  (Polynomial.lcoeff ℤ j) ∘ₗ (Polynomial.aeval (Polynomial.X + Polynomial.C a : ℤ[X])).toLinearMap ∘ₗ
    Polynomial.divByMonicHom Q

theorem mod_by_shift_composition_coefficient (Q : ℤ[X]) (a : ℤ) (j : ℕ) (p : ℤ[X]) :
    linear_map_aeval_div_lcoeff Q a j p = ((p /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j := by
  simp only [linear_map_aeval_div_lcoeff, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.divByMonicHom_apply,
    Polynomial.lcoeff_apply, Polynomial.comp_eq_aeval]

theorem mod_by_comp_shift_sum_expansion (Q : ℤ[X]) (a : ℤ) (j : ℕ) {N : ℕ} (P : ℤ[X]) (hP : P.natDegree < N) :
    ∑ n : Fin N, (((Polynomial.X : ℤ[X]) ^ (n : ℕ) /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j *
      P.coeff n = ((P /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j := by
  rw [← mod_by_shift_composition_coefficient]
  conv_rhs => rw [P.as_sum_range' N hP]
  rw [map_sum, Fin.sum_univ_eq_sum_range (fun n => ((((Polynomial.X : ℤ[X]) ^ n /ₘ Q).comp
    (Polynomial.X + Polynomial.C a)).coeff j * P.coeff n))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Polynomial.smul_X_eq_monomial, LinearMap.map_smul, mod_by_shift_composition_coefficient, smul_eq_mul, mul_comm]

theorem node_separation_polynomial_is_monic_indicator_matrix_lattice_bounds : F.node_separation_polynomial.Monic :=
  Polynomial.monic_prod_of_monic _ _ fun w _ => Polynomial.monic_X_sub_C _

theorem F_factors_as_linear_times_quotient (v : Fin k) : F.node_separation_polynomial = (Polynomial.X - Polynomial.C (F.node v)) * F.node_polynomial_product_step_function_and_node_energy v := by
  rw [labeled_edge_structure.node_separation_polynomial, labeled_edge_structure.node_polynomial_product_step_function_and_node_energy]
  exact (Finset.mul_prod_erase _ (fun w => Polynomial.X - Polynomial.C (F.node w)) (Finset.mem_univ v)).symm

theorem degree_bound_linear_power_times_quotient (j' : Fin (2 * F.pair_relation_def)) (v' : Fin k) :
    ((Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ) * F.node_polynomial_product_step_function_and_node_energy v' ^ (2 * F.pair_relation_def)).natDegree <
      k * (2 * F.pair_relation_def) := by
  have hPi : (F.node_polynomial_product_step_function_and_node_energy v').natDegree ≤ k - 1 := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun x _ => Polynomial.natDegree_X_sub_C (F.node x)]
    simp [Finset.card_erase_of_mem]
  have h1 : ((Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ)).natDegree ≤ (j' : ℕ) :=
    Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_X_sub_C, mul_one])
  have h2 : (F.node_polynomial_product_step_function_and_node_energy v' ^ (2 * F.pair_relation_def)).natDegree ≤ 2 * F.pair_relation_def * (k - 1) :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hPi)
  have from_membership : 1 ≤ k := by have := F.two_le; omega
  have e0 : ∀ r K : ℕ, 1 ≤ K → r * (K - 1) + r = K * r := by
    intro r K hK
    obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le hK
    rw [Nat.add_sub_cancel_left]
    ring
  have e : 2 * F.pair_relation_def * (k - 1) + 2 * F.pair_relation_def = k * (2 * F.pair_relation_def) := e0 _ _ from_membership
  have hj : (j' : ℕ) < 2 * F.pair_relation_def := j'.2
  calc _ ≤ (j' : ℕ) + 2 * F.pair_relation_def * (k - 1) := Polynomial.natDegree_mul_le.trans (add_le_add h1 h2)
    _ < k * (2 * F.pair_relation_def) := by rw [← e, add_comm (2 * F.pair_relation_def * (k - 1))]; exact Nat.add_lt_add_right hj _

theorem product_identity_for_F {b m : ℕ} (h : m + b ≤ 2 * F.pair_relation_def) :
    iterative_intersection_lifted_coefficients.eval_shift_matrix F b m * F.interpolation_matrix * diagonal_high_cutoff F m = polynomial_coefficient_matrix_indicator_matrix_lattice_bounds F b m := by
  ext ⟨j, v⟩ ⟨j', v'⟩
  rw [diagonal_high_cutoff, Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [iterative_intersection_lifted_coefficients.eval_shift_matrix, labeled_edge_structure.interpolation_matrix, polynomial_coefficient_matrix_indicator_matrix_lattice_bounds, Matrix.of_apply]
  rw [mod_by_comp_shift_sum_expansion _ _ _ _ (degree_bound_linear_power_times_quotient F j' v')]
  by_cases hj : m ≤ (j' : ℕ)
  · simp only [hj, if_true, mul_one, and_true]
    have hm : m ≤ 2 * F.pair_relation_def := by omega
    have hP : (Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ) * F.node_polynomial_product_step_function_and_node_energy v' ^ (2 * F.pair_relation_def) =
        F.node_separation_polynomial ^ m * ((Polynomial.X - Polynomial.C (F.node v')) ^ ((j' : ℕ) - m) *
          F.node_polynomial_product_step_function_and_node_energy v' ^ (2 * F.pair_relation_def - m)) := by
      rw [F_factors_as_linear_times_quotient F v', mul_pow, ← pow_mul_pow_sub (Polynomial.X - Polynomial.C (F.node v')) hj,
        ← pow_mul_pow_sub (F.node_polynomial_product_step_function_and_node_energy v') hm]
      ring
    rw [hP, Polynomial.mul_divByMonic_cancel_left _ ((node_separation_polynomial_is_monic_indicator_matrix_lattice_bounds F).pow m), Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    by_cases boolean_component_weight : v = v'
    · subst boolean_component_weight
      rw [if_pos rfl, add_sub_cancel_right, mul_comm]
    · rw [if_neg boolean_component_weight]
      have hdvd : (Polynomial.X : ℤ[X]) ∣ (F.node_polynomial_product_step_function_and_node_energy v').comp (Polynomial.X + Polynomial.C (F.node v)) := by
        have hX : (Polynomial.X - Polynomial.C (F.node v)).comp (Polynomial.X + Polynomial.C (F.node v)) =
            (Polynomial.X : ℤ[X]) := by simp
        rw [labeled_edge_structure.node_polynomial_product_step_function_and_node_energy, Polynomial.prod_comp]
        have hd : (Polynomial.X - Polynomial.C (F.node v)).comp (Polynomial.X + Polynomial.C (F.node v)) ∣
            ∏ w ∈ Finset.univ.erase v',
              (Polynomial.X - Polynomial.C (F.node w)).comp (Polynomial.X + Polynomial.C (F.node v)) :=
          Finset.dvd_prod_of_mem
            (fun w => (Polynomial.X - Polynomial.C (F.node w)).comp (Polynomial.X + Polynomial.C (F.node v)))
            (Finset.mem_erase.2 ⟨boolean_component_weight, Finset.mem_univ v⟩)
        rwa [hX] at hd
      obtain ⟨q, hq⟩ := hdvd
      have h_j_eq_comp : (j : ℕ) < 2 * F.pair_relation_def - m := by have := j.2; omega
      rw [hq, mul_pow, show ∀ A B : ℤ[X], A * (Polynomial.X ^ (2 * F.pair_relation_def - m) * B) =
          Polynomial.X ^ (2 * F.pair_relation_def - m) * (A * B) from fun A B => by ring,
        Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  · simp [hj]

end spectral_character_approximation.arithmetic_geometry_heights.indicator_matrix_lattice_bounds
