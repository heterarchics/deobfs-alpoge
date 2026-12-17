module
public import Proofs.height_bound_framework

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_framework
open entropy_decomposition_determinant MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

namespace schwartz_lemma_statement

variable {R : Type} [CommRing R]

theorem mv_poly_rename_evaluation (r : ℕ) (G : MvPolynomial (Fin 2) R) :
    witt_vector_coefficient_evaluation R r G = rename ![move_type.index_zero_index_type_constructors_3, move_type.index_one_index_type_constructors_3] G := by
  rw [witt_vector_coefficient_evaluation, rename_eq_aeval]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem homogeneous_total_degree_bound_homogeneous_degree_bounds_2 {q : ℕ} (r : ℕ) {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (witt_vector_coefficient_evaluation R r G).totalDegree ≤ q := by
  rw [mv_poly_rename_evaluation]
  exact (totalDegree_rename_le _ G).trans hG.totalDegree_le

theorem log_base_pow_ex_le_log_m {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have hs : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, hs]
  have hshift := Finset.sum_range_succ' (fun i => i) (r ^ 2)
  rw [add_zero] at hshift
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2), ← hshift]
  have hg := Finset.sum_range_id_mul_two (r ^ 2 + 1)
  simp only [Nat.add_sub_cancel] at hg
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by
    have : 4 ≤ r ^ 2 := by nlinarith
    nlinarith
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem homogeneity_homogeneous_degree_bounds_2_2 (r : ℕ) : (prod_X_pow_ex R r).IsHomogeneous (∑ j, ex r j) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem homogeneity_homogeneous_degree_bounds_2_3 (r : ℕ) : (witt_product_polynomial R r).IsHomogeneous (∑ j, (ex r j - 1)) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem product_two_vars_total_degree {σ : Type} (x y : σ) : (X x * X y : MvPolynomial σ R).totalDegree ≤ 2 :=
  ((isHomogeneous_X R x).mul (isHomogeneous_X R y)).totalDegree_le

end schwartz_lemma_statement

open schwartz_lemma_statement in
theorem complexity_bound_B : schwartz_lemma_statement := by
  intro R _ q r K' G s₀ n₀ M hr hG i
  have hF := homogeneous_total_degree_bound_homogeneous_degree_bounds_2 r hG
  have hS := log_base_pow_ex_le_log_m hr
  have hS' : ∑ j, (ex r j - 1) ≤ r ^ 4 :=
    (Finset.sum_le_sum fun j _ => Nat.sub_le (ex r j) 1).trans hS
  have h_r_le_r_pow4 : r + 1 ≤ r ^ 4 + 1 := by
    have : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
    omega
  have h2 : 2 ≤ r ^ 4 := le_trans hr (Nat.le_self_pow (by norm_num) r)
  fin_cases i
  ·
    have hC : (C s₀ ^ r * witt_vector_coefficient_evaluation R r G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by
        rw [← C_pow, totalDegree_C]
        omega)
    have hB : (X move_type.beta ^ r * X move_type.index_type_constructor : MvPolynomial (move_type r) R).totalDegree ≤ r + 1 :=
      ((isHomogeneous_X_pow move_type.beta r).mul (isHomogeneous_X R move_type.index_type_constructor)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    have hC : (C n₀ * witt_vector_coefficient_evaluation R r G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by
        rw [totalDegree_C]
        omega)
    have hP : (prod_X_pow_ex R r * X move_type.def_complement_element).totalDegree ≤ ∑ j, ex r j + 1 :=
      ((homogeneity_homogeneous_degree_bounds_2_2 r).mul (isHomogeneous_X R move_type.def_complement_element)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    exact (totalDegree_sub_C_le _ _).trans ((product_two_vars_total_degree _ _).trans (by omega))
  ·
    have hL : (X move_type.lead : MvPolynomial (move_type r) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R move_type.lead).totalDegree_le
    have hP : (X move_type.index_zero_index_type_constructors_3 ^ K' * witt_product_polynomial R r).totalDegree ≤ K' + ∑ j, (ex r j - 1) :=
      ((isHomogeneous_X_pow move_type.index_zero_index_type_constructors_3 K').mul (homogeneity_homogeneous_degree_bounds_2_3 r)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (product_two_vars_total_degree _ _).trans (by omega)
    · exact (product_two_vars_total_degree _ _).trans (by omega)

end bounded_height_framework.height_bound_framework
