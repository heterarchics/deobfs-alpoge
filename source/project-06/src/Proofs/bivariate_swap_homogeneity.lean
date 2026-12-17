module

public import Proofs.homogeneous_ideal_bound
import Proofs.homogeneous_poly_involution

public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition (x1_power_division)

namespace bivariate_poly_degree_swap

variable {K : Type} [Field K] {d r : ℕ}

theorem homogeneous_total_degree_le {σ : Type} {φ : MvPolynomial σ K} {n : ℕ}
    (hφ : φ.IsHomogeneous n) : φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le

theorem sum_total_degree_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (hf : ∀ j ∈ s, (f j).totalDegree ≤ n) : (∑ j ∈ s, f j).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le hf)

theorem nat_cast_total_degree_zero_bivariate_poly_degree_swap {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def solution_vector (r : ℕ) (i : Fin d) : Fin 2 → move_type r × Fin d := ![(move_type.index_one_index_type_constructors_3, i), (move_type.index_zero_index_type_constructors_3, i)]

def swap_two_variables (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := rename (Equiv.swap (0 : Fin 2) 1) h

theorem swap_preserves_nonzero {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : swap_two_variables h ≠ 0 := by
  intro e
  apply h0
  exact rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective (by rw [map_zero]; exact e)

theorem swap_preserves_homogeneous {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (swap_two_variables h).IsHomogeneous δ :=
  hh.rename_isHomogeneous

theorem swap_rename_composition (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (solution_vector r i) (swap_two_variables (h i)) = evaluate_two_var_poly K d r h i := by
  have e : (rename (solution_vector r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp
      (rename (Equiv.swap (0 : Fin 2) 1)) = aeval ![X (move_type.index_zero_index_type_constructors_3, i), X (move_type.index_one_index_type_constructors_3, i)] :=
    algHom_ext fun j => by fin_cases j <;> simp [solution_vector]
  exact DFunLike.congr_fun e (h i)

def quadratic_form_variable (r : ℕ) (i : Fin d) : MvPolynomial (move_type r × Fin d) K :=
  X (move_type.eta_index, i) * X (move_type.index_zero_index_type_constructors_3, i) + X (move_type.theta_index, i) * X (move_type.index_one_index_type_constructors_3, i)

def binomial_term_poly (r : ℕ) (i : Fin d) (G k : ℕ) : MvPolynomial (move_type r × Fin d) K :=
  X (move_type.eta_index, i) ^ k * X (move_type.theta_index, i) ^ (G - k) * (G.choose k : MvPolynomial (move_type r × Fin d) K)

def geometric_sum_poly (r : ℕ) (i : Fin d) (c : K) (G : ℕ) : MvPolynomial (move_type r × Fin d) K :=
  ∑ j ∈ Finset.range G, quadratic_form_variable r i ^ j * C c ^ (G - 1 - j)

theorem poly_f_total_degree_le_two (i : Fin d) :
    (quadratic_form_variable (K := K) r i).totalDegree ≤ 2 := by
  unfold quadratic_form_variable
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    refine (totalDegree_mul _ _).trans ?_ <;> simp

theorem binomial_term_degree_le_G_bivariate_poly_degree_swap (i : Fin d) {G k : ℕ} (hk : k ≤ G) :
    (binomial_term_poly (K := K) r i G k).totalDegree ≤ G := by
  unfold binomial_term_poly
  have h1 := totalDegree_mul (X (move_type.eta_index, i) ^ k * X (move_type.theta_index, i) ^ (G - k) :
    MvPolynomial (move_type r × Fin d) K) (G.choose k : MvPolynomial (move_type r × Fin d) K)
  have h2 := totalDegree_mul (X (move_type.eta_index, i) ^ k : MvPolynomial (move_type r × Fin d) K)
    (X (move_type.theta_index, i) ^ (G - k))
  rw [nat_cast_total_degree_zero_bivariate_poly_degree_swap] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem geometric_sum_degree_le_2G (i : Fin d) (c : K) (G : ℕ) :
    (geometric_sum_poly r i c G).totalDegree ≤ 2 * G := by
  refine sum_total_degree_le _ _ _ fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h1 := totalDegree_mul (quadratic_form_variable (K := K) r i ^ j) (C c ^ (G - 1 - j))
  have h2 := totalDegree_pow (quadratic_form_variable (K := K) r i) j
  have h3 := Nat.mul_le_mul_left j (poly_f_total_degree_le_two (K := K) (r := r) i)
  have h4 : (C c ^ (G - 1 - j) : MvPolynomial (move_type r × Fin d) K).totalDegree = 0 := by
    rw [← map_pow, totalDegree_C]
  omega

theorem bezout_decomposition_bound (h : Fin d → MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (h0 : h i ≠ 0)
    (hh : (h i).IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (move_type r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      evaluate_two_var_poly K d r h i * Q₁ + X (move_type.index_zero_index_type_constructors_3, i) ^ G * Q₂ =
        X (move_type.index_zero_index_type_constructors_3, i) ^ δ * quadratic_form_variable r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 1 ^ k * X 0 ^ (G - k)) = swap_two_variables (h i) * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 1 ^ k * X 0 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) k).mul (isHomogeneous_X_pow (R := K) (0 : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := x1_power_division (swap_preserves_nonzero h0) (swap_preserves_homogeneous hh) hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), binomial_term_poly r i G k * rename (solution_vector r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), binomial_term_poly r i G k * rename (solution_vector r i) (q₂ k), ?_, ?_, ?_⟩
  · refine sum_total_degree_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (binomial_term_degree_le_G_bivariate_poly_degree_swap i hk')
      ((totalDegree_rename_le _ _).trans (homogeneous_total_degree_le (h₁ k)))).trans (by omega))
  · refine sum_total_degree_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (binomial_term_degree_le_G_bivariate_poly_degree_swap i hk')
      ((totalDegree_rename_le _ _).trans (homogeneous_total_degree_le (h₂ k)))).trans (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, quadratic_form_variable, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have eval2_hom_from_base := congrArg (rename (solution_vector r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have pair_zero_eq_encode_decode_state : solution_vector r i 0 = (move_type.index_one_index_type_constructors_3, i) := rfl
    have f1 : solution_vector r i 1 = (move_type.index_zero_index_type_constructors_3, i) := rfl
    simp only [map_mul, map_add, map_pow, rename_X, swap_rename_composition, pair_zero_eq_encode_decode_state, f1] at eval2_hom_from_base
    unfold binomial_term_poly
    simp only [mul_pow]
    linear_combination (-(X (move_type.eta_index, i) ^ k * X (move_type.theta_index, i) ^ (G - k) *
      (G.choose k : MvPolynomial (move_type r × Fin d) K))) * eval2_hom_from_base

end bivariate_poly_degree_swap

open bivariate_poly_degree_swap in
theorem main_result_weighted_homogeneous_ideal_bound_3 : bivariate_poly_degree_swap := by
  intro K _ d r h δ G c i h0 hh _
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := bezout_decomposition_bound (r := r) h (δ i) G i h0 hh
  refine ⟨Q₁, Q₂, -(X (move_type.index_zero_index_type_constructors_3, i) ^ δ i * geometric_sum_poly r i c G), hQ₁, hQ₂, ?_, ?_⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (move_type.index_zero_index_type_constructors_3, i) ^ δ i : MvPolynomial (move_type r × Fin d) K)
      (geometric_sum_poly r i c G)
    have := geometric_sum_degree_le_2G (r := r) i c G
    simp only [totalDegree_X_pow] at *
    omega
  · have hg : geometric_sum_poly r i c G * (quadratic_form_variable r i - C c) = quadratic_form_variable r i ^ G - C c ^ G :=
      geom_sum₂_mul _ _ _
    have hb : quadratic_relation_polynomial_weighted_homogeneous_ideal_bound K d r c i = quadratic_form_variable r i - C c := rfl
    rw [hb]
    linear_combination (-1 : MvPolynomial (move_type r × Fin d) K) * hsum + X (move_type.index_zero_index_type_constructors_3, i) ^ δ i * hg

end bounded_height_framework.height_bound_framework.polynomial_data_structure
