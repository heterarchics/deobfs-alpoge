import Proofs.root_height_bound_aux
import Proofs.cramer_rule_linear_system

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results
open bounded_height_framework MvPolynomial bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.step_finite_decomposition
open Fintype (card)

namespace growth_function_dominance

theorem nonstrict_growth {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  calc b ≤ (a + b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (Nat.one_le_pow _ _ (by omega))

theorem iterate_nonnegative {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (nonstrict_growth hG _)

theorem double_g_bounded_by (a g : ℕ) : g * (g + g) ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g := by
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2)
  calc g * (g + g) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul (by omega) (by nlinarith)
    _ = (g + 2) ^ 3 := by ring
    _ ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3

theorem double_g_leq_Gprime {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') (g : ℕ) : g * (g + g) ≤ G' g := by
  have h_sub_ne_zero : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact h.1.1 (iterate_nonnegative h.1 8 g)
  exact (double_g_bounded_by a g).trans ((h.1.2 g).trans (h_sub_ne_zero.trans (h.2 g)))

end growth_function_dominance

open growth_function_dominance in
theorem auxiliary_polynomial_vanishing_hilbert_nullstellensatz : submatrix_determinant_properties := by
  intro a G G' hS g κ π μ ι _ _ p A hι hA h_solution_exists
  classical
  set M : μ → ι → κ := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, det_bound_divisibility, h_deformation⟩ := height_bound_framework_3.derivation_height_bounds.size_parameter_class.cramer_rule_determinant.matrix_rank_factorization M
  have he := height_bound_framework_3.recursive_height_bound_chain.single_point_extension.nonzero_det_implies_injective M det_bound_divisibility
  obtain ⟨l₀, hl₀⟩ := height_bound_framework_3.recursive_height_bound_chain.single_point_extension.annihilator_implies_extra_index M det_bound_divisibility h_solution_exists
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    height_bound_framework_3.recursive_height_bound_chain.single_point_extension.extend_with_single_linear_algebra_extension e l₀
        (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* κ := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] κ).toRingHom
  have is_unit_preserved_under_ring_map : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = height_bound_framework_3.recursive_height_bound_chain.single_point_extension.extend_with_single_linear_algebra_extension e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [height_bound_framework_3.recursive_height_bound_chain.single_point_extension.extend_with_single_ring_hom]
    congr 1
    · funext k
      simp only [Function.comp_apply, is_unit_preserved_under_ring_map]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, P,
          Matrix.of_apply]
      split_ifs <;> rfl
    · rw [map_neg, is_unit_preserved_under_ring_map]
      rfl
  have hr : r ≤ g := by simpa using (Fintype.card_le_of_injective e he).trans hι
  have hsize : r * (g + r) ≤ G' g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (double_g_leq_Gprime hS g)
  have bounded_height_matrix : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, main_estimates_and_descent g (N i j)) →
      main_estimates_and_descent (G' g) N.det := fun N hN =>
    height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2
        (by simpa using hsize) (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.gheight_matrix_det N hN)
  refine ⟨Q, fun l => ?_, ⟨l₀, ?_⟩, fun m => ?_⟩
  · by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have kernel_nonzero : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, height_bound_framework_3.recursive_height_bound_chain.single_point_extension.extend_with_single_linear_algebra_extension, Pi.add_apply, he.extend_apply,
          Pi.single_apply, kernel_nonzero, ↓reduceIte,
          add_zero]
      refine bounded_height_matrix _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, height_bound_framework_3.recursive_height_bound_chain.single_point_extension.extend_with_single_linear_algebra_extension, Pi.add_apply,
        Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩), Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.neg_preserves_height_bound (bounded_height_matrix _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x _
  · change φ (Q l₀) ≠ 0
    rw [heval]
    simp only [height_bound_framework_3.recursive_height_bound_chain.single_point_extension.extend_with_single_linear_algebra_extension, Pi.add_apply, Function.extend_apply'
        _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, ne_eq, neg_eq_zero]
    exact det_bound_divisibility
  · have h := height_bound_framework_3.recursive_height_bound_chain.single_point_extension.cramer_rule_orthogonality M he l₀ h_deformation m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results
