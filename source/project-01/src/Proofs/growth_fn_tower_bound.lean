module
public import Proofs.auxiliary_vanishing_height
public import Proofs.determinant_cofactor_lift
public import Proofs.mv_polynomial_l1_norm
public import Proofs.linear_independence_rank

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain.single_point_extension
open Fintype (card)

namespace growth_function_dominance

theorem grow_function_dominates_power {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  calc b ≤ (a + b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega))

theorem iterate_G_ge_b {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (grow_function_dominates_power hG _)

theorem double_g_leq_tower_growth_bound (a g : ℕ) : g * (g + g) ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g := by
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2)
  calc g * (g + g) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul (by omega) (by nlinarith)
    _ = (g + 2) ^ 3 := by ring
    _ ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3

theorem double_g_leq_Gprime {a : ℕ} {G G' : ℕ → ℕ} (h : matrix_reduction_relation a G G') (g : ℕ) : g * (g + g) ≤ G' g := by
  have h_sub_ne_zero : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact h.1.1 (iterate_G_ge_b h.1 8 g)
  exact (double_g_leq_tower_growth_bound a g).trans ((h.1.2 g).trans (h_sub_ne_zero.trans (h.2 g)))

end growth_function_dominance

open growth_function_dominance in
theorem prop_def_3_holds : submatrix_determinant_properties := by
  intro a G G' hS g κ π μ ι _ _ p A hι hA h_solution_exists
  classical
  set M : μ → ι → κ := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, det_bound_divisibility, h_deformation⟩ := size_bound_class.cramer_rule_determinant.independent_rows_have_nonsingular_submatrix M
  have he := nonzero_det_implies_injective M det_bound_divisibility
  obtain ⟨l₀, hl₀⟩ := dependent_rows_exist_outside_range M det_bound_divisibility h_solution_exists
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    extend_with_single_single_point_extension e l₀ (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* κ := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] κ).toRingHom
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = extend_with_single_single_point_extension e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [extend_with_single_ring_hom]
    congr 1
    · funext k
      simp only [Function.comp_apply, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs <;> rfl
    · rw [map_neg, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
      rfl
  have hr : r ≤ g := by simpa using (Fintype.card_le_of_injective e he).trans hι
  have hsize : r * (g + r) ≤ G' g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (double_g_leq_Gprime hS g)
  have bounded_height_matrix : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, bounded_height_number_field_conditions g (N i j)) →
      bounded_height_number_field_conditions (G' g) N.det := fun N hN =>
    polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding (by simpa using hsize) (polynomial_l1_norm_height.height_matrix_det_bound N hN)
  refine ⟨Q, fun l => ?_, ⟨l₀, ?_⟩, fun m => ?_⟩
  · by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have kernel_nonzero : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, extend_with_single_single_point_extension, Pi.add_apply, he.extend_apply, Pi.single_apply, kernel_nonzero, ↓reduceIte, add_zero]
      refine bounded_height_matrix _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, extend_with_single_single_point_extension, Pi.add_apply, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩),
        Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact polynomial_l1_norm_height.degree_neg_height_degree_bounds_2 (bounded_height_matrix _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact polynomial_l1_norm_height.coeff_bound_zero_coefficient_bound_shift _
  · change φ (Q l₀) ≠ 0
    rw [heval]
    simp only [extend_with_single_single_point_extension, Pi.add_apply, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, ne_eq, neg_eq_zero]
    exact det_bound_divisibility
  · have h := determinant_cofactor_orthogonality M he l₀ h_deformation m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
