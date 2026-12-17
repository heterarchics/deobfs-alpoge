module

public import Proofs.truncated_matrix_construction

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

namespace power_series_interpolation

def inverse_power_series (t : ℚ) (i : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (t⁻¹ ^ i) * PowerSeries.rescale (-t⁻¹) (PowerSeries.mk 1 ^ i)

theorem inverse_power_series_mul {t : ℚ} (ht : t ≠ 0) (i : ℕ) :
    (PowerSeries.C t + PowerSeries.X) ^ i * inverse_power_series t i = 1 := by
  have h1 : PowerSeries.C t + PowerSeries.X =
      PowerSeries.C t * PowerSeries.rescale (-t⁻¹) (1 - PowerSeries.X) := by
    rw [map_sub, map_one, PowerSeries.rescale_X, mul_sub, mul_one, ← mul_assoc, ← map_mul,
      mul_neg, mul_inv_cancel₀ ht, map_neg, map_one]
    ring
  rw [h1, inverse_power_series, _root_.mul_pow, ← map_pow, ← map_pow]
  calc _ = PowerSeries.C (t ^ i * t⁻¹ ^ i) *
        PowerSeries.rescale (-t⁻¹) ((1 - PowerSeries.X) ^ i * PowerSeries.mk 1 ^ i) := by
        rw [map_mul, map_mul]; ring
    _ = 1 := by
        rw [← _root_.mul_pow, ← _root_.mul_pow, mul_inv_cancel₀ ht, mul_comm (1 - PowerSeries.X),
          PowerSeries.mk_one_mul_one_sub_eq_one]
        simp

theorem inverse_power_series_coeff (t : ℚ) {i : ℕ} (hi : 1 ≤ i) (o : ℕ) :
    PowerSeries.coeff o (inverse_power_series t i) =
      (-1) ^ o * ((i + o - 1).choose o : ℚ) * t ^ (-((i + o : ℕ) : ℤ)) := by
  obtain ⟨d, rfl⟩ : ∃ d, i = d + 1 := ⟨i - 1, by omega⟩
  rw [inverse_power_series, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk,
    show d + 1 + o - 1 = d + o by omega, Nat.choose_symm_add, _root_.zpow_neg, _root_.zpow_natCast, ← _root_.inv_pow,
    pow_add, _root_.neg_pow]
  ring

def interp_poly_from_vec {e : ℕ} (f : Fin e → ℚ) : ℚ[X] := ∑ i : Fin e, C (f i) * Polynomial.X ^ (i : ℕ)

theorem interp_poly_degree_bound_power_series_interpolation {e : ℕ} (he : 1 ≤ e) (f : Fin e → ℚ) : (interp_poly_from_vec f).natDegree < e := by
  by_cases h : interp_poly_from_vec f = 0
  · rw [h, natDegree_zero]; omega
  · exact (natDegree_lt_iff_degree_lt h).2 (degree_sum_fin_lt f)

theorem mulVec_coeff_identity (q : ℚ[X]) {e e' : ℕ} (f : Fin e → ℚ) (r : Fin e') :
    (poly_coeff_matrix_matrix_step_filtration_foundations q e e').mulVec f r = (q * interp_poly_from_vec f).coeff r := by
  simp only [Matrix.mulVec, dotProduct, poly_coeff_matrix_matrix_step_filtration_foundations, interp_poly_from_vec, Finset.mul_sum, finset_sum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem mulVec_eval_identity {x y : ℚ} (hy : y ≠ 0) {e : ℕ} (f : Fin e → ℚ) :
    (row_vector_from_pair (x, y) e).mulVec f () = y ^ (e - 1) * (interp_poly_from_vec f).eval (x / y) := by
  simp only [Matrix.mulVec, dotProduct, row_vector_from_pair, interp_poly_from_vec, eval_finset_sum, eval_mul, eval_C,
    eval_pow, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : y ^ (e - 1) = y ^ (e - 1 - i) * y ^ (i : ℕ) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hi, div_pow]
  field_simp

section Node

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

def node_product_without_v (v : Fin k) : ℚ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - C (F.node w : ℚ))

def full_node_product : ℚ[X] := ∏ w, (Polynomial.X - C (F.node w : ℚ))

theorem node_product_factorization (v : Fin k) : full_node_product F = (Polynomial.X - C (F.node v : ℚ)) * node_product_without_v F v :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm

def submodule_x (a : ℕ) (color_branch_selection : Fin (2 * F.pair_relation_def) × Fin k → ℚ) : ℚ[X] :=
  ∑ alg_hom_rename : Fin (2 * F.pair_relation_def) × Fin k, C ((a : ℚ) ^ (-((2 * F.pair_relation_def - alg_hom_rename.1 : ℕ) : ℤ)) * color_branch_selection alg_hom_rename) *
    ((Polynomial.X - C (F.node alg_hom_rename.2 : ℚ)) ^ (alg_hom_rename.1 : ℕ) * node_product_without_v F alg_hom_rename.2 ^ (2 * F.pair_relation_def))

theorem hermite_mulVec_coeff (a : ℕ) (color_branch_selection : Fin (2 * F.pair_relation_def) × Fin k → ℚ) (r : Fin (k * (2 * F.pair_relation_def))) :
    (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a).mulVec color_branch_selection r = (submodule_x F a color_branch_selection).coeff r := by
  have is_unit_preserved_under_ring_map : ∀ alg_hom_rename : Fin (2 * F.pair_relation_def) × Fin k,
      (((Polynomial.X - C (F.node alg_hom_rename.2)) ^ (alg_hom_rename.1 : ℕ) * F.node_polynomial_product_step_function_and_node_energy alg_hom_rename.2 ^ (2 * F.pair_relation_def) : ℤ[X]).map (Int.castRingHom ℚ)) =
        (Polynomial.X - C (F.node alg_hom_rename.2 : ℚ)) ^ (alg_hom_rename.1 : ℕ) * node_product_without_v F alg_hom_rename.2 ^ (2 * F.pair_relation_def) := by
    intro alg_hom_rename
    simp [labeled_edge_structure.node_polynomial_product_step_function_and_node_energy, node_product_without_v, Polynomial.map_prod]
  rw [← Matrix.mulVec_mulVec]
  have hd : (F.residual_half_max a).mulVec color_branch_selection = fun alg_hom_rename => (a : ℚ) ^ (-((2 * F.pair_relation_def - alg_hom_rename.1 : ℕ) : ℤ)) * color_branch_selection alg_hom_rename := by
    funext alg_hom_rename
    simp [labeled_edge_structure.residual_half_max, Matrix.mulVec_diagonal]
  rw [hd]
  simp only [Matrix.mulVec, dotProduct, submodule_x, finset_sum_coeff, coeff_C_mul]
  refine Finset.sum_congr rfl fun alg_hom_rename _ => ?_
  rw [← is_unit_preserved_under_ring_map alg_hom_rename, coeff_map]
  simp only [matrix_map_int_to_ring, Matrix.map_apply, labeled_edge_structure.interpolation_matrix, Matrix.of_apply, eq_intCast]
  ring

theorem interp_poly_nat_degree_bound (a : ℕ) (color_branch_selection : Fin (2 * F.pair_relation_def) × Fin k → ℚ) :
    (submodule_x F a color_branch_selection).natDegree < k * (2 * F.pair_relation_def) := by
  have hpi : ∀ v, (node_product_without_v F v).natDegree ≤ k - 1 := by
    intro v
    refine (natDegree_prod_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun w _ => natDegree_X_sub_C (F.node w : ℚ), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have hR := F.h_pair_relation_def
  have hk := F.two_le
  have hle : (submodule_x F a color_branch_selection).natDegree ≤ (2 * F.pair_relation_def - 1) + 2 * F.pair_relation_def * (k - 1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun alg_hom_rename _ => ?_
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (add_le_add ?_ ?_))
    · refine natDegree_pow_le.trans ?_
      rw [natDegree_X_sub_C, mul_one]
      omega
    · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hpi alg_hom_rename.2))
  have h2 : k * (2 * F.pair_relation_def) = 2 * F.pair_relation_def * (k - 1) + 2 * F.pair_relation_def := by
    obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [h2]
  generalize 2 * F.pair_relation_def * (k - 1) = M at hle ⊢
  omega

def shifted_node (a : ℕ) (w : Fin k) : ℚ := F.node w + (a : ℚ)⁻¹

theorem linear_factor_eq {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (m : ℕ) :
    F.linear_constraints a c m = C (a : ℚ) * (Polynomial.X - C (shifted_node F a (F.fin_cyclic_shift c m))) := by
  rw [labeled_edge_structure.linear_constraints, shifted_node, mul_sub, ← C_mul, mul_add, mul_inv_cancel₀ ha]

theorem linear_factor_eval_at_shifted_node {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (m : ℕ) (w : Fin k) :
    (F.linear_constraints a c m).eval (shifted_node F a w) = a * ((F.node w : ℚ) - F.node (F.fin_cyclic_shift c m)) := by
  rw [labeled_edge_structure.linear_constraints, shifted_node]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  rw [mul_add, mul_inv_cancel₀ ha]
  ring

theorem product_of_linear_factors_degree {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (n : ℕ) :
    (∏ m ∈ Finset.range n, F.linear_constraints a c m).natDegree = n := by
  rw [natDegree_prod _ _ (fun m _ => ?_)]
  · have h1 : ∀ m ∈ Finset.range n, (F.linear_constraints a c m).natDegree = 1 := fun m _ => by
      rw [linear_factor_eq F ha, natDegree_C_mul ha, natDegree_X_sub_C]
    rw [Finset.sum_congr rfl h1]
    simp
  · rw [linear_factor_eq F ha]
    exact mul_ne_zero (C_ne_zero.2 ha) (X_sub_C_ne_zero _)

theorem product_of_linear_factors_nonzero {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (n : ℕ) :
    (∏ m ∈ Finset.range n, F.linear_constraints a c m) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun m _ => by
    rw [linear_factor_eq F ha]
    exact mul_ne_zero (C_ne_zero.2 ha) (X_sub_C_ne_zero _)

theorem shifted_node_minus_node {a : ℕ} (ha : (a : ℚ) ≠ 0) (w v : Fin k) :
    shifted_node F a w - F.node v = (F.u a w v : ℚ) / a := by
  simp only [shifted_node, labeled_edge_structure.u]
  push_cast
  field_simp
  ring

theorem poly_eval_at_shifted_node {a : ℕ} (ha : (a : ℚ) ≠ 0) (w : Fin k) :
    (full_node_product F).eval (shifted_node F a w) = ∏ v, (F.u a w v : ℚ) / a := by
  rw [full_node_product, eval_prod]
  exact Finset.prod_congr rfl fun v _ => by rw [eval_sub, eval_X, eval_C, shifted_node_minus_node F ha]

theorem poly_eval_nonzero {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0) :
    (full_node_product F).eval (shifted_node F a w) ≠ 0 := by
  rw [poly_eval_at_shifted_node F ha]
  exact Finset.prod_ne_zero_iff.2 fun v _ => div_ne_zero (Int.cast_ne_zero.2 (hu v)) ha

def shift (s : ℚ) : ℚ[X] →+* PowerSeries ℚ :=
  Polynomial.coeToPowerSeries.ringHom.comp (taylorAlgHom s).toRingHom

theorem shift_eq_taylor_coe (s : ℚ) (p : ℚ[X]) : shift s p = ((taylor s p : ℚ[X]) : PowerSeries ℚ) := rfl

theorem shift_of_constant (s r : ℚ) : shift s (C r) = PowerSeries.C r := by
  rw [shift_eq_taylor_coe, taylor_C, Polynomial.coe_C]

theorem shift_of_linear (s r : ℚ) :
    shift s (Polynomial.X - C r) = PowerSeries.C (s - r) + PowerSeries.X := by
  rw [map_sub, shift_of_constant, shift_eq_taylor_coe, taylor_X, Polynomial.coe_add, Polynomial.coe_X,
    Polynomial.coe_C, map_sub]
  ring

theorem shift_constant_coeff_is_eval (s : ℚ) (p : ℚ[X]) :
    PowerSeries.constantCoeff (shift s p) = p.eval s := by
  rw [shift_eq_taylor_coe, Polynomial.constantCoeff_coe, taylor_coeff_zero]

def matrix_entry_formula_power_series_interpolation (a : ℕ) (w : Fin k) (o : ℕ) (color_branch_selection : Fin (2 * F.pair_relation_def) × Fin k → ℚ) : ℚ :=
  ∑ alg_hom_rename : Fin (2 * F.pair_relation_def) × Fin k, (-1 : ℚ) ^ o * ((2 * F.pair_relation_def - alg_hom_rename.1 + o - 1).choose o : ℚ) *
    (F.u a w alg_hom_rename.2 : ℚ) ^ (-((2 * F.pair_relation_def - alg_hom_rename.1 + o : ℕ) : ℤ)) * color_branch_selection alg_hom_rename

theorem mulVec_entry_eq_formula (a : ℕ) (c : Fin k) (color_branch_selection : Fin (2 * F.pair_relation_def) × Fin k → ℚ)
    (n : Fin (k * (2 * F.pair_relation_def))) : (F.matrix_row_entry a c).mulVec color_branch_selection n = matrix_entry_formula_power_series_interpolation F a (F.fin_cyclic_shift c n) (n / k) color_branch_selection := by
  simp only [Matrix.mulVec, dotProduct, labeled_edge_structure.matrix_row_entry, Matrix.of_apply, matrix_entry_formula_power_series_interpolation]

def power_series_sum_definition (a : ℕ) (w : Fin k) (color_branch_selection : Fin (2 * F.pair_relation_def) × Fin k → ℚ) : PowerSeries ℚ :=
  ∑ alg_hom_rename : Fin (2 * F.pair_relation_def) × Fin k, PowerSeries.C ((a : ℚ) ^ (-((2 * F.pair_relation_def - alg_hom_rename.1 : ℕ) : ℤ)) * color_branch_selection alg_hom_rename) *
    inverse_power_series ((F.u a w alg_hom_rename.2 : ℚ) / a) (2 * F.pair_relation_def - alg_hom_rename.1)

theorem power_series_coefficient_equals_a_pow_times_term {a : ℕ} (ha : (a : ℚ) ≠ 0) (w : Fin k) (color_branch_selection : Fin (2 * F.pair_relation_def) × Fin k → ℚ)
    (o : ℕ) : PowerSeries.coeff o (power_series_sum_definition F a w color_branch_selection) = (a : ℚ) ^ o * matrix_entry_formula_power_series_interpolation F a w o color_branch_selection := by
  rw [power_series_sum_definition, map_sum, matrix_entry_formula_power_series_interpolation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun alg_hom_rename _ => ?_
  have hi : 1 ≤ 2 * F.pair_relation_def - alg_hom_rename.1 := by omega
  have house_pow_le_pow_house : (a : ℚ) ^ (-((2 * F.pair_relation_def - alg_hom_rename.1 : ℕ) : ℤ)) * (a : ℚ) ^ (((2 * F.pair_relation_def - alg_hom_rename.1 + o : ℕ) : ℤ)) =
      (a : ℚ) ^ o := by
    rw [← _root_.zpow_add₀ ha, ← _root_.zpow_natCast]
    congr 1
    push_cast
    ring
  rw [PowerSeries.coeff_C_mul, inverse_power_series_coeff _ hi, div_eq_mul_inv, _root_.mul_zpow, _root_.inv_zpow', neg_neg, ← house_pow_le_pow_house]
  ring

theorem power_series_algebraic_lemma (c T P I : PowerSeries ℚ) {j i R : ℕ} (hR : R = j + i) (h : T ^ i * I = 1) :
    c * (T ^ j * P ^ R) = (T * P) ^ R * (c * I) := by
  subst hR
  linear_combination (-(c * (T ^ j * P ^ (j + i)))) * h

theorem action_on_supported_element {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0)
    (color_branch_selection : Fin (2 * F.pair_relation_def) × Fin k → ℚ) :
    shift (shifted_node F a w) (submodule_x F a color_branch_selection) = shift (shifted_node F a w) (full_node_product F ^ (2 * F.pair_relation_def)) * power_series_sum_definition F a w color_branch_selection := by
  rw [submodule_x, map_sum, power_series_sum_definition, Finset.mul_sum]
  refine Finset.sum_congr rfl fun alg_hom_rename _ => ?_
  have ht : (F.u a w alg_hom_rename.2 : ℚ) / a ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 (hu alg_hom_rename.2)) ha
  have key := inverse_power_series_mul ht (2 * F.pair_relation_def - alg_hom_rename.1)
  rw [node_product_factorization F alg_hom_rename.2]
  simp only [map_mul, map_pow, shift_of_linear, shift_of_constant, shifted_node_minus_node F ha]
  exact power_series_algebraic_lemma _ _ _ _ (by omega) key

end Node

end power_series_interpolation

end spectral_character_approximation.arithmetic_geometry_heights
