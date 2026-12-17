module

public import Proofs.submodule_dimension_delta

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.node_separation_polynomial_mod_arithmetic

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Polynomial

theorem mod_comp_coefficient_identity (P q : ℤ[X]) (j N : ℕ) (g : ℤ[X]) (hg : g.natDegree < N) :
    ∑ n : Fin N, ((Polynomial.X ^ (n : ℕ) /ₘ P).comp q).coeff j * g.coeff n =
      ((g /ₘ P).comp q).coeff j := by
  let L : ℤ[X] →ₗ[ℤ] ℤ :=
    (lcoeff ℤ j).comp ((compRingHom q).toIntAlgHom.toLinearMap.comp (divByMonicHom P))
  have hL : ∀ p, L p = ((p /ₘ P).comp q).coeff j := fun p => rfl
  calc ∑ n : Fin N, ((Polynomial.X ^ (n : ℕ) /ₘ P).comp q).coeff j * g.coeff n
      = ∑ n ∈ Finset.range N, L (g.coeff n • Polynomial.X ^ n) := by
        rw [Fin.sum_univ_eq_sum_range (fun n => ((Polynomial.X ^ n /ₘ P).comp q).coeff j * g.coeff n)]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_smul, hL, smul_eq_mul, mul_comm]
    _ = L (∑ n ∈ Finset.range N, g.coeff n • Polynomial.X ^ n) := (map_sum L _ _).symm
    _ = L g := by
        congr 1
        conv_rhs => rw [g.as_sum_range' N hg]
        simp only [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
    _ = ((g /ₘ P).comp q).coeff j := hL g

theorem vanishing_coefficients_after_shift {a : ℤ} {s j : ℕ} {p : ℤ[X]}
    (hp : (Polynomial.X - C a) ^ s ∣ p) (hj : j < s) : (p.comp (Polynomial.X + C a)).coeff j = 0 := by
  obtain ⟨h, rfl⟩ := hp
  rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right, coeff_X_pow_mul',
    ite_eq_right (by omega)]

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

theorem polynomial_is_monic : F.node_separation_polynomial.Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (F.node w)

theorem node_linear_factor_divides_F (v : Fin k) : (Polynomial.X - C (F.node v)) ∣ F.node_separation_polynomial :=
  Finset.dvd_prod_of_mem (fun w => Polynomial.X - C (F.node w)) (Finset.mem_univ v)

theorem F_poly_degree_equals_k : F.node_separation_polynomial.natDegree = k := by
  unfold labeled_edge_structure.node_separation_polynomial
  rw [natDegree_prod_of_monic]
  · simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  · intro w _
    exact monic_X_sub_C _

theorem mod_degree_bound (m c : ℕ) :
    ((F.node_separation_polynomial ^ m * Polynomial.X ^ c) %ₘ F.node_separation_polynomial ^ (2 * F.pair_relation_def)).natDegree < k * (2 * F.pair_relation_def) := by
  have total_coeff_degree : (F.node_separation_polynomial ^ (2 * F.pair_relation_def)).natDegree = k * (2 * F.pair_relation_def) := by
    rw [natDegree_pow, F_poly_degree_equals_k]
    ring
  have hpos : 0 < k * (2 * F.pair_relation_def) :=
    Nat.mul_pos (by have := F.two_le; omega) (by have := F.h_pair_relation_def; omega)
  rw [← total_coeff_degree]
  refine natDegree_modByMonic_lt _ ((polynomial_is_monic F).pow _) fun h => ?_
  rw [h, natDegree_one] at total_coeff_degree
  omega

theorem lift_as_shifted_step (m c : ℕ) (h : m ≤ 2 * F.pair_relation_def) :
    (F.node_separation_polynomial ^ m * Polynomial.X ^ c) %ₘ F.node_separation_polynomial ^ (2 * F.pair_relation_def) =
      F.node_separation_polynomial ^ m * (Polynomial.X ^ c - F.node_separation_polynomial ^ (2 * F.pair_relation_def - m) *
        ((F.node_separation_polynomial ^ m * Polynomial.X ^ c) /ₘ F.node_separation_polynomial ^ (2 * F.pair_relation_def))) := by
  have hp : F.node_separation_polynomial ^ (2 * F.pair_relation_def) = F.node_separation_polynomial ^ m * F.node_separation_polynomial ^ (2 * F.pair_relation_def - m) := by
    rw [← pow_add]
    congr 1
    omega
  rw [Polynomial.modByMonic_eq_sub_mul_div]
  generalize (F.node_separation_polynomial ^ m * Polynomial.X ^ c) /ₘ F.node_separation_polynomial ^ (2 * F.pair_relation_def) = Q
  rw [hp]
  ring

theorem poly_mod_div_identity (m c : ℕ) (h : m ≤ 2 * F.pair_relation_def) :
    ((F.node_separation_polynomial ^ m * Polynomial.X ^ c) %ₘ F.node_separation_polynomial ^ (2 * F.pair_relation_def)) /ₘ F.node_separation_polynomial ^ m =
      Polynomial.X ^ c - F.node_separation_polynomial ^ (2 * F.pair_relation_def - m) *
        ((F.node_separation_polynomial ^ m * Polynomial.X ^ c) /ₘ F.node_separation_polynomial ^ (2 * F.pair_relation_def)) := by
  rw [lift_as_shifted_step F m c h, mul_divByMonic_cancel_left _ ((polynomial_is_monic F).pow _)]

theorem poly_mod_divisibility {m c d : ℕ} (hd : d ≤ m) :
    F.node_separation_polynomial ^ d ∣ (F.node_separation_polynomial ^ m * Polynomial.X ^ c) %ₘ F.node_separation_polynomial ^ (2 * F.pair_relation_def) := by
  rcases le_or_gt m (2 * F.pair_relation_def) with h | h
  · rw [lift_as_shifted_step F m c h]
    exact (pow_dvd_pow _ hd).mul_right _
  · rw [(modByMonic_eq_zero_iff_dvd ((polynomial_is_monic F).pow _)).2 ((pow_dvd_pow _ h.le).mul_right _)]
    exact dvd_zero _

end spectral_character_approximation.arithmetic_geometry_heights.node_separation_polynomial_mod_arithmetic

namespace spectral_character_approximation.arithmetic_geometry_heights.iterative_intersection_lifted_coefficients

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

def eval_shift_matrix (b m : ℕ) : Matrix (Fin b × Fin k) (Fin (k * (2 * F.pair_relation_def))) ℤ :=
  Matrix.of fun alg_hom_rename n => (((Polynomial.X : ℤ[X]) ^ (n : ℕ) /ₘ F.node_separation_polynomial ^ m).comp
    (Polynomial.X + Polynomial.C (F.node alg_hom_rename.2))).coeff alg_hom_rename.1

def lift (m e : ℕ) : Matrix (Fin (k * (2 * F.pair_relation_def))) (Fin e) ℤ :=
  Matrix.of fun n c => ((F.node_separation_polynomial ^ m * (Polynomial.X : ℤ[X]) ^ (c : ℕ)) %ₘ F.node_separation_polynomial ^ (2 * F.pair_relation_def)).coeff n

theorem eval_lift_product_eq_target {b m : ℕ} (h : m + b ≤ 2 * F.pair_relation_def) (e : ℕ) :
    eval_shift_matrix F b m * lift F m e = F.binomial_matrix_step_function_and_node_energy b e := by
  ext alg_hom_rename c
  rw [Matrix.mul_apply]
  simp only [eval_shift_matrix, lift, Matrix.of_apply, labeled_edge_structure.binomial_matrix_step_function_and_node_energy]
  rw [node_separation_polynomial_mod_arithmetic.mod_comp_coefficient_identity _ _ _ _ _ (node_separation_polynomial_mod_arithmetic.mod_degree_bound F m c),
    node_separation_polynomial_mod_arithmetic.poly_mod_div_identity F m c (by omega), sub_comp, coeff_sub, X_pow_comp,
    coeff_X_add_C_pow, node_separation_polynomial_mod_arithmetic.vanishing_coefficients_after_shift (s := b) ?_ alg_hom_rename.1.isLt, sub_zero, mul_comm]
  exact (pow_dvd_pow_of_dvd (node_separation_polynomial_mod_arithmetic.node_linear_factor_divides_F F alg_hom_rename.2) b).trans
    ((pow_dvd_pow _ (by omega)).mul_right _)

theorem eval_lift_product_zero {b m m' : ℕ} (h : m' + b ≤ m) (e : ℕ) :
    eval_shift_matrix F b m' * lift F m e = 0 := by
  ext alg_hom_rename c
  rw [Matrix.mul_apply]
  simp only [eval_shift_matrix, lift, Matrix.of_apply, Matrix.zero_apply]
  rw [node_separation_polynomial_mod_arithmetic.mod_comp_coefficient_identity _ _ _ _ _ (node_separation_polynomial_mod_arithmetic.mod_degree_bound F m c)]
  obtain ⟨r, hr⟩ := node_separation_polynomial_mod_arithmetic.poly_mod_divisibility F (c := c) h
  rw [hr, pow_add, mul_assoc, mul_divByMonic_cancel_left _ ((node_separation_polynomial_mod_arithmetic.polynomial_is_monic F).pow _)]
  exact node_separation_polynomial_mod_arithmetic.vanishing_coefficients_after_shift
    ((pow_dvd_pow_of_dvd (node_separation_polynomial_mod_arithmetic.node_linear_factor_divides_F F alg_hom_rename.2) b).mul_right _) alg_hom_rename.1.isLt

end spectral_character_approximation.arithmetic_geometry_heights.iterative_intersection_lifted_coefficients
