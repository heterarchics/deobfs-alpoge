module
public import Proofs.node_poly_submodule_lift
public import Proofs.truncated_coefficient_norm
public import Proofs.weighted_polynomial_height

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

namespace pullback_submodule_and_distance_bounds

namespace node_poly_taylor_expansion

theorem monic_division_composition {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic) (f : ℤ[X]) :
    f /ₘ p /ₘ q = f /ₘ (p * q) := by
  refine ((div_modByMonic_unique (f /ₘ p /ₘ q) (f %ₘ p + p * (f /ₘ p %ₘ q)) (Polynomial.Monic.mul hp hq) ⟨?_, ?_⟩).1).symm
  · have e1 := modByMonic_add_div f p
    have e2 := modByMonic_add_div (f /ₘ p) q
    linear_combination e1 + p * e2
  · have h1 : degree (f %ₘ p) < degree (p * q) :=
      (degree_modByMonic_lt f hp).trans_le (degree_le_mul_left p (Polynomial.Monic.ne_zero hq))
    have h2 : degree (p * (f /ₘ p %ₘ q)) < degree (p * q) := by
      rw [degree_mul, degree_mul]
      exact WithBot.add_lt_add_left (degree_eq_bot.not.mpr (Polynomial.Monic.ne_zero hp)) (degree_modByMonic_lt _ hq)
    exact (degree_add_le _ _).trans_lt (max_lt h1 h2)

variable {k : ℕ} (node : Fin k → ℤ)

theorem root_poly_is_monic : (node_polynomial node).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)

theorem child_poly_is_monic (v : Fin k) : (sigma_plus_vertex node v).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)

theorem F_poly_degree_equals_k : (node_polynomial node).natDegree = k := by
  unfold node_polynomial
  rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem child_poly_nat_degree_eq_k_minus_one (v : Fin k) : (sigma_plus_vertex node v).natDegree = k - 1 := by
  unfold sigma_plus_vertex
  rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

theorem polynomial_taylor_expansion_with_remainder (f : ℤ[X]) (N : ℕ) :
    ∑ j ∈ Finset.range N, slice_function node f j * node_polynomial node ^ j + node_polynomial node ^ N * (f /ₘ node_polynomial node ^ N) = f := by
  induction N with
  | zero => simp [divByMonic_one]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have e := modByMonic_add_div (f /ₘ node_polynomial node ^ N) (node_polynomial node)
    rw [monic_division_composition (Polynomial.Monic.pow (root_poly_is_monic node) N) (root_poly_is_monic node), ← pow_succ] at e
    have hd : slice_function node f N = (f /ₘ node_polynomial node ^ N) %ₘ node_polynomial node := rfl
    rw [← hd] at e
    linear_combination ih + node_polynomial node ^ N * e

theorem binary_digit_decomposition {f : ℤ[X]} (b : ℕ) (hf : f.natDegree < 2 * b * k) :
    ∑ j ∈ Finset.range (2 * b), slice_function node f j * node_polynomial node ^ j = f := by
  have hm : (node_polynomial node ^ (2 * b)).Monic := Polynomial.Monic.pow (root_poly_is_monic node) _
  have h0 : f /ₘ node_polynomial node ^ (2 * b) = 0 := by
    rw [divByMonic_eq_zero_iff hm]
    refine degree_lt_degree ?_
    rw [Polynomial.Monic.natDegree_pow (root_poly_is_monic node), F_poly_degree_equals_k]
    simpa [mul_comm, mul_assoc, mul_left_comm] using hf
  have := polynomial_taylor_expansion_with_remainder node f (2 * b)
  rwa [h0, mul_zero, add_zero] at this

theorem coeff_reconstruction_from_fin_k (f : ℤ[X]) (j : ℕ) :
    ∑ i : Fin k, (slice_function node f j).coeff i • (Polynomial.X : ℤ[X]) ^ (i : ℕ) = slice_function node f j := by
  have hd : (slice_function node f j).degree < (k : ℕ) := by
    have := degree_modByMonic_lt (f /ₘ node_polynomial node ^ j) (root_poly_is_monic node)
    rwa [degree_eq_natDegree (Polynomial.Monic.ne_zero (root_poly_is_monic node)), F_poly_degree_equals_k] at this
  simp_rw [smul_X_eq_monomial]
  rw [sum_fin (fun i c => monomial i c) (fun i => monomial_zero_right i) hd]
  exact sum_monomial_eq _

theorem taylor_shift_of_linear_polynomial (a : ℤ) : taylor a (Polynomial.X - C a) = Polynomial.X := by
  rw [map_sub, taylor_X, taylor_C, add_sub_cancel_right]

theorem vandermonde_mulvec_taylor_coeff (b : ℕ) (c : Fin (2 * b) × Fin k → ℤ) (mv : Fin (2 * b) × Fin k) :
    (taylor_coefficient_matrix node b *ᵥ c) mv = (taylor (node mv.2)
      (∑ left_cancel_J_mul_Jprime : Fin (2 * b) × Fin k, c left_cancel_J_mul_Jprime • ((Polynomial.X : ℤ[X]) ^ (left_cancel_J_mul_Jprime.2 : ℕ) * node_polynomial node ^ (left_cancel_J_mul_Jprime.1 : ℕ)))).coeff mv.1 := by
  simp only [mulVec, dotProduct, taylor_coefficient_matrix, Matrix.of_apply, map_sum, map_smul, finset_sum_coeff, coeff_smul,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem lagrange_basis_product_identity (b : ℕ) (mv : Fin (2 * b) × Fin k) :
    ∑ left_cancel_J_mul_Jprime : Fin (2 * b) × Fin k, polynomial_growth_closure node b left_cancel_J_mul_Jprime mv • ((Polynomial.X : ℤ[X]) ^ (left_cancel_J_mul_Jprime.2 : ℕ) * node_polynomial node ^ (left_cancel_J_mul_Jprime.1 : ℕ)) =
      (Polynomial.X - C (node mv.2)) ^ (mv.1 : ℕ) * sigma_plus_vertex node mv.2 ^ (2 * b) := by
  set g := (Polynomial.X - C (node mv.2)) ^ (mv.1 : ℕ) * sigma_plus_vertex node mv.2 ^ (2 * b) with hg
  have total_coeff_degree : g.natDegree < 2 * b * k := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := mv.2.pos; omega⟩
    have hm := mv.1.isLt
    rw [hg, Polynomial.Monic.natDegree_mul (Polynomial.Monic.pow (monic_X_sub_C _) _)
      (Polynomial.Monic.pow (child_poly_is_monic node _) _), Polynomial.Monic.natDegree_pow (monic_X_sub_C _),
      natDegree_X_sub_C, Polynomial.Monic.natDegree_pow (child_poly_is_monic node _), child_poly_nat_degree_eq_k_minus_one, Nat.add_sub_cancel,
      mul_one]
    have e : 2 * b * (k' + 1) = 2 * b * k' + 2 * b := by ring
    rw [e]
    omega
  rw [Fintype.sum_prod_type]
  simp only [polynomial_growth_closure, Matrix.of_apply]
  rw [← hg]
  calc ∑ j : Fin (2 * b), ∑ i : Fin k, (slice_function node g j).coeff i • ((Polynomial.X : ℤ[X]) ^ (i : ℕ) * node_polynomial node ^ (j : ℕ))
      = ∑ j : Fin (2 * b), slice_function node g j * node_polynomial node ^ (j : ℕ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← smul_mul_assoc]
        rw [← Finset.sum_mul, coeff_reconstruction_from_fin_k]
    _ = g := by
        rw [Fin.sum_univ_eq_sum_range (fun j => slice_function node g j * node_polynomial node ^ j)]
        exact binary_digit_decomposition node b total_coeff_degree

theorem product_equals_block_diagonal (b : ℕ) :
    taylor_coefficient_matrix node b * polynomial_growth_closure node b = Matrix.of fun mv h_exists_25 : Fin (2 * b) × Fin k =>
      if mv.2 = h_exists_25.2 then
        poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.taylor (node mv.2) (sigma_plus_vertex node mv.2 ^ (2 * b))) (2 * b) (2 * b) mv.1 h_exists_25.1
      else 0 := by
  ext mv h_exists_25
  have hcol : (taylor_coefficient_matrix node b * polynomial_growth_closure node b) mv h_exists_25 = (taylor_coefficient_matrix node b *ᵥ fun left_cancel_J_mul_Jprime => polynomial_growth_closure node b left_cancel_J_mul_Jprime h_exists_25) mv := by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol, vandermonde_mulvec_taylor_coeff, lagrange_basis_product_identity, Matrix.of_apply]
  split_ifs with boolean_component_weight
  · rw [← boolean_component_weight, taylor_mul, taylor_pow, taylor_shift_of_linear_polynomial, poly_coeff_matrix_matrix_step_filtration_foundations, mul_comm]
  · have hmem : mv.2 ∈ Finset.univ.erase h_exists_25.2 := Finset.mem_erase.mpr ⟨boolean_component_weight, Finset.mem_univ _⟩
    have hsplit : sigma_plus_vertex node h_exists_25.2 = (Polynomial.X - C (node mv.2)) * ∏ w ∈ (Finset.univ.erase h_exists_25.2).erase mv.2,
        (Polynomial.X - C (node w)) := (Finset.mul_prod_erase _ (fun w => Polynomial.X - C (node w)) hmem).symm
    have hX : taylor (node mv.2) ((Polynomial.X - C (node h_exists_25.2)) ^ (h_exists_25.1 : ℕ) * sigma_plus_vertex node h_exists_25.2 ^ (2 * b)) =
        Polynomial.X ^ (2 * b) * (taylor (node mv.2) (Polynomial.X - C (node h_exists_25.2)) ^ (h_exists_25.1 : ℕ) *
          taylor (node mv.2) (∏ w ∈ (Finset.univ.erase h_exists_25.2).erase mv.2, (Polynomial.X - C (node w))) ^ (2 * b)) := by
      rw [hsplit, taylor_mul, taylor_pow, taylor_pow, taylor_mul, taylor_shift_of_linear_polynomial]
      ring
    rw [hX, coeff_X_pow_mul', if_neg (not_le.mpr mv.1.isLt)]

theorem taylor_matrix_det_constant_coeff_pow (p : ℤ[X]) (n : ℕ) : (poly_coeff_matrix_matrix_step_filtration_foundations p n n).det = p.coeff 0 ^ n := by
  rw [det_of_isLowerTriangular]
  · have hd : ∀ i : Fin n, poly_coeff_matrix_matrix_step_filtration_foundations p n n i i = p.coeff 0 := fun i => by
      simp [poly_coeff_matrix_matrix_step_filtration_foundations, coeff_mul_X_pow']
    simp [hd]
  · intro i j hij
    have hij' : (i : ℕ) < j := hij
    simp [poly_coeff_matrix_matrix_step_filtration_foundations, coeff_mul_X_pow', not_le.mpr hij']

theorem node_poly_nonvanishing (hinj : Function.Injective node) (v : Fin k) : (sigma_plus_vertex node v).eval (node v) ≠ 0 := by
  unfold sigma_plus_vertex
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hw).1 (hinj h).symm

theorem matrix_product_nonsingular (hinj : Function.Injective node) (b : ℕ) :
    (taylor_coefficient_matrix node b * polynomial_growth_closure node b).det ≠ 0 := by
  have h_claim : taylor_coefficient_matrix node b * polynomial_growth_closure node b = blockDiagonal fun v =>
      poly_coeff_matrix_matrix_step_filtration_foundations (taylor (node v) (sigma_plus_vertex node v ^ (2 * b))) (2 * b) (2 * b) := by
    rw [product_equals_block_diagonal]
    ext mv h_exists_25
    simp [blockDiagonal_apply]
  rw [h_claim, det_blockDiagonal, Finset.prod_ne_zero_iff]
  intro v _
  rw [taylor_matrix_det_constant_coeff_pow, taylor_coeff_zero, eval_pow]
  exact pow_ne_zero _ (pow_ne_zero _ (node_poly_nonvanishing node hinj v))

end node_poly_taylor_expansion

open node_poly_taylor_expansion

variable {k : ℕ} (node : Fin k → ℤ)

theorem first_matrix_entry_bound {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ) (x y : Fin (2 * b) × Fin k) :
    |taylor_coefficient_matrix node b x y| ≤ (4 * H : ℤ) ^ (6 * k * b) :=
  truncated_coefficient_norm.node_function_bound node hH hn b x y

theorem second_matrix_entry_bound {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ) (x y : Fin (2 * b) × Fin k) :
    |polynomial_growth_closure node b x y| ≤ (4 * H : ℤ) ^ (20 * k * b) :=
  weighted_height_bounds.matrix_entry_height_bound node hH hn b x y

theorem matrix_product_block_decomposition_repeat (b : ℕ) :
    taylor_coefficient_matrix node b * polynomial_growth_closure node b = Matrix.of fun mv h_exists_25 : Fin (2 * b) × Fin k =>
      if mv.2 = h_exists_25.2 then
        poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.taylor (node mv.2) (sigma_plus_vertex node mv.2 ^ (2 * b))) (2 * b) (2 * b) mv.1 h_exists_25.1
      else 0 :=
  product_equals_block_diagonal node b

theorem first_matrix_mulvec_injective (hinj : Function.Injective node) (b : ℕ) : Function.Injective (taylor_coefficient_matrix node b).mulVec := by
  refine Matrix.mulVec_injective_of_det_ne_zero fun h => matrix_product_nonsingular node hinj b ?_
  rw [det_mul, h, zero_mul]

theorem second_matrix_mulvec_injective (hinj : Function.Injective node) (b : ℕ) : Function.Injective (polynomial_growth_closure node b).mulVec := by
  refine Matrix.mulVec_injective_of_det_ne_zero fun h => matrix_product_nonsingular node hinj b ?_
  rw [det_mul, h, mul_zero]

end pullback_submodule_and_distance_bounds

end spectral_character_approximation.arithmetic_geometry_heights
