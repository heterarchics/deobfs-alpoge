module
public import Proofs.sieve_mass_height_bound
public import Proofs.indicator_matrix_lattice
import Proofs.empty_module_7
import Proofs.projection_orth_decomp
import Proofs.riemann_sum_norm_bounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space
namespace euclidean_step_telescoping_bounds
open matroid_structure_entropy_decomposition_determinant_3 matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4.Sub

theorem coprime_matrix_left_inverse {α β : ℤ} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ, s * bidiagonal_matrix α β e = 1 := by
  obtain ⟨x, y, hxy⟩ := h.pow (m := e) (n := e)
  set m := bidiagonal_matrix α β e
  set U : Matrix (Fin e) (Fin e) ℤ := m.submatrix Fin.succ id
  set L : Matrix (Fin e) (Fin e) ℤ := m.submatrix Fin.castSucc id
  have hU : U.det = α ^ e := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [U, m, bidiagonal_matrix]
    · intro i j hij
      simp only [U, m, bidiagonal_matrix, Matrix.submatrix_apply, id, Fin.val_succ]
      have : (j : ℕ) < i := hij
      split_ifs <;> omega
  have hL : L.det = β ^ e := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [L, m, bidiagonal_matrix]
    · intro i j hij
      simp only [L, m, bidiagonal_matrix, Matrix.submatrix_apply, id, Fin.val_castSucc]
      have : (i : ℕ) < j := hij
      split_ifs <;> omega
  let poly_integral_set : Matrix (Fin e) (Fin (e + 1)) ℤ := indicator_matrix_entropy_decomposition_determinant_3 ℤ Fin.succ
  let local_property_family : Matrix (Fin e) (Fin (e + 1)) ℤ := indicator_matrix_entropy_decomposition_determinant_3 ℤ Fin.castSucc
  have h_product_bound_3 : poly_integral_set * m = U := indicator_matrix_mul_submatrix_entropy_decomposition_determinant_3 _ _
  have hPL : local_property_family * m = L := indicator_matrix_mul_submatrix_entropy_decomposition_determinant_3 _ _
  refine ⟨(x • U.adjugate) * poly_integral_set + (y • L.adjugate) * local_property_family, ?_⟩
  rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, h_product_bound_3, hPL, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.adjugate_mul, Matrix.adjugate_mul, hU, hL, smul_smul, smul_smul,
    ← add_smul, hxy, one_smul]

theorem adjugate_matrix_product_is_identity {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (e : ℕ) :
    left_J_negation g.adjugate e * left_J_negation g e = 1 := by
  rw [← mul_anti, Matrix.mul_adjugate, hg, one_smul, matrix_fn_identity]

theorem int_to_field_companion_map (p : ℤ × ℤ) (e : ℕ) : matrix_map_int_to_ring ℚ (row_vector_from_pair p e) = row_vector_from_pair (imag_det_def p) e :=
  pair_operation_commutes_with_ring_map (Int.castRingHom ℚ) p e

theorem int_to_field_shift_map (α β : ℤ) (e : ℕ) : matrix_map_int_to_ring ℚ (bidiagonal_matrix α β e) = bidiagonal_matrix (α : ℚ) β e :=
  linear_resultant_commutes_with_ring_map (Int.castRingHom ℚ) α β e

theorem map_gl_matrix_embedding (g : Matrix (Fin 2) (Fin 2) ℤ) (e : ℕ) : matrix_map_int_to_ring ℚ (left_J_negation g e) = left_J_negation (matrix_map_int_to_ring ℚ g) e :=
  matrix_fn_commutes_with_map (Int.castRingHom ℚ) g e

theorem group_action_preserves_subset {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {ι κ : Type} [Fintype ι] {t : Matrix κ ι R} {x : ι → M.W}
    {N : M.Sub Unit} {i : κ} (h : ∀ j, (t i j • fun _ : Unit => x j) ∈ N.1) :
    (fun _ : Unit => multiplicative_action_instance M.W t x i) ∈ N.1 := by
  have hx : (fun _ : Unit => multiplicative_action_instance M.W t x i) = ∑ j, t i j • fun _ : Unit => x j := by
    funext u
    simp [mulVec_apply_x]
  exact hx ▸ N.1.sum_mem fun j _ => h j

theorem smul_mul_stays_in_submodule {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {N : M.Sub Unit} {a : R} {x : Unit → M.W}
    (h : a • x ∈ N.1) (b : R) : (a * b) • x ∈ N.1 := by
  rw [mul_comm, ← smul_smul]
  exact N.1.smul_mem b h

theorem smul_mem_map_of_mem {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {N : M.Sub Unit} {x : Unit → M.W} (h : x ∈ N.1) (a : R) :
    a • x ∈ (N.map (a • (1 : Matrix Unit Unit R))).1 :=
  ⟨x, h, by funext u; simp [mulVec_apply_x]⟩

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : bounded_matrix_family A k) {p : ℤ × ℤ}

theorem u_eq_v_of_pair (v : Fin k) (p : ℤ × ℤ) : (E.u v p : ℚ) = E.linear_combination_of_evaluations v (imag_det_def p) := by
  simp [bounded_matrix_family.u, matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, E.cast v, imag_det_def]

theorem euclidean_value_nonzero (hp : E.bounded_prime_predicate (imag_det_def p)) (v : Fin k) : E.u v p ≠ 0 := fun h =>
  hp.2 v (by rw [← u_eq_v_of_pair, h, Int.cast_zero])

theorem step_recurrence_succ (hp : E.bounded_prime_predicate (imag_det_def p)) (j : ℕ) :
    equiv_extension_pointwise_iff (row_vector_from_pair p (j + 1)) (E.atom_collection (j + 1)) = g_S_bound (bidiagonal_matrix p.2 (-p.1) j) (E.atom_collection j) := by
  have hneg : E.bounded_prime_predicate (-(p.1 : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
    · simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h
      simp [imag_det_def, Prod.ext_iff, h.1, h.2]
    · simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, imag_det_def] at h ⊢
      linear_combination -h
  have hm : matrix_map_int_to_ring ℚ (bidiagonal_matrix p.2 (-p.1) j) = bidiagonal_matrix (p.2 : ℚ) (-(p.1 : ℚ)) j := by
    rw [int_to_field_shift_map, Int.cast_neg]
  rw [equiv_extension_pointwise_iff, g_S_bound, int_to_field_companion_map, hm, submodule_orthogonal_complement_eq_map hp.1, ← matrix_step_filtration_foundations.matrix_step_function_data_structure.distance_increment_step_pair E.tomatrix_step_function_data_structure hneg j,
      comap_map_of_le_pow, inf_comm]
  rfl

theorem step_equals (hp : E.bounded_prime_predicate (imag_det_def p)) (j : ℕ) :
    g_S_bound (row_vector_from_pair p (j + 1)) (E.atom_collection (j + 1)) = (E.box_sum_over_finite_set (imag_det_def p)).step (E.is_real_vector - j) := by
  have hidx : E.property_R_monotone_with_params ((E.is_real_vector : ℝ) - j) = j + 1 := by
    have hc : ⌈((E.is_real_vector : ℝ) - j)⌉ = (E.is_real_vector : ℤ) - j := by
      exact_mod_cast Int.ceil_intCast ((E.is_real_vector : ℤ) - j)
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.property_R_monotone_with_params, hc]
    omega
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_map_divisor_eval E.tomatrix_step_function_data_structure hp, hidx, g_S_bound, int_to_field_companion_map]

theorem bound_at_infinity (hp : E.bounded_prime_predicate (imag_det_def p)) : is_step_function_matrix_step_filtration_foundations (E.box_sum_over_finite_set (imag_det_def p)) E.is_real_vector :=
  matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid E.tomatrix_step_function_data_structure hp ▸ matrix_step_filtration_foundations.matrix_step_function_data_structure.bound_at_infinity E.tomatrix_step_function_data_structure hp.1

theorem equals_sum (hp : E.bounded_prime_predicate (imag_det_def p)) : (E.box_sum_over_finite_set (imag_det_def p)).step_mean = ∑ v, (E.z v).step_mean :=
  matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid E.tomatrix_step_function_data_structure hp ▸ matrix_step_filtration_foundations.matrix_step_function_data_structure.equals_sum E.tomatrix_step_function_data_structure hp.1

theorem sum_Ioc_eq_range_shift (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  symm
  refine Finset.sum_nbij' (fun j : ℕ => (R : ℤ) - j)
      (fun i : ℤ => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Ioc] at hj ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro j _
    simp
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    push_cast
    rfl

theorem step_sum_identity {y : A.M.F} {R : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y R) :
    ∑ j ∈ Finset.range (2 * R), finite_strict_complete_distance.theta_log_map (y.step (R - j)) = R + y.step_mean := by
  rw [← hy.eq_integral_step, A.mass, mul_one, add_comm]

theorem double_sum_weighted (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ n, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n : ℝ) + 1 - 1 - n = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_step_identity (hp : E.bounded_prime_predicate (imag_det_def p)) :
    ∑ j ∈ Finset.range (2 * E.is_real_vector), (finite_strict_complete_distance.theta_log_map (E.atom_collection j) - j * finite_strict_complete_distance.theta_log_map ((E.box_sum_over_finite_set (imag_det_def p)).step (E.is_real_vector - j))) =
      p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def p)) ^ 2 - E.is_real_vector ^ 2 := by
  have hl (j : ℕ) :
      finite_strict_complete_distance.theta_log_map (E.atom_collection j) = ∑ i ∈ Finset.range j, finite_strict_complete_distance.theta_log_map ((E.box_sum_over_finite_set (imag_det_def p)).step (E.is_real_vector - i)) := by
    rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.bound_as_sum_of_steps E.tomatrix_step_function_data_structure hp.1 j, matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid E.tomatrix_step_function_data_structure hp]
  have hn := (bound_at_infinity E hp).norm_sq_of_G_eq_j_times_v
  rw [A.mass, mul_one] at hn
  simp only [hl, Finset.sum_sub_distrib, double_sum_weighted]
  rw [hn, add_sub_cancel_left, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    push_cast
    ring

theorem absolute_value_leq_norm {y : A.M.F} {R : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y R) : |y.step_mean| ≤ R := by
  have hs := step_sum_identity hy
  have hlo : 0 ≤ ∑ j ∈ Finset.range (2 * R), finite_strict_complete_distance.theta_log_map (y.step (R - j)) :=
    Finset.sum_nonneg fun j _ => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _
  have hhi :
      ∑ j ∈ Finset.range (2 * R), finite_strict_complete_distance.theta_log_map (y.step (R - j)) ≤ ∑ j ∈ Finset.range (2 * R), (1 : ℝ) :=
    Finset.sum_le_sum fun j _ => (finite_strict_complete_distance.rank_monotone_in_naturals le_top).trans_eq A.mass
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hhi
  push_cast at hhi
  rw [abs_le]
  constructor <;> linarith

theorem le_R {y : A.M.F} {R : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y R) : p_adic_norm_formula y.is_rat_of ≤ R := by
  have hw : y.bounded_support_step R :=
    { low := fun a ha => top_le_iff.1 (hy.2.1.ge.trans (y.anti ha))
      high := fun a ha => by
        have h2 : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
        have h3 : (R : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h2
        exact le_bot_iff.1 ((hy.1 a).le.trans ((y.anti h3).trans hy.2.2.le)) }
  exact (step_function_structure_entropy_decomposition_determinant.le_R (L := A.M.Sub Unit) A.mass y).trans
      (hw.ball_bounds (Nat.cast_nonneg R) A.mass.le)

end euclidean_step_telescoping_bounds
end entropy_decomposition_determinant
