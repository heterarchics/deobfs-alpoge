module

public import Proofs.elliptic_mass_height
public import Proofs.indicator_matrix_submodule
import Proofs.empty_module_8
import Proofs.orthogonal_pair_projection
import Proofs.telescoping_integral_bounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space
namespace euclidean_step_telescoping_bounds
open adelic_structure matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2.Sub

theorem coprime_matrix_left_inverse_exists {α β : ℤ} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ, s * bidiagonal_matrix α β e = 1 := by
  have low : ((bidiagonal_matrix α β e).submatrix Fin.castSucc id).det = β ^ e := by
    rw [Matrix.det_of_isLowerTriangular _ fun i j hij => ?_]
    · simp [bidiagonal_matrix]
    · have : (i : ℕ) < j := hij
      simp [bidiagonal_matrix, this.ne, show (i : ℕ) ≠ j + 1 by omega]
  have high : ((bidiagonal_matrix α β e).submatrix Fin.succ id).det = α ^ e := by
    rw [Matrix.det_of_isUpperTriangular fun i j hij => ?_]
    · simp [bidiagonal_matrix]
    · have : (j : ℕ) < i := hij
      simp [bidiagonal_matrix, this.ne', show (i : ℕ) + 1 ≠ j by omega]
  obtain ⟨a, b, hab⟩ := h.pow (m := e) (n := e)
  have prodLift_x : ∀ f : Fin e → Fin (e + 1), ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ,
      s * bidiagonal_matrix α β e = ((bidiagonal_matrix α β e).submatrix f id).det • (1 : Matrix (Fin e) (Fin e) ℤ) := fun f =>
    ⟨_, (Matrix.mul_assoc (Matrix.adjugate _) (indicator_matrix_entropy_decomposition_determinant_2 ℤ f) _).trans (by rw [indicator_matrix_mul_submatrix_entropy_decomposition_determinant_2, Matrix.adjugate_mul])⟩
  obtain ⟨s, hs⟩ := prodLift_x Fin.succ
  obtain ⟨s', hs'⟩ := prodLift_x Fin.castSucc
  refine ⟨a • s + b • s', ?_⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hs, hs', low, high, smul_smul, smul_smul, ← add_smul, hab,
    one_smul]

theorem adjugate_matrix_product_is_identity {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (e : ℕ) :
    matrix_to_companion_matrix g.adjugate e * matrix_to_companion_matrix g e = 1 := by
  rw [← charpoly_mul_reversal, Matrix.mul_adjugate, hg, one_smul, charpoly_one_x]

theorem map_pair_embedding_commutes (p : ℤ × ℤ) (e : ℕ) : matrix_map_int_to_ring ℚ (pair_to_monomial_matrix p e) = pair_to_monomial_matrix (int_pair_to_rat_pair p) e :=
  pair_fn_commutes_with_map (Int.castRingHom ℚ) p e

theorem map_coprime_matrix_embedding (α β : ℤ) (e : ℕ) : matrix_map_int_to_ring ℚ (bidiagonal_matrix α β e) = bidiagonal_matrix (α : ℚ) β e :=
  binary_fn_commutes_with_map (Int.castRingHom ℚ) α β e

theorem map_gl_matrix_embedding (g : Matrix (Fin 2) (Fin 2) ℤ) (e : ℕ) : matrix_map_int_to_ring ℚ (matrix_to_companion_matrix g e) = matrix_to_companion_matrix (matrix_map_int_to_ring ℚ g) e :=
  charpoly_map_commute (Int.castRingHom ℚ) g e

theorem single_col_in_submodule {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{0} R} {ι κ : Type} [Fintype ι] {t : Matrix κ ι R} {x : ι → M.W}
    {N : M.Sub Unit} {i : κ} (h : ∀ j, (t i j • fun _ : Unit => x j) ∈ N.1) :
    (fun _ : Unit => base_tag_true M.W t x i) ∈ N.1 := by
  have sum : (fun _ : Unit => base_tag_true M.W t x i) = ∑ j, t i j • fun _ : Unit => x j := by
    funext
    simp [mulVec_apply_x]
  exact sum ▸ N.1.sum_mem fun j _ => h j

theorem submodule_scalar_mul_closure {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{0} R} {N : M.Sub Unit} {a : R} {x : Unit → M.W}
    (h : a • x ∈ N.1) (b : R) : (a * b) • x ∈ N.1 := by
  rw [mul_comm, mul_smul]
  exact N.1.smul_mem b h

theorem submodule_map_smul_matrix_membership {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{0} R} {N : M.Sub Unit} {x : Unit → M.W} (h : x ∈ N.1) (a : R) :
    a • x ∈ (N.map (a • (1 : Matrix Unit Unit R))).1 :=
  ⟨x, h, by rw [matrix_toLin_smul_apply, mulVec_one_x]⟩

variable {A : adelic_structure} {k : ℕ} (E : bounded_matrix_family A k) {p : ℤ × ℤ}

theorem euclidean_embedding_rational_cast (v : Fin k) (p : ℤ × ℤ) : (E.u v p : ℚ) = E.linear_2 v (int_pair_to_rat_pair p) := by
  simp [bounded_matrix_family.u, matrix_step_function_data_structure.linear_2, E.cast, matrix_map_int_to_ring, int_pair_to_rat_pair]

theorem euclidean_value_nonzero (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) (v : Fin k) : E.u v p ≠ 0 := fun h =>
  hp.2 v (by rw [← euclidean_embedding_rational_cast, h, Int.cast_zero])

theorem euclidean_step_recurrence (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) (j : ℕ) :
    psi_bot_comap (pair_to_monomial_matrix p (j + 1)) (E.step_infimum_submodule (j + 1)) = mapped_sub (bidiagonal_matrix p.2 (-p.1) j) (E.step_infimum_submodule j) := by
  have off : E.twisted_all_steps_in_complement (((-p.1 : ℤ) : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
    · simpa [int_pair_to_rat_pair, Prod.ext_iff] using h
    · simp only [matrix_step_function_data_structure.linear_2, int_pair_to_rat_pair, Int.cast_neg] at h ⊢
      linarith
  rw [psi_bot_comap, mapped_sub, map_pair_embedding_commutes, pair_kernel_is_line hp.1, map_coprime_matrix_embedding, ← E.succ_valuation_identity off j, sub_map_comap, inf_comm,
    Int.cast_neg]
  rfl

theorem euclidean_step_equals_sequence_step (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) (j : ℕ) :
    mapped_sub (pair_to_monomial_matrix p (j + 1)) (E.step_infimum_submodule (j + 1)) = (E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j) := by
  have idx : E.top_index (E.total_rank_sum - j) = j + 1 := by
    rw [matrix_step_function_data_structure.top_index, show (E.total_rank_sum - j : ℝ) = ((E.total_rank_sum - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [E.step_map_divisor_eval hp, mapped_sub, map_pair_embedding_commutes]
  exact congrArg (fun e => (E.step_infimum_submodule e).map (pair_to_monomial_matrix (int_pair_to_rat_pair p) e)) idx.symm

theorem stepped_point_is_nonzero (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) : is_step_function_matrix_step_filtration_foundations (E.support_pair (int_pair_to_rat_pair p)) E.total_rank_sum := E.step_identity_on_valid_points hp ▸ E.stepped_point_is_nonzero hp.1

theorem euclidean_sequence_length_sum (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) : (E.support_pair (int_pair_to_rat_pair p)).step_mean = ∑ v, (E.z v).step_mean :=
  E.step_identity_on_valid_points hp ▸ E.euclidean_sequence_length_sum hp.1

theorem sum_Ioc_eq_range_shift (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem entropy_sum_identity {y : A.M.F} {R : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y R) :
    ∑ j ∈ Finset.range (2 * R), finite_strict_complete_distance.log_cubed_bound (y.step (R - j)) = R + y.step_mean := by
  rw [← hy.F_image_has_zero_mean, A.mass, mul_one, add_comm]

theorem double_sum_range_reindex (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem step_difference_sum_sq_identity (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) :
    ∑ j ∈ Finset.range (2 * E.total_rank_sum), (finite_strict_complete_distance.log_cubed_bound (E.step_infimum_submodule j) - j * finite_strict_complete_distance.log_cubed_bound ((E.support_pair (int_pair_to_rat_pair p)).step (E.total_rank_sum - j))) =
      norm_from_origin (E.support_pair (int_pair_to_rat_pair p)) ^ 2 - E.total_rank_sum ^ 2 := by
  simp only [E.degree_as_sum_of_steps_step_submodule_rank_defects hp.1, E.step_identity_on_valid_points hp]
  rw [(stepped_point_is_nonzero E hp).rep_norm_squared, A.mass, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib, double_sum_range_reindex,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem abs_v_bounded_by_R {y : A.M.F} {R : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y R) : |y.step_mean| ≤ R := by
  have sum := entropy_sum_identity hy
  have low : 0 ≤ ∑ j ∈ Finset.range (2 * R), finite_strict_complete_distance.log_cubed_bound (y.step (R - j)) :=
    Finset.sum_nonneg fun _ _ => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _
  have high := Finset.sum_le_card_nsmul (Finset.range (2 * R)) (fun j => finite_strict_complete_distance.log_cubed_bound (y.step (R - j))) 1
    fun _ _ => (finite_strict_complete_distance.rank_mono_x le_top).trans_eq A.mass
  rw [Finset.card_range, nsmul_one, Nat.cast_mul, Nat.cast_two] at high
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem proj_norm_le_norm_orthogonal_pair_lattice_steps_2 {y : A.M.F} {R : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y R) : norm_from_origin y.shift_by_neg_mean ≤ R := by
  have hy' := bounded_iff.2 hy
  have exists_bounded : y.bounded_support_step R := ⟨fun _ ha => top_le_iff.1 (hy'.2.1 ▸ y.anti ha), hy'.2.2⟩
  have one : top_val (A.M.Sub Unit) = 1 := A.mass
  exact (step_function_structure_entropy_decomposition_determinant.proj_norm_le_norm_orthogonal_pair_lattice_steps_2 one y).trans (exists_bounded.bounded_z_le_R R.cast_nonneg one.le)

end euclidean_step_telescoping_bounds
end entropy_decomposition_determinant
