module

public import Proofs.step_function_matrix_poly
import Proofs.truncation_surjectivity
import Proofs.matrix_kernel_image

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
theorem charpoly_map_commute (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (matrix_to_companion_matrix g e).map φ = matrix_to_companion_matrix (g.map φ) e := charpoly_coeff_vector_truncation.charpoly_map_commute φ g e
theorem pair_fn_commutes_with_map (φ : A →+* B) (p : A × A) (e : ℕ) : (pair_to_monomial_matrix p e).map φ = pair_to_monomial_matrix (φ p.1, φ p.2) e := by
  ext u i
  simp [pair_to_monomial_matrix]
theorem poly_fn_commutes_with_map (φ : A →+* B) (q : A[X]) (e e' : ℕ) : (poly_shift_matrix q e e').map φ = poly_shift_matrix (q.map φ) e e' := by
  ext r i
  rw [Matrix.map_apply, poly_shift_matrix, poly_shift_matrix, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow, map_X]
theorem binary_fn_commutes_with_map (φ : A →+* B) (α β : A) (e : ℕ) : (bidiagonal_matrix α β e).map φ = bidiagonal_matrix (φ α) (φ β) e := by
  ext i j
  simp [bidiagonal_matrix, apply_ite φ]
theorem binary_fn_equals_poly_fn (α β : A) (e : ℕ) : bidiagonal_matrix α β e = poly_shift_matrix (C α * X + C β) e (e + 1) := by
  ext i j
  rw [poly_shift_matrix, add_mul, mul_assoc, ← pow_succ', coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, bidiagonal_matrix]
theorem charpoly_one_x (e : ℕ) : matrix_to_companion_matrix (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := charpoly_coeff_vector_truncation.charpoly_one_x e
theorem charpoly_mul_reversal (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    matrix_to_companion_matrix (g * γ) e = matrix_to_companion_matrix γ e * matrix_to_companion_matrix g e := charpoly_coeff_vector_truncation.charpoly_mul_reversal g γ e
theorem matrix_map_vec_mul (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : pair_to_monomial_matrix p e * matrix_to_companion_matrix γ e =
    pair_to_monomial_matrix (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := charpoly_coeff_vector_truncation.matrix_map_vec_mul γ p e
end Ring
theorem charpoly_det_nonzero {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) : (matrix_to_companion_matrix g e).det ≠ 0 :=
  charpoly_coeff_vector_truncation.charpoly_det_nonzero hg e
theorem one_point_matrix_det_one_matrix_step_filtration_foundations_2 (s : OnePoint K) : (one_point_to_matrix_matrix_step_filtration_foundations s).det = 1 := by
  cases s <;> simp [one_point_to_matrix_matrix_step_filtration_foundations]
theorem pair_s_one_ne_zero (s : OnePoint K) : embed_pair_at_index s ≠ 0 := by
  cases s <;> simp [embed_pair_at_index]
theorem one_point_matrix_entry_sign (s : OnePoint K) : matrix_to_pair (one_point_to_matrix_matrix_step_filtration_foundations s) = embed_pair_at_index s ∨ matrix_to_pair (one_point_to_matrix_matrix_step_filtration_foundations s) = -embed_pair_at_index s := by
  cases s <;> simp [one_point_to_matrix_matrix_step_filtration_foundations, matrix_to_pair, embed_pair_at_index]
theorem one_point_orthogonality_iff_eq (v s : OnePoint K) :
    one_point_to_matrix_matrix_step_filtration_foundations v 0 0 * (embed_pair_at_index s).1 + one_point_to_matrix_matrix_step_filtration_foundations v 0 1 * (embed_pair_at_index s).2 = 0 ↔ v = s := by
  cases v <;> cases s <;> simp [one_point_to_matrix_matrix_step_filtration_foundations, embed_pair_at_index, add_neg_eq_zero, eq_comm]
theorem nonzero_pair_is_scalar_of_one_point {p : K × K} (hp : p ≠ 0) : ∃ (s : OnePoint K) (c : K), c ≠ 0 ∧ p = c • embed_pair_at_index s := by
  obtain ⟨a, b⟩ := p
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨OnePoint.infty, a, fun h => hp (by simp [h]), by simp [embed_pair_at_index]⟩
  · exact ⟨(a / b : K), b, hb, by simp [embed_pair_at_index, mul_div_cancel₀ a hb]⟩
theorem gl_action_preserves_one_point_rep [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (embed_pair_at_index s).1 + γ 0 1 * (embed_pair_at_index s).2, γ 1 0 * (embed_pair_at_index s).1 + γ 1 1 * (embed_pair_at_index s).2) = c • embed_pair_at_index (γ • s) := by
  have det_bound_divisibility : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using γ.det_ne_zero
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    split_ifs with h
    · exact ⟨γ 0 0, fun h' => det_bound_divisibility (by simp [h, h']), by simp [embed_pair_at_index, h]⟩
    · exact ⟨γ 1 0, h, by simp [embed_pair_at_index, mul_div_cancel₀ _ h]⟩
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    split_ifs with h
    · refine ⟨γ 0 0 * a + γ 0 1, fun h' => det_bound_divisibility ?_, by simp [embed_pair_at_index, h]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h'
    · exact ⟨γ 1 0 * a + γ 1 1, h, by simp [embed_pair_at_index, mul_div_cancel₀ _ h]⟩
private theorem companion_matrix_mulvec_injective {q : K[X]} (hq : q ≠ 0) {e m : ℕ} (hm : q.natDegree ≤ m) (x : Fin e → K)
    (hx : (poly_shift_matrix q e (e + m)).mulVec x = 0) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := charpoly_coeff_vector_truncation.coeff_vector_surjective_charpoly_coeff_vector_truncation_2 x
  rw [charpoly_coeff_vector_truncation.matrix_vector_coeff_product q hf] at hx
  rw [(mul_eq_zero.1 (charpoly_coeff_vector_truncation.coeff_vector_injective (f' := 0) (charpoly_coeff_vector_truncation.product_degree_bound_charpoly_coeff_vector_truncation_3 hm hf) (by simp) hx)).resolve_left hq]
  rfl
theorem companion_matrix_kernel_trivial {q : K[X]} (hq : q ≠ 0) (e m : ℕ) (hm : q.natDegree ≤ m) :
    matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (M := M.tomatroid_structure_entropy_decomposition_determinant_2) (poly_shift_matrix q e (e + m)) ⊥ = ⊥ :=
  matroid_structure_entropy_decomposition_determinant_2.Sub.injective_matrix_trivial_kernel (companion_matrix_mulvec_injective hq hm)
theorem pair_kernel_is_line {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (M := M.tomatroid_structure_entropy_decomposition_determinant_2) (pair_to_monomial_matrix p (e + 1)) ⊥ = matroid_structure_entropy_decomposition_determinant_2.Sub.map (bidiagonal_matrix p.2 (-p.1) e) ⊤ := by
  have h₀ : pair_to_monomial_matrix p (e + 1) * bidiagonal_matrix p.2 (-p.1) e = 0 := by
    ext u j
    have h := charpoly_coeff_vector_truncation.val_mul_degree_bound p (natDegree_linear_le (a := p.2) (b := -p.1)) ((natDegree_X_pow_le j).trans
      (Nat.le_sub_one_of_lt j.2))
    rw [show 1 + (e - 1) = e by have := j.2; omega, charpoly_coeff_vector_truncation.homogenized_eval_expanded p 1, charpoly_coeff_vector_truncation.homogenized_eval_expanded p e] at h
    rw [binary_fn_equals_poly_fn]
    refine h.trans (mul_eq_zero_of_left ?_ _)
    simp [coeff_X, coeff_C]
    ring
  refine matroid_structure_entropy_decomposition_determinant_2.Sub.kernel_eq_image_of_complement h₀ (charpoly_coeff_vector_truncation.factorization_from_exact_sequence h₀ ?_ ?_ (by simp))
  · rw [binary_fn_equals_poly_fn]
    refine companion_matrix_mulvec_injective (fun h => hp ?_) natDegree_linear_le
    have h₀ := congrArg (coeff · 0) h
    have h₁ := congrArg (coeff · 1) h
    exact Prod.ext (by simpa using h₀) (by simpa [coeff_C] using h₁)
  · have : ∃ i, pair_to_monomial_matrix p (e + 1) () i ≠ 0 := by
      rcases eq_or_ne p.2 0 with h | h
      · exact ⟨Fin.last e, by simpa [pair_to_monomial_matrix] using fun h' => absurd (Prod.ext h' h) hp⟩
      · exact ⟨0, by simp [pair_to_monomial_matrix, h]⟩
    obtain ⟨i, hi⟩ := this
    refine fun y => ⟨Pi.single i (y () / pair_to_monomial_matrix p (e + 1) () i), funext fun u => ?_⟩
    simpa [div_eq_mul_inv] using mul_div_cancel₀ (y u) hi
theorem pairwise_distinct_slopes_kernel {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (reduced_matrix_construction : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ) (e : ℕ) :
    let J : Matrix (Σ v, Fin (q v)) (Fin (e + ∑ v, q v)) K := fun i j => truncated_inverse_product (g i.1) (q i.1) _ i.2 j
    matroid_structure_entropy_decomposition_determinant_2.Sub.map (M := M.tomatroid_structure_entropy_decomposition_determinant_2) J ⊤ = ⊤ ∧
      matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (M := M.tomatroid_structure_entropy_decomposition_determinant_2) J ⊥ = matroid_structure_entropy_decomposition_determinant_2.Sub.map (poly_shift_matrix (∏ v, matrix_row_to_poly (g v) 0 ^ q v) e _) ⊤ := by
  intro J
  have left_kernel_of_one_minus_eps : ∀ x, J.mulVec x = 0 ↔ ∀ v, (truncated_inverse_product (g v) (q v) _).mulVec x = 0 := fun x =>
    ⟨fun h v => funext fun i => congrFun h ⟨v, i⟩, fun h => funext fun i => congrFun (h i.1) i.2⟩
  have existence_of_differentiable_determinant_function : ∀ x, J.mulVec x = 0 → ∃ y, (poly_shift_matrix (∏ v, matrix_row_to_poly (g v) 0 ^ q v) e _).mulVec y = x := fun x hx => by
    obtain ⟨f, hf, rfl⟩ := charpoly_coeff_vector_truncation.coeff_vector_surjective_charpoly_coeff_vector_truncation_2 x
    obtain ⟨u, hu, rfl⟩ := charpoly_coeff_vector_truncation.factorization_from_vanishing hg q reduced_matrix_construction hf ((left_kernel_of_one_minus_eps _).1 hx)
    exact ⟨_, charpoly_coeff_vector_truncation.matrix_vector_coeff_product _ hu _⟩
  refine ⟨matroid_structure_entropy_decomposition_determinant_2.Sub.surjective_matrix_full_image (charpoly_coeff_vector_truncation.surjective_mulvec_from_rank_bound existence_of_differentiable_determinant_function (by simp)),
    matroid_structure_entropy_decomposition_determinant_2.Sub.kernel_eq_image_of_complement ?_ existence_of_differentiable_determinant_function⟩
  ext i j
  exact congrFun ((left_kernel_of_one_minus_eps _).2 (charpoly_coeff_vector_truncation.vanishing_of_scaled_polynomial hg q (charpoly_coeff_vector_truncation.monomial_degree_lt_charpoly_coeff_vector_truncation j))) i

namespace chain_threshold_structure
variable (Λ : chain_threshold_structure K)
theorem up_down_id_one_point (f : ℕ) (s : OnePoint K) : Λ.up f (Λ.tensor_decomposition_full f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f a)
theorem down_up_id_one_point (f : ℕ) (s : OnePoint K) : Λ.tensor_decomposition_full f (Λ.up f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.symm_apply_apply f a)
@[simp] theorem zero_id_frobenius_data_up_down_maps (s : OnePoint K) : Λ.tensor_decomposition_full 0 s = s := by
  cases s <;> rfl
@[simp] theorem frobenius_fixes_one_point (f : ℕ) (s : OnePoint K) : (one_2 K).tensor_decomposition_full f s = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_fixed rfl f)
theorem frobenius_up_succ_commutes (f : ℕ) (s : OnePoint K) : Λ.up 1 (Λ.tensor_decomposition_full (f + 1) s) = Λ.tensor_decomposition_full f s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ ((congrArg Λ.φ (Function.iterate_succ_apply' _ f a)).trans (Λ.φ.apply_symm_apply _))
theorem frobenius_commutes_with_up (f e : ℕ) (s : OnePoint K) : Λ.tensor_decomposition_full f (Λ.up e s) = Λ.up e (Λ.tensor_decomposition_full f s) := by
  cases s with
  | infty => rfl
  | coe a =>
    have h : Function.Commute Λ.φ.symm Λ.φ := fun x => (Λ.φ.symm_apply_apply x).trans (Λ.φ.apply_symm_apply x).symm
    exact congrArg _ (h.iterate_iterate f e a)
theorem up_decomposition (s : OnePoint K) : embed_pair_at_index (Λ.up 1 s) = (Λ.φ (embed_pair_at_index s).1, Λ.φ (embed_pair_at_index s).2) := by
  cases s <;> simp [embed_pair_at_index, up]
end chain_threshold_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
