module
public import Proofs.step_function_matrix_poly
import Proofs.trunc_matrix_factorization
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
theorem matrix_fn_commutes_with_map (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (matrix_from_poly_coeffs g e).map φ = matrix_from_poly_coeffs (g.map φ) e := charpoly_coeff_vector_truncation.matrix_fn_commutes_with_map φ g e
theorem pair_operation_commutes_with_ring_map (φ : A →+* B) (p : A × A) (e : ℕ) : (row_vector_from_pair p e).map φ = row_vector_from_pair (φ p.1, φ p.2) e := by
  ext; simp [row_vector_from_pair]
theorem poly_resultant_commutes_with_ring_map (φ : A →+* B) (q : A[X]) (e e' : ℕ) : (poly_coeff_matrix_matrix_step_filtration_foundations q e e').map φ = poly_coeff_matrix_matrix_step_filtration_foundations (q.map φ) e e' := by
  ext; simp only [Matrix.map_apply, poly_coeff_matrix_matrix_step_filtration_foundations, coeff_mul_X_pow', coeff_map]; split_ifs <;> simp
theorem linear_resultant_commutes_with_ring_map (φ : A →+* B) (α β : A) (e : ℕ) : (bidiagonal_matrix α β e).map φ = bidiagonal_matrix (φ α) (φ β) e := by
  ext; simp only [Matrix.map_apply, bidiagonal_matrix]; split_ifs <;> simp
theorem linear_poly_trunc_eq (α β : A) (e : ℕ) : bidiagonal_matrix α β e = poly_coeff_matrix_matrix_step_filtration_foundations (C α * X + C β) e (e + 1) := by
  ext i j; simp [bidiagonal_matrix, poly_coeff_matrix_matrix_step_filtration_foundations, add_mul, mul_assoc, ← pow_succ', coeff_C_mul, coeff_X_pow]
theorem matrix_fn_identity (e : ℕ) : matrix_from_poly_coeffs (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := charpoly_coeff_vector_truncation.matrix_fn_identity e
theorem mul_anti (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    matrix_from_poly_coeffs (g * γ) e = matrix_from_poly_coeffs γ e * matrix_from_poly_coeffs g e := charpoly_coeff_vector_truncation.mul_anti g γ e
theorem matrix_map_vec_mul (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : row_vector_from_pair p e * matrix_from_poly_coeffs γ e =
    row_vector_from_pair (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := charpoly_coeff_vector_truncation.matrix_map_vec_mul γ p e
end Ring
theorem matrix_map_det_nonzero {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) : (matrix_from_poly_coeffs g e).det ≠ 0 :=
  charpoly_coeff_vector_truncation.matrix_map_det_nonzero hg e
theorem one_point_matrix_det_one_matrix_step_filtration_foundations_3 (s : OnePoint K) : (matrix_from_fin3 s).det = 1 := by
  cases s <;> simp [matrix_from_fin3, Matrix.det_fin_two]
theorem one_point_coord_nonzero (s : OnePoint K) : def_height_bounds_and_constructions_3 s ≠ 0 := by
  cases s <;> simp [def_height_bounds_and_constructions_3, Prod.ext_iff]
theorem one_point_matrix_first_row_is_plus_minus_vector (s : OnePoint K) : matrix_to_pair (matrix_from_fin3 s) = def_height_bounds_and_constructions_3 s ∨ matrix_to_pair (matrix_from_fin3 s) = -def_height_bounds_and_constructions_3 s := by
  cases s <;> simp [matrix_to_pair, matrix_from_fin3, def_height_bounds_and_constructions_3]
theorem one_point_orthogonality_iff_eq (v s : OnePoint K) :
    matrix_from_fin3 v 0 0 * (def_height_bounds_and_constructions_3 s).1 + matrix_from_fin3 v 0 1 * (def_height_bounds_and_constructions_3 s).2 = 0 ↔ v = s := by
  cases v <;> cases s <;> simp [matrix_from_fin3, def_height_bounds_and_constructions_3, add_neg_eq_zero, eq_comm]
theorem exists_zero_coordinate {p : K × K} (hp : p ≠ 0) : ∃ (s : OnePoint K) (c : K), c ≠ 0 ∧ p = c • def_height_bounds_and_constructions_3 s := by
  by_cases h : p.2 = 0
  · refine ⟨OnePoint.infty, p.1, fun h1 => hp (Prod.ext h1 h),
      Prod.ext (by simp [def_height_bounds_and_constructions_3]) (by simp [def_height_bounds_and_constructions_3, h])⟩
  · exact ⟨(p.1 / p.2 : K), p.2, h, Prod.ext (by simp [def_height_bounds_and_constructions_3, mul_div_cancel₀ _ h]) (by simp [def_height_bounds_and_constructions_3])⟩
theorem gl2_action_scales_projective_coords [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (def_height_bounds_and_constructions_3 s).1 + γ 0 1 * (def_height_bounds_and_constructions_3 s).2, γ 1 0 * (def_height_bounds_and_constructions_3 s).1 + γ 1 1 * (def_height_bounds_and_constructions_3 s).2) = c • def_height_bounds_and_constructions_3 (γ • s) := by
  have hd := γ.det_ne_zero
  rw [Matrix.det_fin_two] at hd
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0
    · exact ⟨γ 0 0, fun h0 => hd (by simp [h, h0]), by simp [h, def_height_bounds_and_constructions_3]⟩
    · exact ⟨γ 1 0, h, by simp [h, def_height_bounds_and_constructions_3, mul_div_cancel₀ _ h]⟩
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    by_cases h : γ 1 0 * a + γ 1 1 = 0
    · refine ⟨γ 0 0 * a + γ 0 1, fun h0 => hd ?_, by simp [h, def_height_bounds_and_constructions_3]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h0
    · exact ⟨γ 1 0 * a + γ 1 1, h, by simp [h, def_height_bounds_and_constructions_3, mul_div_cancel₀ _ h]⟩
private theorem sylvester_matrix_mulvec_injective {q : K[X]} (hq : q ≠ 0) {e m : ℕ} (hm : q.natDegree ≤ m) (x : Fin e → K)
    (hx : (poly_coeff_matrix_matrix_step_filtration_foundations q e (e + m)).mulVec x = 0) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := charpoly_coeff_vector_truncation.coeff_vector_surjective_charpoly_coeff_vector_truncation_3 x
  rw [charpoly_coeff_vector_truncation.matrix_vec_mul_poly_product q hf] at hx
  have h0 : q * f = 0 := charpoly_coeff_vector_truncation.injective_charpoly_coeff_vector_truncation (charpoly_coeff_vector_truncation.product_degree_bound_charpoly_coeff_vector_truncation_4 hm hf)
    (by simp) (hx.trans (funext fun _ => by simp [charpoly_coeff_vector_truncation.polynomial_logarithmic_cost_expression]))
  rw [(mul_eq_zero.1 h0).resolve_left hq]; funext; simp [charpoly_coeff_vector_truncation.polynomial_logarithmic_cost_expression]
theorem companion_matrix_kernel_trivial {q : K[X]} (hq : q ≠ 0) (e m : ℕ) (hm : q.natDegree ≤ m) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (M := M.tomatroid_structure_entropy_decomposition_determinant_4) (poly_coeff_matrix_matrix_step_filtration_foundations q e (e + m)) ⊥ = ⊥ :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.sub_module_kernel_trivial_of_injective (sylvester_matrix_mulvec_injective hq hm)
theorem submodule_orthogonal_complement_eq_map {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (M := M.tomatroid_structure_entropy_decomposition_determinant_4) (row_vector_from_pair p (e + 1)) ⊥ = matroid_structure_entropy_decomposition_determinant_4.Sub.map (bidiagonal_matrix p.2 (-p.1) e) ⊤ := by
  have hl : C p.2 * X + C (-p.1) ≠ 0 := fun h => hp (Prod.ext (by simpa using congrArg (coeff · 0) h)
    (by simpa using congrArg (coeff · 1) h))
  have h0 : row_vector_from_pair p (e + 1) * bidiagonal_matrix p.2 (-p.1) e = 0 := by
    ext u j
    have e1 : ∀ i : Fin (e + 1), ((i : ℕ) = j + 1 ↔ i = j.succ) := fun i => by simp [Fin.ext_iff]
    have e2 : ∀ i : Fin (e + 1), ((i : ℕ) = j ↔ i = j.castSucc) := fun i => by simp [Fin.ext_iff]
    simp only [Matrix.mul_apply, row_vector_from_pair, bidiagonal_matrix, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, e1, e2,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.val_succ, Fin.val_castSucc, Matrix.zero_apply]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt j.2
    have a1 : e + 1 - 1 - (j + 1) = k := by omega
    have a2 : e + 1 - 1 - j = k + 1 := by omega
    rw [a1, a2]; ring
  have ht : Function.Surjective (row_vector_from_pair p (e + 1)).mulVec := by
    intro c
    by_cases h2 : p.2 = 0
    · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h2)
      exact ⟨Pi.single (Fin.last e) (c () / p.1 ^ e), funext fun ⟨⟩ => by simp [row_vector_from_pair]; field_simp⟩
    · exact ⟨Pi.single 0 (c () / p.2 ^ e), funext fun ⟨⟩ => by simp [row_vector_from_pair]; field_simp⟩
  have hs : ∀ y, (bidiagonal_matrix p.2 (-p.1) e).mulVec y = 0 → y = 0 := fun y hy =>
    sylvester_matrix_mulvec_injective hl natDegree_linear_le y (by rwa [linear_poly_trunc_eq] at hy)
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_module_image_of_kernel_splitting h0 (charpoly_coeff_vector_truncation.kernel_image_factorization h0 hs ht (by simp))
theorem pairwise_distinct_eigenvalue_matrix_construction {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (reduced_matrix_construction : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ) (e : ℕ) :
    let J : Matrix (Σ v, Fin (q v)) (Fin (e + ∑ v, q v)) K := fun i j => trunc_times_inverse (g i.1) (q i.1) _ i.2 j
    matroid_structure_entropy_decomposition_determinant_4.Sub.map (M := M.tomatroid_structure_entropy_decomposition_determinant_4) J ⊤ = ⊤ ∧
      matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (M := M.tomatroid_structure_entropy_decomposition_determinant_4) J ⊥ = matroid_structure_entropy_decomposition_determinant_4.Sub.map (poly_coeff_matrix_matrix_step_filtration_foundations (∏ v, matrix_row_to_poly (g v) 0 ^ q v) e _) ⊤ := by
  intro J
  have left_kernel_of_one_minus_eps : ∀ x, J.mulVec x = 0 ↔ ∀ v, (trunc_times_inverse (g v) (q v) (e + ∑ w, q w)).mulVec x = 0 := fun x =>
    ⟨fun h v => funext fun i => congrFun h ⟨v, i⟩, fun h => funext fun ⟨v, i⟩ => congrFun (h v) i⟩
  have hex : ∀ x, J.mulVec x = 0 → ∃ y, (poly_coeff_matrix_matrix_step_filtration_foundations (∏ v, matrix_row_to_poly (g v) 0 ^ q v) e (e + ∑ w, q w)).mulVec y = x := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := charpoly_coeff_vector_truncation.coeff_vector_surjective_charpoly_coeff_vector_truncation_3 x
    obtain ⟨u, hu, rfl⟩ := charpoly_coeff_vector_truncation.product_annihilator_factorization hg q reduced_matrix_construction hf ((left_kernel_of_one_minus_eps _).1 hx)
    exact ⟨_, charpoly_coeff_vector_truncation.matrix_vec_mul_poly_product _ hu _⟩
  have h0 : J * poly_coeff_matrix_matrix_step_filtration_foundations (∏ v, matrix_row_to_poly (g v) 0 ^ q v) e (e + ∑ w, q w) = 0 := by
    ext r c
    obtain ⟨u, hu, hc⟩ := charpoly_coeff_vector_truncation.coeff_vector_surjective_charpoly_coeff_vector_truncation_3 (Pi.single c (1 : K))
    have := congrFun ((left_kernel_of_one_minus_eps ((poly_coeff_matrix_matrix_step_filtration_foundations (∏ v, matrix_row_to_poly (g v) 0 ^ q v) e _).mulVec (Pi.single c 1))).2 fun v => by
      rw [hc, charpoly_coeff_vector_truncation.matrix_vec_mul_poly_product _ hu]; exact charpoly_coeff_vector_truncation.product_annihilator_sufficient hg q hu v) r
    rw [Matrix.mulVec_mulVec] at this
    simpa [Matrix.mulVec_single] using this
  exact ⟨matroid_structure_entropy_decomposition_determinant_4.Sub.sub_module_image_top_of_surjective (charpoly_coeff_vector_truncation.surjective_mulvec_from_factorization hex (by simp)),
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_module_image_of_kernel_splitting h0 hex⟩

namespace chain_threshold_structure
variable (Λ : chain_threshold_structure K)
theorem up_then_down_is_id (f : ℕ) (s : OnePoint K) : Λ.up f (Λ.tensor_decomposition_full f s) = s := by
  cases s <;> simp [up, tensor_decomposition_full, (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f) _]
theorem down_then_up_is_id (f : ℕ) (s : OnePoint K) : Λ.tensor_decomposition_full f (Λ.up f s) = s := by
  cases s <;> simp [up, tensor_decomposition_full, (Function.LeftInverse.iterate Λ.φ.symm_apply_apply f) _]
@[simp] theorem down_zero_is_id (s : OnePoint K) : Λ.tensor_decomposition_full 0 s = s := by
  cases s <;> simp [tensor_decomposition_full]
@[simp] theorem down_trivial_group_is_id (f : ℕ) (s : OnePoint K) : (stab_one K).tensor_decomposition_full f s = s := by
  cases s <;> simp [tensor_decomposition_full, stab_one]
theorem up_one_down_succ_eq_down (f : ℕ) (s : OnePoint K) : Λ.up 1 (Λ.tensor_decomposition_full (f + 1) s) = Λ.tensor_decomposition_full f s := by
  have h : ∀ x, Λ.φ (Λ.φ.symm^[f] (Λ.φ.symm x)) = Λ.φ.symm^[f] x := fun x => by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', RingEquiv.apply_symm_apply]
  cases s <;> simp [up, tensor_decomposition_full, h]
theorem down_commutes_with_up (f e : ℕ) (s : OnePoint K) : Λ.tensor_decomposition_full f (Λ.up e s) = Λ.up e (Λ.tensor_decomposition_full f s) := by
  have hc : Function.Commute Λ.φ.symm Λ.φ := fun x => by simp
  cases s <;> simp [up, tensor_decomposition_full, (hc.iterate_iterate f e).eq]
theorem up_one_decomposition (s : OnePoint K) : def_height_bounds_and_constructions_3 (Λ.up 1 s) = (Λ.φ (def_height_bounds_and_constructions_3 s).1, Λ.φ (def_height_bounds_and_constructions_3 s).2) := by
  cases s <;> simp [up, def_height_bounds_and_constructions_3]
end chain_threshold_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
