import Proofs.scalar_extension_lattices

open scoped Kronecker
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.rank_preservation
open entropy_decomposition_determinant Matrix

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq ι]

def block_diagonal_matrix_matrix_step_filtration_foundations (ι : Type) [DecidableEq ι] (v : n → K) : Matrix ι (ι × n) K :=
  Matrix.of fun k i => if k = i.1 then v i.2 else 0

def filter_structure_shift_lift_convexity (X : M.Sub (ι × n)) (T : Matrix n n K) : Prop :=
  X.map ((1 : Matrix ι ι K) ⊗ₖ T) ≤ X

theorem submodule_map_add_subadditive {κ μ : Type} [Fintype κ] [Fintype μ] (t t' : Matrix κ μ K) (X : M.Sub μ) :
    X.map (t + t') ≤ X.map t ⊔ X.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mulVec_add_2]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem submodule_map_smul_monotone {κ μ : Type} [Fintype κ] [Fintype μ] (s : K) (t : Matrix κ μ K) (X : M.Sub μ) :
    X.map (s • t) ≤ X.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_toLin_smul_apply]
  exact Submodule.smul_mem _ s ⟨x, hx, rfl⟩

theorem submodule_stability_identity [DecidableEq n] (X : M.Sub (ι × n)) : filter_structure_shift_lift_convexity X 1 := by
  rw [filter_structure_shift_lift_convexity, one_kronecker_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

theorem filter_structure_shift_lift_convexity.add {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : filter_structure_shift_lift_convexity X T) (h' : filter_structure_shift_lift_convexity X T') :
    filter_structure_shift_lift_convexity X (T + T') := by
  rw [filter_structure_shift_lift_convexity, kronecker_add]
  exact (submodule_map_add_subadditive _ _ X).trans (sup_le h h')

theorem filter_structure_shift_lift_convexity.smul {X : M.Sub (ι × n)} {T : Matrix n n K} (h : filter_structure_shift_lift_convexity X T) (s : K) : filter_structure_shift_lift_convexity X (s • T) := by
  rw [filter_structure_shift_lift_convexity, kronecker_smul]
  exact (submodule_map_smul_monotone s _ X).trans h

theorem eigenvalue_sub_mul_compat {a b c : Type} [Fintype b] (T : Matrix a b K) (T' : Matrix b c K) :
    (1 : Matrix ι ι K) ⊗ₖ (T * T') = ((1 : Matrix ι ι K) ⊗ₖ T) * ((1 : Matrix ι ι K) ⊗ₖ T') := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem filter_structure_shift_lift_convexity.mul {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : filter_structure_shift_lift_convexity X T) (h' : filter_structure_shift_lift_convexity X T') :
    filter_structure_shift_lift_convexity X (T * T') := by
  rw [filter_structure_shift_lift_convexity, eigenvalue_sub_mul_compat, ← matroid_structure_entropy_decomposition_determinant_2.Sub.map_map_composition_hahn_series_coefficients_and_embeddings]
  exact (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ h').trans h

section eigenvalue_decomposition_main_claim
variable {f : ℕ} (V : Matrix (Fin f) n K)

theorem V_mul_identity_eq_diagonal [DecidableEq n] : V * (1 : Matrix n n K) = diagonal (fun _ : Fin f => (1 : K)) * V := by
  rw [Matrix.mul_one, diagonal_one, Matrix.one_mul]

theorem V_mul_mul_eigenvalue {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A * B) = diagonal (fun k => a k * b k) * V := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, diagonal_mul_diagonal]

theorem V_mul_add_eigenvalue {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A + B) = diagonal (fun k => a k + b k) * V := by
  rw [Matrix.mul_add, hA, hB, ← Matrix.add_mul, diagonal_add]

theorem V_mul_smul_eigenvalue (s : K) {A : Matrix n n K} {a : Fin f → K} (hA : V * A = diagonal a * V) :
    V * (s • A) = diagonal (fun k => s * a k) * V := by
  rw [Matrix.mul_smul, hA, ← Matrix.smul_mul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

end eigenvalue_decomposition_main_claim

variable {R : Type} (ρ : R → Matrix n n K) {f : ℕ} (V : Matrix (Fin f) n K) (χ : Fin f → R → K)
  (c : Fin f → Fin f → R)

theorem exists_localizer_at_point [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, filter_structure_shift_lift_convexity X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j))
    (i : Fin f) : ∃ D, filter_structure_shift_lift_convexity X D ∧ V * D = diagonal (Pi.single i (1 : K)) * V := by
  classical
  let g : Fin f → Fin f → K := fun j k => (χ i (c i j) - χ j (c i j))⁻¹ * (χ k (c i j) + -χ j (c i j) * 1)
  have key : ∀ s : Finset (Fin f), ∃ D, filter_structure_shift_lift_convexity X D ∧ V * D = diagonal (fun k => ∏ j ∈ s, g j k) * V := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, submodule_stability_identity X, by simp⟩
    | insert j s hj ih =>
      obtain ⟨D, hD, h_third_2⟩ := ih
      have h1 := V_mul_add_eigenvalue V (hχ (c i j)) (V_mul_smul_eigenvalue V (-χ j (c i j)) (V_mul_identity_eq_diagonal V))
      have h2 := V_mul_mul_eigenvalue V (V_mul_smul_eigenvalue V (χ i (c i j) - χ j (c i j))⁻¹ h1) h_third_2
      refine ⟨_, (((hX _).add ((submodule_stability_identity X).smul _)).smul _).mul hD, h2.trans ?_⟩
      congr 2
      funext k
      rw [Finset.prod_insert hj]
  obtain ⟨D, hD, h_third_2⟩ := key (Finset.univ.erase i)
  refine ⟨D, hD, h_third_2.trans ?_⟩
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same]
    refine Finset.prod_eq_one fun j hj => ?_
    have kernel_nonzero := sub_ne_zero.2 (hc k j (Finset.ne_of_mem_erase hj).symm)
    simp only [g, mul_one, ← sub_eq_add_neg]
    exact inv_mul_cancel₀ kernel_nonzero
  · rw [Pi.single_eq_of_ne hk]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) (by simp [g])

theorem tensor_V_weight_evaluation (x : ι × n → M.W) (k : ι) (i : Fin f) :
    base_tag_true M.W ((1 : Matrix ι ι K) ⊗ₖ V) x (k, i) = base_tag_true M.W (block_diagonal_matrix_matrix_step_filtration_foundations ι (V i)) x k := by
  simp only [mulVec_apply_x, kroneckerMap_apply, block_diagonal_matrix_matrix_step_filtration_foundations, of_apply, one_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

omit [Fintype ι] [Fintype n] in
theorem row_scaling_linearity (s : K) (v : n → K) : block_diagonal_matrix_matrix_step_filtration_foundations ι (fun l => s * v l) = s • block_diagonal_matrix_matrix_step_filtration_foundations ι v := by
  ext k p
  simp only [block_diagonal_matrix_matrix_step_filtration_foundations, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem map_tensor_V_decomposition [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, filter_structure_shift_lift_convexity X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    X.map ((1 : Matrix ι ι K) ⊗ₖ V) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun i => X.map (block_diagonal_matrix_matrix_step_filtration_foundations ι (V i)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup.2 fun i => ⟨x, hx, ?_⟩
    funext k
    exact (tensor_V_weight_evaluation V x k i).symm
  · intro z hz
    have hz' := fun i => matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup.1 hz i
    choose y hy hyz using hz'
    choose D hD h_third_2 using exists_localizer_at_point ρ V χ c X hX hχ hc
    refine ⟨∑ i, base_tag_true M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i),
      Submodule.sum_mem _ fun i _ => hD i ⟨y i, hy i, rfl⟩, ?_⟩
    funext ⟨k, j⟩
    rw [map_sum, Finset.sum_apply]
    have e : ∀ i, base_tag_true M.W ((1 : Matrix ι ι K) ⊗ₖ V) (base_tag_true M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i)) (k, j) =
        (Pi.single i (1 : K) : Fin f → K) j • base_tag_true M.W (block_diagonal_matrix_matrix_step_filtration_foundations ι (V j)) (y i) k := by
      intro i
      have row : (diagonal (Pi.single i (1 : K)) * V) j = fun l => (Pi.single i (1 : K) : Fin f → K) j * V j l :=
        funext fun l => diagonal_mul _ _ _ _
      rw [← mulVec_mul_assoc, ← eigenvalue_sub_mul_compat, h_third_2 i, tensor_V_weight_evaluation, row, row_scaling_linearity, matrix_toLin_smul_apply, Pi.smul_apply]
    simp only [e]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne' hi, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul, hyz j]

theorem rank_sum_decomposition_submodule_stability_eigenvalue_kernel_2 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, filter_structure_shift_lift_convexity X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    finite_strict_complete_distance.neg_log (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) = ∑ i, finite_strict_complete_distance.neg_log (X.map (block_diagonal_matrix_matrix_step_filtration_foundations ι (V i))) := by
  rw [map_tensor_V_decomposition ρ V χ c X hX hχ hc, finite_strict_complete_distance.entropy_pi_eq_sum]

theorem rank_bound_with_kernel (X : M.Sub (ι × n)) {A : Matrix n n K} (hA : V * A = 0) (h_mul_le_11 : filter_structure_shift_lift_convexity X A) :
    finite_strict_complete_distance.neg_log (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) + finite_strict_complete_distance.neg_log (X.map ((1 : Matrix ι ι K) ⊗ₖ A)) ≤ finite_strict_complete_distance.neg_log X := by
  have h := finite_strict_complete_distance.entropy_map_add_comap ((1 : Matrix ι ι K) ⊗ₖ V) X
  have hle : X.map ((1 : Matrix ι ι K) ⊗ₖ A) ≤ X ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T ((1 : Matrix ι ι K) ⊗ₖ V) ⊥ := by
    refine le_inf h_mul_le_11 (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap.1 ?_)
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.map_map_composition_hahn_series_coefficients_and_embeddings, ← eigenvalue_sub_mul_compat, hA, kronecker_zero, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_zero]
  linarith [finite_strict_complete_distance.val_strictMono_2.monotone hle]

theorem rank_bound_factorization_submodule_stability_eigenvalue_kernel {κ : Type} [Fintype κ] (X : M.Sub (ι × n)) {B : Matrix n n K} (C : Matrix n κ K)
    (W : Matrix κ n K) (hB : B = C * W) :
    finite_strict_complete_distance.neg_log (X.map ((1 : Matrix ι ι K) ⊗ₖ B)) ≤ finite_strict_complete_distance.neg_log (X.map ((1 : Matrix ι ι K) ⊗ₖ W)) := by
  rw [hB, eigenvalue_sub_mul_compat, ← matroid_structure_entropy_decomposition_determinant_2.Sub.map_map_composition_hahn_series_coefficients_and_embeddings]
  exact finite_strict_complete_distance.rank_le_of_map _ _

end bounded_height_framework.algebraic_number_theory_minkowski.rank_preservation
