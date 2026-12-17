module
public import Proofs.pair_encoding_cone_identity
public import Proofs.sieve_equidistribution_estimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds.pair_encoding_and_cone_identities

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

open Matrix

section Frame

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem elementary_matrix_det_one_pair_encoding_and_cone_identities (r : ℕ) (u : ℤ) : (binomial_lower_triangular_matrix r u).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [binomial_lower_triangular_matrix]
  · intro i l hli
    simp [binomial_lower_triangular_matrix, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

def block_diagonal_swapped_matrix (Φ : Type) [DecidableEq Φ] (r : ℕ) (u : ℤ) : Matrix (Φ × Fin (r + 1)) (Φ × Fin (r + 1)) ℤ :=
  (Matrix.blockDiagonal fun _ : Φ => binomial_lower_triangular_matrix r u).submatrix Prod.swap Prod.swap

theorem swapped_block_det_one (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) : (block_diagonal_swapped_matrix Φ r u).det = 1 := by
  have h := Matrix.det_submatrix_equiv_self (Equiv.prodComm Φ (Fin (r + 1)))
    (Matrix.blockDiagonal fun _ : Φ => binomial_lower_triangular_matrix r u)
  rw [block_diagonal_swapped_matrix, show (Prod.swap : Φ × Fin (r + 1) → Fin (r + 1) × Φ) = Equiv.prodComm Φ (Fin (r + 1)) from rfl, h,
    Matrix.det_blockDiagonal]
  simp [elementary_matrix_det_one_pair_encoding_and_cone_identities]

theorem matrix_vector_mul_coefficient {N : ℕ} (u : ℤ) (Z : Φ × Fin (r + 1) → ZMod N) (φ : Φ) (i : Fin (r + 1)) :
    ((block_diagonal_swapped_matrix Φ r u).map (Int.cast : ℤ → ZMod N) *ᵥ Z) (φ, i) = binomial_power_matrix (u : ZMod N) (fun l => Z (φ, l)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, block_diagonal_swapped_matrix, Matrix.map_apply,
    Matrix.submatrix_apply, Prod.swap, Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single φ]
  · simp [binomial_power_matrix, binomial_lower_triangular_matrix, Matrix.mulVec, dotProduct]
  · intro φ' _ h
    simp [Ne.symm h]
  · simp

theorem mapped_block_det_one_mod (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) (N : ℕ) :
    ((block_diagonal_swapped_matrix Φ r u).map (Int.cast : ℤ → ZMod N)).det = 1 := by
  rw [show (block_diagonal_swapped_matrix Φ r u).map (Int.cast : ℤ → ZMod N) = (Int.castRingHom (ZMod N)).mapMatrix (block_diagonal_swapped_matrix Φ r u)
    from rfl, ← RingHom.map_det, swapped_block_det_one, map_one]

end Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem invertible_matrix_preserves_pair_property {N : ℕ} [NeZero N] {E₁ E₂ : product_finite_type → σ → ZMod N} (h : uniform_random_variable fun o => (E₁ o, E₂ o))
    (M : Matrix σ σ (ZMod N)) (hM : IsUnit M.det) : uniform_random_variable fun o => (M *ᵥ E₁ o, M *ᵥ E₂ o) :=
  independent_family_measure.indep_equiv_map h
    { toFun := fun z => (M *ᵥ z.1, M *ᵥ z.2)
      invFun := fun z => (M⁻¹ *ᵥ z.1, M⁻¹ *ᵥ z.2)
      left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
      right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }

theorem addition_preserves_pair_property {N : ℕ} [NeZero N] {E₁ E₂ : product_finite_type → σ → ZMod N} (h : uniform_random_variable fun o => (E₁ o, E₂ o)) :
    uniform_random_variable fun o => (E₁ o, E₁ o + E₂ o) :=
  independent_family_measure.indep_equiv_map h
    { toFun := fun x => (x.1, x.1 + x.2)
      invFun := fun x => (x.1, x.2 - x.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

theorem cone_product_decomposition (S : zeta_measure_structure D) {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (b : Φ → mono_data r)
    (hb : ∀ φ i, decreasing_truncated_sequence_prop n (b φ i)) {E : product_finite_type → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : uniform_random_variable E) :
    (span_of_finset_pairwise Finset.univ fun φ => Cone.cone_module_from_family S n (b φ) fun o l => E o (φ, l)) =
      Cone.cone_module_from_family S n (fun q => b q.1 q.2) E := by
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := S.existence_orthogonal_cone_family (E := fun q o => E o q) hE
  have hu : ∀ q : Φ × Fin (r + 1), mollifier_function_construction S n (b q.1 q.2) (fun o => E o q) ∈ ℒ :=
    fun q => hmem q _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone S (hb q.1 q.2))
  rw [Cone.cone_module_from_family, convex_set_exists.finset_sum_fubini hu]
  rfl

theorem cone_binary_op_invertible_matrix_identity (S : zeta_measure_structure D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, decreasing_truncated_sequence_prop n (A α))
    (M : Matrix σ σ (ZMod (p ^ n))) (hM : IsUnit M.det) {F₁ F₂ : product_finite_type → σ → ZMod (p ^ n)}
    (h : uniform_random_variable fun o => (F₁ o, F₂ o)) :
    Cone.cone_module_from_family S n A (fun o => M *ᵥ F₁ o) ⊞₂ Cone.cone_module_from_family S n A (fun o => M *ᵥ F₂ o) =
      Cone.cone_module_from_family S n A (fun o => M *ᵥ F₁ o) ⊞₂ Cone.cone_module_from_family S n A (fun o => M *ᵥ (F₁ o + F₂ o)) := by
  rw [cone_convolution_sum_identity S hA (invertible_matrix_preserves_pair_property h M hM)]
  simp only [Matrix.mulVec_add]

theorem binary_op_identity {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (n : ℕ)
    (a : Φ → mono_data r) (ha : ∀ φ, all_satisfy_predicate n (a φ)) {E₁ E₂ : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}
    (h : uniform_random_variable fun o => (E₁ o, E₂ o)) (v : option_int_type) :
    sieve_equidistribution.conditional_main_term (w := w) P n a E₁ v ⊞₂ sieve_equidistribution.conditional_main_term (w := w) P n a E₂ v =
      sieve_equidistribution.conditional_main_term (w := w) P n a E₁ v ⊞₂ sieve_equidistribution.conditional_main_term (w := w) P n a (fun o => E₁ o + E₂ o) v := by
  unfold sieve_equidistribution.conditional_main_term
  split_ifs with h7
  · have h₁ : uniform_random_variable E₁ := independent_family_measure.indep_fst h
    have h₂ : uniform_random_variable E₂ := independent_family_measure.pair_independent_snd h
    have h₃ : uniform_random_variable fun o => E₁ o + E₂ o := independent_family_measure.pair_independent_snd (addition_preserves_pair_property h)
    cases v with
    | none =>
      simp only [cone_family_by_option_int, cone_reversed_coefficients]
      rw [cone_product_decomposition _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₁,
        cone_product_decomposition _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₂,
        cone_product_decomposition _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₃]
      have hA : ∀ q : Φ × Fin (r + 1), decreasing_truncated_sequence_prop n ((a q.1 ∘ Fin.rev) q.2) := fun q => ha q.1 _
      have t1 := cone_convolution_sum_identity (w.sys P h7) hA h
      exact t1
    | some u =>
      simp only [cone_family_by_option_int, cone_with_integer_shift]
      set M := (block_diagonal_swapped_matrix Φ r u).map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) with matrix_def_proof
      have hM : IsUnit M.det := by rw [matrix_def_proof, mapped_block_det_one_mod]; exact isUnit_one
      have key : ∀ E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n),
          (fun φ => Cone.cone_module_from_family (w.sys P h7) n (a φ) fun o => binomial_power_matrix (u : ZMod ((P : ℕ) ^ n)) fun l => E o (φ, l)) =
            fun φ => Cone.cone_module_from_family (w.sys P h7) n (a φ) fun o l => (M *ᵥ E o) (φ, l) := by
        intro E
        funext φ
        congr 1
        funext o l
        rw [matrix_def_proof, matrix_vector_mul_coefficient]
      have hu : ∀ {E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, uniform_random_variable E → uniform_random_variable fun o => M *ᵥ E o :=
        fun hE => independent_family_measure.indep_equiv_map hE
          { toFun := fun z => M *ᵥ z
            invFun := fun z => M⁻¹ *ᵥ z
            left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
            right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }
      have hb : ∀ φ i, decreasing_truncated_sequence_prop n (a φ i) := fun φ i => ha φ i
      rw [key, key, key, cone_product_decomposition _ a hb (hu h₁), cone_product_decomposition _ a hb (hu h₂), cone_product_decomposition _ a hb (hu h₃)]
      have hA : ∀ q : Φ × Fin (r + 1), decreasing_truncated_sequence_prop n (a q.1 q.2) := fun q => ha q.1 q.2
      have t1 := cone_binary_op_invertible_matrix_identity (w.sys P h7) hA M hM h
      exact t1
  · rfl

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds.pair_encoding_and_cone_identities
