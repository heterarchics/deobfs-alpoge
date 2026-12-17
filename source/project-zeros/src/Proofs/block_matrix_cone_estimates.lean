module
public import Proofs.entropy_bound_transform
public import Proofs.sieve_equidistribution_estimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

open Matrix entropy_decomposition_determinant.module_map_teichmuller

private theorem block_matrix_det_one (r : ℕ) (u : ℤ) : (binomial_lower_triangular_matrix r u).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [binomial_lower_triangular_matrix]
  · intro i l hli
    simp [binomial_lower_triangular_matrix, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

private def block_diag_submatrix_block_matrix_cone_estimates (Φ : Type) [DecidableEq Φ] (r : ℕ) (u : ℤ) :
    Matrix (Φ × Fin (r + 1)) (Φ × Fin (r + 1)) ℤ :=
  (Matrix.blockDiagonal fun _ : Φ => binomial_lower_triangular_matrix r u).submatrix Prod.swap Prod.swap

private theorem block_diag_submatrix_det_one (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) :
    (block_diag_submatrix_block_matrix_cone_estimates Φ r u).det = 1 := by
  have h := Matrix.det_submatrix_equiv_self (Equiv.prodComm Φ (Fin (r + 1)))
    (Matrix.blockDiagonal fun _ : Φ => binomial_lower_triangular_matrix r u)
  rw [block_diag_submatrix_block_matrix_cone_estimates, show (Prod.swap : Φ × Fin (r + 1) → Fin (r + 1) × Φ) = Equiv.prodComm Φ (Fin (r + 1)) from rfl, h,
    Matrix.det_blockDiagonal]
  simp [block_matrix_det_one]

private theorem block_matrix_vec_mul_eq_shift {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r N : ℕ} (u : ℤ)
    (Z : Φ × Fin (r + 1) → ZMod N) (φ : Φ) (i : Fin (r + 1)) :
    ((block_diag_submatrix_block_matrix_cone_estimates Φ r u).map (Int.cast : ℤ → ZMod N) *ᵥ Z) (φ, i) = binomial_power_matrix (u : ZMod N) (fun l => Z (φ, l)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, block_diag_submatrix_block_matrix_cone_estimates, Matrix.map_apply,
    Matrix.submatrix_apply, Prod.swap, Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single φ]
  · simp [binomial_power_matrix, binomial_lower_triangular_matrix, Matrix.mulVec, dotProduct]
  · intro φ' _ h
    simp [Ne.symm h]
  · simp

private theorem unit_matrix_preserves_nonvanishing {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} [NeZero N]
    {E : product_finite_type → σ → ZMod N} (hE : uniform_random_variable E) (M : Matrix σ σ (ZMod N)) (hM : IsUnit M.det) :
    uniform_random_variable fun ω => M *ᵥ E ω :=
  independent_family_measure.indep_equiv_map hE
    { toFun := fun z => M *ᵥ z
      invFun := fun z => M⁻¹ *ᵥ z
      left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
      right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }

private theorem block_matrix_det_one_mod_N (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) (N : ℕ) :
    ((block_diag_submatrix_block_matrix_cone_estimates Φ r u).map (Int.cast : ℤ → ZMod N)).det = 1 := by
  rw [show (block_diag_submatrix_block_matrix_cone_estimates Φ r u).map (Int.cast : ℤ → ZMod N) = (Int.castRingHom (ZMod N)).mapMatrix (block_diag_submatrix_block_matrix_cone_estimates Φ r u)
    from rfl, ← RingHom.map_det, block_diag_submatrix_det_one, map_one]

private theorem cone_product_eq_matrix_action {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
    {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (a : Φ → mono_data r) (ha : ∀ φ i, decreasing_truncated_sequence_prop n (a φ i))
    {E : product_finite_type → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : uniform_random_variable E) (u : ℤ) :
    (span_of_finset_pairwise Finset.univ fun φ => Cone.cone_module_from_family S n (a φ) fun ω => binomial_power_matrix (u : ZMod (p ^ n)) fun l => E ω (φ, l)) =
      Cone.cone_module_from_family S n (fun q => a q.1 q.2) fun ω => (block_diag_submatrix_block_matrix_cone_estimates Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω := by
  have hF : uniform_random_variable fun ω => (block_diag_submatrix_block_matrix_cone_estimates Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω :=
    unit_matrix_preserves_nonvanishing hE _ (by rw [block_matrix_det_one_mod_N]; exact isUnit_one)
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ :=
    S.existence_orthogonal_cone_family (E := fun q ω => ((block_diag_submatrix_block_matrix_cone_estimates Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω) q) hF
  have hu : ∀ q : Φ × Fin (r + 1), mollifier_function_construction S n (a q.1 q.2)
      (fun ω => ((block_diag_submatrix_block_matrix_cone_estimates Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω) q) ∈ ℒ :=
    fun q => hmem q _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone S (ha q.1 q.2))
  rw [Cone.cone_module_from_family, convex_set_exists.finset_sum_fubini hu]
  refine finset_sum_congr_modular_pair_constructions fun φ _ => ?_
  rw [Cone.cone_module_from_family]
  refine finset_sum_congr_modular_pair_constructions fun i _ => ?_
  simp only [block_matrix_vec_mul_eq_shift]

theorem cone_inequality_via_matrix {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (n : ℕ) {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {r : ℕ} (a : Φ → mono_data r) (ha : ∀ φ i, decreasing_truncated_sequence_prop n (a φ i)) {s : ℕ → ℝ → ℝ≥0} (hs : decreasing_truncated_sequence_prop n s)
    (hle : ∀ φ i m μ, a φ i m μ ≤ s m μ) {E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) (u : ℤ)
    {Γ : Type} {V : product_finite_type → Γ} (hV : Loc V) :
    inner_product_form (sieve_equidistribution.conditional_main_term (w := w) P n a E (some u)) (kernel_quotient_path_construction (w.core P).W' V) ≤
      inner_product_form (Cone.cone_module_from_family (w.sys P hP) n (fun _ => s) E) (kernel_quotient_path_construction (w.core P).W' V) := by
  have h_log_height : sieve_equidistribution.conditional_main_term (w := w) P n a E (some u) = Cone.cone_module_from_family (w.sys P hP) n (fun q => a q.1 q.2)
      fun ω => (block_diag_submatrix_block_matrix_cone_estimates Φ r u).map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) *ᵥ E ω := by
    simp only [sieve_equidistribution.conditional_main_term, hP, ↓reduceDIte]
    exact cone_product_eq_matrix_action (w.sys P hP) a ha hE u
  rw [h_log_height]
  have key := spectral_character_approximation.jacobian_chart_compatibility_lifting.matrix_transform_entropy_bound (w.sys P hP) (fun q => ha q.1 q.2) hs (fun q => hle q.1 q.2) (block_diag_submatrix_block_matrix_cone_estimates Φ r u)
    (by rw [block_diag_submatrix_det_one, Int.cast_one]; exact isUnit_one) hE hV
  exact key

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates
