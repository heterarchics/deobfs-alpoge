module
public import Proofs.dual_derivations_transcendence

@[expose] public section

namespace bounded_height_framework.V.derivation_logarithmic_matrix

variable {K : Type} [Field K] [CharZero K]

noncomputable def derivation_log_derivative_matrix {ι μ : Type} (d : μ → Derivation ℚ K K) (u : ι → K) : Matrix ι μ K :=
  Matrix.of fun i j => d j (u i) / u i

theorem derivation_matrix_update_row {ι μ m : Type} [DecidableEq m] (d : μ → Derivation ℚ K K) (u : ι → K) (B : m → ι)
    (k : m) (i : ι) :
    derivation_log_derivative_matrix d (u ∘ Function.update B k i) = (derivation_log_derivative_matrix d (u ∘ B)).updateRow k (derivation_log_derivative_matrix d u i) := by
  ext k' j
  by_cases h : k' = k
  · subst h
    simp [derivation_log_derivative_matrix]
  · simp [derivation_log_derivative_matrix, h]

theorem cramer_row_expansion {s : ℕ} (M : Matrix (Fin s) (Fin s) K) (hM : M.det ≠ 0) (r : Fin s → K)
    (j : Fin s) : ∑ k, (M.updateRow k r).det / M.det * M k j = r j := by
  have h := congrFun (Matrix.mulVec_cramer M.transpose r) j
  have h2 : ∀ k, (M.transpose.updateCol k r).det = (M.updateRow k r).det := fun k => by
    rw [Matrix.updateCol_transpose, Matrix.det_transpose]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.cramer_apply, h2, Pi.smul_apply, smul_eq_mul,
    Matrix.det_transpose] at h
  calc ∑ k, (M.updateRow k r).det / M.det * M k j = (∑ k, M k j * (M.updateRow k r).det) / M.det := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = r j := by rw [h]; field_simp

theorem sum_smul_deriv_apply {μ : Type} [Fintype μ] (C : μ → K) (D : μ → Derivation ℚ K K) (y : K) :
    (∑ j, C j • D j) y = ∑ j, C j * D j y := by
  classical
  refine Finset.induction_on (Finset.univ : Finset μ) (by simp) ?_
  intro j t hj ih
  rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

theorem block_matrix_det_factorization {c s : ℕ} (M : Matrix (Fin c ⊕ Fin s) (Fin c ⊕ Fin s) K)
    (N : Matrix (Fin c ⊕ Fin s) (Fin c) K) (L L' : Matrix (Fin c ⊕ Fin s) (Fin s) K) (L₀ : Matrix (Fin s) (Fin s) K)
    (C : Matrix (Fin c) (Fin s) K) (hL : L = L' * L₀) (hM : ∀ i a, M i (Sum.inl a) = N i a + ∑ j, C a j * L i j)
    (hM' : ∀ i j, M i (Sum.inr j) = L i j) :
    M.det = (Matrix.of fun i => Sum.elim (N i) (L' i)).det * L₀.det := by
  have key : M = (Matrix.of fun i => Sum.elim (N i) (L' i)) * Matrix.fromBlocks 1 0 (L₀ * C.transpose) L₀ := by
    ext i j
    cases j with
    | inl a =>
      rw [hM, hL]
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.one_apply, Matrix.transpose_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
        Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    | inr j =>
      rw [hM', hL]
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
  rw [key, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

theorem matrix_det_in_valuation_subring_derivation_logarithmic_matrix {n : Type} [Fintype n] [DecidableEq n] (O : ValuationSubring K) (X : Matrix n n K)
    (h : ∀ i j, X i j ∈ O) : X.det ∈ O := by
  have hX : X = (Matrix.of fun i j => (⟨X i j, h i j⟩ : O)).map O.subtype := by
    ext i j
    rfl
  rw [hX, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact SetLike.coe_mem _

theorem opaque_self_reference_theorem : integrality_from_wronskian_implication := by
  intro place K _ _ κ hfg c s δ D hδ hD ξ B₀ h₀
  change (derivation_log_derivative_matrix D (ξ ∘ B₀)).det ≠ 0 at h₀
  by_contra hρ
  have h_adjoin_property : (Algebra.adjoin κ (Set.range fun B : Fin s → Fin c ⊕ Fin s =>
      determinant_ratio D (ξ ∘ B) / determinant_ratio D (ξ ∘ B₀))).FG := by
    classical
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
    exact Subalgebra.fg_adjoin_finset _
  obtain ⟨O, a_in_o, h_valuation_8, hO⟩ := place K κ hfg _ h_adjoin_property _ hρ
  choose E e_witness h_existence using fun a => hO (δ a) (hδ a)
  choose C hC using fun a => (Submodule.mem_span_range_iff_exists_fun K).1 (hD (E a) (e_witness a))
  have det_bound_divisibility := block_matrix_det_factorization (derivation_log_derivative_matrix (Sum.elim δ D) ξ) (Matrix.of fun i a => (δ a - E a) (ξ i) / ξ i) (derivation_log_derivative_matrix D ξ)
    (Matrix.of fun i k => ((derivation_log_derivative_matrix D (ξ ∘ B₀)).updateRow k (derivation_log_derivative_matrix D ξ i)).det / (derivation_log_derivative_matrix D (ξ ∘ B₀)).det)
    (derivation_log_derivative_matrix D (ξ ∘ B₀)) (Matrix.of C)
    (by
      ext i j
      rw [Matrix.mul_apply]
      exact (cramer_row_expansion _ h₀ (derivation_log_derivative_matrix D ξ i) j).symm)
    (by
      intro i a
      simp only [derivation_log_derivative_matrix, Matrix.of_apply, Sum.elim_inl]
      rw [← hC a, Derivation.sub_apply, sum_smul_deriv_apply, sub_div, Finset.sum_div]
      simp only [mul_div_assoc]
      ring)
    (fun i j => rfl)
  have hmem : (Matrix.of fun i => Sum.elim (fun a => (δ a - E a) (ξ i) / ξ i)
      (fun k => ((derivation_log_derivative_matrix D (ξ ∘ B₀)).updateRow k (derivation_log_derivative_matrix D ξ i)).det / (derivation_log_derivative_matrix D (ξ ∘ B₀)).det)).det ∈ O := by
    refine matrix_det_in_valuation_subring_derivation_logarithmic_matrix O _ fun i j => ?_
    cases j with
    | inl a => exact h_existence a (ξ i)
    | inr k =>
      refine a_in_o _ (Algebra.subset_adjoin ⟨Function.update B₀ k i, ?_⟩)
      change (derivation_log_derivative_matrix D (ξ ∘ Function.update B₀ k i)).det / (derivation_log_derivative_matrix D (ξ ∘ B₀)).det = _
      rw [derivation_matrix_update_row]
      rfl
  apply h_valuation_8
  change (derivation_log_derivative_matrix (Sum.elim δ D) ξ).det / (derivation_log_derivative_matrix D (ξ ∘ B₀)).det ∈ O
  rw [det_bound_divisibility, mul_div_cancel_right₀ _ h₀]
  exact hmem

end bounded_height_framework.V.derivation_logarithmic_matrix
