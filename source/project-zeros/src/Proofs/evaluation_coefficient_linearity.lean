module
public import Proofs.residue_sieve_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.evaluation_coefficient_linearity

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {Φ : Type} {κ m k : ℕ}

private theorem evaluation_additive_evaluation_coefficient_linearity (v : option_int_type) (Z Z' : Fin (m + 1) → ℤ) : filter_transform v (Z + Z') = filter_transform v Z + filter_transform v Z' := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_add (binomial_lower_triangular_matrix m s) Z Z'

private theorem evaluation_subtractive_evaluation_coefficient_linearity (v : option_int_type) (Z Z' : Fin (m + 1) → ℤ) : filter_transform v (Z - Z') = filter_transform v Z - filter_transform v Z' := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_sub (binomial_lower_triangular_matrix m s) Z Z'

private theorem evaluation_smul_evaluation_coefficient_linearity (v : option_int_type) (c : ℤ) (Z : Fin (m + 1) → ℤ) : filter_transform v (c • Z) = c • filter_transform v Z := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_smul (binomial_lower_triangular_matrix m s) c Z

theorem coefficient_extraction_additive (v : option_int_type) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    filter_truncation v i (x + y) = filter_truncation v i x + filter_truncation v i y := by
  funext p
  exact congrFun (evaluation_additive_evaluation_coefficient_linearity v (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

theorem coefficient_extraction_subtractive (v : option_int_type) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    filter_truncation v i (x - y) = filter_truncation v i x - filter_truncation v i y := by
  funext p
  exact congrFun (evaluation_subtractive_evaluation_coefficient_linearity v (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

theorem coefficient_extraction_smul (v : option_int_type) (i : ℕ) (c : ℤ) (x : Φ × Fin (m + 1) → ℤ) :
    filter_truncation v i (c • x) = c • filter_truncation v i x := by
  funext p
  exact congrFun (evaluation_smul_evaluation_coefficient_linearity v c (fun l => x (p.1, l))) p.2

private theorem evaluation_of_extension_some (s : ℤ) (final_assembly_result : k ≤ m) (D : is_norm_on_R2 κ k → ℤ) (φ : Fin κ) (l : Fin (m + 1))
    (hl : (l : ℕ) ≤ k) :
    filter_transform (some s) (fun j => extend_index_set (m := m) k D (φ, j)) l =
      filter_transform (some s) (fun j => D (φ, j)) ⟨l, Nat.lt_succ_of_le hl⟩ := by
  set g : ℕ → ℤ := fun j => if h : j ≤ k then ((j.choose l : ℕ) : ℤ) * s ^ (j - l) * D (φ, ⟨j, Nat.lt_succ_of_le h⟩)
    else 0 with hg
  have h1 : filter_transform (some s) (fun j => extend_index_set (m := m) k D (φ, j)) l = ∑ j : Fin (m + 1), g j := by
    simp only [filter_transform, binomial_power_matrix, Matrix.mulVec, dotProduct, binomial_lower_triangular_matrix, extend_index_set, hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have h2 : filter_transform (some s) (fun j => D (φ, j)) ⟨l, Nat.lt_succ_of_le hl⟩ = ∑ j : Fin (k + 1), g j := by
    simp only [filter_transform, binomial_power_matrix, Matrix.mulVec, dotProduct, binomial_lower_triangular_matrix, hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.lt_succ_iff.mp j.2, ↓reduceDIte]
  rw [h1, h2, Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
  simp only [Finset.mem_range] at hj
  have hjk : ¬ j ≤ k := by omega
  simp only [hg, hjk, ↓reduceDIte]

theorem coefficient_extraction_of_extension_congruent_some (s : ℤ) {i : ℕ} (hi : i ≤ k) (final_assembly_result : k ≤ m) {D D' : is_norm_on_R2 κ k → ℤ}
    (h : filter_truncation (some s) i D = filter_truncation (some s) i D') :
    filter_truncation (some s) i (extend_index_set (m := m) k D) = filter_truncation (some s) i (extend_index_set (m := m) k D') := by
  funext p
  have hl : ((p.2 : Fin (m + 1)) : ℕ) ≤ k := le_trans p.2.2 hi
  have e := congrFun h (p.1, ⟨⟨p.2, Nat.lt_succ_of_le hl⟩, p.2.2⟩)
  simp only [filter_truncation] at e ⊢
  rw [evaluation_of_extension_some s final_assembly_result D p.1 p.2 hl, evaluation_of_extension_some s final_assembly_result D' p.1 p.2 hl]
  exact e

private theorem evaluation_of_extension_none (D : is_norm_on_R2 κ k → ℤ) (φ : Fin κ) (l : Fin (m + 1)) :
    filter_transform none (fun j => extend_index_set (m := m) k D (φ, j)) l =
      if h : m - (l : ℕ) ≤ k then D (φ, ⟨m - l, Nat.lt_succ_of_le h⟩) else 0 := by
  simp only [filter_transform, Function.comp, extend_index_set, Fin.val_rev]
  split_ifs with h1 h2 h2
  · congr 3; omega
  · omega
  · omega
  · rfl

theorem coefficient_extraction_of_extension_none_vanishes {i : ℕ} (hi : i + k < m) (D : is_norm_on_R2 κ k → ℤ) :
    filter_truncation none i (extend_index_set (m := m) k D) = 0 := by
  funext p
  have hl := p.2.2
  simp only [filter_truncation, Pi.zero_apply]
  have hk : ¬ m - ((p.2 : Fin (m + 1)) : ℕ) ≤ k := by omega
  rw [evaluation_of_extension_none]
  simp only [hk, ↓reduceDIte]

theorem coefficient_extraction_of_extension_congruent_none {i : ℕ} (hi : m ≤ i + k) (final_assembly_result : k ≤ m) {D D' : is_norm_on_R2 κ k → ℤ}
    (h : filter_truncation none (i + k - m) D = filter_truncation none (i + k - m) D') :
    filter_truncation none i (extend_index_set (m := m) k D) = filter_truncation none i (extend_index_set (m := m) k D') := by
  funext p
  have hl := p.2.2
  have hlm := p.2.1.2
  simp only [filter_truncation]
  rw [evaluation_of_extension_none, evaluation_of_extension_none]
  by_cases hk : m - ((p.2 : Fin (m + 1)) : ℕ) ≤ k
  · simp only [hk, ↓reduceDIte]
    have e := congrFun h (p.1, ⟨⟨(p.2 : ℕ) - (m - k), by omega⟩, by simp only; omega⟩)
    simp only [filter_truncation, filter_transform, Function.comp, Fin.rev] at e
    have hidx : k - ((p.2 : ℕ) - (m - k)) = m - (p.2 : ℕ) := by omega
    convert e using 3 <;> simp [hidx]
  · simp only [hk, ↓reduceDIte]

end spectral_character_approximation.pairing_pattern_structure.evaluation_coefficient_linearity
