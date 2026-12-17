module

public import Proofs.evaluation_subspace_matrix
public import Proofs.pi_map_submodule_rank

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.submodule_decomposition

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

def fin_sum_equiv_double (k b : ℕ) : (Fin k × Fin b) ⊕ ((Fin k × Fin (2 * b)) ⊕ (Fin k × Fin b)) ≃ Fin k × Fin (2 * (2 * b)) :=
  ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodSumDistrib _ _ _).symm).trans
    (Equiv.prodSumDistrib _ _ _).symm).trans
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (by ring)))))

theorem fin_sum_equiv_inl_case {k b : ℕ} (v : Fin k) (i : Fin b) :
    fin_sum_equiv_double k b (Sum.inl (v, i)) = (v, ⟨i, by omega⟩) :=
  Prod.ext (by simp [fin_sum_equiv_double]) (Fin.ext (by simp [fin_sum_equiv_double]))

theorem fin_sum_equiv_inr_inl_case {k b : ℕ} (v : Fin k) (j : Fin (2 * b)) :
    fin_sum_equiv_double k b (Sum.inr (Sum.inl (v, j))) = (v, ⟨b + j, by omega⟩) :=
  Prod.ext (by simp [fin_sum_equiv_double]) (Fin.ext (by simp [fin_sum_equiv_double]))

theorem fin_sum_equiv_inr_inr_case {k b : ℕ} (v : Fin k) (j : Fin b) :
    fin_sum_equiv_double k b (Sum.inr (Sum.inr (v, j))) = (v, ⟨b + (2 * b + j), by omega⟩) :=
  Prod.ext (by simp [fin_sum_equiv_double]) (Fin.ext (by simp [fin_sum_equiv_double]))

theorem sub_module_decomposition {k : ℕ} (u : Fin k → h.W.M.F) (b : ℕ) (hu : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (u v) b) :
    ∃ σ : (Fin k × Fin b) ⊕ ((Fin k × Fin (2 * b)) ⊕ (Fin k × Fin b)) ≃ Fin k × Fin (2 * (2 * b)),
      evaluation_subspace h u (2 * b) =
        ((⊥ : h.W.M.Sub (Fin k × Fin b)).sum_submodule ((evaluation_subspace h u b).sum_submodule (⊤ : h.W.M.Sub (Fin k × Fin b)))).map
          (equivalence_permutation_matrix L σ) := by
  refine ⟨fin_sum_equiv_double k b, ?_⟩
  have hbot : ∀ (v : Fin k) (a : ℝ), (b : ℝ) + 1 ≤ a → (u v).step a = ⊥ := fun v a ha =>
    le_bot_iff.mp ((hu v).2.2 ▸ (u v).anti ha)
  have htop : ∀ (v : Fin k) (a : ℝ), a ≤ -(b : ℝ) → (u v).step a = ⊤ := fun v a ha =>
    top_le_iff.mp ((hu v).2.1 ▸ (u v).anti ha)
  have hmid : ∀ j : ℕ, ((2 * b : ℕ) : ℝ) - ((b + j : ℕ) : ℝ) = (b : ℝ) - (j : ℝ) := fun j => by
    push_cast; ring
  rw [reindex_equiv_sum_distrib.equiv_inverse_relation]
  ext x
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_pi_index_mem_iff]
  unfold evaluation_subspace
  constructor
  · intro hx
    rw [matrix_step_filtration_foundations.pi_mem_iff_forall] at hx
    refine ⟨x ∘ fin_sum_equiv_double k b, ?_, by ext p; simp⟩
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup]
    refine ⟨?_, ?_, ?_⟩
    · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot]
      funext ⟨v, i⟩
      have hxi := hx (fin_sum_equiv_double k b (Sum.inl (v, i)))
      rw [fin_sum_equiv_inl_case] at hxi
      rw [hbot v _ (by have := i.isLt; push_cast; linarith [(by exact_mod_cast this : (i : ℝ) + 1 ≤ b)]),
        matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot] at hxi
      exact congrFun hxi ()
    · rw [matrix_step_filtration_foundations.pi_mem_iff_forall]
      rintro ⟨v, j⟩
      have hxj := hx (fin_sum_equiv_double k b (Sum.inr (Sum.inl (v, j))))
      rw [fin_sum_equiv_inr_inl_case] at hxj
      simp only at hxj
      rw [hmid] at hxj
      simpa [fin_sum_equiv_inr_inl_case] using hxj
    · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_top_carrier]
      exact Submodule.mem_top
  · rintro ⟨y, hy, rfl⟩
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot, matrix_step_filtration_foundations.pi_mem_iff_forall] at hy
    obtain ⟨hy0, hy1, -⟩ := hy
    rw [matrix_step_filtration_foundations.pi_mem_iff_forall]
    intro p
    rcases hs : (fin_sum_equiv_double k b).symm p with ⟨v, i⟩ | ⟨v, j⟩ | ⟨v, j⟩
    · have hp : p = fin_sum_equiv_double k b (Sum.inl (v, i)) := (Equiv.symm_apply_eq _).mp hs
      have h0 : y (Sum.inl (v, i)) = 0 := congrFun hy0 (v, i)
      simp only [Function.comp_apply, hs, h0]
      exact Submodule.zero_mem _
    · have hp : p = fin_sum_equiv_double k b (Sum.inr (Sum.inl (v, j))) := (Equiv.symm_apply_eq _).mp hs
      have h1 := hy1 (v, j)
      simp only [Function.comp_apply, hs]
      rw [hp, fin_sum_equiv_inr_inl_case]
      simp only
      rw [hmid]
      exact h1
    · have hp : p = fin_sum_equiv_double k b (Sum.inr (Sum.inr (v, j))) := (Equiv.symm_apply_eq _).mp hs
      simp only [Function.comp_apply, hs]
      rw [hp, fin_sum_equiv_inr_inr_case]
      simp only
      rw [htop v _ (by push_cast; linarith), matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_top_carrier]
      exact Submodule.mem_top

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.submodule_decomposition
