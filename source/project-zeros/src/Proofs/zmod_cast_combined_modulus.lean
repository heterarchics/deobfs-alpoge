module

public import Proofs.sum_type_zmod_gauss
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.convex_finsum_properties
public import Proofs.admissible_density_projection

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.independence_and_le_transport

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.main_sieve_estimate.zmod_sum_type_constructions

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

theorem zmod_cast_roundtrip_eq_id {m n : ℕ} [NeZero n] (h : m = n) (a : ZMod n) : (((a.val : ZMod m)).val : ZMod n) = a := by
  subst h
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem inl_eval (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) (i : σ₁) (l : Fin N) :
    spectral_character_approximation.combined_modulus N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') (Sum.inl i, l) = q (Sum.inl i) := by
  simp [spectral_character_approximation.combined_modulus, right_injections_finset]

omit [DecidableEq σ₁] [DecidableEq σ₀] in
theorem inl_notin (i : σ₁) : (Sum.inl i : σ₁ ⊕ σ₀) ∉ right_injections_finset σ₁ σ₀ := by
  simp [right_injections_finset]

def equiv_sigma1_fin_to_complement (N : ℕ) : σ₁ × Fin N ≃ {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ right_injections_finset σ₁ σ₀} :=
  Equiv.ofBijective (fun k => ⟨(Sum.inl k.1, k.2), inl_notin k.1⟩)
    ⟨fun a b h => by
      have h' := congrArg Subtype.val h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h'
      exact Prod.ext h'.1 h'.2,
    fun k => by
      obtain ⟨⟨a, l⟩, h⟩ := k
      cases a with
      | inl i => exact ⟨(i, l), rfl⟩
      | inr j => exact absurd h (by simp [right_injections_finset])⟩

end spectral_character_approximation.main_sieve_estimate.independence_and_le_transport
