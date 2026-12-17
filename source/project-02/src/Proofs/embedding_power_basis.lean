module
public import Proofs.power_basis_height_bound

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module

variable {K : Type*} [Field K] [NumberField K] {θ : K}

private theorem power_basis_span_top (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    Submodule.span ℚ (Set.range fun i : Fin (finrank ℚ K) => θ ^ (i : ℕ)) = ⊤ := by
  have hd : (minpoly ℚ θ).natDegree = finrank ℚ K := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ θ), hθ,
      IntermediateField.finrank_top']
  have hli := linearIndependent_pow (K := ℚ) θ
  rw [hd] at hli
  exact hli.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)

private theorem mixed_embeddings_span_full (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    Submodule.span ℝ (Set.range fun i : Fin (finrank ℚ K) => mixedEmbedding K (θ ^ (i : ℕ))) =
      ⊤ := by
  set W := Submodule.span ℝ
    (Set.range fun i : Fin (finrank ℚ K) => mixedEmbedding K (θ ^ (i : ℕ)))
  have hK : ∀ y : K, mixedEmbedding K y ∈ W := by
    intro y
    have hy : y ∈ Submodule.span ℚ (Set.range fun i : Fin (finrank ℚ K) => θ ^ (i : ℕ)) := by
      rw [power_basis_span_top hθ]
      exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => simpa using W.add_mem hx hy
    | smul q x _ hx =>
      have h := map_ratCast_smul (mixedEmbedding K) ℚ ℝ q x
      rw [Rat.cast_id] at h
      rw [h]
      exact W.smul_mem _ hx
  rw [eq_top_iff, ← (latticeBasis K).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [latticeBasis_apply]
  exact hK _

theorem embeddings_span_power_basis_alias : embeddings_span_power_basis := by
  intro K _ _ θ hθ z hz
  let x : mixedSpace K := (fun w => (z w.1).re, fun w => z w.1)
  have hx : x ∈ Submodule.span ℝ
      (Set.range fun i : Fin (finrank ℚ K) => mixedEmbedding K (θ ^ (i : ℕ))) := by
    rw [mixed_embeddings_span_full hθ]
    exact Submodule.mem_top
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
  refine ⟨r, fun w => ?_⟩
  by_cases hw : w.IsReal
  · have h := congrArg (fun y : mixedSpace K => ((y.1 ⟨w, hw⟩ : ℝ) : ℂ)) hr
    simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply,
      mixedEmbedding_apply_isReal, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
      embedding_of_isReal_apply, x] at h
    rw [show z w = ((z w).re : ℂ) from Complex.ext (by simp) (by simpa using hz w hw), ← h]
    simp only [map_pow]
  · have hc : w.IsComplex := not_isReal_iff_isComplex.1 hw
    have h := congrArg (fun y : mixedSpace K => y.2 ⟨w, hc⟩) hr
    simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply,
      mixedEmbedding_apply_isComplex, Complex.real_smul, x] at h
    simp only [← h, map_pow]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition
