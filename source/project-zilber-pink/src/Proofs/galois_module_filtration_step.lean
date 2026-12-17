import Mathlib
import Proofs.adic_filtration_galois

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem galois_module_step (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) (i : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ energy_vector K M v α i)
    (pred_trace : ∑ τ : Gal(M/K), multiplicative_action_instance K M (v.adicCompletion K) τ x ∈ energy_vector K M v α (i + 1)) :
    ∃ y ∈ energy_vector K M v α i, x - (y - multiplicative_action_instance K M (v.adicCompletion K) σ y) ∈ energy_vector K M v α (i + 1) := by
  classical
  obtain ⟨B, hB, h_det_bound⟩ := adic_tensor_basis_and_valuation_characterization (v := v) α hα
  have hact : ∀ ρ τ : Gal(M/K), multiplicative_action_instance K M (v.adicCompletion K) ρ (B τ) = B (ρ * τ) := by
    intro ρ τ
    rw [hB, hB, tensor_action_on_pure_tensor, AlgEquiv.mul_apply]
  have hxi : ∀ τ, Valued.v (B.repr x τ) ≤ to_with_zero_multiplicative_neg i := (h_det_bound i x).1 hx
  set S : v.adicCompletion K := ∑ τ, B.repr x τ with hS
  have hsum : ∑ ρ : Gal(M/K), multiplicative_action_instance K M (v.adicCompletion K) ρ x = S • ∑ μ, B μ := by
    conv_lhs => rw [← B.sum_repr x]
    simp only [map_sum, map_smul, hact]
    rw [Finset.sum_comm, hS, Finset.sum_smul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)
  have h_span_eq_germ_submodule : Valued.v S ≤ to_with_zero_multiplicative_neg (i + 1) := by
    have h1 := (h_det_bound (i + 1) _).1 pred_trace 1
    rw [hsum] at h1
    simpa [Finsupp.single_apply] using h1
  have hk : ∀ τ : Gal(M/K), ∃ k : ℕ, σ ^ k = τ := fun τ =>
    (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr (hσ τ))
  choose k hk using hk
  set Y := ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ j) with h_y_def_4
  have hY : multiplicative_action_instance K M (v.adicCompletion K) σ Y =
      ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)) := by
    simp only [h_y_def_4, map_sum, map_smul, hact, pow_succ']
  have reduce_polynomial_identity_to_S : ∀ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ j) -
      ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)) =
      B.repr x τ • B 1 - B.repr x τ • B τ := by
    intro τ
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun j => B.repr x τ • B (σ ^ j)),
      pow_zero, hk τ]
  have key : x - (-Y - multiplicative_action_instance K M (v.adicCompletion K) σ (-Y)) = S • B 1 := by
    rw [map_neg, hY]
    calc x - (-Y - -∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)))
        = x + (Y - ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1))) := by abel
      _ = x + ∑ τ, (B.repr x τ • B 1 - B.repr x τ • B τ) := by
        rw [h_y_def_4, ← Finset.sum_sub_distrib]
        simp only [reduce_polynomial_identity_to_S]
      _ = S • B 1 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← hS, B.sum_repr]
        abel
  refine ⟨-Y, ?_, ?_⟩
  · refine neg_mem (sum_mem fun τ _ => sum_mem fun j _ => ?_)
    apply AddSubgroup.subset_closure
    refine ⟨B.repr x τ, σ ^ j, hxi τ, ?_⟩
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · rw [key]
    apply AddSubgroup.subset_closure
    refine ⟨S, 1, h_span_eq_germ_submodule, ?_⟩
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
