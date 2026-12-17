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

theorem galois_coherence_step (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) (i : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ energy_vector K M v α i) (h_val_ge_one : multiplicative_action_instance K M (v.adicCompletion K) σ x - x ∈ energy_vector K M v α (i + 1)) :
    ∃ y ∈ energy_vector K M v α i, x - ∑ τ : Gal(M/K), multiplicative_action_instance K M (v.adicCompletion K) τ y ∈ energy_vector K M v α (i + 1) := by
  classical
  obtain ⟨B, hB, h_det_bound⟩ := adic_tensor_basis_and_valuation_characterization (v := v) α hα
  set c := B.repr x with hc
  have h_base_tag_mul : ∀ ρ τ : Gal(M/K), multiplicative_action_instance K M (v.adicCompletion K) ρ (B τ) = B (ρ * τ) := by
    intro ρ τ
    rw [hB, hB, tensor_action_on_pure_tensor, AlgEquiv.mul_apply]
  have hact : multiplicative_action_instance K M (v.adicCompletion K) σ x = ∑ ρ : Gal(M/K), c (σ⁻¹ * ρ) • B ρ := by
    conv_lhs => rw [← B.sum_repr x]
    rw [map_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft σ) (fun ρ => c (σ⁻¹ * ρ) • B ρ)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, h_base_tag_mul]
    simp [Equiv.coe_mulLeft, inv_mul_cancel_left, hc]
  have h_divisibility_7 : ∀ ρ : Gal(M/K), B.repr (multiplicative_action_instance K M (v.adicCompletion K) σ x) (σ * ρ) = c ρ := by
    intro ρ
    rw [hact, B.repr_sum_self]
    simp
  have h1 : ∀ ρ : Gal(M/K), Valued.v (c ρ - c (σ * ρ)) ≤ to_with_zero_multiplicative_neg (i + 1) := by
    intro ρ
    have := (h_det_bound (i + 1) _).1 h_val_ge_one (σ * ρ)
    rw [map_sub, Finsupp.sub_apply, h_divisibility_7] at this
    exact this
  have house_pow_le_pow_house : ∀ k : ℕ, Valued.v (c (σ ^ k) - c 1) ≤ to_with_zero_multiplicative_neg (i + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e1 : c (σ ^ (k + 1)) - c 1 = -(c (σ ^ k) - c (σ * σ ^ k)) + (c (σ ^ k) - c 1) := by
        rw [pow_succ']; ring
      rw [e1]
      refine Valuation.map_add_le _ ?_ ih
      rw [Valuation.map_neg]
      exact h1 _
  have cubic_diophantine_bound_for_helper_fn : ∀ τ : Gal(M/K), Valued.v (c τ - c 1) ≤ to_with_zero_multiplicative_neg (i + 1) := by
    intro τ
    have hτ : τ ∈ Submonoid.powers σ := (mem_powers_iff_mem_zpowers).2 (hσ τ)
    obtain ⟨k, rfl⟩ := hτ
    exact house_pow_le_pow_house k
  have hsum : ∑ τ : Gal(M/K), multiplicative_action_instance K M (v.adicCompletion K) τ (c 1 • B 1) =
      ∑ τ : Gal(M/K), (fun _ => c 1) τ • B τ := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, h_base_tag_mul, mul_one]
  refine ⟨c 1 • B 1, ?_, ?_⟩
  · rw [h_det_bound]
    intro τ
    rw [map_smul, B.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact (h_det_bound i x).1 hx 1
    · simp
  · rw [hsum, h_det_bound]
    intro τ
    rw [map_sub, Finsupp.sub_apply, B.repr_sum_self]
    exact cubic_diophantine_bound_for_helper_fn τ

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
