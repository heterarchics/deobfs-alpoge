import Mathlib
import Proofs.adic_filtration_galois
import Proofs.adic_completion_convergence

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

private theorem adic_cauchy_completeness (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (j : ℤ)
    (c : ℕ → v.adicCompletion K)
    (hc : ∀ r : ℕ, Valued.v (c (r + 1) - c r) ≤ to_with_zero_multiplicative_neg (j + r)) :
    ∃ s : v.adicCompletion K, ∀ r : ℕ, Valued.v (s - c r) ≤ to_with_zero_multiplicative_neg (j + r) := by
  obtain ⟨π₀, hπ₀⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer K v
  set π : v.adicCompletion K := (π₀ : v.adicCompletion K) with pi_def_eq
  have hπ : Valued.v π = WithZero.exp (-1 : ℤ) := by
    rw [← hπ₀]
    exact IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v π₀
  have pi_ne_zero_2 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have h_val_bound_5 : ∀ n : ℤ, Valued.v (π ^ n) = WithZero.exp (-n) := by
    intro n
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    congr 1
    simp
  obtain ⟨s', hs'⟩ := limit_exists_in_imC v (fun r => π ^ (-j) * c r) (by
    intro r
    rw [← mul_sub, map_mul, h_val_bound_5]
    calc WithZero.exp (-(-j)) * Valued.v (c (r + 1) - c r)
        ≤ WithZero.exp (-(-j)) * to_with_zero_multiplicative_neg (j + r) := by have h := hc r; gcongr
      _ = WithZero.exp (-(r : ℤ)) := by
        rw [to_with_zero_multiplicative_neg, ← WithZero.exp_eq_coe_ofAdd, ← WithZero.exp_add]
        congr 1
        ring)
  refine ⟨π ^ j * s', fun r => ?_⟩
  have hsplit : π ^ j * s' - c r = π ^ j * (s' - π ^ (-j) * c r) := by
    rw [mul_sub, ← mul_assoc, ← zpow_add₀ pi_ne_zero_2]
    simp
  rw [hsplit, map_mul, h_val_bound_5]
  calc WithZero.exp (-j) * Valued.v (s' - π ^ (-j) * c r)
      ≤ WithZero.exp (-j) * WithZero.exp (-(r : ℤ)) := by have h := hs' r; gcongr; exact h
    _ = to_with_zero_multiplicative_neg (j + r) := by
      rw [to_with_zero_multiplicative_neg, ← WithZero.exp_eq_coe_ofAdd, ← WithZero.exp_add]
      congr 1
      ring

theorem tensor_adic_cauchy_completeness (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (j : ℤ)
    (a : ℕ → (v.adicCompletion K ⊗[K] M)) (ha : ∀ r : ℕ, a (r + 1) - a r ∈ energy_vector K M v α (j + r)) :
    ∃ s : (v.adicCompletion K ⊗[K] M), ∀ r : ℕ, s - a r ∈ energy_vector K M v α (j + r) := by
  obtain ⟨B, -, h_det_bound⟩ := adic_tensor_basis_and_valuation_characterization (v := v) α hα
  have hd : ∀ τ : Gal(M/K), ∀ r : ℕ,
      Valued.v (B.repr (a (r + 1)) τ - B.repr (a r) τ) ≤ to_with_zero_multiplicative_neg (j + r) := by
    intro τ r
    have h := (h_det_bound _ _).1 (ha r) τ
    rwa [map_sub, Finsupp.sub_apply] at h
  choose s hs using fun τ : Gal(M/K) =>
    adic_cauchy_completeness v j (fun r => B.repr (a r) τ) (hd τ)
  refine ⟨B.equivFun.symm s, fun r => (h_det_bound _ _).2 fun τ => ?_⟩
  rw [map_sub, Finsupp.sub_apply, ← B.equivFun_apply, LinearEquiv.apply_symm_apply]
  exact hs τ r

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
