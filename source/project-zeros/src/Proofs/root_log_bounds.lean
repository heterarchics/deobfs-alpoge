module
public import Proofs.product_equivariance_map

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.root_and_log_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem root_inequality_from_power {a T : ℝ} (n : ℕ) (hn : n ≠ 0) (ha : 0 ≤ a) (h : a ^ n ≤ T) : a ≤ T ^ ((n : ℝ)⁻¹) :=
  calc a = (a ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hn).symm
    _ ≤ T ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha n) h (by positivity)

theorem card_congruence_from_kernel_equiv {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ Δ Δ' : Type} (X : product_finite_type → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => f (X o)) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => f' (X o)) := by
  unfold kernel_quotient_path_construction
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem exp_le_nat_from_log_bound {lo : ℝ} {Q : ℕ} (hQ : 0 < (Q : ℝ)) (h : lo ≤ Real.log Q) : Real.exp lo ≤ Q := by
  rw [← Real.exp_log hQ]
  exact Real.exp_le_exp.2 h

end spectral_character_approximation.Base.root_and_log_bounds
