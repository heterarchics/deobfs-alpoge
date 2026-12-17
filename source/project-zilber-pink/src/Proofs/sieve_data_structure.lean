module
public import Proofs.field_sieve_separation
public import Proofs.matroid_field_bridge
public import Proofs.sieve_height_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def weighted_sum_with_integral {σ₀ σ₁ : Type} (n : ℕ) (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁)
    (scaled_ker_projection : L ≃ₐ[ℚ] L) (A₀ : Finset (σ₀ ⊕ σ₁)) (t : ℝ) : ℝ :=
  t * ∑ τ' : L ≃ₐ[ℚ] L, single_weight_integral_sum n (b (some (.inr j), τ')) +
    ∑ m ∈ Finset.range n, (∫ μ in Set.Ioi (0 : ℝ),
      ((b (none, scaled_ker_projection) m μ : ℝ) - b (some (.inr j), scaled_ker_projection) m μ) * min t μ / μ) +
    t * ∑ γ ∈ A₀, ∑ τ' : L ≃ₐ[ℚ] L, single_weight_integral_sum n (b (some γ, τ'))

open Classical in
structure sieve_data_structure_field_galois_approximation (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (n : ℕ) (T poly_bounded_at h_lo_nonneg τ tau_val ε e₁ R B : ℝ) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (scaled_ker_projection : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (k : ℕ) (V : Option (σ₀ ⊕ σ₁) → saturation_set → 𝓞 L)
    (cN : Fin k → ℤ) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k) : Prop where
  hT : 100 ≤ T
  hn : ∀ P ∈ ω.S, n * Real.log P ≤ T
  hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ T
  hb : ∀ i, decreasing_truncated_sequence_prop n (b i)
  homogeneous_approx_bound : 100 ≤ poly_bounded_at
  b_le_approximation : ∀ i m μ, (b i m μ : ℝ) ≤ poly_bounded_at
  he₁ : e₁ ≤ poly_bounded_at
  approx_bound : poly_bounded_at ^ 2 * T ^ 2 + 1 ≤ R
  hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < h_lo_nonneg
  prime_lower_bound : ∀ P ∈ ω.S, h_lo_nonneg ≤ (P : ℝ)
  hint : ∀ m μ, b (some (.inr j), scaled_ker_projection) m μ ≤ b (none, scaled_ker_projection) m μ ∧
    b (none, scaled_ker_projection) (m + 1) μ ≤ b (some (.inr j), scaled_ker_projection) m μ
  hk : 3 ≤ k
  sieve_nonzero_cond : ∀ m μ, (b (none, scaled_ker_projection) m μ : ℝ) - b (some (.inr j), scaled_ker_projection) m μ ≠ 0 → μ ≤ poly_bounded_at ∧
    2 * μ / k ≤ (b (none, scaled_ker_projection) m μ : ℝ) - b (some (.inr j), scaled_ker_projection) m μ ∧
    (b (none, scaled_ker_projection) m μ : ℝ) - b (some (.inr j), scaled_ker_projection) m μ ≤ μ
  heq : ∀ τ', τ' ≠ scaled_ker_projection → b (none, τ') = b (some (.inr j), τ')
  hV : ∀ α, Loc (V α)
  hω : w.monotone_predicate_le ω
  supported_by_k_3 : w.supported_by_K_only ≤ T
  evasion_condition : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n), w.evasion_condition_field_sieve_construction_2 P n τ E V
  hτ : 0 ≤ τ
  tau_le_bound : τ ≤ tau_val
  h_bound_11 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * tau_val ≤ 1 / 2
  hc : Function.Injective cN
  hneg : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1
  nonvanishing_log_representation : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2
  injective_mod_p : ω.weight_exception_sum_bound ε fun P => Function.Injective fun v => (cN v : ZMod P)
  hg : ∀ v, D.g v = toF (modified_weights ((cN v : ℤ) : 𝓞 L))
  hR : ∀ v, (D.R v : ℝ) ≤ R
  hfin : ∀ v, w.finite_step_range_condition (D.z v)
  hD : ∀ v, w.conductor_sum (D.z v) ≤ B
  almost_every : ∀ v, ω.weight_exception_sum_bound ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n),
    w.evasion_condition_field_sieve_construction_2 P n τ E V →
    dist (w.truncated_composition_in_kernel P (D.z v)) (w.omega_is_good.cone_module_from_family P n b
      (update_add_multiple_additive_combinatorics_sieve E (none, scaled_ker_projection) (some (.inr j), scaled_ker_projection) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁
  hε : (k + 2) * ε ≤ 1 / 2
  hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ

end additive_combinatorics_sieve.Field.field_galois_approximation
