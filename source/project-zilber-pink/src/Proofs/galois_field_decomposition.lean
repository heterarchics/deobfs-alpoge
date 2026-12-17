module
public import Proofs.field_approximation_condition
public import Proofs.field_sieve_construction
public import Proofs.additive_sieve_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

def galois_field_nonempty_condition (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (β : L ≃ₐ[ℚ] L) (T : ℝ), 2 ≤ T → w.supported_by_K_only ≤ T →
    ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : prime_weight_structure) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ c ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.bounded_support_step (lam ^ c) Y → w.field_approximation_condition_field_sieve_construction ω Y₀ (T ^ c)⁻¹ → Real.log Y ≤ T → lam ^ c ≤ ω.Λ → Y ^ n * lam ^ c ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.approximation_structure_field_sieve_construction ω β q n (extract_fin_option j (Set.Ioc lo hi)) (T ^ c) (lam * T ^ c) T⁻¹ (T ^ 4)⁻¹ T⁻¹)

def uniform_nonempty_property (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∀ c₁ : ℕ, ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (β : L ≃ₐ[ℚ] L) (sc : sieve_parameter_context) (g : Parameters), w.scaled_approximation_condition_field_sieve_construction c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], decreasing_truncated_sequence_prop sc.n a → g.consistent_weighting a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.approximation_structure_field_sieve_construction sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def galois_field_decomposition_property (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c c' : ℕ, 1 ≤ c ∧ ∀ (w : main_construction_data_additive_combinatorics_sieve L) (m : ℕ) (ℓ : ℝ) (sc sc₁ : sieve_parameter_context) (g : Parameters) (Lp : ℕ),
    c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ →
    sc₁.G = sc.G → sc₁.lo = sc.lo → sc₁.Y = sc.Y → sc.Y ≤ 4 * sc.lo → w.full_approximation_property_field_sieve_construction c' sc g → w.supported_by_K_only ≤ ℓ →
    Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
    let vr := Real.exp (Lp * g.η)
    let j₀ := g.β * vr
    let wd := j₀ * (m : ℝ) ^ c
    let M := m * wd
    let a := (m : ℝ) ^ 2 * wd
    (m : ℝ) ^ c' ≤ vr → 4 * a ≤ g.β * Real.exp (g.K * g.η) → (m : ℝ) ^ c' ≤ sc.T →
    ∃ (k : ℕ) (r : Fin k → ℝ) (amf_construction : Fin k → flat_sequence g Lp) (iA commuting_subalgebra_def : Fin k → ℕ) (F : Fin k → ℝ → ℝ) (infinite_place_coefficient_data : ℝ),
      0 < k ∧ (k : ℝ) ≤ (m : ℝ) ^ c' ∧ (m : ℝ) / ℓ ^ c ≤ infinite_place_coefficient_data ∧ infinite_place_coefficient_data ≤ m ∧
      (∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2 ∧ (amf_construction α).n ≤ 2 * m ∧ Lp ≤ iA α ∧ iA α ≤ commuting_subalgebra_def α ∧ commuting_subalgebra_def α ≤ g.K) ∧
      (∀ α, r α * a = g.β * Real.exp (commuting_subalgebra_def α * g.η)) ∧
      (∀ α i, iA α ≤ i → i < commuting_subalgebra_def α → (amf_construction α).amf_construction i = 1) ∧ (∀ α i, commuting_subalgebra_def α ≤ i → (amf_construction α).amf_construction i = 0) ∧
      (∀ α, M / c ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ c * M) ∧
      (∀ α, Measurable (F α)) ∧
      (∀ α μ, j₀ ≤ μ → 0 ≤ F α μ ∧ F α μ ≤ min (m : ℝ) (c * M / μ)) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → F α μ' ≤ F α μ + 10) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → μ * F α μ ≤ μ' * F α μ') ∧
      (∀ α μ, j₀ ≤ μ → μ ≤ r α * a → F α μ ≤ (amf_construction α).flat_sequence_weight μ) ∧
      (∀ μ, 2 * j₀ ≤ μ →
        (∑ α, r α) * infinite_place_coefficient_data * smooth_cutoff_kernel (μ / wd) - k * ℓ ^ c ≤ ∑ α, r α * F α (r α * μ) ∧
        ∑ α, r α * (amf_construction α).flat_sequence_weight (r α * μ) ≤ (∑ α, r α) * infinite_place_coefficient_data * smooth_cutoff_kernel (μ / wd) + k * ℓ ^ c) ∧
      ∑ α, r α * (amf_construction α).n ≤ 4 * (∑ α, r α) * infinite_place_coefficient_data + k * ℓ ^ c ∧
      ∀ (proj_to_j_ne h_beta_le_b : L ≃ₐ[ℚ] L) (rho_image_in_ball : ℕ) [NeZero rho_image_in_ball] (int_vec_to_rat : ℕ → ℕ),
        sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ rho_image_in_ball → Real.log rho_image_in_ball ≤ m * ℓ ^ 2 →
        (∀ α, sc.Y * (g.β * sc.T) ^ c' ≤ int_vec_to_rat (amf_construction α).n + 1 ∧ int_vec_to_rat (amf_construction α).n + 1 ≤ rho_image_in_ball ∧
          Real.exp (ℓ ^ c) ≤ int_vec_to_rat (amf_construction α).n + 1) →
        ∀ (approx_condition : ∀ α, w.field_sieve_data sc₁ proj_to_j_ne (int_vec_to_rat (amf_construction α).n + 1) (g.interval_indicator_sum (iA α) (commuting_subalgebra_def α)))
          (JB : ∀ α, w.field_sieve_data sc h_beta_le_b rho_image_in_ball ((amf_construction α).truncated_indicator_sum (iA α))),
          w.multi_sieve_quality approx_condition ((m : ℝ) ^ c') (∑ α, r α * a * Real.log (int_vec_to_rat (amf_construction α).n + 1) + k * a * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹ ∧
          w.multi_sieve_quality JB ((m : ℝ) ^ c') (k * m * M * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹

end additive_combinatorics_sieve.Field.field_galois_approximation
