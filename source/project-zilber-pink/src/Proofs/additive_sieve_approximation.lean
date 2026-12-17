module
public import Proofs.sieve_parameter_context
public import Proofs.smooth_cutoff_prime_sum

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def Parameters.consistent_weighting (g : Parameters) (a : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ m, ∀ i < g.K, ∀ μ ∈ g.scaled_indicator i, ∀ μ' ∈ g.scaled_indicator i, a m μ = a m μ') ∧
    ∀ m μ, (∀ i < g.K, μ ∉ g.scaled_indicator i) → a m μ = 0

def CoefficientData.power_param {g : Parameters} (S : CoefficientData g) (hi s : ℝ) (P : ℕ) : ℝ :=
  ∑ i ∈ (Finset.range g.K).filter (fun i : ℕ => 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η)),
    g.η * S.φ i * min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s

def galois_field_nonempty_condition : Prop :=
  ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (T : ℝ), 2 ≤ T → ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : prime_weight_structure) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ c ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.bounded_support_step (lam ^ c) Y → ω.frame_prop_condition Y₀ (T ^ c)⁻¹ → Real.log Y ≤ T → lam ^ c ≤ ω.Λ → Y ^ n * lam ^ c ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.approximation_structure_field_sieve_construction ω q n (extract_fin_option j (Set.Ioc lo hi)) (T ^ c) (lam * T ^ c) T⁻¹ (T ^ 4)⁻¹ T⁻¹)

def uniform_nonempty_property : Prop :=
  ∀ c₁ : ℕ, ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), field_setup c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], decreasing_truncated_sequence_prop sc.n a → g.consistent_weighting a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.approximation_structure_field_sieve_construction sc.ω q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def main_approximation_property_field_galois_approximation : Prop :=
  ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), parameter_constraints_main_result_estimates c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → CoefficientData g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).morphism_structure (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (S α).iterative_join) (R D ε : ℝ), w.multi_sieve_quality J R D ε → 1 ≤ R → R ≤ sc.G → D ≤ sc.G → 0 ≤ ε → ε ≤ 1 →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (minkowski_construction : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ minkowski_construction P) → (∀ P, 0 ≤ minkowski_construction P) →
    ∀ (N : ℕ), sc.T ^ c ≤ N → (N : ℝ) ≤ g.β →
    ∀ (v : σ → ℕ) [∀ α, NeZero (v α)], (∀ α, Real.log (v α) ≤ z) →
    ∀ (X : ∀ k : σ × Fin N, saturation_set → ZMod (q k.1)) (Rx : ∀ k : σ × Fin N, saturation_set → Fin (v k.1)),
      proper_analytic_action_data (fun ω k => (X k ω, Rx k ω)) →
    ∀ ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data w.A, ν.supp = Ps →
      (∀ P ∈ Ps, ν.n P = (w.A.pl P).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ fun k : σ × Fin N =>
        (s k.1 P).toNNReal • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant
          (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1, Rx k ω)))) →
    ∃ y : w.A.M.F, IsRat w.d y ((N * R * sc.T) ^ c) (N * D + (N * R * sc.T) ^ c) ∧
      dist y (w.multi_sieve_apply (fun k : σ × Fin N => J k.1) X) ≤ 2 * (ε + 1 / sc.T) * Real.sqrt (Fintype.card σ * N) ∧
      w.d.corrected_integral_def ν y ≤ N * (D - ∑ P ∈ Ps, Real.log P * ∑ α, ((S α).power_param (hi α) (s α P) P - g.β / sc.T -
          100 * ε * minkowski_construction P * Real.sqrt z)) + (N * R * sc.T * Real.log (g.β * sc.G)) ^ c

def local_uniqueness_property : Prop :=
  ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), parameter_constraints_main_result_estimates c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (S : Option (σ₀ ⊕ σ₁) → CoefficientData g), (∀ α i, (S α).φ i = 1) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (l L : ℕ), (∀ i, l ≤ i → i < l + L → (S none).f i = (S (some (.inr j))).f i + 1) →
      (∀ i, (i < l ∨ l + L ≤ i) → (S none).f i = (S (some (.inr j))).f i) →
      Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (N : ℕ) [NeZero N] (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
      (X : saturation_set → ZMod N) (T₀ : saturation_set → witt_vector_root_data) (T₁ : saturation_set → hp_decomp),
      (Fintype.card witt_vector_root_data : ℝ) ≤ Real.exp sc.T → (Fintype.card hp_decomp : ℝ) ≤ Real.exp sc.T →
      proper_analytic_action_data (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (algebraic_closure_Q_in_C β)] (U : ∀ β, saturation_set → ZMod (algebraic_closure_Q_in_C β)),
      (∀ β, proper_analytic_action_data (U β)) → (∀ a, measurable_wrt (U (.inl a)) T₀) → (∀ b, measurable_wrt (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ algebraic_closure_Q_in_C β ∧ (algebraic_closure_Q_in_C β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → saturation_set → ZMod ((P : ℕ) ^ sc.n), proper_analytic_action_data (fun ω β => E β ω) ∧
        ∀ β, probability_x (fun ω => E β ω ≠ real_span_lie _ (inv_apply_2 (U β)) ω) ≤ sc.τ / 4) →
      (algebraic_closure_Q_in_C (.inr j) : ℝ) * sc.T ^ c ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (u u' : ℤ), u ≡ u' [ZMOD (q₀ : ℕ)] → Real.log (1 + |u|) ≤ sc.T → Real.log (1 + |u'|) ≤ sc.T →
    ∀ (V₀ V₀' : saturation_set → ℤ), Loc V₀ → Loc V₀' →
      probability_x (fun ω => V₀ ω ≠ inv_apply_2 X ω + u * inv_apply_2 (U (.inr j)) ω) ≤ sc.τ / 4 →
      probability_x (fun ω => V₀' ω ≠ inv_apply_2 X ω + u' * inv_apply_2 (U (.inr j)) ω) ≤ sc.τ / 4 →
    ∀ x x' : w.A.M.F,
      w.good_reduction_element sc (fun α => (S α).iterative_join) (fun α => α.elim V₀ fun β => inv_apply_2 (U β)) x →
      w.good_reduction_element sc (fun α => (S α).iterative_join) (fun α => α.elim V₀' fun β => inv_apply_2 (U β)) x' →
      dist ((w.A.pl q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • x)) ((w.A.pl q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • x')) ≤ g.β / sc.T

def galois_field_decomposition_property : Prop :=
  ∃ c c' : ℕ, 1 ≤ c ∧ ∀ (w : main_construction_data_additive_combinatorics_sieve) (m : ℕ) (ℓ : ℝ) (sc sc₁ : sieve_parameter_context) (g : Parameters) (L : ℕ),
    c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ →
    sc₁.G = sc.G → sc₁.lo = sc.lo → sc₁.Y = sc.Y → sc.Y ≤ 4 * sc.lo → parameter_constraints_main_result_estimates c' sc g →
    Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
    let vr := Real.exp (L * g.η)
    let j₀ := g.β * vr
    let wd := j₀ * (m : ℝ) ^ c
    let M := m * wd
    let a := (m : ℝ) ^ 2 * wd
    (m : ℝ) ^ c' ≤ vr → 4 * a ≤ g.β * Real.exp (g.K * g.η) → (m : ℝ) ^ c' ≤ sc.T →
    ∃ (k : ℕ) (r : Fin k → ℝ) (amf_construction : Fin k → flat_sequence g L) (iA commuting_subalgebra_def : Fin k → ℕ) (F : Fin k → ℝ → ℝ) (infinite_place_coefficient_data : ℝ),
      0 < k ∧ (k : ℝ) ≤ (m : ℝ) ^ c' ∧ (m : ℝ) / ℓ ^ c ≤ infinite_place_coefficient_data ∧ infinite_place_coefficient_data ≤ m ∧
      (∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2 ∧ (amf_construction α).n ≤ 2 * m ∧ L ≤ iA α ∧ iA α ≤ commuting_subalgebra_def α ∧ commuting_subalgebra_def α ≤ g.K) ∧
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
      ∀ (rho_image_in_ball : ℕ) [NeZero rho_image_in_ball] (int_vec_to_rat : ℕ → ℕ),
        sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ rho_image_in_ball → Real.log rho_image_in_ball ≤ m * ℓ ^ 2 →
        (∀ α, sc.Y * (g.β * sc.T) ^ c' ≤ int_vec_to_rat (amf_construction α).n + 1 ∧ int_vec_to_rat (amf_construction α).n + 1 ≤ rho_image_in_ball ∧
          Real.exp (ℓ ^ c) ≤ int_vec_to_rat (amf_construction α).n + 1) →
        ∀ (approx_condition : ∀ α, w.field_sieve_data sc₁ (int_vec_to_rat (amf_construction α).n + 1) (g.interval_indicator_sum (iA α) (commuting_subalgebra_def α)))
          (JB : ∀ α, w.field_sieve_data sc rho_image_in_ball ((amf_construction α).truncated_indicator_sum (iA α))),
          w.multi_sieve_quality approx_condition ((m : ℝ) ^ c') (∑ α, r α * a * Real.log (int_vec_to_rat (amf_construction α).n + 1) + k * a * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹ ∧
          w.multi_sieve_quality JB ((m : ℝ) ^ c') (k * m * M * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹

def main_theorem_statement_additive_combinatorics_sieve : Prop :=
  Nonempty main_construction_data_additive_combinatorics_sieve → uniform_nonempty_property → galois_field_decomposition_property → main_approximation_property_field_galois_approximation → local_uniqueness_property →
    ∀ δ : ℝ, δ < 1 / 2 → prime_sum_log_difference_bound δ

end additive_combinatorics_sieve
