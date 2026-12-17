module
public import Proofs.finite_measure_entropy
public import Proofs.height_diophantine_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
open Finset Real NumberField IsDedekindDomain Module bounded_height_framework.V.algebraic_independence_bounding Height
open scoped Pointwise Classical

def entropy_axioms : Prop := ∀ {Ω α β γ : Type} (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ), μ.is_probability_measure_entropy_mutual_information_fundamentals →
  0 ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals X Y ∧ μ.conditional_entropy_entropy_mutual_information_fundamentals X Y ≤ μ.entropy_of_map X ∧ μ.entropy_of_map X ≤ Real.log #(μ.supp.image X) ∧
  (μ.y_determines_x Z Y → μ.conditional_entropy_entropy_mutual_information_fundamentals X Z ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals X Y) ∧ (μ.y_determines_x Y X → μ.conditional_entropy_entropy_mutual_information_fundamentals X Y = 0) ∧
  μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (X ω, Z ω)) Y = μ.conditional_entropy_entropy_mutual_information_fundamentals Z Y + μ.conditional_entropy_entropy_mutual_information_fundamentals X (fun ω => (Y ω, Z ω))

def product_entropy_bound_with_collision (ε κ : ℝ) : Prop := ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂)
  (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.is_probability_measure_entropy_mutual_information_fundamentals → μ₂.is_probability_measure_entropy_mutual_information_fundamentals →
  (μ₁.finset_prod_x μ₂).y_determines_x W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  ((μ₁.finset_prod_x μ₂).indicator_embed W).measure_of_event (fun p => x p.1.1 ≠ x p.2.1) ≤ κ →
  (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => x ω.1) W ≤ ε * (μ₁.conditional_entropy_entropy_mutual_information_fundamentals x al + μ₂.conditional_entropy_entropy_mutual_information_fundamentals y be)

def product_entropy_exists_kappa : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ product_entropy_bound_with_collision ε κ

def product_entropy_small_sum_bound : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : finitely_supported_weighted_measure Ω₁)
  (μ₂ : finitely_supported_weighted_measure Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.is_probability_measure_entropy_mutual_information_fundamentals → μ₂.is_probability_measure_entropy_mutual_information_fundamentals →
  (μ₁.finset_prod_x μ₂).y_determines_x W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  μ₁.conditional_entropy_entropy_mutual_information_fundamentals x al + μ₂.conditional_entropy_entropy_mutual_information_fundamentals y be < Real.exp (-21 / ε) →
  (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => x ω.1) W ≤ ε * (μ₁.conditional_entropy_entropy_mutual_information_fundamentals x al + μ₂.conditional_entropy_entropy_mutual_information_fundamentals y be)

def product_entropy_explicit_bound : Prop := ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : finitely_supported_weighted_measure Ω₁)
  (μ₂ : finitely_supported_weighted_measure Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.is_probability_measure_entropy_mutual_information_fundamentals → μ₂.is_probability_measure_entropy_mutual_information_fundamentals →
  (μ₁.finset_prod_x μ₂).y_determines_x W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  ((μ₁.finset_prod_x μ₂).indicator_embed W).measure_of_event (fun p => x p.1.1 ≠ x p.2.1) ≤ κ →
  (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => x ω.1) W ≤
    κ * (1 - Real.log κ) + κ * Real.log 2 + Real.sqrt κ * (μ₁.conditional_entropy_entropy_mutual_information_fundamentals x al + μ₂.conditional_entropy_entropy_mutual_information_fundamentals y be)

def sumset_entropy_structure : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ κ₁ K₁ : ℝ, 0 < κ₁ ∧ 0 < K₁ ∧ ∀ {Ω₁ Ω₂ α β γ : Type}
  (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ),
  μ₁.is_probability_measure_entropy_mutual_information_fundamentals → μ₂.is_probability_measure_entropy_mutual_information_fundamentals →
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.measure_of_event (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.measure_of_event fun ω => lam ω = l) →
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.measure_of_event (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.measure_of_event fun ω => mu ω = l) →
  (μ₁.finset_prod_x μ₂).y_determines_x W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) →
  (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1 ∨ ∃ Δ : ℕ, 1 ≤ Δ ∧
    κ₁ ≤ ((μ₁.finset_prod_x μ₂).indicator_embed W).measure_of_event (fun p => (Δ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) ∧
    μ₁.expected_value (fun ω => |(X ω : ℝ)|) + μ₂.expected_value (fun ω => |(Y ω : ℝ)|) ≤ K₁ * Δ

def deterministic_function_existence : Prop := ∀ {Ω α β : Type} (μ : finitely_supported_weighted_measure Ω) (T : Ω → α) (V : Ω → β) (E : Ω → Prop) (K γ : ℝ), μ.is_probability_measure_entropy_mutual_information_fundamentals →
  0 < γ → μ.conditional_entropy_entropy_mutual_information_fundamentals T V ≤ K → γ ≤ μ.measure_of_event E →
    ∃ τ : β → α, γ / 2 * Real.exp (-2 * K / γ) ≤ μ.measure_of_event fun ω => E ω ∧ T ω = τ (V ω)

def entropy_axioms_implies_product_small_bound : Prop := entropy_axioms → product_entropy_small_sum_bound
def entropy_axioms_implies_explicit_product_bound : Prop := entropy_axioms → product_entropy_explicit_bound
def product_small_bound_implies_kappa_existence : Prop := product_entropy_small_sum_bound → product_entropy_explicit_bound → product_entropy_exists_kappa
def entropy_axioms_implies_sumset_structure : Prop := entropy_axioms → sumset_entropy_structure
def entropy_axioms_implies_deterministic_existence : Prop := entropy_axioms → deterministic_function_existence

def good_scale_set (X : Finset ℂ) (ν : ℂ → ℝ) (θ : ℝ) (x : ℂ) : Set ℤ :=
  {l | ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ l, ν y ≤ (1 - θ) * ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + 5), ν y}

def good_scale_cardinality_bound : Prop := ∀ (θ : ℝ) (N : ℕ) (X₁ X₂ : Finset ℂ) (ν₁ ν₂ : ℂ → ℝ), 0 < θ → θ < 1 / 4 → 1 ≤ N →
  (∀ y ∈ X₁, 1 / (N : ℝ) ≤ ν₁ y) → (∀ y ∈ X₂, 1 / (N : ℝ) ^ 2 ≤ ν₂ y) → ∑ y ∈ X₁, ν₁ y ≤ 1 → ∑ y ∈ X₂, ν₂ y ≤ 1 →
  (∀ x ∈ X₁, ((good_scale_set X₁ ν₁ θ x).ncard : ℝ) ≤ 5 * Real.log N / θ) ∧
  (∀ x ∈ X₂, ((good_scale_set X₂ ν₂ θ x).ncard : ℝ) ≤ 10 * Real.log N / θ) ∧
  ∀ σ c : ℂ, c ≠ 0 → (#((X₁.image (σ - ·)).filter fun a => a * c ∈ X₂ ∧
    ⌊Real.logb 2 ‖c‖⌋ ∉ Set.image2 (· - ·) (good_scale_set X₂ ν₂ θ (a * c)) (good_scale_set X₁ ν₁ θ (σ - a))) : ℝ) ≤
      36 ^ (15 * Real.log N / Real.log (1 / (2 * θ)))

def sumset_entropy_bound_number_field : Prop := ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ C₀ : ℝ, ∀ (K : Type) [Field K] [NumberField K] (A B C : Finset K)
  (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  C₀ * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) →
  (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => Quotient.mk (log_height_setoid K) ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N

def main_hypothesis_bundle_entropy_axioms_and_sumset_bounds : Prop := entropy_axioms → good_scale_cardinality_bound → sumset_entropy_bound_number_field

namespace galois_descent_data_galois_descent_heights
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)

def sup_exponential_weight (n₀ : HeightOneSpectrum (𝓞 K) → ℤ) (h_setoid : Setoid K) : galois_descent_data_galois_descent_heights K := ⟨A, n₀, ⊤, h_setoid, Setoid.comap Prod.snd h_setoid⟩

def sigma_injective_on_A_prime (σ : galois_descent_data_galois_descent_heights K) : Prop := ∀ a ∈ σ.A', ∀ a' ∈ σ.A', reduce_element P σ.n a = reduce_element P σ.n a' → a = a'

def sigma_density_bound (σ : galois_descent_data_galois_descent_heights K) (R₀ : ℕ) : Prop :=
  #σ.A' * #B * #C ≤ 2 * #((σ.A' ×ˢ B ×ˢ C).filter fun ω => σ.fiber_count_sigma_approximation_and_partition C ω.1 ω.2.2 < R₀)

end galois_descent_data_galois_descent_heights

def decomposition_existence_entropy_axioms_and_sumset_bounds_3 : Prop := entropy_axioms → ∀ (ε κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ₀ : galois_descent_data_galois_descent_heights K), 0 < ε → 0 < κ → κ ≤ 1 / 2 →
  B.Nonempty → C.Nonempty → P.Nonempty → σ₀.valid_basis_conditions P A C →
  ∃ L : Finset (galois_descent_data_galois_descent_heights K), (∀ τ ∈ L, τ.valid_basis_conditions P A C ∧ σ₀.n ≤ τ.n ∧ τ.lam ≤ σ₀.lam ∧ τ.mu ≤ σ₀.mu ∧ τ.F ≤ σ₀.F ∧
      (τ.bad_partition_condition P A B C ε κ R₀ ∨ τ.sigma_injective_on_A_prime P ∨ τ.sigma_density_bound B C R₀)) ∧
    (L : Set (galois_descent_data_galois_descent_heights K)).PairwiseDisjoint galois_descent_data_galois_descent_heights.A' ∧ L.biUnion galois_descent_data_galois_descent_heights.A' = σ₀.A' ∧
    σ₀.ev_join_meet_defect P B C - ε * σ₀.energy_functional P B C - 4 * Real.log 2 / κ ≤ ∑ τ ∈ L, (#τ.A' / #σ₀.A' : ℝ) * τ.ev_join_meet_defect P B C

def noetherian_fiberwise_analysis : Prop := entropy_axioms → ∀ (η κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (N : ℕ) (n₀ : HeightOneSpectrum (𝓞 K) → ℤ)
  (h_setoid : Setoid K) (L : Finset (galois_descent_data_galois_descent_heights K)),
  0 < η → η ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ → A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A →
  (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  Real.log (10 * R₀) ≤ η * Real.log N / 10 → 60 / (κ * η) ≤ Real.log N →
  (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => Quotient.mk h_setoid ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) →
  (∀ a ∈ A, ∀ a' ∈ A, reduce_element P n₀ a = reduce_element P n₀ a') →
  (∀ τ ∈ L, τ.valid_basis_conditions P A C ∧ τ.mu ≤ h_setoid ∧ (τ.sigma_injective_on_A_prime P ∨ τ.sigma_density_bound B C R₀)) →
  (L : Set (galois_descent_data_galois_descent_heights K)).PairwiseDisjoint galois_descent_data_galois_descent_heights.A' → L.biUnion galois_descent_data_galois_descent_heights.A' = A →
  (galois_descent_data_galois_descent_heights.sup_exponential_weight A n₀ h_setoid).ev_join_meet_defect P B C - η / 70 * (galois_descent_data_galois_descent_heights.sup_exponential_weight A n₀ h_setoid).energy_functional P B C - 4 * Real.log 2 / κ ≤
    ∑ τ ∈ L, (#τ.A' / #A : ℝ) * τ.ev_join_meet_defect P B C → False

def existence_of_good_sigma : Prop := entropy_axioms → decomposition_existence_entropy_axioms_and_sumset_bounds_3 → noetherian_fiberwise_analysis → ∀ (η κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (N : ℕ) (h_setoid : Setoid K),
  0 < η → η ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ → A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A →
  (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N → P.Nonempty → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuation_log_val q x = 0) →
  Real.log (10 * R₀) ≤ η * Real.log N / 10 → 60 / (κ * η) ≤ Real.log N →
  (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => Quotient.mk h_setoid ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) →
  ∃ σ : galois_descent_data_galois_descent_heights K, σ.mu ≤ h_setoid ∧ σ.bad_partition_condition P A B C (η / 70) κ R₀

namespace galois_descent_data_galois_descent_heights
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ : galois_descent_data_galois_descent_heights K)

def sigma_bad_spectrum_filter : Finset (HeightOneSpectrum (𝓞 K)) := P.filter fun q =>
  ¬ (∀ a ∈ σ.A', ∀ a' ∈ σ.A', σ.lam.r a a' → valuation_log_val q a = valuation_log_val q a') ∨ ¬ (∀ c ∈ C, ∀ c' ∈ C, σ.mu.r c c' → valuation_log_val q c = valuation_log_val q c')

def sigma_triple_map (ω : K × K × K) : K × Quotient σ.lam × Quotient σ.mu :=
  (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)

def sigma_approximation_condition (q : HeightOneSpectrum (𝓞 K)) (Δ : ℕ) (m : K → ℤ) (K₁ κ₁ : ℝ) : Prop := 1 ≤ Δ ∧
  (∀ c ∈ C, ∀ c' ∈ C, σ.mu.r c c' → m c = m c') ∧
  (σ.C_measure_equals B C).expected_value (fun ω => |(valuation_log_val q ω.2.2 : ℝ) - m ω.2.2|) ≤ K₁ * Δ ∧
  κ₁ ≤ ((σ.C_measure_equals B C).indicator_embed σ.sigma_triple_map).measure_of_event fun p => (Δ : ℤ) ≤ |valuation_log_val q p.1.2.2 - valuation_log_val q p.2.2.2|

def sigma_separation_measure (q : HeightOneSpectrum (𝓞 K)) (Δ R₀ : ℕ) : ℝ :=
  ((σ.C_measure_equals B C).indicator_embed σ.sigma_triple_map).measure_of_event fun p => R₀ ≤ σ.fiber_count_sigma_approximation_and_partition C p.1.1 p.1.2.2 ∧
    (p.1.2.2 = p.2.2.2 ∨ (Δ : ℤ) ≤ 3 * valuation_log_val q (p.2.2.2 / p.1.2.2 - 1))

end galois_descent_data_galois_descent_heights

def existence_of_approximation_parameters_entropy_axioms_and_sumset_bounds : Prop := entropy_axioms → sumset_entropy_structure → ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 →
  ∃ κ₁ K₁ : ℝ, 0 < κ₁ ∧ 0 < K₁ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : galois_descent_data_galois_descent_heights K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuation_log_val q x = 0) → σ.bad_partition_condition P A B C ε κ R₀ →
    ∀ q ∈ σ.sigma_bad_spectrum_filter P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.sigma_approximation_condition B C q Δ m K₁ κ₁

def entropy_quotient : Prop := entropy_axioms → deterministic_function_existence → ∀ ε κ κ₁ K₁ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 0 < κ₁ →
  0 < K₁ → product_entropy_bound_with_collision ε κ → ∃ κ₃ : ℝ, 0 < κ₃ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : galois_descent_data_galois_descent_heights K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuation_log_val q x = 0) → σ.bad_partition_condition P A B C ε κ R₀ →
    ∀ q ∈ σ.sigma_bad_spectrum_filter P C, ∀ (Δ : ℕ) (m : K → ℤ), σ.sigma_approximation_condition B C q Δ m K₁ κ₁ → κ₃ ≤ σ.sigma_separation_measure B C q Δ R₀

def implies_entropy_axioms_and_sumset_bounds : Prop := ∀ (ε κ κ₁ K₁ κ₃ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : galois_descent_data_galois_descent_heights K), 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ →
  B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuation_log_val q x = 0) → σ.mu ≤ log_height_setoid K →
  σ.bad_partition_condition P A B C ε κ R₀ →
  (∀ q ∈ σ.sigma_bad_spectrum_filter P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.sigma_approximation_condition B C q Δ m K₁ κ₁ ∧ κ₃ ≤ σ.sigma_separation_measure B C q Δ R₀) →
  lattice_reduction_core K κ₃ K₁ R₀

def combined_existence_of_parameters : Prop := ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 →
  product_entropy_bound_with_collision ε κ → ∃ κ₃ K₁ : ℝ, 0 < κ₃ ∧ 0 < K₁ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : galois_descent_data_galois_descent_heights K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, valuation_log_val q x = 0) → σ.mu ≤ log_height_setoid K →
    σ.bad_partition_condition P A B C ε κ R₀ → lattice_reduction_core K κ₃ K₁ R₀

def main_implication_chain_entropy_axioms_and_sumset_bounds : Prop := entropy_axioms → sumset_entropy_structure → deterministic_function_existence → existence_of_approximation_parameters_entropy_axioms_and_sumset_bounds → entropy_quotient → implies_entropy_axioms_and_sumset_bounds → combined_existence_of_parameters

def Core : Prop := ∀ η : ℝ, 0 < η → ∃ κ K₁ : ℝ, 0 < κ ∧ 0 < K₁ ∧ ∀ r R₀ : ℕ, ∃ N₀ : ℕ,
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (A B C : Finset K) (N : ℕ), A.Nonempty → B.Nonempty →
    C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N → N₀ ≤ N →
    (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) → lattice_reduction_core K κ K₁ R₀

def core_implication_chain : Prop := entropy_axioms → product_entropy_exists_kappa → sumset_entropy_structure → deterministic_function_existence → sumset_entropy_bound_number_field → existence_of_good_sigma → decomposition_existence_entropy_axioms_and_sumset_bounds_3 → noetherian_fiberwise_analysis → combined_existence_of_parameters →
  Core

def valuation_ratio_log_bound : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) (c c' : K),
  c ≠ 0 → c' ≠ 0 → (∀ q ∉ S, valuation_log_val q c = valuation_log_val q c') → (∀ w : InfinitePlace K, w c' < 2 * w c) →
    degree_weight_finsupp (c' / c) ≤ Real.log 2 + (∑ q ∈ S, |(valuation_log_val q c' : ℝ) - valuation_log_val q c| * local_height_weight q) / finrank ℚ K

def bounded_log_height_finite : Prop := ∀ (r : ℕ) (H : ℝ), ∃ M : ℕ, ∀ (K : Type) [Field K] [NumberField K] (U : Finset K),
  finrank ℚ K ≤ r → (∀ x ∈ U, degree_weight_finsupp x ≤ H) → #U ≤ M

def linear_multivariate_polynomial : Prop := ∀ e m : ℕ, ∃ D : ℕ, ∀ (K : Type) [Field K] [CharZero K] (U : Fin m → Finset K) (R : ℕ),
  1 ≤ R → (∀ j, R ≤ #(U j)) →
    (#((Fintype.piFinset U).filter fun u => has_small_degree_annihilator e u) : ℝ) * R ≤ D * #(Fintype.piFinset U)

def weighted_valuation_sumset_bound (G : ℕ → ℕ) : Prop := ∀ g k : ℕ, 3 * k + 2 ≤ g → ∀ (K : Type) [Field K] [NumberField K],
  finrank ℚ K ≤ g → ∀ (s : K) (t : Fin k → K), s ≠ 0 → (∀ j, t j ≠ 0 ∧ t j ≠ 1) →
    ¬ has_small_degree_annihilator (G g) (fun o : Option (Fin k) => o.elim s t) →
    ∀ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p ∉ Q, valuation_log_val p s = 0 ∧ ∀ j, valuation_log_val p (t j) = 0) →
      ∑ p ∈ Q, ∑ j, (max 0 (valuation_log_val p (t j - 1)) : ℝ) * local_height_weight p ≤ ∑ p ∈ Q, local_height_weight p +
        (logHeight₁ s + ∑ j, (logHeight₁ (t j) + 2 * logHeight₁ (t j - 1))) / (g + 1) +
        Real.log |(discr K : ℝ)| + G g

def core_implies_weighted_bound_entropy_axioms_and_sumset_bounds_3 : Prop := polynomial_l1_norm_height → ∀ G, valuation_height_bounds_3.brunn_minkowski_lattice.height_one_diophantine_bound G → weighted_valuation_sumset_bound G

def discriminant_linear_height_bound : Prop := ∀ r : ℕ, ∃ a b : ℝ, ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K) (T : ℝ),
  finrank ℚ K ≤ r → 0 ≤ T → IntermediateField.adjoin ℚ (Set.range u) = ⊤ → (∀ j, degree_weight_finsupp (u j) ≤ T) →
    Real.log |(discr K : ℝ)| ≤ finrank ℚ K * (a * T + b)

def ramification_height : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] (φ : K' →+* K)
  (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ x : K', degree_weight_finsupp (φ x) = degree_weight_finsupp x) ∧
  ∃ Q : Finset (HeightOneSpectrum (𝓞 K')), (∑ p ∈ Q, local_height_weight p) / finrank ℚ K' ≤ ∑ q ∈ S, local_height_weight q ∧
    (∀ x : K', (∑ q ∈ S, (max 0 (valuation_log_val q (φ x)) : ℝ) * local_height_weight q) / finrank ℚ K ≤
      (∑ p ∈ Q, (max 0 (valuation_log_val p x) : ℝ) * local_height_weight p) / finrank ℚ K') ∧
    ∀ x : K', x ≠ 0 → (∀ q ∉ S, valuation_log_val q (φ x) = 0) → ∀ p ∉ Q, valuation_log_val p x = 0

def lifting_to_generating_extension : Prop := ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K),
  ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (φ : K' →+* K) (u' : Fin k → K'),
    (∀ j, φ (u' j) = u j) ∧ IntermediateField.adjoin ℚ (Set.range u') = ⊤

def epsilon_weighted_valuation_bound : Prop := ∀ r : ℕ, ∃ a : ℝ, ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ (e : ℕ) (C₁ : ℝ),
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : K) (u : Fin k → K) (T : ℝ), 0 ≤ T → s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
    (∀ q ∉ S, valuation_log_val q s = 0 ∧ ∀ j, valuation_log_val q (u j) = 0) → degree_weight_finsupp s ≤ T → (∀ j, degree_weight_finsupp (u j) ≤ T) →
    ¬ has_small_degree_annihilator e (fun o : Option (Fin k) => o.elim s u) →
      (∑ q ∈ S, ∑ j, (max 0 (valuation_log_val q (u j - 1)) : ℝ) * local_height_weight q) / finrank ℚ K ≤
        ∑ q ∈ S, local_height_weight q + a * T + ε * ∑ j, degree_weight_finsupp (u j) + C₁

def epsilon_bound_implication_chain : Prop := polynomial_l1_norm_height → discriminant_linear_height_bound → ramification_height → lifting_to_generating_extension → ∀ G : ℕ → ℕ, weighted_valuation_sumset_bound G → epsilon_weighted_valuation_bound

def nonexistence_of_invariant : Prop := ∀ (r : ℕ) (κ K₁ : ℝ), 0 < κ → 0 < K₁ → ∃ R₀ : ℕ, 1 ≤ R₀ ∧
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ¬ lattice_reduction_core K κ K₁ R₀

def multidegree_valuation : Prop := valuation_ratio_log_bound → bounded_log_height_finite → linear_multivariate_polynomial → epsilon_weighted_valuation_bound → nonexistence_of_invariant

def main_theorem_implication_entropy_axioms_and_sumset_bounds : Prop := entropy_axioms_and_sumset_bounds → manin_musat_sumset_productset_bound

structure main_theorem_structure_entropy_axioms_and_sumset_bounds : Prop where
  main_entropy_theorem : entropy_axioms
  entropy_axioms_imply_product_small_sum_bound : entropy_axioms_implies_product_small_bound
  entropy_axioms_implies_product_bound_alias : entropy_axioms_implies_explicit_product_bound
  product_bound_implies_kappa : product_small_bound_implies_kappa_existence
  entropy_implies_sumset : entropy_axioms_implies_sumset_structure
  main_result_89 : entropy_axioms_implies_deterministic_existence
  good_scale_cardinality_bound_holds : good_scale_cardinality_bound
  opaque_prop_chain_h : main_hypothesis_bundle_entropy_axioms_and_sumset_bounds
  decomposition_existence_entropy_axioms_and_sumset_bounds_2 : decomposition_existence_entropy_axioms_and_sumset_bounds_3
  count : noetherian_fiberwise_analysis
  main_result_29 : existence_of_good_sigma
  approx_existence : existence_of_approximation_parameters_entropy_axioms_and_sumset_bounds
  entropy_quotient_2 : entropy_quotient
  height_one_spectrum_weighted_condition_result : implies_entropy_axioms_and_sumset_bounds
  entropy_sumset_bounds : main_implication_chain_entropy_axioms_and_sumset_bounds
  main_result_135 : core_implication_chain
  log_height_root_ratio_bound_entropy_axioms_and_sumset_bounds : valuation_ratio_log_bound
  implies_height_conjectures_and_cross_ratio : bounded_log_height_finite
  linear_polynomial_bundle : linear_multivariate_polynomial
  core_implies_weighted_bound_entropy_axioms_and_sumset_bounds_2 : core_implies_weighted_bound_entropy_axioms_and_sumset_bounds_3
  discr_bound : discriminant_linear_height_bound
  descend : ramification_height
  lifting_to_generating_extension_holds : lifting_to_generating_extension
  epsilon_chain : epsilon_bound_implication_chain
  main_theorem_chain_six_holds : multidegree_valuation
  main_theorem_implication : main_theorem_implication_entropy_axioms_and_sumset_bounds

theorem main_theorem_structure_entropy_axioms_and_sumset_bounds.combined_construction (s : main_theorem_structure_entropy_axioms_and_sumset_bounds) : Core :=
  s.main_result_135 s.main_entropy_theorem (s.product_bound_implies_kappa (s.entropy_axioms_imply_product_small_sum_bound s.main_entropy_theorem) (s.entropy_axioms_implies_product_bound_alias s.main_entropy_theorem))
    (s.entropy_implies_sumset s.main_entropy_theorem) (s.main_result_89 s.main_entropy_theorem) (s.opaque_prop_chain_h s.main_entropy_theorem s.good_scale_cardinality_bound_holds) s.main_result_29
    s.decomposition_existence_entropy_axioms_and_sumset_bounds_2 s.count
    (s.entropy_sumset_bounds s.main_entropy_theorem (s.entropy_implies_sumset s.main_entropy_theorem) (s.main_result_89 s.main_entropy_theorem) s.approx_existence s.entropy_quotient_2 s.height_one_spectrum_weighted_condition_result)

theorem main_theorem_structure_entropy_axioms_and_sumset_bounds.frame_implies_bound (s : main_theorem_structure_entropy_axioms_and_sumset_bounds) (sizes : polynomial_l1_norm_height) {G : ℕ → ℕ} (frame : valuation_height_bounds_3.brunn_minkowski_lattice.height_one_diophantine_bound G) :
    nonexistence_of_invariant :=
  s.main_theorem_chain_six_holds s.log_height_root_ratio_bound_entropy_axioms_and_sumset_bounds s.implies_height_conjectures_and_cross_ratio s.linear_polynomial_bundle
    (s.epsilon_chain sizes s.discr_bound s.descend s.lifting_to_generating_extension_holds G (s.core_implies_weighted_bound_entropy_axioms_and_sumset_bounds_2 sizes G frame))

theorem main_theorem_structure_entropy_axioms_and_sumset_bounds.conjunction_x (s : main_theorem_structure_entropy_axioms_and_sumset_bounds) (sizes : polynomial_l1_norm_height) {G : ℕ → ℕ} (frame : valuation_height_bounds_3.brunn_minkowski_lattice.height_one_diophantine_bound G) :
    entropy_axioms_and_sumset_bounds ∧ manin_musat_sumset_productset_bound := by
  have sp : entropy_axioms_and_sumset_bounds := by
    intro d η hη
    obtain ⟨κ, K₁, hκ, hK₁, core⟩ := s.combined_construction η hη
    obtain ⟨R₀, -, hR₀⟩ := s.frame_implies_bound sizes frame d κ K₁ hκ hK₁
    obtain ⟨N₀, hN₀⟩ := core d R₀
    refine ⟨N₀, fun F _ _ hF A B C N hA hB hC h_bound_37 h_log_nonneg_15 hAN hBN h_c0_le_n hN => ?_⟩
    by_contra h
    push_neg at h
    exact hR₀ F hF (hN₀ F hF A B C N hA hB hC h_bound_37 h_log_nonneg_15 hAN hBN h_c0_le_n hN h.1 h.2)
  exact ⟨sp, s.main_theorem_implication sp⟩

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
