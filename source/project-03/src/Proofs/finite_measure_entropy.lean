module
public import Proofs.sumset_productset_bound
public import Proofs.fast_growing_dependence_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
open Finset Real NumberField IsDedekindDomain Module
open scoped Pointwise Classical

structure finitely_supported_weighted_measure (Ω : Type) where
  supp : Finset Ω
  w : Ω → ℝ

namespace finitely_supported_weighted_measure
variable {Ω Ω' α β γ : Type}

def is_probability_measure_entropy_mutual_information_fundamentals (μ : finitely_supported_weighted_measure Ω) : Prop := (∀ ω, 0 ≤ μ.w ω) ∧ ∑ ω ∈ μ.supp, μ.w ω = 1

def measure_of_event (μ : finitely_supported_weighted_measure Ω) (E : Ω → Prop) : ℝ := ∑ ω ∈ μ.supp with E ω, μ.w ω

def expected_value (μ : finitely_supported_weighted_measure Ω) (f : Ω → ℝ) : ℝ := ∑ ω ∈ μ.supp, μ.w ω * f ω

def entropy_of_map (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) : ℝ := ∑ x ∈ μ.supp.image X, negMulLog (μ.measure_of_event fun ω => X ω = x)

def conditional_entropy_entropy_mutual_information_fundamentals (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) (Y : Ω → β) : ℝ := μ.entropy_of_map (fun ω => (X ω, Y ω)) - μ.entropy_of_map Y

def uniformly_bounded_finite_collection (s : Finset Ω) : finitely_supported_weighted_measure Ω := ⟨s, fun _ => 1 / #s⟩

def finset_prod_x (μ : finitely_supported_weighted_measure Ω) (ν : finitely_supported_weighted_measure Ω') : finitely_supported_weighted_measure (Ω × Ω') := ⟨μ.supp ×ˢ ν.supp, fun p => μ.w p.1 * ν.w p.2⟩

def indicator_embed (μ : finitely_supported_weighted_measure Ω) (W : Ω → γ) : finitely_supported_weighted_measure (Ω × Ω) :=
  ⟨(μ.supp ×ˢ μ.supp).filter fun p => W p.1 = W p.2,
    fun p => μ.w p.1 * μ.w p.2 / μ.measure_of_event fun ω => W ω = W p.1⟩

def y_determines_x (μ : finitely_supported_weighted_measure Ω) (Y : Ω → β) (X : Ω → α) : Prop :=
  ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω = Y ω' → X ω = X ω'

end finitely_supported_weighted_measure

section Field
variable {K : Type} [Field K] [NumberField K]

def valuation_log_val (q : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ := -WithZero.log (q.valuation K x)

def local_height_weight (q : HeightOneSpectrum (𝓞 K)) : ℝ := Real.log (Ideal.absNorm q.asIdeal)

def degree_weight_finsupp (x : K) : ℝ := Height.logHeight₁ x / finrank ℚ K

def reduce_element (P : Finset (HeightOneSpectrum (𝓞 K))) (n : HeightOneSpectrum (𝓞 K) → ℤ) (x : K) :
    HeightOneSpectrum (𝓞 K) → Set K :=
  fun q => if q ∈ P then {y | y = x ∨ n q ≤ valuation_log_val q (y - x)} else ∅

variable (K) in
def log_height_setoid : Setoid K := Setoid.ker fun c : K => fun w : InfinitePlace K => ⌊Real.logb 2 (w c)⌋

end Field

structure galois_descent_data_galois_descent_heights (K : Type) [Field K] [NumberField K] where
  A' : Finset K
  n : HeightOneSpectrum (𝓞 K) → ℤ
  lam : Setoid K
  mu : Setoid K
  F : Setoid (K × K)

namespace galois_descent_data_galois_descent_heights
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)
  (σ τ₁ τ₂ : galois_descent_data_galois_descent_heights K)

def C_measure_equals : finitely_supported_weighted_measure (K × K × K) := finitely_supported_weighted_measure.uniformly_bounded_finite_collection (σ.A' ×ˢ B ×ˢ C)

def ev_join_meet_defect : ℝ :=
  (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)) +
    (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))

def energy_functional : ℝ :=
  (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => reduce_element P σ.n ω.1) +
    (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.1) (fun ω => reduce_element P σ.n ω.2.1) +
    (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
    (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
    (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))

def valid_basis_conditions : Prop := σ.A' ⊆ A ∧ σ.A'.Nonempty ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, ∀ c' ∈ C, σ.F.r (a, c) (a', c') → σ.mu.r c c') ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, ∀ c' ∈ C, a * c = a' * c' → σ.mu.r c c' → σ.F.r (a, c) (a', c')) ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, reduce_element P σ.n a = reduce_element P σ.n a' → σ.F.r (a, c) (a', c))

def matrix_reduction_relation : Prop := valid_basis_conditions P A C τ₁ ∧ (τ₂.A' = ∅ ∨ valid_basis_conditions P A C τ₂) ∧ Disjoint τ₁.A' τ₂.A' ∧ τ₁.A' ∪ τ₂.A' = σ.A' ∧
  ∀ τ ∈ [τ₁, τ₂], σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F

def step_mean (f : galois_descent_data_galois_descent_heights K → ℝ) : ℝ := (#τ₁.A' / #σ.A' : ℝ) * f τ₁ + (#τ₂.A' / #σ.A' : ℝ) * f τ₂

def epsilon_approximation_condition (ε : ℝ) : Prop := matrix_reduction_relation P A C σ τ₁ τ₂ ∧
  σ.ev_join_meet_defect P B C - step_mean σ τ₁ τ₂ (ev_join_meet_defect P B C) ≤ ε * (σ.energy_functional P B C - step_mean σ τ₁ τ₂ (energy_functional P B C)) ∧
  (step_mean σ τ₁ τ₂ (energy_functional P B C) < σ.energy_functional P B C ∨ τ₂.A' = ∅ ∧ τ₁.A' = σ.A' ∧ τ₁.lam = σ.lam ∧ τ₁.mu = σ.mu ∧
    τ₁.F = σ.F ∧ ∃ q ∈ P, τ₁.n = Function.update σ.n q (σ.n q + 1))

def fiber_count_sigma_approximation_and_partition (a c : K) : ℕ := #((σ.A' ×ˢ C).filter fun p => p.1 * p.2 = a * c ∧ σ.lam.r a p.1 ∧ σ.mu.r c p.2)

def option_condition (R₀ : ℕ) : Finset K := σ.A'.filter fun a => #B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.fiber_count_sigma_approximation_and_partition C a p.2 < R₀)

def bad_partition_condition (ε κ : ℝ) (R₀ : ℕ) : Prop := valid_basis_conditions P A C σ ∧
  (∃ a ∈ σ.A', ∃ a' ∈ σ.A', a ≠ a' ∧ reduce_element P σ.n a = reduce_element P σ.n a') ∧
  (#(σ.option_condition B C R₀) : ℝ) < κ / 2 * #σ.A' ∧ ∀ τ₁ τ₂ : galois_descent_data_galois_descent_heights K, ¬ epsilon_approximation_condition P A B C σ τ₁ τ₂ ε

end galois_descent_data_galois_descent_heights

def lattice_reduction_core (K : Type) [Field K] [NumberField K] (κ K₁ : ℝ) (R₀ : ℕ) : Prop :=
  ∃ (T : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (m : HeightOneSpectrum (𝓞 K) → Finset K → ℤ),
    (∀ Γ ∈ T, Γ.Nonempty ∧ (0 : K) ∉ Γ) ∧ (∀ Γ, 0 ≤ wt Γ) ∧ ∑ Γ ∈ T, wt Γ = 1 ∧
    (∀ Γ ∈ T, ∀ c ∈ Γ, ∀ c' ∈ Γ, (∀ q ∉ S, valuation_log_val q c = valuation_log_val q c') ∧ ∀ w : InfinitePlace K, w c < 2 * w c') ∧
    (1 / 4 : ℝ) ≤ ∑ Γ ∈ T with R₀ ≤ #Γ, wt Γ ∧
    ∀ q ∈ S, 1 ≤ Δ q ∧
      ∑ Γ ∈ T, wt Γ * (∑ c ∈ Γ, |(valuation_log_val q c : ℝ) - m q Γ|) / #Γ ≤ K₁ * Δ q ∧
      κ ≤ ∑ Γ ∈ T with R₀ ≤ #Γ, wt Γ *
        #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuation_log_val q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
