module
public import Proofs.valuation_rigidity_spectrum

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial NumberField IsDedekindDomain bounded_height_framework.height_bound_implications.Core

structure approximation_structure_probabilistic_independence_bounds (L : Type) [Field L] [NumberField L] (ι : Type) where
  ρ : ι → L
  inj : Function.Injective ρ
  stab_u : ∀ (γ : L ≃ₐ[ℚ] L) (i : ι), ∃ j, γ (ρ i) = ρ j
  i₀ : ι

section
variable {L : Type} [Field L] [NumberField L]

def valuation_le_power_local_embedding_approximation (w : well_typed_assignment L) (q : ℕ) (N : ℤ) (y : L) : Prop := w.valuation L y ≤ w.valuation L ((q : L) ^ N)

def is_orthogonal_all_levels (w : well_typed_assignment L) (γ : L ≃ₐ[ℚ] L) : Prop := ∀ y : L, w.valuation L (γ y) = w.valuation L y

def approximation_structure_probabilistic_independence_bounds.witt_congruence_pair {ι : Type} (Φ : approximation_structure_probabilistic_independence_bounds L ι) (w : well_typed_assignment L) (i : ι) : Prop :=
  ∃ γ : L ≃ₐ[ℚ] L, is_orthogonal_all_levels w γ ∧ γ (Φ.ρ Φ.i₀) = Φ.ρ i

def bounded_height_number_field_structure {ι : Type} (ρ : ι → L) (w : well_typed_assignment L) (q B : ℕ) : Prop :=
  (∀ i, valuation_le_power_local_embedding_approximation w q (-B) (ρ i)) ∧ ∀ i j, i ≠ j → w.valuation L ((q : L) ^ B) ≤ w.valuation L (ρ i - ρ j)

def approximation_structure_probabilistic_independence_bounds.bounded_by_m {ι : Type} (Φ : approximation_structure_probabilistic_independence_bounds L ι) (w : well_typed_assignment L) (q B : ℕ) : Prop := bounded_height_number_field_structure Φ.ρ w q B
end

def entropy_height_bounds (a : ℚ[X]) (h : ℝ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ Real.log M ≤ h ∧ ∀ k, ∃ z : ℤ, a.coeff k = z / M ∧ negation_vector z ≤ h

def valuation_padic_agreement : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : well_typed_assignment L) (q : ℕ) (N : ℤ) (r : ℚ), Over w q → r ≠ 0 →
    (valuation_le_power_local_embedding_approximation w q N (r : L) ↔ N ≤ padicValRat q r)

def galois_interpolation : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : approximation_structure_probabilistic_independence_bounds L ι) (y : ι → L),
    (∀ (γ : L ≃ₐ[ℚ] L) i j, γ (Φ.ρ i) = Φ.ρ j → γ (y i) = y j) →
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ ∀ i, aeval (Φ.ρ i) a = y i

def coeff_valuation_lower_bound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : approximation_structure_probabilistic_independence_bounds L ι) (w : well_typed_assignment L) (q B : ℕ) (a : ℚ[X]),
    Over w q → Φ.bounded_by_m w q B → a.degree < Fintype.card ι → (∀ i, valuation_le_power_local_embedding_approximation w q 0 (aeval (Φ.ρ i) a)) →
    ∀ k, a.coeff k ≠ 0 → -(2 * Fintype.card ι * B : ℤ) ≤ padicValRat q (a.coeff k)

def coeff_valuation_implies_valuation : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : approximation_structure_probabilistic_independence_bounds L ι) (w : well_typed_assignment L) (q B : ℕ) (N : ℤ) (a : ℚ[X]),
    Over w q → Φ.bounded_by_m w q B → a.degree < Fintype.card ι →
    (∀ k, a.coeff k ≠ 0 → N + Fintype.card ι * B ≤ padicValRat q (a.coeff k)) →
    ∀ i, valuation_le_power_local_embedding_approximation w q N (aeval (Φ.ρ i) a)

def chinese_remainst_avoidance : Prop :=
  ∀ (G : Type) [AddCommGroup G] (q : ℕ) (H : Finset (AddSubgroup G)), q.Prime → H.card < q →
    (∀ h ∈ H, h ≠ ⊤ ∧ ∀ g : G, q • g ∈ h) → ∃ g : G, ∀ h ∈ H, g ∉ h

def galois_integral_element_existence : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : well_typed_assignment L) (q : ℕ) (γ : L ≃ₐ[ℚ] L), Over w q → γ ≠ 1 →
    ∃ y : L, IsIntegral ℤ y ∧ ¬ valuation_le_power_local_embedding_approximation w q (padicValNat q (Nat.card (L ≃ₐ[ℚ] L)) + 1) (γ y - y)

def step_approximation_condition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (G : Type) [AddCommGroup G] (w : well_typed_assignment L) (q C r : ℕ) (f : Fin r → G →+ L)
    (g₀ : G) (C₀ : ℕ), Over w q → (∀ j g, valuation_le_power_local_embedding_approximation w q 0 (f j g)) → (∀ j, ∃ g, ¬ valuation_le_power_local_embedding_approximation w q C (f j g)) →
    ∃ g, ∀ j, ¬ valuation_le_power_local_embedding_approximation w q (C₀ + r * C) (f j (g₀ + (q ^ C₀) • g))

open Classical in
def ramification_height : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : well_typed_assignment L) (q C : ℕ) (S H : Subgroup (L ≃ₐ[ℚ] L)) (θ : L),
    Over w q → S ≤ H → (∀ g : L ≃ₐ[ℚ] L, w.valuation L (g θ) ≤ 1) → (∀ g ∉ S, ¬ valuation_le_power_local_embedding_approximation w q C (g θ - θ)) →
    ∀ γ ∉ H, ∃ k, ¬ valuation_le_power_local_embedding_approximation w q (Nat.card H * C)
      (γ ((∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) -
        (∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k)

open Classical in
def subgroup_polynomial_coefficient_valuation : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : well_typed_assignment L) (S H : Subgroup (L ≃ₐ[ℚ] L)) (θ : L),
    S ≤ H → (∀ g : L ≃ₐ[ℚ] L, w.valuation L (g θ) ≤ 1) → (∀ g ∉ S, w.valuation L (g θ - θ) = 1) →
    ∀ γ ∉ H, ∃ k, w.valuation L
      (γ ((∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) -
        (∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) = 1

def interpolation_polynomial_existence_local_embedding_approximation : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : approximation_structure_probabilistic_independence_bounds L ι) (w : well_typed_assignment L) (q C : ℕ),
    Over w q → (C = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, valuation_approximately_fixed w h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀) →
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, valuation_le_power_local_embedding_approximation w q 0 (aeval (Φ.ρ i) a)) ∧
      ∀ i ≠ Φ.i₀, w.valuation L ((q : L) ^ C) ≤ w.valuation L (aeval (Φ.ρ i) a - aeval (Φ.ρ Φ.i₀) a)

def selective_vanishing_polynomial : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : approximation_structure_probabilistic_independence_bounds L ι) (w : well_typed_assignment L) (q N : ℕ),
    Over w q → ∃ a : ℚ[X], a.degree < Fintype.card ι ∧
      ∀ i, (Φ.witt_congruence_pair w i → valuation_le_power_local_embedding_approximation w q N (aeval (Φ.ρ i) a - 1)) ∧ (¬ Φ.witt_congruence_pair w i → valuation_le_power_local_embedding_approximation w q N (aeval (Φ.ρ i) a))

def simultaneous_approximation_polynomial : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : approximation_structure_probabilistic_independence_bounds L ι) (S : Finset ℕ) (w : ℕ → well_typed_assignment L)
    (B N : ℕ → ℕ) (a : ℕ → ℚ[X]),
    (∀ q ∈ S, Over (w q) q ∧ Φ.bounded_by_m (w q) q (B q) ∧ (a q).degree < Fintype.card ι ∧
      ∀ i, valuation_le_power_local_embedding_approximation (w q) q 0 (aeval (Φ.ρ i) (a q))) →
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      entropy_height_bounds b (∑ q ∈ S, (N q + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ q ∈ S, ∀ i, valuation_le_power_local_embedding_approximation (w q) q (N q) (aeval (Φ.ρ i) (b - a q))) ∧ (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧
      Function.Injective fun i => aeval (Φ.ρ i) b

def complex_approximation_polynomial : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : approximation_structure_probabilistic_independence_bounds L ι) (τ : L →+* ℂ) (B N : ℝ) (y : ι → ℂ),
    0 ≤ B → 0 ≤ N →
    (∀ i, ∃ j, τ (Φ.ρ j) = starRingEnd ℂ (τ (Φ.ρ i)) ∧ y j = starRingEnd ℂ (y i)) →
    (∀ i, ‖τ (Φ.ρ i)‖ ≤ Real.exp B ∧ ‖y i‖ ≤ 2 * Fintype.card ι) →
    (∀ i j, i ≠ j → Real.exp (-B) ≤ ‖τ (Φ.ρ i - Φ.ρ j)‖) →
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧ entropy_height_bounds b (N + 6 * Fintype.card ι * (B + 2)) ∧
      ∀ i, ‖τ (aeval (Φ.ρ i) b) - y i‖ ≤ Real.exp (-N)

end bounded_height_framework.height_bound_implications.Loc
