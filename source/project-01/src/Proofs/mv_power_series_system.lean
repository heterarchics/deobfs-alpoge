import Mathlib

namespace multivariable_power_series_bounds

open Complex MvPolynomial Height Module

variable {σ : Type} [Fintype σ]

noncomputable def multivariable_exponential_character (d : σ →₀ ℕ) (ξ : σ → ℂ) : ℂ := exp (Real.pi * I * ∑ j, d j * ξ j)

def mv_power_series_has_sum_on_set (H : Set (σ → ℂ)) (a : MvPowerSeries σ ℂ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∀ ξ ∈ H, HasSum (fun d => MvPowerSeries.coeff d a * multivariable_exponential_character d ξ) (F ξ)

def is_sum_of_finite_order_roots {K : Type} [CommRing K] (n : ℕ) (z : K) : Prop :=
  ∃ l : Multiset K, l.card ≤ n ∧ (∀ ζ ∈ l, IsOfFinOrder ζ) ∧ l.sum = z

def bounded_order_power_series_expansion (H : Set (σ → ℂ)) (B : ℕ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∃ a, mv_power_series_has_sum_on_set H a F ∧ ∀ d, is_sum_of_finite_order_roots ((d.degree + 2) ^ B) (MvPowerSeries.coeff d a)

structure System (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  value : S → (σ → ℂ) → ι → ℂ
  pos : 0 < B
  sym2_card_le_succ_sq : Fintype.card σ ≤ B
  finite_cardinality_bound_twist_data_group_structure : Fintype.card S ≤ B
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  h_reduced_subset : reduced ⊆ domain
  lattice_shift_membership : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  bounded_by_system_construction : ∀ s i, bounded_order_power_series_expansion domain B fun ξ => value s ξ i
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ index_map_x ∈ domain, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' index_map_x
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ index_map_x ∈ reduced, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' index_map_x
  lower : ∀ ξ ∈ reduced, ∀ t : ℂ, t.im = -1 / B →
    (fun j => ξ j + t) ∈ domain ∧ ∀ s, ‖value s fun j => ξ j + t‖ ≤ B * ‖value s ξ‖

namespace System

variable {ι S κ : Type} [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ} (X : System σ ι S B)

def span_set : Set (ι → ℂ) := {p | ∃ s, ∃ ξ ∈ X.domain, ∃ c : ℂ, c ≠ 0 ∧ p = c • X.value s ξ}

def valuation_dominance_condition_main_multivariable_approximation (y : κ → ι) (f : ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ∘ y ≠ 0) ∧ ∀ ξ ∈ X.reduced, δ * ‖X.value s ξ ∘ y‖ ≤ ‖X.value s ξ f‖ → ξ ∈ K

def injectivity_condition (y : κ → ι) : Prop := ∀ s, ∀ ξ ∈ X.reduced, ∀ (c : ℂ) (v : σ → ℂ),
  (∀ l, HasDerivAt (fun t : ℂ => X.value s (ξ + t • v) (y l)) (c * X.value s ξ (y l)) 0) → v = 0

end System

def complexity_bound_B (B : ℕ) : ℕ := (B + 1) * (B * (B ^ 2 * (B + 1) + 1) ^ B + 1)

def iterated_complexity_bound (B : ℕ) : ℕ := (complexity_bound_B B + 1) ^ (B + 1)

def witt_poly_degree_bound_witt_vector_height_bounds_3_3 (B : ℕ) : ℕ :=
  (2 * (B ^ 2 * complexity_bound_B B + 2) ^ (2 * B * complexity_bound_B B) * (iterated_complexity_bound B + 1)) ^ 3 ^ iterated_complexity_bound B

def auxiliary_height_coefficient (B : ℕ) : ℕ := iterated_complexity_bound B + witt_poly_degree_bound_witt_vector_height_bounds_3_3 B * B

def existence_of_nonzero_homogeneous_vanishing_polynomial : Prop := ∀ (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) (X : System σ ι S B)
  (L : (ι → ℂ) →ₗ[ℂ] (Option (Option σ) → ℂ)), ∃ P : MvPolynomial (Option (Option σ)) ℂ, P ≠ 0 ∧
    P.IsHomogeneous (complexity_bound_B B) ∧ ∀ p ∈ X.span_set, eval (L p) P = 0

def existence_of_homogeneous_polynomial_with_nonzero_constant_coefficient_multivariable_power_series_bounds_2 : Prop := ∀ (σ ι S κ : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : ι), X.injectivity_condition y → X.valuation_dominance_condition_main_multivariable_approximation y f →
    ∃ G : MvPolynomial (Option κ) ℂ, G.IsHomogeneous (complexity_bound_B B) ∧
      G.coeff (Finsupp.single none (complexity_bound_B B)) ≠ 0 ∧ ∀ p ∈ X.span_set, eval (fun o => p (o.elim f y)) G = 0

def height_inequality_bound_multivariable_power_series_bounds_2 : Prop := ∀ (σ ι S κ J : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] [Fintype J] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : J → ι), Fintype.card κ ≤ B → Fintype.card J ≤ B → X.injectivity_condition y →
  (∀ j, X.valuation_dominance_condition_main_multivariable_approximation y (f j)) → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (u : J → L) (w : κ → L),
    ∀ p ∈ X.span_set, ∀ α β : ℂ, α ≠ 0 → p ∘ f = α • (i ∘ u) → p ∘ y = β • (i ∘ w) →
      logHeight u ≤ logHeight w + auxiliary_height_coefficient B * finrank ℚ L

end multivariable_power_series_bounds
