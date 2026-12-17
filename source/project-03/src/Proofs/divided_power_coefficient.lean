module
public import Proofs.ramification_kahler_derivations

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open valuation_height_bounds_3.heights_valuations_kahler Finset

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι]
  (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι))

def divided_power_coefficient (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) (f : K) (a : ℕ) : P.L := ((a.factorial : ℚ)⁻¹) • P.x p ((⇑𝓑.D)^[a] f)

def binomial_inverse_power (δ : P.L) (N b : ℕ) : P.L := (-1) ^ b * ((N + b - 1).choose b : P.L) * δ⁻¹ ^ (N + b)

def iterated_pd_on_basis (l : ι) (n : ℕ) (j : 𝓑.witt_polynomial_data_index_type) : P.L :=
  ((n.factorial : ℚ)⁻¹) • (P.pd (.inr l))^[n] (transition_coefficient_heights_valuations_kahler P l j)

def partial_fraction_kernel_element (i : ι) (j : 𝓑.witt_polynomial_data_index_type) : P.L :=
  (∑ l, P.x (.inl j) (𝓑.dual l) * P.x (.inr i) (𝓑.ω l)) / (P.x (.inr i) 𝓑.t - P.x (.inl j) 𝓑.t)

def coefficient_formula_main (l : ι) (n : ℕ) (i : ι) (j : ℕ) : P.L :=
  (if l = i then
    ∑ l', ∑ r ∈ range (n + 1), divided_power_coefficient P (.inr l) (𝓑.dual l') r * divided_power_coefficient P (.inr i) (𝓑.ω l') (j + n + 1 - r)
  else
    ∑ l', ∑ r ∈ range (n + 1), divided_power_coefficient P (.inr l) (𝓑.dual l') r * ∑ a ∈ range (j + 1),
      divided_power_coefficient P (.inr i) (𝓑.ω l') a *
        binomial_inverse_power P (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) (n - r + 1) (j - a)) -
  ∑ j', iterated_pd_on_basis P l n j' * ((j.factorial : ℚ)⁻¹) • (P.pd (.inr i))^[j] (partial_fraction_kernel_element P i j')

end Defs

def coefficient_formula_prop : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K)
  (ι : Type) [DecidableEq ι] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)) (Y : ramification_data_heights_valuations_kahler P) (𝒪 : ramification_filtration Y) (l : ι) (n : ℕ) (i : ι)
    (j : ℕ), 𝒪.coeff (.inr i) j (Y.corrected_derivative l n i) = coefficient_formula_main P l n i j

def kernel_map_identity_prop : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K)
  (ι : Type) [DecidableEq ι] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)) (Y : ramification_data_heights_valuations_kahler P) (e : ℕ) (Φ : matrix_filtration_data Y e) (l : ι) (n : ℕ),
    Φ.matrix_of_element (Y.derivative_element l n) = ((n.factorial : ℚ)⁻¹) • ((Φ.matrix_of_element (Y.kernel (.inr l))).map (P.pd (.inr l))^[n] -
      ∑ j, (P.pd (.inr l))^[n] (transition_coefficient_heights_valuations_kahler P l j) • Φ.matrix_of_element (Y.kernel (.inl j)))

def filtration_stability_prop : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K) (ι M : Type)
  [DecidableEq ι] [DecidableEq M] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)) (p : M → ι) (Γ : Finset P.L)
  (S : normed_valuation_structure P.L M), valuation_subring_condition_heights_valuations_kahler P p Γ S → ∀ (i : M) (f : P.L),
    f ∈ P.sub_2 (insert (.inr (p i)) (Set.range Sum.inl)) → ∀ α ρ, f ∈ S.V α ρ → ∀ r : ℕ,
      (P.pd (.inr (p i)))^[r] f ∈ S.V (α + (r : ℤ) • Pi.single i 1) ρ

def prop_a : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)) (p : M ↪ ι),
    ∃ Γ : Finset P.L, ∀ S, valuation_subring_condition_heights_valuations_kahler P p Γ S → ∀ (l : M) (n : ℕ) (i : M) (j : ℕ),
      coefficient_formula_main P (p l) n (p i) j ∈ S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 3

def prop_b : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)) (Y : ramification_data_heights_valuations_kahler P)
  (p : M ↪ ι) (e : ℕ) (Φ : matrix_filtration_data Y e), ∃ Γ : Finset P.L, ∀ S, valuation_subring_condition_heights_valuations_kahler P p Γ S → ∀ (l : M) (n : ℕ) a b,
    Φ.matrix_of_element (Y.derivative_element (p l) n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 3

def implication_a : Prop := filtration_stability_prop → prop_a
def implication_b : Prop := kernel_map_identity_prop → filtration_stability_prop → prop_b
def implication_c : Prop := coefficient_formula_prop → prop_a → prop_b → valuation_bound_existence_heights_valuations_kahler_3

end bounded_height_framework.valuation_transcendence_main
