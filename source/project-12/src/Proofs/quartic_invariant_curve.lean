import Proofs.valuation_finiteness

noncomputable section
namespace bounded_height_framework.quartic_invariant_dependence_conjectures
open NumberField IsDedekindDomain Height Module bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field bounded_height_framework.valuation_derivation_framework

section subalgebra_extension_existence
variable {R : Type} [CommRing R]

def discriminant_like_poly_quartic_invariant_dependence_conjectures (m p t : R) : R :=
  m ^ 4 - p * t * (5248 * m ^ 2 + 81920 * m * (p + t) + 262144 * (p ^ 2 + t ^ 2) + 192512 * p * t)

def quartic_invariant (u : Fin 4 → R) : R := discriminant_like_poly_quartic_invariant_dependence_conjectures ((u 0 - u 1) ^ 2 - 4 * (u 2 * u 3)) (u 0 * u 1) (u 2 * u 3)

def swap_properties (j : Fin 3) : Equiv.Perm (Fin 4) := Equiv.swap 1 j.succ

def exists_vanishing_invariant (u : Fin 4 → R) : Prop := ∃ j, quartic_invariant (u ∘ swap_properties j) = 0

variable (R) in
def elliptic_curve_set : Set (R × R) := {P | P.2 ^ 2 = P.1 ^ 3 + P.1 + 2}

def curve_point_to_tuple (P : R × R) : Fin 4 → R :=
  ![(P.1 ^ 2 + 3 - 2 * P.2) ^ 2, (P.1 ^ 2 + 3 + 2 * P.2) ^ 2, -2 * (P.1 + 1) ^ 4, -32]

end subalgebra_extension_existence

def surjective_pair_condition : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (u : Fin 4 → K),
  (∑ i, u i = 0 ∧ quartic_invariant u = 0) ↔ ∃ c : K, u = c • ![1, 1, -2, 0] ∨ ∃ P ∈ elliptic_curve_set K, u = c • curve_point_to_tuple P

def exists_nonzero_polynomial_d : Prop := ∃ d : Polynomial ℚ, d ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (F : Subfield K),
  ∀ P ∈ elliptic_curve_set K, Polynomial.aeval P.1 d ≠ 0 → (∀ i, curve_point_to_tuple P i ∈ F) → P.1 ∈ F ∧ P.2 ∈ F

def irreducible_and_injective_roots : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
  Irreducible (quartic_invariant ![.X 0, .X 1, .X 2, -(.X 0 + .X 1 + .X 2)] : MvPolynomial (Fin 3) K) ∧
    Function.Injective fun j => {u : Fin 4 → K | ∑ i, u i = 0 ∧ quartic_invariant (u ∘ swap_properties j) = 0}

def normalization_structure {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (a : Fin 4 → F) : Prop :=
  ∀ v ∉ S, ∀ k, (∀ j, v.valuation F (a j) ≤ v.valuation F (a k)) →
    ∀ i, v.valuation F (a i / a k) = 1 ∨ v.valuation F (a i / a k) ≤ WithZero.exp (-7 : ℤ)

def log_height_upper_bound_quartic_invariant_dependence_conjectures : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))), S.Finite →
  ∀ a : Fin 4 → F, good_four_tuple a → normalization_structure S a → exists_vanishing_invariant a ∨
    logHeight a ≤ ack 13 28 * fiber_card (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

def infinite_solution_set_equivalence : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))), S.Finite →
  (∀ v ∉ S, v.valuation F 2 = 1) → ({a : Fin 4 → F | a 0 = 1 ∧ good_four_tuple a ∧ normalization_structure S a}.Infinite ↔ (elliptic_curve_set F).Infinite)

def two_eighth_power_finiteness : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∃ v : HeightOneSpectrum (𝓞 F), v.valuation F 2 = WithZero.exp (-1 : ℤ)) →
    {P : Projectivization F (Fin 4 → F) | P.rep 0 ^ 8 + P.rep 1 ^ 8 = P.rep 2 ^ 8 + P.rep 3 ^ 8 ∧
      P.rep 0 ^ 8 + P.rep 1 ^ 8 ≠ 0 ∧ P.rep 0 ^ 8 ≠ P.rep 2 ^ 8 ∧ P.rep 0 ^ 8 ≠ P.rep 3 ^ 8}.Finite

def scaled_log_height_bound {F : Type} [Field F] [NumberField F] (n N : ℕ) (c x : Fin 4 → F) : Prop :=
  N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (fiber_card fun v : HeightOneSpectrum (𝓞 F) =>
    ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|))

def weighted_sum_power_log_height_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 → (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) → scaled_log_height_bound 29 N c x

section heights_valuations_kahler
variable (k : Type) [Field k]

def squarefree_value_density {L : Type} [Field L] [Algebra k L] (a : Fin 4 → L) : Prop := ∃ i j, Transcendental k (a i / a j)

def span_set {L : Type} [Field L] [Algebra k L] (a : Fin 4 → L) : Set (Fin 4 → k) :=
  {x | ∀ (n : ℕ) (G : MvPolynomial (Fin 4) k), G.IsHomogeneous n → MvPolynomial.aeval a G = 0 →
    MvPolynomial.eval x G = 0}

def transcendental_solution_locus_family (N : ℕ) : Set (Set (Fin 4 → k)) := {C | ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L),
  transcendental_degree_one_with_rational_algebraic k L ∧ kaehler_differential_rank k L ≤ 1 ∧ squarefree_value_density k a ∧ ∑ i, a i ^ N = 0 ∧ C = span_set k a}

variable {k} in
def proportional_pair_condition {L : Type} [Field L] [Algebra k L] (ζ η : k) (y : Fin 4 → L) : Prop := y 0 = ζ • y 1 ∧ y 2 = η • y 3

variable {k} in
def quadratic_pair_relation {L : Type} [Field L] [Algebra k L] (δ β γ : k) (y : Fin 4 → L) : Prop :=
  δ • y 0 ^ 2 - γ ^ 2 • y 1 ^ 2 = (δ * β) • (y 2 * y 3) ∧ δ • y 2 ^ 2 + β ^ 2 • y 3 ^ 2 = (δ * γ) • (y 0 * y 1)

def proportional_locus_family (N : ℕ) : Set (Set (Fin 4 → k)) :=
  {C | ∃ (j : Fin 3) (ζ η : k), ζ ^ N = -1 ∧ η ^ N = -1 ∧ C = {x | proportional_pair_condition ζ η (x ∘ swap_properties j)}}

def quadratic_relation_locus : Set (Set (Fin 4 → k)) :=
  {C | ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ C = {x | quadratic_pair_relation δ β γ (x ∘ swap_properties j)}}

end heights_valuations_kahler

def eighth_power_sum_condition : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (N : ℕ), 7 ≤ N →
  transcendental_solution_locus_family k N = if N = 8 then proportional_locus_family k N ∪ quadratic_relation_locus k else proportional_locus_family k N

def graph_size_index_function : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
  (∀ N, 0 < N → (proportional_locus_family k N).ncard = 3 * N ^ 2) ∧ (quadratic_relation_locus k).ncard = 384 ∧ Disjoint (proportional_locus_family k 8) (quadratic_relation_locus k)

end bounded_height_framework.quartic_invariant_dependence_conjectures
