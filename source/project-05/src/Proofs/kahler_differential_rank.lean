module
public import Proofs.transcendence_wronskian_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField

section Defs
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def transcendental_extension_with_trivial_residues_heights_valuations_kahler : Prop :=
  (∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x

def kaehler_differential_submodule_heights_valuations_kahler : Submodule k Ω[K⁄k] :=
  ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O),
    Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k K u}

def kaehler_differential_rank : ℕ := finrank k (kaehler_differential_submodule_heights_valuations_kahler k K)

def upper_range_set : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}

variable {k K}

structure entropy_axioms_full (G : k[X][X]) (t y : K) : Prop where
  transcendental : Transcendental k t
  adjoin_eq : k⟮t, y⟯ = ⊤
  root : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0
  natDegree_pos : 0 < G.natDegree
  natDegree_eq : G.natDegree = finrank k⟮t⟯ K

def bounded_bivariate_polynomial (G : k[X][X]) (n : ℕ) : Prop := G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n
end Defs

def normalized_sum_all_places {F : Type} [Field F] [NumberField F] (G : F[X][X]) : ℝ :=
  ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, diophantine_approximation_height_bounds.ht ((G.coeff i).coeff j)

def bounded_small_valuation_count : Prop := ∀ g, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → kaehler_differential_rank F K = g → (upper_range_set F K).encard ≤ B

def height_bound_for_good_polynomials : Prop := ∀ g, 2 ≤ g → ∃ N n : ℕ, ∀ d, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → kaehler_differential_rank F K = g → N < (upper_range_set F K).encard →
      ∃ (G : F[X][X]) (t y : K), entropy_axioms_full G t y ∧ bounded_bivariate_polynomial G n ∧ normalized_sum_all_places G ≤ C * (1 + Real.log |(discr F : ℝ)|)

def many_isomorphic_extensions : Prop := ∀ g, 2 ≤ g → ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Fin (B + 1) → Type) [∀ i, Field (K i)] [∀ i, Algebra F (K i)],
    (∀ i, transcendental_extension_with_trivial_residues_heights_valuations_kahler F (K i) ∧ kaehler_differential_rank F (K i) = g ∧ N < (upper_range_set F (K i)).encard) →
      ∃ i j, i ≠ j ∧ Nonempty (K i ≃ₐ[F] K j)

def bounded_valuation_count_by_degree : Prop := ∀ g, 2 ≤ g → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (K : Type) [Field K] [Algebra F K], transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → kaehler_differential_rank F K = g → (upper_range_set F K).encard ≤ B

def bounded_rational_points_on_curves : Prop := ∀ n d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K), transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → 2 ≤ kaehler_differential_rank F K → entropy_axioms_full G t y →
    bounded_bivariate_polynomial G n → G.IsPrimitive → {p : F × F | G.evalEval p.1 p.2 = 0}.encard ≤ B

def quadratic_extension_genus_formula : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
  Squarefree f → 0 < f.natDegree → entropy_axioms_full (X ^ 2 - C f) t y → transcendental_extension_with_trivial_residues_heights_valuations_kahler k K ∧ kaehler_differential_rank k K = (f.natDegree - 1) / 2

def valuation_submodule_rank_formula_heights_valuations_kahler : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], transcendental_extension_with_trivial_residues_heights_valuations_kahler k K →
  ∀ t : K, Transcendental k t → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ V : Submodule k K,
    (∀ f, f ∈ V ↔ ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → f ∈ O ∨ (t ∉ O ∧ f / t ^ n ∈ O)) →
      finrank k V + kaehler_differential_rank k K = n * finrank k⟮t⟯ K + 1

open bounded_height_framework.V in
def conjecture_composite_statement : Prop :=
  ((∀ d, height_upper_bound_property_diophantine_approximation_framework_2 {d} fun C L => C * (1 + L)) → bounded_small_valuation_count) ∧
  ((height_upper_bound_property_diophantine_approximation_framework_2 Set.univ fun C L => C * (1 + L)) → height_bound_for_good_polynomials ∧ many_isomorphic_extensions) ∧
  ((∀ d, height_upper_bound_property_diophantine_approximation_framework_2 {d} fun C L => L + C) → bounded_valuation_count_by_degree ∧ bounded_rational_points_on_curves)

end valuation_height_bounds_4.heights_valuations_kahler
