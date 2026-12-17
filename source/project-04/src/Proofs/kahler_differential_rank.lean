module
public import Proofs.transcendence_wronskian_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField

section Defs
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def transcendental_extension_class_derivation_conductor_valuation : Prop :=
  (∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x

def kaehler_differential_submodule_heights_valuations_kahler : Submodule k Ω[K⁄k] :=
  ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O),
    Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k K u}

def defect_of_curve : ℕ := finrank k (kaehler_differential_submodule_heights_valuations_kahler k K)

def morphism_group : Set (ValuationSubring K) :=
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

def log_height_with_one {F : Type} [Field F] [NumberField F] (G : F[X][X]) : ℝ :=
  ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, diophantine_approximation_height_bounds.ht ((G.coeff i).coeff j)

def bounded_small_valuation_count : Prop := ∀ g, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], transcendental_extension_class_derivation_conductor_valuation F K → defect_of_curve F K = g → (morphism_group F K).encard ≤ B

def height_bound_for_good_polynomials : Prop := ∀ g, 2 ≤ g → ∃ N n : ℕ, ∀ d, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], transcendental_extension_class_derivation_conductor_valuation F K → defect_of_curve F K = g → N < (morphism_group F K).encard →
      ∃ (G : F[X][X]) (t y : K), entropy_axioms_full G t y ∧ bounded_bivariate_polynomial G n ∧ log_height_with_one G ≤ C * (1 + Real.log |(discr F : ℝ)|)

def many_isomorphic_extensions : Prop := ∀ g, 2 ≤ g → ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Fin (B + 1) → Type) [∀ i, Field (K i)] [∀ i, Algebra F (K i)],
    (∀ i, transcendental_extension_class_derivation_conductor_valuation F (K i) ∧ defect_of_curve F (K i) = g ∧ N < (morphism_group F (K i)).encard) →
      ∃ i j, i ≠ j ∧ Nonempty (K i ≃ₐ[F] K j)

def bounded_valuation_count_by_degree : Prop := ∀ g, 2 ≤ g → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (K : Type) [Field K] [Algebra F K], transcendental_extension_class_derivation_conductor_valuation F K → defect_of_curve F K = g → (morphism_group F K).encard ≤ B

def bounded_rational_points_on_curves : Prop := ∀ n d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K), transcendental_extension_class_derivation_conductor_valuation F K → 2 ≤ defect_of_curve F K → entropy_axioms_full G t y →
    bounded_bivariate_polynomial G n → G.IsPrimitive → {p : F × F | G.evalEval p.1 p.2 = 0}.encard ≤ B

def quadratic_extension_genus_formula : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
  Squarefree f → 0 < f.natDegree → entropy_axioms_full (X ^ 2 - C f) t y → transcendental_extension_class_derivation_conductor_valuation k K ∧ defect_of_curve k K = (f.natDegree - 1) / 2

def valuation_submodule_rank_formula_heights_valuations_kahler : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], transcendental_extension_class_derivation_conductor_valuation k K →
  ∀ t : K, Transcendental k t → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ V : Submodule k K,
    (∀ f, f ∈ V ↔ ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → f ∈ O ∨ (t ∉ O ∧ f / t ^ n ∈ O)) →
      finrank k V + defect_of_curve k K = n * finrank k⟮t⟯ K + 1

open bounded_height_framework.V in
def conjecture_composite_statement : Prop :=
  ((∀ d, height_upper_bound_property_diophantine_approximation_framework_2 {d} fun C L => C * (1 + L)) → bounded_small_valuation_count) ∧
  ((height_upper_bound_property_diophantine_approximation_framework_2 Set.univ fun C L => C * (1 + L)) → height_bound_for_good_polynomials ∧ many_isomorphic_extensions) ∧
  ((∀ d, height_upper_bound_property_diophantine_approximation_framework_2 {d} fun C L => L + C) → bounded_valuation_count_by_degree ∧ bounded_rational_points_on_curves)

end valuation_height_bounds_4.heights_valuations_kahler
