module
public import Proofs.kahler_differential_rank
public import Proofs.adic_differential_equations

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Module Polynomial IntermediateField bounded_height_framework.V Finset valuation_height_bounds_4.heights_valuations_kahler

structure witt_polynomial_data (k K : Type) [Field k] [Field K] [Algebra k K] where
  t : K
  transcendental : Transcendental k t
  m : ℕ
  ω : Basis (Fin (m + 1)) k⟮t⟯ K
  d : Fin (m + 1) → ℕ
  omega_zero_eq_one : ω 0 = 1
  d_zero : d 0 = 0
  d_pos : ∀ l, l ≠ 0 → 0 < d l
  trace_eq_aeval_minpoly : ∀ l, l ≠ 0 → Algebra.trace k⟮t⟯ K (ω l) = 0
  table : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → k[X]
  mul_eq : ∀ l l', ω l * ω l' = ∑ a, aeval t (table l l' a) * ω a
  hermite_degree_bound : ∀ l l' a, table l l' a ≠ 0 → (table l l' a).natDegree + d a ≤ d l + d l'
  dual : Fin (m + 1) → K
  dual_basis_trace_identity : ∀ l l', Algebra.trace k⟮t⟯ K (ω l * dual l') = if l = l' then 1 else 0
  D : Derivation k K K
  det_t_eq_one : D t = 1

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def kaehler_differential_condition_heights_valuations_kahler (k : Type) [Field k] [Algebra k K] (t s : K) : Prop :=
  s • KaehlerDifferential.D k K t ∈ kaehler_differential_submodule_heights_valuations_kahler k K

abbrev witt_polynomial_data.witt_polynomial_data_index_type (𝓑 : witt_polynomial_data k K) : Type := (l : Fin (𝓑.m + 1)) × Fin (𝓑.d l - 1)

def witt_polynomial_data.submodule_x (𝓑 : witt_polynomial_data k K) (a : 𝓑.witt_polynomial_data_index_type) : K := 𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1

def witt_polynomial_data.basis_twist_valuation_condition (𝓑 : witt_polynomial_data k K) : Prop := ∀ a, kaehler_differential_condition_heights_valuations_kahler k 𝓑.t (𝓑.submodule_x a)

structure derivation_extension_data (D : Derivation k K K) (ι : Type) [DecidableEq ι] : Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  [algebra : Algebra k L]
  x : ι → K →ₐ[k] L
  independent : ∀ i (n : ℕ) (f : Fin n → K), LinearIndependent k f →
    LinearIndependent (adjoin k (⋃ j ∈ ({i}ᶜ : Set ι), Set.range (x j))) (x i ∘ f)
  adjoin_eq : adjoin k (⋃ j, Set.range (x j)) = ⊤
  pd : ι → Derivation k L L
  pd_diagonal : ∀ i j f, pd i (x j f) = if i = j then x i (D f) else 0

attribute [instance] derivation_extension_data.field derivation_extension_data.charZero derivation_extension_data.algebra

def derivation_extension_data.adjoin_pair {D : Derivation k K K} {ι : Type} [DecidableEq ι] (P : derivation_extension_data D ι) (I : Set ι) :
    IntermediateField k P.L :=
  adjoin k (⋃ j ∈ I, Set.range (P.x j))

def evaluate_generator_at_twist {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)) (j : 𝓑.witt_polynomial_data_index_type ⊕ ι)
    (a : 𝓑.witt_polynomial_data_index_type) : P.L :=
  P.x j (𝓑.submodule_x a)

end Defs

def integral_basis_existence_heights_valuations_kahler_3 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], transcendental_extension_with_trivial_residues_heights_valuations_kahler k K →
  ∀ t : K, Transcendental k t → ∃ 𝓑 : witt_polynomial_data k K, 𝓑.t = t ∧
    (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f → ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t (c l) * 𝓑.ω l) ∧
    ∀ f : K, IsIntegral (Algebra.adjoin k {t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t⁻¹ (c l) * (𝓑.ω l / t ^ 𝓑.d l)

def kaehler_trace_equivalence_heights_valuations_kahler : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t s : K), Transcendental k t →
  FiniteDimensional k⟮t⟯ K →
    ((∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → t ∈ O → s • KaehlerDifferential.D k K t ∈
        Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}) ↔
      ∀ f : K, IsIntegral (Algebra.adjoin k {t}) f → (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t})

def basis_properties_conjecture : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K),
  LinearIndependent k 𝓑.submodule_x ∧ (∀ s, kaehler_differential_condition_heights_valuations_kahler k 𝓑.t s → s ∈ Submodule.span k (Set.range 𝓑.submodule_x)) ∧
    valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank k K ≤ Fintype.card 𝓑.witt_polynomial_data_index_type ∧
      (𝓑.basis_twist_valuation_condition → valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank k K = Fintype.card 𝓑.witt_polynomial_data_index_type) ∧
        Function.Bijective fun s : K => s • KaehlerDifferential.D k K 𝓑.t

def basis_with_valuation_existence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], transcendental_extension_with_trivial_residues_heights_valuations_kahler k K →
  ∀ t : K, Transcendental k t → ∃ 𝓑 : witt_polynomial_data k K, 𝓑.t = t ∧ 𝓑.basis_twist_valuation_condition

def schanuel_bounded_degree_condition (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], transcendental_extension_with_trivial_residues_heights_valuations_kahler k K →
  ∀ (t s : K), Transcendental k t → s ≠ 0 → kaehler_differential_condition_heights_valuations_kahler k t s → kaehler_differential_condition_heights_valuations_kahler k t (t * s) →
    ∀ σ : Fin (valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank k K) → K, LinearIndependent k σ → (∀ a, kaehler_differential_condition_heights_valuations_kahler k t (σ a)) →
      ∃ (e : ℕ) (G : k[X][X]), e ≤ n (valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank k K) ∧
        entropy_axioms_full G t (∑ a : Fin (valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank k K), (e : K) ^ (a : ℕ) * σ a) ∧
        bounded_bivariate_polynomial G (n (valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank k K)) ∧ G.IsPrimitive

def auxiliary_decomposition_data_height_bound_specialization : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], transcendental_extension_with_trivial_residues_heights_valuations_kahler k K →
  ∀ (D : Derivation k K K) (t : K), D t = 1 → ∀ (A : Type) [Fintype A] (s : A → K), (∀ a, kaehler_differential_condition_heights_valuations_kahler k t (s a)) →
    ∃ (Ξ Γ : Finset K) (S : Finset k) (N : ℕ), (∀ u ∈ Ξ, D u ≠ 0) ∧
      ∀ (F : Type) [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F), (∀ g ∈ Γ, g ∈ z.A) →
        (∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ c ∈ S, w (z.val (algebraMap k K c)) ≤ ν) →
          ∃ u ∈ Ξ, ∀ a, w (z.val (s a)) ≤ N * ν ^ N * w (z.val (D u / u))) ∧
        ∀ O : ValuationSubring F, (∀ c ∈ S, z.val (algebraMap k K c) ∈ O) → ∃ u ∈ Ξ, O.valuation (z.val u) = 1 ∧
          (∀ a, z.val (s a / D u) ∈ O) ∧ ∀ a b, z.val ((s a * D (s b) - s b * D (s a)) / D u ^ 3) ∈ O

def joint_extension_property : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  transcendental_extension_with_trivial_residues_heights_valuations_kahler k K → ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : Algebra L E) (_ : IsScalarTower k L E)
    (y : K →ₐ[k] E), transcendental_extension_with_trivial_residues_heights_valuations_kahler L E ∧ adjoin L (Set.range y) = ⊤ ∧
    (∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent L (y ∘ f)) ∧
    ∀ (D₁ : Derivation k L L) (D₂ : Derivation k K K), ∃ D : Derivation k E E,
      (∀ c, D (algebraMap L E c) = algebraMap L E (D₁ c)) ∧ ∀ f, D (y f) = y (D₂ f)

def derivation_prolongation_exists : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], transcendental_extension_with_trivial_residues_heights_valuations_kahler k K →
  ∀ (D : Derivation k K K) (ι : Type) [Fintype ι] [DecidableEq ι], Nonempty (derivation_extension_data D ι)

def prolongation_embedding_compatibility : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (ι ι' : Type)
  [Fintype ι] [DecidableEq ι] [DecidableEq ι'] (P : derivation_extension_data D ι) (P' : derivation_extension_data D ι') (e : ι ↪ ι'),
    ∃ ψ : P.L →ₐ[k] P'.L, (∀ i f, ψ (P.x i f) = P'.x (e i) f) ∧ (∀ i g, P'.pd (e i) (ψ g) = ψ (P.pd i g)) ∧
      ∀ j, j ∉ Set.range e → ∀ g, P'.pd j (ψ g) = 0

def prolongation_matrix_nonsingular : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (ι A : Type)
  [DecidableEq ι] [Fintype A] [DecidableEq A] (P : derivation_extension_data D ι) (e : A ↪ ι) (f : A → K), LinearIndependent k f →
    (Matrix.of fun j b => P.x (e j) (f b)).det ≠ 0

def implication_to_heights_valuations_kahler_2 : Prop := kaehler_trace_equivalence_heights_valuations_kahler → basis_properties_conjecture
def implication_to_heights_valuations_kahler_3 : Prop := integral_basis_existence_heights_valuations_kahler_3 → kaehler_trace_equivalence_heights_valuations_kahler → basis_with_valuation_existence
def existence_of_bounded_degree_condition : Prop := basis_with_valuation_existence → basis_properties_conjecture → ∃ n, schanuel_bounded_degree_condition n
def implication_to_heights_valuations_kahler_4 : Prop := joint_extension_property → derivation_prolongation_exists
def integral_basis_kaehler_conjunction : Prop := integral_basis_existence_heights_valuations_kahler_3 → kaehler_trace_equivalence_heights_valuations_kahler → basis_properties_conjecture → quadratic_extension_genus_formula ∧ valuation_submodule_rank_formula_heights_valuations_kahler

end bounded_height_framework.valuation_transcendence_main
