import Proofs.schneider_transcendence_height

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties IntermediateField

namespace bounded_height_framework.valuation_bound_main_theorem

def denominator_2 {A : Type} [CommRing A] (t u v x y z : A) : A := (u ^ 2 + (t ^ 6 - 1) * v ^ 2) * x ^ 3 +
  (t ^ 6 - 1) * (u ^ 2 + 2 * (t ^ 6 - 1) * v ^ 2) * y ^ 3 + (t ^ 6 - 1) ^ 2 * (u ^ 2 + 3 * (t ^ 6 - 1) * v ^ 2) * z ^ 3

def valuation_extension_property_valuation_bound_main_theorem (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) : Prop := ∀ (K' : Type) [Field K']
  [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] [FiniteDimensional K K'],
  (∀ O : ValuationSubring K', n_residue_valuation_subring k n O → ∀ a : K', ∃ b : K, O.valuation a = O.valuation (algebraMap K K' b)) →
    ∀ (E : IntermediateField k K') (p : ℕ), 0 < p → ¬ property_v_valuation_subring_cover k E p

def lifting_property_submodule_rank_annihilator (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t u x y : K) : Prop :=
  adjoin k {t, u, x, y} = ⊤ ∧ AlgebraicIndependent k ![t, x, y] ∧ denominator_2 t u 1 x y 1 = 0

def Integral : Prop := ∀ (k : Type) [Field k] [CharZero k], ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t u x y : K),
  lifting_property_submodule_rank_annihilator k t u x y ∧ ∀ P : MvPolynomial (Fin 4) k, aeval ![t, u, x, y] P = 0 ↔ denominator_2 (X 0) (X 1) 1 (X 2) (X 3) 1 ∣ P

def alg_closed_valuation_consequence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] (t u x y : K),
  lifting_property_submodule_rank_annihilator k t u x y → valuation_extension_property_valuation_bound_main_theorem k K 3

def finitely_generated_zero_set : Prop := ∀ (F : Type) [Field F] [CharZero F], (⊤ : IntermediateField ℚ F).FG →
  {t : F | ∃ u v x y z : F, (u ≠ 0 ∨ v ≠ 0) ∧ (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ denominator_2 t u v x y z = 0}.Finite

def no_principal_generator : Prop := ∀ (F : Type) [Field F] [CharZero F], (⊤ : IntermediateField ℚ F).FG →
  ∃ P : MvPolynomial (Fin 4) F, ¬ denominator_2 (X 0) (X 1) 1 (X 2) (X 3) 1 ∣ P ∧
    ∀ a : Fin 4 → F, denominator_2 (a 0) (a 1) 1 (a 2) (a 3) 1 = 0 → eval a P = 0

def valuation_bound_property_valuation_bound_main_theorem : Prop := ∀ (F : Type) [Field F] (O : ValuationSubring F) (t u v x y z : F), O.valuation 6 = 1 →
  (u ≠ 0 ∨ v ≠ 0) → (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → denominator_2 t u v x y z = 0 → O.valuation (t ^ 6 - 1) < 1 →
    ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2

def bounded_valuation_set_finite : Prop := ∀ (F : Type) [Field F] [CharZero F], (⊤ : IntermediateField ℚ F).FG →
  {t : F | ∀ O : ValuationSubring F, O.valuation 6 = 1 → O.valuation (t ^ 6 - 1) < 1 →
    ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2}.Finite

def is_uniformizer_height_valuation_transfer {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (S : Set Ω) (π : Ω) : Prop :=
  π ≠ 0 ∧ O.valuation π < 1 ∧ ∀ a ∈ S, a ≠ 0 → ∃ j : ℤ, O.valuation a = O.valuation π ^ j

def transcendental_discrete_valuation : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (ϖ : Ω), Transcendental L ϖ →
  (∃ O : ValuationSubring Ω, (∀ a : L, algebraMap L Ω a ∈ O) ∧ O.valuation ϖ < 1) ∧
    ∀ O : ValuationSubring Ω, (∀ a : L, algebraMap L Ω a ∈ O) → O.valuation ϖ < 1 → is_uniformizer_height_valuation_transfer O (adjoin L {ϖ}) ϖ

def finite_place_integrality : Prop := ∀ (M Ω : Type) [Field M] [Field Ω] [Algebra M Ω] (O : ValuationSubring Ω) (ϖ r : Ω) (n : ℕ), 0 < n →
  is_uniformizer_height_valuation_transfer O (Set.range (algebraMap M Ω)) ϖ → r ^ n ∈ Set.range (algebraMap M Ω) →
    O.valuation r ^ n = O.valuation ϖ → is_uniformizer_height_valuation_transfer O (adjoin M {r}) r

def valuation_square_membership_implies_adjoin : Prop := ∀ (M Ω : Type) [Field M] [Field Ω] [Algebra M Ω] (O : ValuationSubring Ω) (ϖ r : Ω) (j : ℤ),
  O.valuation 2 = 1 → is_uniformizer_height_valuation_transfer O (Set.range (algebraMap M Ω)) ϖ → r ^ 2 ∈ Set.range (algebraMap M Ω) →
    O.valuation r = O.valuation ϖ ^ j → is_uniformizer_height_valuation_transfer O (adjoin M {r}) ϖ

def valuation_property_comap_preservation : Prop := ∀ (k K Ω : Type) [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower k K Ω] [Algebra.IsAlgebraic K Ω] (n : ℕ) (O : ValuationSubring Ω), n_residue_valuation_subring k n O →
    n_residue_valuation_subring k n (O.comap (algebraMap K Ω))

def subfield_valuation_trichotomy : Prop := ∀ (L Ω : Type) [Field L] [CharZero L] [Field Ω] [Algebra L Ω] (ξ : Ω)
  [FiniteDimensional (adjoin L {ξ}) Ω] (O : ValuationSubring Ω) (S : Subfield Ω), (∀ a : L, algebraMap L Ω a ∈ O) →
    (∀ a ∈ S, a ∈ O) ∨ ∃ π ∈ S, is_uniformizer_height_valuation_transfer O S π

def derivation_integral_closure : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
  (M M' : IntermediateField k Ω) (π : Ω) (D : Derivation k Ω Ω), (∀ a : k, algebraMap k Ω a ∈ O) → M ≤ M' →
  (∀ a ∈ M', IsAlgebraic M a) → π ∈ M → is_uniformizer_height_valuation_transfer O M' π → (∀ a ∈ M, a ∈ O → D a ∈ O) → ∀ a ∈ M', a ∈ O → D a ∈ O

def derivation_valuation_transcendental_quadratic : Prop := ∀ (L Ω : Type) [Field L] [CharZero L] [Field Ω] [Algebra L Ω] (O : ValuationSubring Ω) (ξ w : Ω)
  (q : Polynomial L) (D : Derivation L Ω Ω), (∀ a : L, algebraMap L Ω a ∈ O) → Transcendental L ξ → q.natDegree ≤ 4 →
    w ^ 2 = Polynomial.aeval ξ q → D ξ = w → ∀ a ∈ adjoin L {ξ, w}, a ∈ O → D a ∈ O

def derivation_determinant_valuation_bound_valuation_bound_main_theorem : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] (L E : IntermediateField k Ω)
  (p : ℕ) (g : Fin p → E) (D₀ : Fin p → Derivation k E E) (D : Derivation L Ω Ω), L.FG → has_transcendence_basis L Ω 1 →
  IsTranscendenceBasis k g → (∀ a i, D₀ a (g i) = if a = i then 1 else 0) → (∃ i, D (g i) ≠ 0) → ∃ ψ : Ω, ψ ≠ 0 ∧
    ∀ O : ValuationSubring Ω, (∀ a ∈ L, a ∈ O) → ∀ z : Fin p → E, (∀ i, (z i : Ω) ∈ O ∧ D (z i) ∈ O) →
      ψ * ((Matrix.of fun a i => D₀ a (z i)).det : E) ∈ O

def graded_trace_decomposition : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] (L E : IntermediateField k Ω)
  (p : ℕ) (D : Derivation L Ω Ω), L.FG → has_transcendence_basis L Ω 1 → D ≠ 0 → property_v_valuation_subring_cover k E p →
    (∀ O : ValuationSubring Ω, (∀ a ∈ L, a ∈ O) → ∀ a ∈ E, a ∈ O → D a ∈ O) → ∀ a ∈ E, IsAlgebraic L a

def alg_closed_independent_replacement : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (t u x y s : Ω),
  AlgebraicIndependent k ![t, x, y] → denominator_2 t u 1 x y 1 = 0 → s ^ 3 = t ^ 6 - 1 → ∃ l : Fin 2 → Ω,
    AlgebraicIndependent k ![t, l 0, l 1] ∧ ∀ i, ∃ (ξ w : Ω) (q : Polynomial (adjoin k {s, t, l i})),
      Transcendental (adjoin k {s, t, l i}) ξ ∧ q.natDegree ≤ 4 ∧ w ≠ 0 ∧ w ^ 2 = Polynomial.aeval ξ q ∧
        ∀ a ∈ ({u, x, y} : Set Ω), a ∈ adjoin (adjoin k {s, t, l i}) {ξ, w}

def integrality_cone_fundamental_theory : Prop := ∀ (k K : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] (t u x y : K),
  lifting_property_submodule_rank_annihilator k t u x y → ∀ (K' : Type) [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
  [FiniteDimensional K K'],
  (∀ O : ValuationSubring K', n_residue_valuation_subring k 3 O → ∀ a : K', ∃ b : K, O.valuation a = O.valuation (algebraMap K K' b)) →
    ∀ (E : IntermediateField k K') (p : ℕ), property_v_valuation_subring_cover k E p →
      ∀ a ∈ E, IsAlgebraic (adjoin k {algebraMap K K' t}) a

def cubic_form_nonzero_solution : Prop := ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (T r : κ) (x y β : K), T ≠ 0 →
  AlgebraicIndependent κ ![x, y] → β ∈ adjoin κ {x, y} →
    β ^ 2 * (x ^ 3 + algebraMap κ K (2 * T) * y ^ 3 + algebraMap κ K (3 * T ^ 2)) =
      algebraMap κ K r * (x ^ 3 + algebraMap κ K T * y ^ 3 + algebraMap κ K (T ^ 2)) → β = 0

def alg_closed_adjoin_characterization : Prop := ∀ (k K : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] (t u x y : K),
  lifting_property_submodule_rank_annihilator k t u x y → ∀ a : K, IsAlgebraic (adjoin k {t}) a → a ∈ adjoin k {t}

def valuation_extension_algebraic_agreement : Prop := ∀ (κ K K' : Type) [Field κ] [CharZero κ] [Field K] [Field K'] [Algebra κ K] [Algebra κ K']
  [Algebra K K'] [IsScalarTower κ K K'] [FiniteDimensional K K'] (O : ValuationSubring K) (O₁ : ValuationSubring K'),
  (∀ a : K, IsAlgebraic κ a → a ∈ Set.range (algebraMap κ K)) →
  (∀ a : κ, algebraMap κ K a ∈ O ↔ algebraMap κ K' a ∈ O₁) → ∃ O' : ValuationSubring K',
    (∀ a : K, algebraMap K K' a ∈ O' ↔ a ∈ O) ∧ ∀ a : K', IsAlgebraic κ a → (a ∈ O' ↔ a ∈ O₁)

def discr_divisibility_subset : Prop := ∀ (k K : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] (t u x y : K),
  lifting_property_submodule_rank_annihilator k t u x y → ∀ (ϖ : K) (e : ℕ), (ϖ = t⁻¹ ∨ ∃ c : k, ϖ = t - algebraMap k K c) → 1 < e →
    ∃ O : ValuationSubring K, n_residue_valuation_subring k 3 O ∧ O.valuation ϖ < 1 ∧ ∀ a : K, O.valuation a ^ e ≠ O.valuation ϖ

def valuation_property_negation : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (t : Ω)
  (E M : IntermediateField k Ω) (p : ℕ), Transcendental k t → t ∈ M → E ≤ M → (∀ a ∈ M, IsAlgebraic (adjoin k {t}) a) →
  (∀ (O : ValuationSubring Ω) (ϖ : Ω), (∀ a : k, algebraMap k Ω a ∈ O) → (ϖ = t⁻¹ ∨ ∃ c : k, ϖ = t - algebraMap k Ω c) →
    O.valuation ϖ < 1 → is_uniformizer_height_valuation_transfer O M ϖ) → 0 < p → ¬ property_v_valuation_subring_cover k E p

end bounded_height_framework.valuation_bound_main_theorem
