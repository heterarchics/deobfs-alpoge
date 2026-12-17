import Mathlib

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
open Function

abbrev integral_span (k : Type) [Field k] : Type := AlgebraicClosure (RatFunc k)

def block_to_move (k : Type) [Field k] : integral_span k := algebraMap (RatFunc k) (integral_span k) RatFunc.X

variable {k : Type} [Field k]

abbrev padic_integral_closure (u : integral_span k) : Subalgebra (Algebra.adjoin k {u}) (integral_span k) :=
  integralClosure (Algebra.adjoin k {u}) (integral_span k)

def galois_group_fixing_set (s : Set (integral_span k)) : Subgroup (integral_span k ≃ₐ[k] integral_span k) :=
  fixingSubgroup _ (insert (block_to_move k) s ∪ {x | IsAlgebraic k x})

def congruent_mod_lattice_matrix_quadratic_forms_2 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (σ τ : Ω → Ω) : Prop :=
  ∀ x ∈ O, σ x ∈ O ∧ τ x ∈ O ∧ σ x - τ x ∈ O.nonunits

def ramification_character_condition {s : Set (integral_span k)} {M : Type} [Group M] (χ : galois_group_fixing_set s →* M) : Prop :=
  (∃ s' : Set (integral_span k), s'.Finite ∧ ∀ σ, (∀ x ∈ s', σ.1 x = x) → χ σ = 1) ∧
    ∀ σ (O : ValuationSubring (integral_span k)), (∀ c, algebraMap k _ c ∈ O) → congruent_mod_lattice_matrix_quadratic_forms_2 O σ.1 id → χ σ = 1

def derivation_dual_number_hom : Prop := ∀ (E K : Type) [Field E] [Field K] [Algebra E K], Algebra.EssFiniteType E K →
  (∀ s : K →ₐ[E] DualNumber K, (∀ x, (s x).fst = x) → ∀ x, (s x).snd = 0) → Algebra.IsAlgebraic E K

def padic_valuation_subring_and_galois_automorphisms : Prop := ∀ (R K Ω : Type) [CommRing R] [Field K] [Field Ω] [IsAlgClosed Ω] (j : R →+* K)
  (f : R →+* Ω), Injective j → ∃ (O : ValuationSubring K) (e : O →+* Ω) (h : ∀ a, j a ∈ O), ∀ a, e ⟨j a, h a⟩ = f a

def injectivity_from_fraction_ring_neron_group_law_main_theorems_3 : Prop := ∀ (k R K : Type) [Field k] [CommRing R] [Field K] [Algebra k R] [Algebra k K]
  [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K] (g : R →ₐ[k] K), Algebra.EssFiniteType k K →
    Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range g)) K → Injective g

def twist_data : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Algebra L Ω] [IsGalois L Ω] [Field F] (S : Subring Ω)
  (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (e e' : S →+* F), (∀ (x : S) (c : L), x = algebraMap L Ω c → e x = e' x) →
    ∃ σ : Ω ≃ₐ[L] Ω, ∀ x : S, e' x = e ⟨σ x, h σ x x.2⟩

def valuation_ring_maximal_ideal_property : Prop := ∀ (k : Type) [Field k] (u : integral_span k) (P : Ideal (padic_integral_closure u)),
  u = block_to_move k ∨ u = (block_to_move k)⁻¹ → P.IsMaximal → (∀ x : padic_integral_closure u, ∃ c : padic_integral_closure u, IsAlgebraic k c.1 ∧ x - c ∈ P) ∧
    ∃ O : ValuationSubring (integral_span k), (∀ x, x ∈ O ↔ ∃ a b : padic_integral_closure u, b ∉ P ∧ x * b = a) ∧
      ∀ x : padic_integral_closure u, x.1 ∈ O.nonunits ↔ x ∈ P

def valuation_aeval_commutes : Prop := ∀ (k : Type) [Field k] (y : integral_span k), y ∈ padic_integral_closure (block_to_move k) → y ∈ padic_integral_closure (block_to_move k)⁻¹ →
  IsAlgebraic k y

def character_lifting_existence : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (integral_span k))
  (χ : galois_group_fixing_set s →* Multiplicative (ZMod p)) (u : integral_span k), u = block_to_move k ∨ u = (block_to_move k)⁻¹ → ramification_character_condition χ →
    ∃ y ∈ padic_integral_closure u, ∀ σ : galois_group_fixing_set s, σ.1 y - y = ((χ σ).toAdd.val : ℕ)

def frobenius_fixed_element_decomposition : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (integral_span k)), s.Finite →
  ∃ v : Finset (integral_span k), ∀ y ∈ padic_integral_closure (block_to_move k), ∀ y' ∈ padic_integral_closure (block_to_move k)⁻¹,
    (∀ σ ∈ galois_group_fixing_set s, σ (y - y') = y - y') → ∃ i : ℕ, ∃ a ∈ padic_integral_closure (block_to_move k), ∃ a' ∈ padic_integral_closure (block_to_move k)⁻¹,
      (∀ σ ∈ galois_group_fixing_set s, σ a = a) ∧
        (y - y') ^ p ^ i - a - a' ∈ Submodule.span (algebraicClosure k (integral_span k)) (v : Set (integral_span k))

def character_range_cardinality_bound : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (integral_span k)), s.Finite →
  ∃ r : ℕ, ∀ (M : Type) [CommGroup M] (χ : galois_group_fixing_set s →* M), (∀ σ, χ σ ^ p = 1) → ramification_character_condition χ →
    (Set.range χ).encard ≤ r

def valuation_subring_construction_neron_group_law_main_theorems : Prop := ∀ (k : Type) [Field k] [Fintype k] (s : Set (integral_span k)) (N : ℕ), s.Finite →
  ∃ (m : ℕ) (a : Fin N → integral_span k) (O : Fin N → ValuationSubring (integral_span k))
    (φ : Fin N → integral_span k ≃ₐ[k] integral_span k), 0 < m ∧ Injective a ∧ ∀ i, IsAlgebraic k (a i) ∧
      (∀ y ∈ padic_integral_closure (block_to_move k), y ∈ O i) ∧ block_to_move k - a i ∈ (O i).nonunits ∧ (∀ x ∈ insert (block_to_move k) s, φ i x = x) ∧
        congruent_mod_lattice_matrix_quadratic_forms_2 (O i) (φ i) (· ^ Fintype.card k ^ m)

def implication_galois_valuation_to_character : Prop := twist_data → valuation_ring_maximal_ideal_property → character_lifting_existence
def implication_integrality_to_character_bound : Prop := valuation_aeval_commutes → character_lifting_existence → frobenius_fixed_element_decomposition → character_range_cardinality_bound
def implication_galois_valuation_to_construction_neron_group_law_main_theorems_3 : Prop := twist_data → valuation_ring_maximal_ideal_property → valuation_subring_construction_neron_group_law_main_theorems

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
