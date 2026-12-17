module
public import Proofs.holomorphic_injectivity
public import Proofs.valuation_dominance_properties

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField MvPolynomial Pointwise

structure number_field_setup : Type 1 where
  k : Type
  [field : Field k]
  [numberField : NumberField k]
  r : ℕ
  ι : Type
  ρ : ι → MvPolynomial (Fin (r + 1)) k
  homogeneous : aeval_scaling_coefficients ρ
  ω : gluing_data_structure_derivation_height_main ρ
  G : ω.group_structure_data
  spanning : ω.derivation_vanishing_property_good_points_derivations
  closed : ω.ring_like_structure_on_relation
  E : Type
  [e_le_k_via_span_condition : Field E]
  [algebra : Algebra k E]
  [closure : IsAlgClosure k E]

attribute [instance] number_field_setup.field number_field_setup.numberField number_field_setup.e_le_k_via_span_condition number_field_setup.algebra number_field_setup.closure

def divisible_subgroup {A : Type} [AddCommGroup A] (H : AddSubgroup A) : Prop :=
  ∀ m : ℕ, m ≠ 0 → ∀ s ∈ H, ∃ s' ∈ H, m • s' = s

def unit_sum_condition (F : Polynomial ℤ) : Prop :=
  ∀ j : ℕ, j ≠ 0 → ∃ (a b : Polynomial ℤ) (R : ℤ), R ≠ 0 ∧ a * F + b * (Polynomial.X ^ j - 1) = Polynomial.C R

def is_frobenius_approx {k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) (q : ℕ) (τ : E ≃ₐ[k] E) :
    Prop :=
  (∀ a, a ∈ O ↔ τ a ∈ O) ∧ ∀ a ∈ O, O.valuation (τ a - a ^ q) < 1

def fixed_value_set_finite {k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) (p : ℕ) (I : Set (E ≃ₐ[k] E)) :
    Prop :=
  {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ}.Finite

namespace number_field_setup
variable (S : number_field_setup) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

def base_tag_true (τ : S.E ≃ₐ[S.k] S.E) : Module.End ℤ (S.G.pointed_stalk_hom S.E) :=
  (S.G.map S.homogeneous (τ : S.E →ₐ[S.k] S.E)).toIntLinearMap

def const (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] :
    S.G.pointed_stalk_hom S.E →+ S.G.pointed_stalk_hom K :=
  S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K)

def derivation_component (D : Derivation S.E K K) (P : S.G.pointed_stalk_hom K) (a : Fin S.ω.g) : K :=
  S.G.submodule_x S.homogeneous a (D.restrictScalars S.k) P

def is_denominator (P : S.G.pointed_stalk_hom K) : Prop :=
  ∃ o ξ, S.ω.base_point_condition o ξ ∧ P.compatibility_condition_extension_data_boundedness ξ ∧ IntermediateField.adjoin S.E (Set.range ξ) = ⊤

def frobenius_twisted_vector (P : S.G.pointed_stalk_hom K) : Set (S.G.pointed_stalk_hom S.E) := {p | P.structure_equivalence_under_substitution S.E p}

def stabilizer_subgroup_transcendence_setup (P : S.G.pointed_stalk_hom K) : AddSubgroup (S.G.pointed_stalk_hom S.E) := AddAction.stabilizer (S.G.pointed_stalk_hom S.E) (S.frobenius_twisted_vector P)

def vanishing_condition_transcendence_setup (A : Set (S.G.pointed_stalk_hom S.E)) (δ : S.G.pointed_stalk_hom K) : Prop :=
  ∀ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e → (∀ p ∈ A, aeval p.1.rep q = 0) →
    aeval δ.1.rep q = 0

def good_set_condition_transcendence_setup (P : S.G.pointed_stalk_hom K) (A : Set (S.G.pointed_stalk_hom S.E)) : Prop := A ⊆ S.frobenius_twisted_vector P ∧ S.vanishing_condition_transcendence_setup A P

def structure_equivalence_section_bundle_quotient (P : S.G.pointed_stalk_hom K) (δ : S.G.pointed_stalk_hom L) : Prop :=
  ∀ lam : Fin S.ω.g → S.E,
    (∀ v : Fin S.ω.g → S.E, (∃ D, S.derivation_component D P = fun a => algebraMap S.E K (v a)) → ∑ a, lam a * v a = 0) →
    ∀ D : Derivation S.E L L, ∑ a, lam a • S.derivation_component D δ a = 0

def admissible_pair_transcendence_setup (H₀ H : AddSubgroup (S.G.pointed_stalk_hom S.E)) : Prop :=
  H₀ ≤ H ∧ (H₀.addSubgroupOf H).FiniteIndex ∧ divisible_subgroup H₀ ∧
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.pointed_stalk_hom K₀), S.is_denominator Z ∧ S.frobenius_twisted_vector Z = H₀

def integral_unital_tuple (O : ValuationSubring S.E) (x : Fin (S.r + 1) → S.E) : Prop :=
  (∀ l, x l ∈ O) ∧ ∃ o, S.ω.Λ o = ∅ ∧ O.valuation (x o) = 1

def Integral (O : ValuationSubring S.E) (p : S.G.pointed_stalk_hom S.E) : Prop := ∃ x, p.compatibility_condition_extension_data_boundedness x ∧ S.integral_unital_tuple O x

def congruent_mod_lattice_matrix_quadratic_forms_3 (O : ValuationSubring S.E) (p q : S.G.pointed_stalk_hom S.E) : Prop :=
  ∃ x y, p.compatibility_condition_extension_data_boundedness x ∧ q.compatibility_condition_extension_data_boundedness y ∧ S.integral_unital_tuple O x ∧ ∀ l, O.valuation (x l - y l) < 1

def nonarchimedean_absolute_value_condition (O : ValuationSubring S.E) : Prop :=
  (∀ j l α, algebraMap S.k S.E ((S.G.law j l).coeff α) ∈ O) ∧ S.Integral O 0 ∧
    ∀ (p q : S.G.pointed_stalk_hom S.E) x y, p.compatibility_condition_extension_data_boundedness x → q.compatibility_condition_extension_data_boundedness y → S.integral_unital_tuple O x → S.integral_unital_tuple O y →
      ∃ j, S.integral_unital_tuple O fun l => aeval (Sum.elim x y) (S.G.law j l)

end number_field_setup
end valuation_height_bounds_4.derivation_height_main
