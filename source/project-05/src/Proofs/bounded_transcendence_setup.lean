module
public import Proofs.bounded_height_property
public import Proofs.valuation_height_bound_2
public import Proofs.valuation_ring_specialization

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

def bounded_finset_derivation_height_main (g : ℕ) {E : Type} [Field E] (V : Finset E) : Prop :=
  V.card ≤ g ∧ ∀ t ∈ V, bounded_algebraic_dependence g fun _ : Unit => t

def poly_valuation_lift (g : ℕ) (Φ : Polynomial ℤ) : Prop := Φ.natDegree ≤ g ∧ ∀ i, (Φ.coeff i).natAbs ≤ g

def not_algebraically_independent_wrt_bound (e : ℕ) {ι E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] (W : ι → Ω) (T : Finset ι) (w : ι → E) : Prop :=
  def_specialization E W w ∧ ¬ bounded_algebraic_dependence e fun t : T => w t

namespace number_field_setup
variable (S : number_field_setup)

def good_element_transcendence_setup (g : ℕ) (θ : S.k) : Prop :=
  S.setup_satisfies_conditions g θ ∧ (∀ b, S.ω.Λ b = ∅) ∧
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.pointed_stalk_hom K₀) (orthogonal_pair_l : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.good_tuple_condition_transcendence_setup g Z orthogonal_pair_l ζ T₀ ∧ S.frobenius_twisted_vector Z = Set.univ

structure valuation_data_structure_transcendence_setup (g : ℕ) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (P : S.G.pointed_stalk_hom Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))) where
  H : AddSubgroup (S.G.pointed_stalk_hom S.E)
  Q : S.G.pointed_stalk_hom Ω
  η : Fin (S.r + 1) → Ω
  p : ℕ
  lam : Fin p → Fin S.ω.g → S.E
  n : ℕ
  V : Finset S.E
  sized : S.good_tuple_condition_transcendence_setup g P o ξ T
  basis : IsTranscendenceBasis S.E fun t : T => ξ t
  map_4 : S.ω.base_point_condition o η ∧ Q.compatibility_condition_extension_data_boundedness η ∧ ∀ l, bounded_dependence_with_constant g (fun t : T => ξ t) (η l)
  frobenius_twisted_eq : S.frobenius_twisted_vector (P - Q) = H
  approximation_closed_under_subtraction : ∃ o' b T', S.good_tuple_condition_transcendence_setup g (P - Q) o' b T'
  le : H ≤ S.stabilizer_subgroup_transcendence_setup P
  exists_mth_root_in_idele_group : divisible_subgroup H
  index : 0 < n ∧ n ≤ g ∧ ∀ s ∈ S.stabilizer_subgroup_transcendence_setup P, n • s ∈ H
  constants : bounded_finset_derivation_height_main g V ∧ p ≤ g ∧ ∀ i a, lam i a ∈ V
  frame : ∀ v : Fin S.ω.g → S.E,
    (∀ i, ∑ a, lam i a * v a = 0) ↔ ∃ D, S.derivation_component D P = fun a => algebraMap S.E Ω (v a)
  h_col_matrix_zero : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ a, lam i a • S.derivation_component D P a = 0) → ∀ l, D (η l) = 0
  basis_decomposition_implies_property : ∀ τ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, τ t = t) →
    ∀ x, (x ∈ S.frobenius_twisted_vector P ↔ S.base_tag_true τ x ∈ S.frobenius_twisted_vector P) ∧ (x ∈ H ↔ S.base_tag_true τ x ∈ H)

end number_field_setup
end valuation_height_bounds_4.derivation_height_main
