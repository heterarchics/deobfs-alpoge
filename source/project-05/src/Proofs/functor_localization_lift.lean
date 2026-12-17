module
public import Proofs.group_law_structure

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

structure functor_with_localization_lift (T : functor_structure ρ) (t : ℕ) : Type 1 where
  tree_truncation_data : ∀ (R : Type) [CommRing R] [Algebra k R], Type
  [group : ∀ (R : Type) [CommRing R] [Algebra k R], AddCommGroup (tree_truncation_data R)]
  map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S], (R →ₐ[k] S) → tree_truncation_data R →+ tree_truncation_data S
  map_id : ∀ {R : Type} [CommRing R] [Algebra k R] (P : tree_truncation_data R), map (AlgHom.id k R) P = P
  map_map : ∀ {R S U : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing U] [Algebra k U]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] U) (P : tree_truncation_data R), map f' (map f P) = map (f'.comp f) P
  proj : ∀ {R : Type} [CommRing R] [Algebra k R], tree_truncation_data R →+ T.tree_truncation_data R
  proj_map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : tree_truncation_data R),
    proj (map f P) = T.map f (proj P)
  normalized_weyl_element : ∀ {R : Type} [CommRing R] [Algebra k R], Additive (Fin t → Rˣ) →+ tree_truncation_data R
  functor_lift : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (u : Fin t → Rˣ),
    map f (normalized_weyl_element (.ofMul u)) = normalized_weyl_element (.ofMul fun j => Units.map (f : R →* S) (u j))
  injective_weyl_element : ∀ {R : Type} [CommRing R] [Algebra k R], Function.Injective (normalized_weyl_element (R := R))
  exact : ∀ {R : Type} [CommRing R] [Algebra k R] (P : tree_truncation_data R), proj P = 0 ↔ ∃ u, normalized_weyl_element u = P
  lift : ∀ {R : Type} [CommRing R] [Algebra k R] (P : T.tree_truncation_data R), ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ f ∈ s,
    ∃ Q : tree_truncation_data (Localization.Away f), proj Q = T.map (IsScalarTower.toAlgHom k R (Localization.Away f)) P

attribute [instance] functor_with_localization_lift.group

def main_existence_claim_derivation_height_main : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ →
    ∀ (T : functor_structure ρ) (o : Fin (r + 1)) (e : Fin (r + 1) → k), T.extended_graph_type (0 : T.tree_truncation_data k) o e →
    ∀ (ω : gluing_data_structure_derivation_height_main ρ) (h : ω.g = r + 1), (∀ b, ω.Λ b = ∅ ↔ T.chart_covering_bijection b) →
      T.dual_number_subtraction_condition o e (fun a => ω.c (a.cast h.symm)) →
      ∃ G : ω.group_structure_data, ω.derivation_vanishing_property_good_points_derivations ∧ ω.ring_like_structure_on_relation ∧ ∀ (L : Type) [Field L] [Algebra k L],
        ∃ e : T.tree_truncation_data L ≃+ G.pointed_stalk_hom L, ∀ P x, (e P).compatibility_condition_extension_data_boundedness x ↔ T.compatibility_condition_extension_data_boundedness P x

def main_claim_implication : Prop := addition_law_exists → dual_number_derivation_lift_2 → subtraction_law_exists → main_existence_claim_derivation_height_main

def reduction_existence_claim : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ →
    ∀ T : functor_structure ρ, (∀ j, T.chart_covering_bijection j) → ∀ (t : ℕ) (X : functor_with_localization_lift T t),
    ∃ (r' n : ℕ) (ρ' : Fin n → MvPolynomial (Fin (r' + 1)) k) (T' : functor_structure ρ')
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.tree_truncation_data R ≃+ T'.tree_truncation_data R) (o : Fin (r' + 1)) (e : Fin (r' + 1) → k)
      (ω : gluing_data_structure_derivation_height_main ρ') (h : ω.g = r' + 1), aeval_scaling_coefficients ρ' ∧
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.tree_truncation_data R),
        φ S (X.map f P) = T'.map f (φ R P)) ∧
      T'.extended_graph_type (0 : T'.tree_truncation_data k) o e ∧ (∀ b, ω.Λ b = ∅ ↔ T'.chart_covering_bijection b) ∧ T'.dual_number_subtraction_condition o e fun a => ω.c (a.cast h.symm)

def bezout_ideal_quotient_lifting : Prop := addition_law_exists → reduction_existence_claim

end valuation_height_bounds_4.derivation_height_main
