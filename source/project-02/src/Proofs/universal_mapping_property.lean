module
public import Proofs.functor_localization_lift

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace functor_with_localization_lift
variable {T : functor_structure ρ} {t : ℕ} (X : functor_with_localization_lift T t)

def universal_mapping_property_condition : Prop :=
  ∀ b, ∃ σ : ∀ (R : Type) [CommRing R] [Algebra k R], {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0} →
      X.tree_truncation_data R,
    (∀ (R : Type) [CommRing R] [Algebra k R] x, T.solution_point_data (X.proj (σ R x)) b x.1) ∧
    ∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) x y,
      (∀ l, y.1 l = f (x.1 l)) → X.map f (σ R x) = σ S y

def reduced_system_existence : Prop :=
  ∃ (r' n : ℕ) (ρ' : Fin n → MvPolynomial (Fin (r' + 1)) k) (T' : functor_structure ρ')
    (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.tree_truncation_data R ≃+ T'.tree_truncation_data R) (o : Fin (r' + 1)) (e : Fin (r' + 1) → k)
    (ω : gluing_data_structure_derivation_height_main ρ') (h : ω.g = r' + 1), abelian_function_data ρ' ∧
    (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.tree_truncation_data R),
      φ S (X.map f P) = T'.map f (φ R P)) ∧
    T'.solution_point_data (0 : T'.tree_truncation_data k) o e ∧ (∀ b, ω.Λ b = ∅ ↔ T'.good_parametrization_structure b) ∧ T'.dual_number_subtraction_condition o e fun a => ω.c (a.cast h.symm)

end functor_with_localization_lift
end valuation_height_bounds_3.derivation_height_main
