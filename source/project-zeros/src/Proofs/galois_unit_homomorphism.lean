import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.cyclotomic_quotient_cardinality

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace galois_divisor_group

open NumberField NumberField.InfinitePlace shift_operator_exact_sequences

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

def unit_group_avoiding_ideals (S : Finset (Ideal (𝓞 K))) : Subgroup Mˣ :=
  ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) ∉ S), congruence_unit_subgroup M Q 0

def image_of_oeM_units : Subgroup Mˣ := (Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M)).range

def galois_perm_of_infinite_places (σ : Gal(M/K)) : Equiv.Perm (InfinitePlace M) := MulAction.toPerm σ⁻¹

def galois_unit_homomorphism (σ : Gal(M/K)) : Mˣ →* Mˣ := Units.map (σ : M →* M)

end

noncomputable def endomorphism_on_additive_subgroup {G : Type*} [CommGroup G] (φ : G →* G) (H : Subgroup G)
    (h : ∀ x ∈ H, φ x ∈ H) : AddMonoid.End (Additive H) :=
  comm_group_hom_to_additive_end ((φ.comp H.subtype).codRestrict H fun x => h x x.2)

noncomputable def endomorphism_on_additive_quotient {G : Type*} [CommGroup G] (φ : G →* G) (H N : Subgroup G)
    (hH : ∀ x ∈ H, φ x ∈ H) (hN : ∀ x ∈ N, φ x ∈ N) :
    AddMonoid.End (Additive (H ⧸ N.subgroupOf H)) :=
  comm_group_hom_to_additive_end (QuotientGroup.map (N.subgroupOf H) (N.subgroupOf H)
    ((φ.comp H.subtype).codRestrict H fun x => hH x x.2) (by
      intro x hx
      rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
      exact hN _ hx))

def restrict_endomorphism_to_subgroup_galois_divisor_group {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A) (H : AddSubgroup A)
    (h : ∀ x ∈ H, φ x ∈ H) : AddMonoid.End H :=
  (φ.comp H.subtype).codRestrict H fun x => h x x.2

def degree_zero_divisors (X : Type*) [Fintype X] : AddSubgroup (X → ℤ) :=
  (AddMonoidHom.mk' (fun f : X → ℤ => ∑ x, f x) fun f g => by
    simp [Finset.sum_add_distrib]).ker

def permutation_action_on_functions {X : Type*} (π : Equiv.Perm X) : AddMonoid.End (X → ℤ) where
  toFun f := f ∘ π
  map_zero' := rfl
  map_add' _ _ := rfl

end galois_divisor_group

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
