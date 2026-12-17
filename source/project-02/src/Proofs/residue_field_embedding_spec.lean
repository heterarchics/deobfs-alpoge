import Proofs.valuation_axiom_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.transcendental_approximation
open valuation_derivation_degree.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
  {Q : Fin m → place_type_measure_minkowski_constructions K L}

theorem injective_embedding_of_points (V : lifted_valuation L W) (s : Set (place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift)) :
    Set.InjOn (fun P : place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift => (⟨V, P⟩ : tower_solution L W)) s := fun _ _ _ _ h => by simpa using h

def spec (ν : counting_bound_axioms W f Q) (V : lifted_valuation L W) : Finset (place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift) :=
  (ν.N ∪ Finset.univ.image ν.log_val_sum_bound).preimage (fun P => (⟨V, P⟩ : tower_solution L W)) (injective_embedding_of_points V _)

theorem spec_membership_iff (ν : counting_bound_axioms W f Q) {V : lifted_valuation L W} {P : place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift} :
    P ∈ spec ν V ↔ ⟨V, P⟩ ∈ ν.N ∨ ⟨V, P⟩ ∈ Set.range ν.log_val_sum_bound := by
  rw [spec, Finset.mem_preimage]
  simp

theorem spec_card_bound (ν : counting_bound_axioms W f Q) (V : lifted_valuation L W) : ((spec ν V).card : ℤ) ≤ ν.total_count V := by
  have h1 : (spec ν V).card ≤ ((ν.N ∪ Finset.univ.image ν.log_val_sum_bound).filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn (fun P => ⟨V, P⟩) (fun P hP => by
      simp only [Finset.coe_filter, Set.mem_setOf_eq]
      exact ⟨Finset.mem_preimage.1 (Finset.mem_coe.1 hP), trivial⟩) (injective_embedding_of_points V _)
  have h2 : ((ν.N ∪ Finset.univ.image ν.log_val_sum_bound).filter fun b => b.1 = V).card ≤
      (ν.N.filter fun b => b.1 = V).card + (Finset.univ.filter fun j => (ν.log_val_sum_bound j).1 = V).card := by
    rw [Finset.filter_union]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    rw [Finset.filter_image]
    exact Finset.card_image_le
  simp only [counting_bound_axioms.total_count, counting_bound_axioms.count_in_N]
  omega

end bounded_height_framework.filter_structure_shift_lift_convexity.transcendental_approximation
