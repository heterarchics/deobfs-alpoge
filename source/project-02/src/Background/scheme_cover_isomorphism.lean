import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.scheme_ideal_coprod
import Background.locally_principal_ideal_sheaf
import Background.cosimplicial_transitions
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace ideal_sheaf_smooth_resolution

private theorem iso_restriction_composition {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (V : Z.Opens)
    (h1 : IsIso (f ∣_ (g ⁻¹ᵁ V))) (h2 : IsIso (g ∣_ V)) : IsIso ((f ≫ g) ∣_ V) := by
  have := h1
  have := h2
  have h : IsIso (f ∣_ (g ⁻¹ᵁ V) ≫ g ∣_ V) := inferInstance
  rw [morphismRestrict_comp]
  exact h

private theorem cover_arrow_is_iso_on_disjoint_open {X : Scheme.{u}} (s : blowup_sequence X)
    (S : Set X) (U : X.Opens) (hU : Disjoint (U : Set X) S) (hs : s.strata_in_set S)
    (i : ℕ) (hi : i ≤ s.length) :
    IsIso (s.stratum_inclusion i ∣_ U) := by
  revert hi
  induction i with
  | zero =>
    intro _
    show IsIso (s.stratum_inclusion 0 ∣_ U)
    have h0 : (homOfLE (Nat.zero_le 0) : (0 : ℕ) ⟶ 0).op = 𝟙 (op (0 : ℕ)) := rfl
    have : IsIso (s.stratum_inclusion 0) := by
      rw [blowup_sequence.cosimplicial_object_zeroth_map_formula, blowup_sequence.cosimplicial_object_transition_compat, h0, CategoryTheory.Functor.map_id,
        Category.id_comp]
      infer_instance
    infer_instance
  | succ i ih =>
    intro hi
    have hi' : i < s.length := hi
    have h2 : IsIso (s.stratum_inclusion i ∣_ U) := ih (Nat.le_of_succ_le hi)
    have hcomp : s.blowup_sequence_step i ≫ s.stratum_inclusion i = s.stratum_inclusion (i + 1) :=
      s.stratum_inclusion_compat (Nat.le_succ i)
    have hb : normalized_blowup (s.blowup_sequence_step i) (s.center i) := s.cosimplicial_object_succ_center_commutative i hi'
    have hres := hb.restrict_embedding_to_smaller_subalgebra (s.stratum_inclusion i ⁻¹ᵁ U)
    have htop : (s.center i).comap (s.stratum_inclusion i ⁻¹ᵁ U).ι = ⊤ := by
      apply comap_top_of_disjoint_support
      intro x hx
      have h1 := hs i hi' ((s.stratum_inclusion i ⁻¹ᵁ U).ι.base x) hx
      have hxV : (s.stratum_inclusion i ⁻¹ᵁ U).ι.base x
          ∈ ((s.stratum_inclusion i ⁻¹ᵁ U : (s.blowup_sequence_term i).Opens) : Set (s.blowup_sequence_term i)) := by
        rw [← Scheme.Opens.range_ι]
        exact Set.mem_range_self x
      have h2' : (s.stratum_inclusion i).base ((s.stratum_inclusion i ⁻¹ᵁ U).ι.base x) ∈ (U : Set X) := hxV
      exact Set.disjoint_left.mp hU h2' h1
    rw [htop] at hres
    have h1 : IsIso (s.blowup_sequence_step i ∣_ (s.stratum_inclusion i ⁻¹ᵁ U)) := hres.is_iso_of_top_admissible
    have key : IsIso ((s.blowup_sequence_step i ≫ s.stratum_inclusion i) ∣_ U) :=
      iso_restriction_composition (s.blowup_sequence_step i) (s.stratum_inclusion i) U h1 h2
    rw [hcomp] at key
    exact key

theorem cover_gluing_is_iso_on_disjoint_open {X : Scheme.{u}} (s : blowup_sequence X)
    (S : Set X) (U : X.Opens) (hU : Disjoint (U : Set X) S) (hs : s.strata_in_set S) :
    IsIso (s.top_stratum_inclusion ∣_ U) := by
  rw [blowup_sequence.cosimplicial_object_last_map_eq_top]
  exact cover_arrow_is_iso_on_disjoint_open s S U hU hs s.length le_rfl

theorem cover_gluing_is_iso_on_smooth_locus {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFinitePresentation f] (s : blowup_sequence X)
    (hs : s.strata_in_set ((singular_locus_closed f : TopologicalSpace.Closeds X) : Set X)) :
    IsIso (s.top_stratum_inclusion ∣_ f.smoothLocus) := by
  refine cover_gluing_is_iso_on_disjoint_open s _ f.smoothLocus ?_ hs
  show Disjoint (f.smoothLocus : Set X) ((f.smoothLocus : Set X)ᶜ)
  exact disjoint_compl_right

end ideal_sheaf_smooth_resolution
