import Mathlib
import Background.ideal_sheaf_comap_support
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def pushforward_ideal {S X : Scheme.{u}} (σ : S ⟶ X) (I : S.IdealSheafData) : X.IdealSheafData :=
  (I.subschemeι ≫ σ).ker

theorem map_equals_pushforward_ideal {S X : Scheme.{u}} (f : S ⟶ X) (I : S.IdealSheafData) :
    I.map f = pushforward_ideal f I := rfl

theorem pushforward_ideal_composition {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) (I : W.IdealSheafData) :
    pushforward_ideal (g ≫ w) I = pushforward_ideal w (pushforward_ideal g I) := by
  simp only [← map_equals_pushforward_ideal, Scheme.IdealSheafData.map_comp]

theorem pushforward_ideal_unfold {S X : Scheme.{u}} (σ : S ⟶ X) (I : S.IdealSheafData) :
    pushforward_ideal σ I = (I.subschemeι ≫ σ).ker := rfl

def blowup_sequence.filtration_isomorphic {X : Scheme.{u}} (B B' : blowup_sequence X) : Prop :=
  B.length = B'.length ∧
    ∃ e : ∀ i : ℕ, i ≤ B.length → (B.blowup_sequence_term i ≅ B'.blowup_sequence_term i),
      ((e 0 (Nat.zero_le _)).hom ≫ B'.isoZero.hom = B.isoZero.hom) ∧
      (∀ i : ℕ, ∀ hi : i < B.length,
        (e (i + 1) hi).hom ≫ B'.blowup_sequence_step i = B.blowup_sequence_step i ≫ (e i hi.le).hom) ∧
      (∀ i : ℕ, ∀ hi : i < B.length,
        (B'.center i).comap (e i hi.le).hom = B.center i)

theorem blowup_sequence.filtration_isomorphic_to_self {X : Scheme.{u}} (B : blowup_sequence X) : B.filtration_isomorphic B := by
  refine ⟨rfl, fun i _ => Iso.refl _, ?_, ?_, ?_⟩ <;> simp

def filtration_lifts_along_closed_immersion {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (B : blowup_sequence X) (existence_of_special_jets : blowup_sequence S) : Prop :=
  existence_of_special_jets.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ existence_of_special_jets.length → (existence_of_special_jets.blowup_sequence_term i ⟶ B.blowup_sequence_term i),
      (∀ i : ℕ, ∀ hi : i ≤ existence_of_special_jets.length, IsClosedImmersion (σ i hi)) ∧
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = existence_of_special_jets.isoZero.hom ≫ j) ∧
      (∀ i : ℕ, ∀ hi : i < existence_of_special_jets.length,
        σ (i + 1) hi ≫ B.blowup_sequence_step i = existence_of_special_jets.blowup_sequence_step i ≫ σ i hi.le) ∧
      (∀ i : ℕ, ∀ hi : i < existence_of_special_jets.length,
        existence_of_special_jets.center i = (B.center i).comap (σ i hi.le)) ∧
      (∀ i : ℕ, ∀ hi : i < existence_of_special_jets.length,
        (σ (i + 1) hi).ker =
          ideal_sheaf_data_ker_of_morphism (B.blowup_sequence_step i) (B.center i) (σ i hi.le).ker)

def filtration_descends_along_closed_immersion {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (existence_of_special_jets : blowup_sequence S) (B : blowup_sequence X) : Prop :=
  existence_of_special_jets.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ existence_of_special_jets.length → (existence_of_special_jets.blowup_sequence_term i ⟶ B.blowup_sequence_term i),
      (∀ i : ℕ, ∀ hi : i ≤ existence_of_special_jets.length, IsClosedImmersion (σ i hi)) ∧
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = existence_of_special_jets.isoZero.hom ≫ j) ∧
      (∀ i : ℕ, ∀ hi : i < existence_of_special_jets.length,
        σ (i + 1) hi ≫ B.blowup_sequence_step i = existence_of_special_jets.blowup_sequence_step i ≫ σ i hi.le) ∧
      (∀ i : ℕ, ∀ hi : i < existence_of_special_jets.length,
        B.center i = pushforward_ideal (σ i hi.le) (existence_of_special_jets.center i)) ∧
      (∀ i : ℕ, ∀ hi : i < existence_of_special_jets.length,
        (σ (i + 1) hi).ker =
          ideal_sheaf_data_ker_of_morphism (B.blowup_sequence_step i) (B.center i) (σ i hi.le).ker)

theorem filtration_descends_along_closed_immersion.respects_complex_length_eq {S X : Scheme.{u}} {j : S ⟶ X} [IsClosedImmersion j]
    {existence_of_special_jets : blowup_sequence S} {B : blowup_sequence X} (h : filtration_descends_along_closed_immersion j existence_of_special_jets B) :
    existence_of_special_jets.length = B.length := h.1

def morphism_respects_complexes {X' X : Scheme.{u}} (φ : X' ⟶ X)
    (B' : blowup_sequence X') (B : blowup_sequence X) : Prop :=
  B'.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ B'.length → (B'.blowup_sequence_term i ⟶ B.blowup_sequence_term i),
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = B'.isoZero.hom ≫ φ) ∧
      (∀ i : ℕ, ∀ hi : i < B'.length,
        IsPullback (σ (i + 1) hi) (B'.blowup_sequence_step i) (B.blowup_sequence_step i) (σ i hi.le)) ∧
      (∀ i : ℕ, ∀ hi : i < B'.length,
        B'.center i = (B.center i).comap (σ i hi.le))

private def zero_index_morphism_construction {X' X : Scheme.{u}} (g : X' ⟶ X) (t : blowup_sequence X') (s : blowup_sequence X)
    (i : ℕ) (kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i = 0) : t.blowup_sequence_term i ⟶ s.blowup_sequence_term i :=
  eqToHom (congrArg t.blowup_sequence_term kernel_preservation_bounded_height_polynomials_and_eigenform_exi) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
    eqToHom (congrArg s.blowup_sequence_term kernel_preservation_bounded_height_polynomials_and_eigenform_exi).symm

theorem morphism_respects_complexes.respects_complex_length_zero {X' X : Scheme.{u}} (g : X' ⟶ X) (t : blowup_sequence X')
    (s : blowup_sequence X) (ht : t.length = 0) (hs : s.length = 0) :
    morphism_respects_complexes g t s := by
  refine ⟨ht.trans hs.symm,
    fun i hi => zero_index_morphism_construction g t s i (Nat.eq_zero_of_le_zero (le_of_le_of_eq hi ht)),
    ?_, ?_, ?_⟩
  · simp [zero_index_morphism_construction]
  · intro i hi
    exact absurd (lt_of_lt_of_eq hi ht) (Nat.not_lt_zero i)
  · intro i hi
    exact absurd (lt_of_lt_of_eq hi ht) (Nat.not_lt_zero i)

theorem morphism_respects_complexes.respects_complex_length_eq {X' X : Scheme.{u}} {φ : X' ⟶ X}
    {B' : blowup_sequence X'} {B : blowup_sequence X} (h : morphism_respects_complexes φ B' B) :
    B'.length = B.length := h.1

end ideal_sheaf_smooth_resolution
