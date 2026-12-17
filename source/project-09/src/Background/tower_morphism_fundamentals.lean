import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_map
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

structure tower_morphism_data {S X : Scheme.{u}} (j : S ⟶ X) (existence_of_special_jets : blowup_sequence S) (B : blowup_sequence X) where
  length_match : existence_of_special_jets.length = B.length
  σ : ∀ i : ℕ, i ≤ B.length → (existence_of_special_jets.blowup_sequence_term i ⟶ B.blowup_sequence_term i)
  closed_immersion : ∀ (i : ℕ) (hi : i ≤ B.length), IsClosedImmersion (σ i hi)
  zero : σ 0 (Nat.zero_le B.length) ≫ B.isoZero.hom = existence_of_special_jets.isoZero.hom ≫ j
  square : ∀ (i : ℕ) (hi : i < B.length),
    σ (i + 1) hi ≫ B.blowup_sequence_step i = existence_of_special_jets.blowup_sequence_step i ≫ σ i hi.le
  center : ∀ (i : ℕ) (hi : i < B.length),
    B.center i = pushforward_ideal (σ i hi.le) (existence_of_special_jets.center i)

private theorem ker_compose_eq {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) :
    (g ≫ w).ker = pushforward_ideal w g.ker :=
  Scheme.Hom.ker_comp g w

private theorem comap_iso_ideal_sheaf {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    (pushforward_ideal f J).comap f = J := by
  rw [show pushforward_ideal f J = J.map f from map_equals_pushforward_ideal ..]
  exact ideal_sheaf_data_map_comap_eq f J

private theorem extend_tower_isomorphism {X : Scheme.{u}} (B B' : blowup_sequence X) (i : ℕ)
    (hi : i < B.length) (hi' : i < B'.length) (f : B.blowup_sequence_term i ≅ B'.blowup_sequence_term i)
    (hf : (B'.center i).comap f.hom = B.center i) :
    ∃ g : B.blowup_sequence_term (i + 1) ≅ B'.blowup_sequence_term (i + 1),
      g.hom ≫ B'.blowup_sequence_step i = B.blowup_sequence_step i ≫ f.hom := by
  have hB := B.cosimplicial_object_succ_center_commutative i hi
  have hB' := B'.cosimplicial_object_succ_center_commutative i hi'
  have tower_height_base : locally_principal_ideal ((B.center i).comap (B.blowup_sequence_step i)) := hB.1
  have val_ext_adjoin_wit : locally_principal_ideal ((B'.center i).comap (B'.blowup_sequence_step i)) := hB'.1
  have hinv : (B.center i).comap f.inv = B'.center i := by
    rw [← hf, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  have c1 : locally_principal_ideal ((B'.center i).comap (B.blowup_sequence_step i ≫ f.hom)) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hf]
    exact tower_height_base
  have c2 : locally_principal_ideal ((B.center i).comap (B'.blowup_sequence_step i ≫ f.inv)) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hinv]
    exact val_ext_adjoin_wit
  obtain ⟨a, ha⟩ := (hB'.2 _ (B.blowup_sequence_step i ≫ f.hom) c1).exists
  obtain ⟨b, hb⟩ := (hB.2 _ (B'.blowup_sequence_step i ≫ f.inv) c2).exists
  have hab : a ≫ b = 𝟙 _ := by
    refine (hB.2 _ (B.blowup_sequence_step i) tower_height_base).unique ?_ ?_
    · rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    · rw [Category.id_comp]
  have hba : b ≫ a = 𝟙 _ := by
    refine (hB'.2 _ (B'.blowup_sequence_step i) val_ext_adjoin_wit).unique ?_ ?_
    · rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    · rw [Category.id_comp]
  exact ⟨⟨a, b, hab, hba⟩, ha⟩

private theorem tower_morphism_center_compatibility {S X : Scheme.{u}} {j : S ⟶ X}
    {existence_of_special_jets : blowup_sequence S} {B B' : blowup_sequence X}
    (d : tower_morphism_data j existence_of_special_jets B) (d' : tower_morphism_data j existence_of_special_jets B')
    (i : ℕ) (hi : i < B.length) (hi' : i < B'.length)
    (f : B.blowup_sequence_term i ≅ B'.blowup_sequence_term i) (hf : d.σ i hi.le ≫ f.hom = d'.σ i hi'.le) :
    (B'.center i).comap f.hom = B.center i := by
  rw [d'.center i hi', ← hf, pushforward_ideal_composition, comap_iso_ideal_sheaf, d.center i hi]

namespace tower_morphism_data

theorem tower_morphism_exists {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {existence_of_special_jets : blowup_sequence S} {B : blowup_sequence X} (h : filtration_descends_along_closed_immersion j existence_of_special_jets B) :
    Nonempty (tower_morphism_data j existence_of_special_jets B) := by
  obtain ⟨hlen, σ, hci, h0, reduce_polynomial_identity_to_S, commute_bound, existence_of_differentiable_determinant_function⟩ := h
  refine ⟨⟨hlen, fun i hi => σ i (by omega), fun i hi => hci i _, ?_, ?_, ?_⟩⟩
  · exact h0
  · intro i hi
    exact reduce_polynomial_identity_to_S i (by omega)
  · intro i hi
    exact commute_bound i (by omega)

theorem tower_morphism_length_eq {S X : Scheme.{u}} {j : S ⟶ X}
    {existence_of_special_jets : blowup_sequence S} {B B' : blowup_sequence X}
    (d : tower_morphism_data j existence_of_special_jets B) (d' : tower_morphism_data j existence_of_special_jets B') :
    B.length = B'.length :=
  d.length_match ▸ d'.length_match

theorem lift_equiv_unique {S X : Scheme.{u}} {j : S ⟶ X} [IsClosedImmersion j]
    {existence_of_special_jets : blowup_sequence S} {B B' : blowup_sequence X}
    (d : tower_morphism_data j existence_of_special_jets B) (d' : tower_morphism_data j existence_of_special_jets B') :
    B.filtration_isomorphic B' := by
  have h_reg_cond : B.length = B'.length := tower_morphism_length_eq d d'
  have sl_condition : existence_of_special_jets.length = B.length := d.length_match
  have key : ∀ n : ℕ, n ≤ B.length →
      ∃ e : ∀ i : ℕ, i ≤ n → (B.blowup_sequence_term i ≅ B'.blowup_sequence_term i),
        (∀ (i : ℕ) (hi : i ≤ n) (h1 : i ≤ B.length) (h2 : i ≤ B'.length),
            d.σ i h1 ≫ (e i hi).hom = d'.σ i h2) ∧
        ((e 0 (Nat.zero_le n)).hom ≫ B'.isoZero.hom = B.isoZero.hom) ∧
        (∀ (i : ℕ) (hi : i + 1 ≤ n),
            (e (i + 1) hi).hom ≫ B'.blowup_sequence_step i
              = B.blowup_sequence_step i ≫ (e i (Nat.le_of_succ_le hi)).hom) := by
    intro n
    induction n with
    | zero =>
        intro _
        refine ⟨fun i hi => eqToIso (congrArg B.blowup_sequence_term (Nat.le_zero.mp hi)) ≪≫
          (B.isoZero ≪≫ B'.isoZero.symm) ≪≫
          eqToIso (congrArg B'.blowup_sequence_term (Nat.le_zero.mp hi).symm), ?_, ?_, ?_⟩
        · intro i hi h1 h2
          obtain rfl : i = 0 := Nat.le_zero.mp hi
          have hz : d.σ 0 h1 ≫ B.isoZero.hom = d'.σ 0 h2 ≫ B'.isoZero.hom :=
            d.zero.trans d'.zero.symm
          have hgoal : d.σ 0 h1 ≫ B.isoZero.hom ≫ B'.isoZero.inv = d'.σ 0 h2 := by
            rw [← Category.assoc, hz, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          simpa using hgoal
        · simp
        · intro i hi
          exact absurd hi (Nat.not_succ_le_zero i)
    | succ n ih =>
        intro hn1
        obtain ⟨e, hσ, h0, hsq⟩ := ih (by omega)
        have hnB : n < B.length := by omega
        have h_n_lt_len : n < B'.length := by omega
        have hnS : n < existence_of_special_jets.length := by omega
        have center_eq_comap_3 : (B'.center n).comap (e n le_rfl).hom = B.center n :=
          tower_morphism_center_compatibility d d' n hnB h_n_lt_len (e n le_rfl)
            (hσ n le_rfl hnB.le h_n_lt_len.le)
        obtain ⟨g, hg⟩ := extend_tower_isomorphism B B' n hnB h_n_lt_len (e n le_rfl) center_eq_comap_3
        refine ⟨fun i hi => if opaque_X_property_from_group_data : i ≤ n then e i opaque_X_property_from_group_data else
            eqToIso (congrArg B.blowup_sequence_term (by omega : i = n + 1)) ≪≫ g ≪≫
              eqToIso (congrArg B'.blowup_sequence_term (by omega : n + 1 = i)), ?_, ?_, ?_⟩
        · intro i hi h1 h2
          by_cases opaque_X_property_from_group_data : i ≤ n
          · simp only [dif_pos opaque_X_property_from_group_data]
            exact hσ i opaque_X_property_from_group_data h1 h2
          · have h_level_bound_2 : i = n + 1 := by omega
            subst h_level_bound_2
            simp only [dif_neg opaque_X_property_from_group_data, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
              Category.id_comp, Category.comp_id]
            have h_comap_center : (B'.center n).comap (d'.σ n h_n_lt_len.le) = existence_of_special_jets.center n := by
              have := d'.closed_immersion            n h_n_lt_len.le
              rw [d'.center n h_n_lt_len, show pushforward_ideal (d'.σ n h_n_lt_len.le) (existence_of_special_jets.center n)
                  = (existence_of_special_jets.center n).map (d'.σ n h_n_lt_len.le) from map_equals_pushforward_ideal ..,
                ideal_sheaf_data_map_comap_eq]
            have h_locally_principal_4 : locally_principal_ideal
                ((B'.center n).comap (existence_of_special_jets.blowup_sequence_step n ≫ d'.σ n h_n_lt_len.le)) := by
              rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, h_comap_center]
              exact (existence_of_special_jets.cosimplicial_object_succ_center_commutative        n hnS).1
            have reduce_polynomial_identity_to_S : (d.σ (n + 1) hnB ≫ g.hom) ≫ B'.blowup_sequence_step n
                = existence_of_special_jets.blowup_sequence_step n ≫ d'.σ  n h_n_lt_len.le := by
              rw [Category.assoc, hg, ←     Category.assoc, d.square n hnB, Category.assoc,
                hσ n le_rfl hnB.le h_n_lt_len.le]
            exact ((B'.cosimplicial_object_succ_center_commutative              n h_n_lt_len).2 _
              (existence_of_special_jets.blowup_sequence_step n ≫ d'.σ n h_n_lt_len.le) h_locally_principal_4).unique reduce_polynomial_identity_to_S (d'.square n h_n_lt_len)
        · have z_decomposition : (0 : ℕ) ≤ n := Nat.zero_le n
          simp only [dif_pos z_decomposition]
          exact h0
        · intro i hi
          by_cases opaque_X_property_from_group_data : i + 1 ≤ n
          · have torsion_pow_bound : i ≤ n := Nat.le_of_succ_le opaque_X_property_from_group_data
            simp only [dif_pos opaque_X_property_from_group_data, dif_pos torsion_pow_bound]
            exact hsq i opaque_X_property_from_group_data
          · have h_eq_n : i = n := by omega
            have h_le_length_2 : i ≤ n := le_of_eq h_eq_n
            subst h_eq_n
            simp only [dif_neg opaque_X_property_from_group_data, dif_pos h_le_length_2, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
              Category.id_comp, Category.comp_id]
            exact hg
  obtain ⟨e, hσ, h0, hsq⟩ := key B.length le_rfl
  refine ⟨h_reg_cond, e, h0, ?_, ?_⟩
  · intro i hi
    exact hsq i hi
  · intro i hi
    exact tower_morphism_center_compatibility d d' i hi (by omega) (e i hi.le)
      (hσ i hi.le hi.le (by omega))

end tower_morphism_data

theorem filtration_descends_along_closed_immersion.related_towers_are_equivalent {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {existence_of_special_jets : blowup_sequence S} {B B' : blowup_sequence X}
    (h : filtration_descends_along_closed_immersion j existence_of_special_jets B) (h' : filtration_descends_along_closed_immersion j existence_of_special_jets B') :
    B.filtration_isomorphic B' := by
  obtain ⟨d⟩ := tower_morphism_data.tower_morphism_exists j h
  obtain ⟨d'⟩ := tower_morphism_data.tower_morphism_exists j h'
  exact d.lift_equiv_unique d'

end ideal_sheaf_smooth_resolution
