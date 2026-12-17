import Mathlib
import Background.pushforward_ideal_filtration
import Background.cosimplicial_transitions
import Background.single_step_resolution
import Background.scheme_iso_vanishing_ideal
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

private theorem transition_map_reflexivity {X : Scheme.{u}} (u : blowup_sequence X) {a : ℕ}
    (h : a ≤ a) : u.alg_indep_elim h = 𝟙 (u.blowup_sequence_term a) := by
  have h0 : (CategoryTheory.homOfLE h).op = 𝟙 (Opposite.op a) := rfl
  rw [u.cosimplicial_object_transition_compat, h0, CategoryTheory.Functor.map_id]

theorem blowup_sequence.tower_iso_commutes {X : Scheme.{u}} (s t : blowup_sequence X) (L : ℕ)
    (e : ∀ i : ℕ, i ≤ L → (s.blowup_sequence_term i ≅ t.blowup_sequence_term i))
    (reduce_polynomial_identity_to_S : ∀ i : ℕ, ∀ hi : i < L,
      (e (i + 1) hi).hom ≫ t.blowup_sequence_step i = s.blowup_sequence_step i ≫ (e i hi.le).hom) :
    ∀ a b : ℕ, ∀ hab : a ≤ b, ∀ hb : b ≤ L,
      (e b hb).hom ≫ t.alg_indep_elim hab = s.alg_indep_elim hab ≫ (e a (hab.trans hb)).hom := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      have ht : t.alg_indep_elim (le_refl a) = 𝟙 (t.blowup_sequence_term a) := transition_map_reflexivity t (le_refl a)
      have hs : s.alg_indep_elim (le_refl a) = 𝟙 (s.blowup_sequence_term a) := transition_map_reflexivity s (le_refl a)
      rw [ht, hs, Category.comp_id, Category.id_comp]
  | succ n hn ih =>
      intro hb
      have hn' : n ≤ L := Nat.le_of_succ_le hb
      have h1 : n ≤ n + 1 := Nat.le_succ n
      rw [← t.cosimplicial_object_transition_compose hn h1, ← s.cosimplicial_object_transition_compose hn h1, ← t.cosimplicial_object_succ_transition n,
        ← s.cosimplicial_object_succ_transition n, ← Category.assoc, reduce_polynomial_identity_to_S n hb, Category.assoc, ih hn']
      simp

theorem blowup_sequence.tower_limit_iso_commutes {X : Scheme.{u}} (s t : blowup_sequence X) (L : ℕ)
    (e : ∀ i : ℕ, i ≤ L → (s.blowup_sequence_term i ≅ t.blowup_sequence_term i))
    (reduce_polynomial_identity_to_S : ∀ i : ℕ, ∀ hi : i < L,
      (e (i + 1) hi).hom ≫ t.blowup_sequence_step i = s.blowup_sequence_step i ≫ (e i hi.le).hom)
    (house_zero_eq_zero_house_function_and_theta_polynomials : (e 0 (Nat.zero_le _)).hom ≫ t.isoZero.hom = s.isoZero.hom) :
    ∀ b : ℕ, ∀ hb : b ≤ L, (e b hb).hom ≫ t.stratum_inclusion b = s.stratum_inclusion b := by
  intro b hb
  have hd := ideal_sheaf_smooth_resolution.blowup_sequence.tower_iso_commutes s t L e reduce_polynomial_identity_to_S 0 b (Nat.zero_le b) hb
  have h0 : (e 0 ((Nat.zero_le b).trans hb)).hom ≫ t.isoZero.hom = s.isoZero.hom := house_zero_eq_zero_house_function_and_theta_polynomials
  rw [ideal_sheaf_smooth_resolution.blowup_sequence.cosimplicial_object_zeroth_map_formula, ideal_sheaf_smooth_resolution.blowup_sequence.cosimplicial_object_zeroth_map_formula, ← Category.assoc,
    hd, Category.assoc, h0]

theorem tower_pullback_lift {X' X : Scheme.{u}}
    (t : blowup_sequence X') (s : blowup_sequence X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.blowup_sequence_term i ⟶ s.blowup_sequence_term i))
    (reduce_polynomial_identity_to_S : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.blowup_sequence_step i) (s.blowup_sequence_step i) (σ i hi.le)) :
    ∀ a b : ℕ, ∀ hab : a ≤ b, ∀ hb : b ≤ L,
      IsPullback (σ b hb) (t.alg_indep_elim hab) (s.alg_indep_elim hab) (σ a (hab.trans hb)) := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      rw [transition_map_reflexivity, transition_map_reflexivity]
      exact (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  | succ b hab ih =>
      intro hb
      have hlt : b < L := hb
      have key := (reduce_polynomial_identity_to_S b hlt).paste_vert (ih hlt.le)
      have e₁ : t.blowup_sequence_step b ≫ t.alg_indep_elim hab = t.alg_indep_elim (hab.trans (Nat.le_succ b)) := by
        rw [blowup_sequence.cosimplicial_object_succ_transition, blowup_sequence.cosimplicial_object_transition_compose]
      have e₂ : s.blowup_sequence_step b ≫ s.alg_indep_elim hab = s.alg_indep_elim (hab.trans (Nat.le_succ b)) := by
        rw [blowup_sequence.cosimplicial_object_succ_transition, blowup_sequence.cosimplicial_object_transition_compose]
      rw [e₁, e₂] at key
      exact key

theorem tower_limit_pullback {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : blowup_sequence X') (s : blowup_sequence X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.blowup_sequence_term i ⟶ s.blowup_sequence_term i))
    (house_zero_eq_zero_house_function_and_theta_polynomials : σ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (reduce_polynomial_identity_to_S : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.blowup_sequence_step i) (s.blowup_sequence_step i) (σ i hi.le)) :
    ∀ b : ℕ, ∀ hb : b ≤ L,
      IsPullback (σ b hb) (t.stratum_inclusion b) (s.stratum_inclusion b) g := by
  intro b hb
  have hA := tower_pullback_lift t s L σ reduce_polynomial_identity_to_S 0 b (Nat.zero_le b) hb
  have hsq : CommSq t.isoZero.hom (σ 0 ((Nat.zero_le b).trans hb)) g s.isoZero.hom :=
    ⟨house_zero_eq_zero_house_function_and_theta_polynomials.symm⟩
  have hB : IsPullback (σ 0 ((Nat.zero_le b).trans hb)) t.isoZero.hom s.isoZero.hom g :=
    (IsPullback.of_horiz_isIso hsq).flip
  rw [t.cosimplicial_object_zeroth_map_formula b, s.cosimplicial_object_zeroth_map_formula b]
  exact hA.paste_vert hB

theorem tower_morphism_surjective {X' X : Scheme.{u}} (g : X' ⟶ X)
    [AlgebraicGeometry.Surjective g]
    (t : blowup_sequence X') (s : blowup_sequence X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.blowup_sequence_term i ⟶ s.blowup_sequence_term i))
    (house_zero_eq_zero_house_function_and_theta_polynomials : σ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (reduce_polynomial_identity_to_S : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.blowup_sequence_step i) (s.blowup_sequence_step i) (σ i hi.le)) :
    ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Surjective (σ i hi) := by
  intro i hi
  have hsq : IsPullback (σ i hi) (t.stratum_inclusion i) (s.stratum_inclusion i) g :=
    tower_limit_pullback g t s L σ house_zero_eq_zero_house_function_and_theta_polynomials reduce_polynomial_identity_to_S i hi
  have hg : AlgebraicGeometry.Surjective g := inferInstance
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) hsq.flip hg

namespace morphism_respects_complexes

theorem comp {X'' X' X : Scheme.{u}} {ψ : X'' ⟶ X'} {φ : X' ⟶ X}
    {u : blowup_sequence X''} {t : blowup_sequence X'} {s : blowup_sequence X}
    (hu : morphism_respects_complexes ψ u t) (ht : morphism_respects_complexes φ t s) :
    morphism_respects_complexes (ψ ≫ φ) u s := by
  obtain ⟨l_ne_one, σ, coordinate_satisfies_H, hp1, hc1⟩ := hu
  obtain ⟨path_extension_with_constraints, τ, hz2, hp2, norm_inv_two_complex_le_one⟩ := ht
  have hle : ∀ i : ℕ, i ≤ u.length → i ≤ t.length := fun i hi => by omega
  have hlt : ∀ i : ℕ, i < u.length → i < t.length := fun i hi => by omega
  refine ⟨l_ne_one.trans path_extension_with_constraints, fun i hi => σ i hi ≫ τ i (hle i hi), ?_, ?_, ?_⟩
  · rw [Category.assoc, hz2, ← Category.assoc, coordinate_satisfies_H, Category.assoc]
  · intro i hi
    exact (hp1 i hi).paste_horiz (hp2 i (hlt i hi))
  · intro i hi
    rw [hc1 i hi, norm_inv_two_complex_le_one i (hlt i hi)]
    simp [Scheme.IdealSheafData.comap_comp]

theorem tower_morphism_iso_source {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : blowup_sequence X'} {s : blowup_sequence X}
    (h : morphism_respects_complexes g t s) (he : t.filtration_isomorphic t') :
    morphism_respects_complexes g t' s := by
  have hlen : t.length = s.length := h.1
  obtain ⟨σ, house_zero_eq_zero_house_function_and_theta_polynomials, hpb, center_eq_comap_3⟩ := h.2
  have hlen' : t.length = t'.length := he.1
  obtain ⟨e, h_e_bound, h_factor_2, h_last_component_36⟩ := he.2
  have hconv : ∀ i : ℕ, i ≤ t'.length → i ≤ t.length := fun i hi => by omega
  refine ⟨hlen'.symm.trans hlen,
    fun i hi => (e i (hconv i hi)).inv ≫ σ i (hconv i hi), ?_, ?_, ?_⟩
  · have key : ((e 0 (hconv 0 (Nat.zero_le t'.length))).inv ≫
        σ 0 (hconv 0 (Nat.zero_le t'.length))) ≫ s.isoZero.hom = t'.isoZero.hom ≫ g := by
      rw [Category.assoc, house_zero_eq_zero_house_function_and_theta_polynomials, Iso.inv_comp_eq, ← Category.assoc, h_e_bound]
    exact key
  · intro i hi
    have hi' : i < t.length := by omega
    have hsq : CommSq (e (i + 1) hi').inv (t'.blowup_sequence_step i) (t.blowup_sequence_step i) (e i hi'.le).inv := by
      refine ⟨?_⟩
      rw [Iso.inv_comp_eq, ← Category.assoc, h_factor_2 i hi', Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    exact (IsPullback.of_horiz_isIso hsq).paste_horiz (hpb i hi')
  · intro i hi
    have hi' : i < t.length := by omega
    have key : t'.center i = (s.center i).comap ((e i hi'.le).inv ≫ σ i hi'.le) := by
      rw [Scheme.IdealSheafData.comap_comp, ← center_eq_comap_3 i hi', ← h_last_component_36 i hi',
        ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
    exact key

theorem tower_morphism_iso_target {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : blowup_sequence X'} {s s' : blowup_sequence X}
    (h : morphism_respects_complexes g t s) (he : s.filtration_isomorphic s') :
    morphism_respects_complexes g t s' := by
  obtain ⟨l_ne_one, σ, coordinate_satisfies_H, hp1, hc1⟩ := h
  obtain ⟨path_extension_with_constraints, e, hz2, hp2, norm_inv_two_complex_le_one⟩ := he
  have hle : ∀ i : ℕ, i ≤ t.length → i ≤ s.length := fun i hi => by omega
  have hlt : ∀ i : ℕ, i < t.length → i < s.length := fun i hi => by omega
  refine ⟨l_ne_one.trans path_extension_with_constraints, fun i hi => σ i hi ≫ (e i (hle i hi)).hom, ?_, ?_, ?_⟩
  · rw [Category.assoc, hz2]
    exact coordinate_satisfies_H
  · intro i hi
    refine (hp1 i hi).paste_horiz ?_
    exact IsPullback.of_horiz_isIso ⟨hp2 i (hlt i hi)⟩
  · intro i hi
    have h2 := norm_inv_two_complex_le_one i (hlt i hi)
    rw [hc1 i hi, ← h2]
    simp [Scheme.IdealSheafData.comap_comp]

private theorem tower_limit_zero_eq {X : Scheme.{u}} (s : blowup_sequence X) :
    s.stratum_inclusion 0 = s.isoZero.hom := by
  rw [blowup_sequence.cosimplicial_object_zeroth_map_formula, transition_map_reflexivity s (le_refl 0), Category.id_comp]

private theorem tower_limit_succ_factor {X : Scheme.{u}} (s : blowup_sequence X) (i : ℕ) :
    s.blowup_sequence_step i ≫ s.stratum_inclusion i = s.stratum_inclusion (i + 1) := by
  rw [blowup_sequence.cosimplicial_object_succ_transition, blowup_sequence.stratum_inclusion_compat]

theorem unique_2 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : blowup_sequence X'} {s : blowup_sequence X}
    (h : morphism_respects_complexes g t s) (h' : morphism_respects_complexes g t' s) :
    t.filtration_isomorphic t' := by
  obtain ⟨hl, σ, hz, hp, hc⟩ := h
  obtain ⟨hl', τ, hz', hp', hc'⟩ := h'
  have hlen : t.length ≤ t'.length := le_of_eq (hl.trans hl'.symm)
  have hA : ∀ i : ℕ, ∀ hi : i ≤ t.length,
      IsPullback (σ i hi) (t.stratum_inclusion i) (s.stratum_inclusion i) g :=
    tower_limit_pullback g t s t.length σ hz hp
  have hB : ∀ i : ℕ, ∀ hi : i ≤ t'.length,
      IsPullback (τ i hi) (t'.stratum_inclusion i) (s.stratum_inclusion i) g :=
    tower_limit_pullback g t' s t'.length τ hz' hp'
  have key : ∀ i : ℕ, ∀ hi : i ≤ t.length, ∃ e : t.blowup_sequence_term i ≅ t'.blowup_sequence_term i,
      e.hom ≫ τ i (hi.trans hlen) = σ i hi ∧ e.hom ≫ t'.stratum_inclusion i = t.stratum_inclusion i :=
    fun i hi =>
      ⟨(hA i hi).isoIsPullback _ _ (hB i (hi.trans hlen)),
        (hA i hi).isoIsPullback_hom_fst _ _ (hB i (hi.trans hlen)),
        (hA i hi).isoIsPullback_hom_snd _ _ (hB i (hi.trans hlen))⟩
  choose e he1 e2_intertwining using key
  refine ⟨hl.trans hl'.symm, e, ?_, ?_, ?_⟩
  · have h0 := e2_intertwining 0 (Nat.zero_le t.length)
    rwa [tower_limit_zero_eq t', tower_limit_zero_eq t] at h0
  · intro i hi
    have norm_inv_two_i_complex_le_one : i < t'.length := lt_of_lt_of_le hi hlen
    refine (hB i (hi.le.trans hlen)).hom_ext ?_ ?_
    · have period_matrix_col0 : τ (i + 1) norm_inv_two_i_complex_le_one ≫ s.blowup_sequence_step i = t'.blowup_sequence_step i ≫ τ i norm_inv_two_i_complex_le_one.le :=
        (hp' i norm_inv_two_i_complex_le_one).w
      have period_matrix_col1 : σ (i + 1) hi ≫ s.blowup_sequence_step i = t.blowup_sequence_step i ≫ σ i hi.le := (hp i hi).w
      rw [Category.assoc, Category.assoc, ← period_matrix_col0, he1 i hi.le, ← Category.assoc,
        he1 (i + 1) hi]
      exact period_matrix_col1
    · rw [Category.assoc, Category.assoc, tower_limit_succ_factor t' i,
        e2_intertwining (i + 1) hi, e2_intertwining i hi.le, tower_limit_succ_factor t i]
  · intro i hi
    have norm_inv_two_i_complex_le_one : i < t'.length := lt_of_lt_of_le hi hlen
    rw [hc' i norm_inv_two_i_complex_le_one, hc i hi, ← he1 i hi.le]
    simp [Scheme.IdealSheafData.comap_comp]

theorem tower_morphism_center_trivial {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : blowup_sequence X'} {s : blowup_sequence X}
    (h : morphism_respects_complexes g t s) (i : ℕ) (hi : i < s.length)
    (hs : s.center i = ⊤) : t.center i = ⊤ := by
  obtain ⟨hlen, σ, -, -, center_eq_comap_3⟩ := h
  have hi' : i < t.length := by omega
  rw [center_eq_comap_3 i hi', hs, Scheme.IdealSheafData.comap_top]

theorem center_ne_top_preserved_under_map {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : blowup_sequence X'} {s : blowup_sequence X}
    (h : morphism_respects_complexes g t s)
    (ht : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) :
    ∀ i : ℕ, i < s.length → s.center i ≠ ⊤ := by
  obtain ⟨hlen, _, _, _, center_eq_comap_3⟩ := h
  intro i hi htop
  have hi' : i < t.length := by omega
  refine ht i hi' ?_
  rw [center_eq_comap_3 i hi', htop]
  simp

private theorem ideal_sheaf_top_of_comap_top_surjective {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    [AlgebraicGeometry.Surjective f] (I : Z.IdealSheafData)
    (h : I.comap f = ⊤) : I = ⊤ := by
  refine (Scheme.IdealSheafData.support_eq_bot_iff I).mp ?_
  have hsup := Scheme.IdealSheafData.support_comap I f
  rw [h, Scheme.IdealSheafData.support_top] at hsup
  refine TopologicalSpace.Closeds.coe_eq_empty.mp (Set.eq_empty_of_forall_notMem ?_)
  intro z hz
  obtain ⟨y, hy⟩ := f.surjective z
  rw [← hy] at hz
  have h2 : y ∈ (⊥ : TopologicalSpace.Closeds ↥Y) := by
    rw [hsup]
    exact hz
  exact h2

theorem center_top_iff_under_surjective_map {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g]
    {t : blowup_sequence X'} {s : blowup_sequence X}
    (h : morphism_respects_complexes g t s) (i : ℕ) (hi : i < s.length) :
    t.center i = ⊤ ↔ s.center i = ⊤ := by
  refine ⟨?_, fun hs => tower_morphism_center_trivial h i hi hs⟩
  intro ht
  obtain ⟨hlen, σ, house_zero_eq_zero_house_function_and_theta_polynomials, hpb, center_eq_comap_3⟩ := h
  have hi' : i < t.length := by omega
  have hsurj : AlgebraicGeometry.Surjective (σ i hi'.le) :=
    tower_morphism_surjective g t s t.length σ house_zero_eq_zero_house_function_and_theta_polynomials hpb i hi'.le
  have hc := center_eq_comap_3 i hi'
  rw [ht] at hc
  exact ideal_sheaf_top_of_comap_top_surjective (σ i hi'.le) (s.center i) hc.symm

end morphism_respects_complexes

end ideal_sheaf_smooth_resolution
