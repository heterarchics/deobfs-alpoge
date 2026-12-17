import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_lifting
import Background.cosimplicial_transitions
import Background.diagram_morphism_tower
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace covering_data_ideal_sheaf_smooth_resolution

private theorem scheme_comp_base_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by
  simp

private theorem eqToHom_trans_base {A B C : Scheme.{u}} (h : A = B) (h' : B = C)
    (x : ↥A) : (eqToHom h').base ((eqToHom h).base x) = (eqToHom (h.trans h')).base x := by
  subst h
  subst h'
  simp

private theorem eqToHom_refl_base_id {A : Scheme.{u}} (h : A = A) (x : ↥A) :
    (eqToHom h).base x = x := by
  simp

private theorem iso_inv_base_hom_base_id {A B : Scheme.{u}} (e : A ≅ B) (x : ↥A) :
    e.inv.base (e.hom.base x) = x := by
  simp

private theorem center_support_transport_eqToHom {X : Scheme.{u}} (d : scheme_tower X) {a b : ℕ}
    (hab : a = b) (h : d.obj a = d.obj b) (z : ↥(d.obj a))
    (hz : z ∈ (d.center a).support) : (eqToHom h).base z ∈ (d.center b).support := by
  subst hab
  simpa using hz

private theorem proj_compat_eqToHom {X : Scheme.{u}} (d : scheme_tower X) {a b : ℕ}
    (hab : a = b) (h : d.obj a = d.obj b) (z : ↥(d.obj a)) :
    (d.proj b).base ((eqToHom h).base z) = (d.proj a).base z := by
  subst hab
  simp

section flat_witt_coefficient_bounds

private def length_one_morphism_construction {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X) (t' : scheme_tower Y)
    (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1) :
    (j : ℕ) → j ≤ t'.to_sphereLike.length → (t'.to_sphereLike.blowup_sequence_term j ⟶ t.to_sphereLike.blowup_sequence_term j)
  | 0, _ =>
      eqToHom (t'.to_sphereLike_obj 0) ≫ (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
        eqToHom (t.to_sphereLike_obj 0).symm
  | 1, _ => eqToHom (t'.to_sphereLike_obj 1) ≫ q ≫ eqToHom (t.to_sphereLike_obj 1).symm
  | (_ + 2), h => absurd h (by rw [scheme_tower.to_sphereLike_length, ht']; omega)

private theorem length_one_same_length {X Y : Scheme.{u}} (t : scheme_tower X) (t' : scheme_tower Y)
    (ht : t.length = 1) (ht' : t'.length = 1) : t'.to_sphereLike.length = t.to_sphereLike.length := by
  rw [scheme_tower.to_sphereLike_length, scheme_tower.to_sphereLike_length, ht', ht]

private theorem length_one_index_bound {X Y : Scheme.{u}} (t : scheme_tower X) (t' : scheme_tower Y)
    (ht : t.length = 1) (ht' : t'.length = 1) :
    ∀ j : ℕ, j < t'.to_sphereLike.length → j < t.to_sphereLike.length := by
  intro j hj
  rw [length_one_same_length t t' ht ht'] at hj
  exact hj

private theorem length_one_index_lt_succ {Y : Scheme.{u}} (t' : scheme_tower Y)
    (t_prime_len : t'.length = 1) : ∀ j : ℕ, j < t'.to_sphereLike.length → j < j + 1 :=
  fun j _ => Nat.lt_succ_self j

private theorem length_one_is_pullback {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X)
    (t' : scheme_tower Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j ≤ t'.to_sphereLike.length),
      IsPullback (length_one_morphism_construction g t t' ht' q j hj) (t'.to_sphereLike.stratum_inclusion j) (t.to_sphereLike.stratum_inclusion j) g := by
  have hlen : t'.to_sphereLike.length = 1 := by rw [scheme_tower.to_sphereLike_length, ht']
  have house_zero_eq_zero_house_function_and_theta_polynomials : IsPullback (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) t'.isoZero.hom
      t.isoZero.hom g := by
    have hsq : CommSq t'.isoZero.hom (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) g t.isoZero.hom := by
      constructor
      simp
    exact (IsPullback.of_horiz_isIso hsq).flip
  have h_derivation_6 : t'.to_sphereLike.stratum_inclusion 0 = t'.isoZero.hom := by
    rw [scheme_tower.to_sphereLike_proj, scheme_tower.proj_zero_2]
  have hs0 : t.to_sphereLike.stratum_inclusion 0 = t.isoZero.hom := by
    rw [scheme_tower.to_sphereLike_proj, scheme_tower.proj_zero_2]
  have h_s1_ne_zero : t'.to_sphereLike.stratum_inclusion 1 = t'.map 0 ≫ t'.isoZero.hom := by
    rw [scheme_tower.to_sphereLike_proj]
    show t'.proj (0 + 1) = t'.map 0 ≫ t'.isoZero.hom
    rw [scheme_tower.proj_succ, scheme_tower.proj_zero_2]
  have hs1 : t.to_sphereLike.stratum_inclusion 1 = t.map 0 ≫ t.isoZero.hom := by
    rw [scheme_tower.to_sphereLike_proj]
    show t.proj (0 + 1) = t.map 0 ≫ t.isoZero.hom
    rw [scheme_tower.proj_succ, scheme_tower.proj_zero_2]
  intro j hj
  have hj1 : j = 0 ∨ j = 1 := by omega
  rcases hj1 with rfl | rfl
  · have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : length_one_morphism_construction g t t' ht' q 0 hj = t'.isoZero.hom ≫ g ≫ t.isoZero.inv :=
      (Category.id_comp ((t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
          eqToHom (t.to_sphereLike_obj 0).symm)).trans
        (Category.comp_id (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, hs0, h_derivation_6]
    exact house_zero_eq_zero_house_function_and_theta_polynomials
  · have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : length_one_morphism_construction g t t' ht' q 1 hj = q :=
      (Category.id_comp (q ≫ eqToHom (t.to_sphereLike_obj 1).symm)).trans (Category.comp_id q)
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, hs1, h_s1_ne_zero]
    exact hq.paste_vert house_zero_eq_zero_house_function_and_theta_polynomials

private theorem length_one_step_commutes {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X)
    (t' : scheme_tower Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j < t'.to_sphereLike.length),
      t'.to_sphereLike.blowup_sequence_step j ≫ length_one_morphism_construction g t t' ht' q j (le_of_lt hj) =
        length_one_morphism_construction g t t' ht' q (j + 1) hj ≫
          t.to_sphereLike.alg_indep_elim (le_of_lt (length_one_index_lt_succ t' ht' j hj)) := by
  intro j hj
  have hlen : t'.to_sphereLike.length = t'.length := t'.to_sphereLike_length
  have hj0 : j = 0 := by omega
  subst hj0
  have h1 : t'.to_sphereLike.blowup_sequence_step 0 = t'.map 0 := t'.to_sphereLike_map 0
  have h2 : t.to_sphereLike.alg_indep_elim (le_of_lt (length_one_index_lt_succ t' ht' 0 hj)) = t.map 0 :=
    (t.to_sphereLike.cosimplicial_object_succ_transition 0).symm.trans (t.to_sphereLike_map 0)
  rw [h1, h2]
  show t'.map 0 ≫ (𝟙 (t'.obj 0) ≫ (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫ 𝟙 (t.obj 0)) =
    (𝟙 (t'.obj 1) ≫ q ≫ 𝟙 (t.obj 1)) ≫ t.map 0
  simp only [Category.id_comp, Category.comp_id]
  exact hq.w.symm

private theorem length_one_center_comap {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X)
    (t' : scheme_tower Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (center_eq_comap_3 : t'.center 0 = (t.center 0).comap (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j < t'.to_sphereLike.length),
      t'.to_sphereLike.center j = (t.to_sphereLike.center j).comap (length_one_morphism_construction g t t' ht' q j (le_of_lt hj)) := by
  have hlen : t'.to_sphereLike.length = 1 := by rw [scheme_tower.to_sphereLike_length, ht']
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : length_one_morphism_construction g t t' ht' q 0 (le_of_lt hj) =
      t'.isoZero.hom ≫ g ≫ t.isoZero.inv :=
    (Category.id_comp ((t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
        eqToHom (t.to_sphereLike_obj 0).symm)).trans
      (Category.comp_id (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, scheme_tower.to_sphereLike_center, scheme_tower.to_sphereLike_center]
  exact center_eq_comap_3

private theorem length_one_center_ne_top {Y : Scheme.{u}} (t' : scheme_tower Y)
    (ht' : t'.length = 1) (kernel_nonzero : t'.center 0 ≠ ⊤) :
    ∀ j : ℕ, j < t'.to_sphereLike.length → t'.to_sphereLike.center j ≠ ⊤ := by
  have hlen : t'.to_sphereLike.length = 1 := by rw [scheme_tower.to_sphereLike_length, ht']
  intro j hj
  rw [hlen] at hj
  have hj0 : j = 0 := by omega
  subst hj0
  rw [scheme_tower.to_sphereLike_center]
  exact kernel_nonzero

private theorem length_one_omitted_condition {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X)
    (t' : scheme_tower Y) (ht : t.length = 1) (ht' : t'.length = 1) :
    ∀ i : ℕ, i < t.to_sphereLike.length → (∀ j : ℕ, j < t'.to_sphereLike.length → j ≠ i) →
      ∀ z : ↥(t.to_sphereLike.blowup_sequence_term i), z ∈ (t.to_sphereLike.center i).support →
        ∀ x' : ↥Y, g.base x' ≠ (t.to_sphereLike.stratum_inclusion i).base z := by
  have hlen : t.to_sphereLike.length = 1 := t.to_sphereLike_length.trans ht
  have hlen' : t'.to_sphereLike.length = 1 := t'.to_sphereLike_length.trans ht'
  intro i hi h_ultrafilter_empty
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i = 0 := by omega
  have h0 : (0 : ℕ) < t'.to_sphereLike.length := by omega
  exact absurd kernel_preservation_bounded_height_polynomials_and_eigenform_exi.symm (h_ultrafilter_empty 0 h0)

def length_one_lift_data {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X) (t' : scheme_tower Y)
    (ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    (center_eq_comap_3 : t'.center 0 = (t.center 0).comap (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    (kernel_nonzero : t'.center 0 ≠ ⊤) :
    covering_data_ideal_sheaf_smooth_resolution g t'.to_sphereLike t.to_sphereLike where
  idx := fun j => j
  map := length_one_morphism_construction g t t' ht' q
  idx_length_eq := length_one_same_length t t' ht ht'
  idx_lt := length_one_index_bound t t' ht ht'
  idx_strictly_increasing := length_one_index_lt_succ t' ht'
  isPullback := length_one_is_pullback g t t' ht ht' q hq
  step := length_one_step_commutes g t t' ht ht' q hq
  h_comap_eq_center := length_one_center_comap g t t' ht ht' q center_eq_comap_3
  boundary_centers_not_top := length_one_center_ne_top t' ht' kernel_nonzero
  omitted := length_one_omitted_condition g t t' ht ht'

end flat_witt_coefficient_bounds

theorem ideal_comap_top_of_disjoint_support {X Y T : Scheme.{u}} (g : Y ⟶ X) (π : T ⟶ X)
    (I : T.IdealSheafData)
    (h_forall_lt_length : ∀ z : ↥T, z ∈ I.support → ∀ y : ↥Y, g.base y ≠ π.base z)
    (u : Y ⟶ T) (hu : IsPullback u (𝟙 Y) π g) : I.comap u = ⊤ := by
  have hcomm : u ≫ π = g := by
    have h := hu.w
    rwa [Category.id_comp] at h
  have hb : ∀ y : ↥Y, π.base (u.base y) = g.base y := by
    intro y
    have h1 : (u ≫ π).base y = g.base y := by rw [hcomm]
    simpa using h1
  have hsupp : (I.comap u).support = ⊥ := by
    rw [Scheme.IdealSheafData.support_comap]
    refine le_antisymm ?_ bot_le
    intro y hy
    have hz : u.base y ∈ I.support := hy
    exact absurd (hb y).symm (h_forall_lt_length (u.base y) hz y)
  exact (Scheme.IdealSheafData.support_eq_bot_iff _).mp hsupp

section no_preimage_in_centers

private def no_preimage_in_centers {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X) : Prop :=
  ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
    ∀ y : ↥Y, g.base y ≠ (t.proj i).base z

private theorem flat_pullback_snd_is_iso {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : scheme_tower X) (h_forall_lt_length : no_preimage_in_centers g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) : IsIso (pullback.snd (t.map i) u) := by
  have hB : normalized_blowup (t.map i) (t.center i) := t.blowup_map i hi
  have htop : (t.center i).comap u = ⊤ :=
    ideal_comap_top_of_disjoint_support g (t.proj i) (t.center i) (h_forall_lt_length i hi) u hu
  have e_le_c : locally_principal_ideal ((t.center i).comap u) := by
    rw [htop]
    exact top_ideal_sheaf_satisfies_property Y
  obtain ⟨k, hk, -⟩ := hB.unique_lifting_under Y u e_le_c
  have hw : k ≫ t.map i = 𝟙 Y ≫ u := by rw [hk, Category.id_comp]
  have locally_principal_2 : locally_principal_ideal ((t.center i).comap (pullback.snd (t.map i) u ≫ u)) := by
    have hc : (t.center i).comap (pullback.snd (t.map i) u ≫ u) =
        ((t.center i).comap u).comap (pullback.snd (t.map i) u) := by
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hc, htop]
    exact top_comap_satisfies_property _
  refine ⟨⟨pullback.lift k (𝟙 Y) hw, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      refine hB.away_ring_hom_ext locally_principal_2 ?_ pullback.condition
      rw [Category.assoc, hk]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  · rw [pullback.lift_snd]

private noncomputable def lift_to_next_object {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : scheme_tower X) (h_forall_lt_length : no_preimage_in_centers g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) : Y ⟶ t.obj (i + 1) :=
  letI := flat_pullback_snd_is_iso g t h_forall_lt_length i hi u hu
  inv (pullback.snd (t.map i) u) ≫ pullback.fst (t.map i) u

private theorem lift_is_pullback {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : scheme_tower X) (h_forall_lt_length : no_preimage_in_centers g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) :
    IsPullback (lift_to_next_object g t h_forall_lt_length i hi u hu) (𝟙 Y) (t.proj (i + 1)) g := by
  have hiso : IsIso (pullback.snd (t.map i) u) := flat_pullback_snd_is_iso g t h_forall_lt_length i hi u hu
  have hsq : IsPullback (inv (pullback.snd (t.map i) u) ≫ pullback.fst (t.map i) u) (𝟙 Y)
      (t.map i) u := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (pullback.snd (t.map i) u)).symm ?_ ?_
    · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.id_comp]
    · simp
    · simp
  have h_index_bound_9 := hsq.paste_vert hu
  simp only [Category.comp_id] at h_index_bound_9
  rw [scheme_tower.proj_succ]
  exact h_index_bound_9

private theorem iso_zero_pullback {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X) :
    IsPullback (g ≫ t.isoZero.inv) (𝟙 Y) (t.proj 0) g := by
  have hiso : IsIso (t.proj 0) := by
    rw [t.proj_zero_2]
    infer_instance
  have hsq : CommSq (𝟙 Y) (g ≫ t.isoZero.inv) g (t.proj 0) := by
    constructor
    simp [t.proj_zero_2]
  exact (IsPullback.of_horiz_isIso hsq).flip

private noncomputable def flat_lift_pullback_squares {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : scheme_tower X) (h_forall_lt_length : no_preimage_in_centers g t) :
    (i : ℕ) → i ≤ t.length → {u : Y ⟶ t.obj i // IsPullback u (𝟙 Y) (t.proj i) g}
  | 0, _ => ⟨g ≫ t.isoZero.inv, iso_zero_pullback g t⟩
  | (i + 1), h =>
      let hi : i < t.length := by omega
      let fin_pred := flat_lift_pullback_squares g t h_forall_lt_length i hi.le
      ⟨lift_to_next_object g t h_forall_lt_length i hi fin_pred.1 fin_pred.2, lift_is_pullback g t h_forall_lt_length i hi fin_pred.1 fin_pred.2⟩

private noncomputable def flat_lift_terminal_morphism {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : scheme_tower X) (h_forall_lt_length : no_preimage_in_centers g t) : Y ⟶ t.obj t.length :=
  (flat_lift_pullback_squares g t h_forall_lt_length t.length le_rfl).1

private theorem trivial_chain_obj_zero_eq {Y : Scheme.{u}} (e : scheme_tower Y) (he : e.length = 0) (j : ℕ)
    (hj : j ≤ e.to_sphereLike.length) : e.to_sphereLike.blowup_sequence_term j = e.obj 0 := by
  have hlen : e.to_sphereLike.length = 0 := e.to_sphereLike_length.trans he
  have hj0 : j = 0 := by omega
  subst hj0
  exact e.to_sphereLike_obj 0

private noncomputable def flat_lift_trivial_chain_map {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : scheme_tower X) (h_forall_lt_length : no_preimage_in_centers g t) (e : scheme_tower Y) (he : e.length = 0)
    (j : ℕ) (hj : j ≤ e.to_sphereLike.length) : e.to_sphereLike.blowup_sequence_term j ⟶ t.to_sphereLike.blowup_sequence_term t.length :=
  eqToHom (trivial_chain_obj_zero_eq e he j hj) ≫ e.isoZero.hom ≫ flat_lift_terminal_morphism g t h_forall_lt_length ≫
    eqToHom (t.to_sphereLike_obj t.length).symm

private theorem nerve_length_eq_chain_length {X : Scheme.{u}} (t : scheme_tower X) :
    t.length = t.to_sphereLike.length := (t.to_sphereLike_length).symm

private theorem trivial_length_implies_chain_bound {X Y : Scheme.{u}} (t : scheme_tower X) (e : scheme_tower Y)
    (he : e.length = 0) : ∀ j : ℕ, j < e.to_sphereLike.length → t.length < t.to_sphereLike.length := by
  intro j hj
  rw [scheme_tower.to_sphereLike_length, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem trivial_length_contradiction {X Y : Scheme.{u}} (t : scheme_tower X) (e : scheme_tower Y)
    (he : e.length = 0) : ∀ j : ℕ, j < e.to_sphereLike.length → t.length < t.length := by
  intro j hj
  rw [scheme_tower.to_sphereLike_length, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem flat_lift_trivial_is_pullback {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : scheme_tower X) (h_forall_lt_length : no_preimage_in_centers g t) (e : scheme_tower Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j ≤ e.to_sphereLike.length),
      IsPullback (flat_lift_trivial_chain_map g t h_forall_lt_length e he j hj) (e.to_sphereLike.stratum_inclusion j)
        (t.to_sphereLike.stratum_inclusion t.length) g := by
  have hlen : e.to_sphereLike.length = 0 := e.to_sphereLike_length.trans he
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hpb : IsPullback (flat_lift_terminal_morphism g t h_forall_lt_length) (𝟙 Y) (t.proj t.length) g :=
    (flat_lift_pullback_squares g t h_forall_lt_length t.length le_rfl).2
  have hiso : IsPullback e.isoZero.hom e.isoZero.hom (𝟙 Y) (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have hcomp := hiso.paste_horiz hpb
  simp only [Category.id_comp] at hcomp
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : flat_lift_trivial_chain_map g t h_forall_lt_length e he 0 hj = e.isoZero.hom ≫ flat_lift_terminal_morphism g t h_forall_lt_length := by
    show 𝟙 (e.obj 0) ≫ e.isoZero.hom ≫ flat_lift_terminal_morphism g t h_forall_lt_length ≫ 𝟙 (t.obj t.length) =
      e.isoZero.hom ≫ flat_lift_terminal_morphism g t h_forall_lt_length
    simp
  have hs : e.to_sphereLike.stratum_inclusion 0 = e.isoZero.hom :=
    (e.to_sphereLike_proj 0).trans e.proj_zero_2
  have hf : t.to_sphereLike.stratum_inclusion t.length = t.proj t.length := t.to_sphereLike_proj t.length
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, hs, hf]
  exact hcomp

private theorem flat_lift_trivial_step_commutes {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : scheme_tower X) (h_forall_lt_length : no_preimage_in_centers g t) (e : scheme_tower Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.to_sphereLike.length),
      e.to_sphereLike.blowup_sequence_step j ≫ flat_lift_trivial_chain_map g t h_forall_lt_length e he j (le_of_lt hj) =
        flat_lift_trivial_chain_map g t h_forall_lt_length e he (j + 1) hj ≫
          t.to_sphereLike.alg_indep_elim (le_of_lt (trivial_length_contradiction t e he j hj)) := by
  intro j hj
  have hlen : e.to_sphereLike.length = 0 := e.to_sphereLike_length.trans he
  exact absurd hj (by rw [hlen]; exact Nat.not_lt_zero j)

private theorem flat_lift_trivial_center_compat {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : scheme_tower X) (h_forall_lt_length : no_preimage_in_centers g t) (e : scheme_tower Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.to_sphereLike.length),
      e.to_sphereLike.center j =
        (t.to_sphereLike.center t.length).comap (flat_lift_trivial_chain_map g t h_forall_lt_length e he j (le_of_lt hj)) := by
  have hlen : e.to_sphereLike.length = 0 := e.to_sphereLike_length.trans he
  intro j hj
  exact absurd hj (by omega)

private theorem trivial_chain_center_neq_top {Y : Scheme.{u}} (e : scheme_tower Y) (he : e.length = 0) :
    ∀ j : ℕ, j < e.to_sphereLike.length → e.to_sphereLike.center j ≠ ⊤ := by
  intro j hj
  rw [scheme_tower.to_sphereLike_length, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem flat_lift_omitted_condition {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X)
    (h_forall_lt_length : no_preimage_in_centers g t) (e : scheme_tower Y) (h_length_zero : e.length = 0) :
    ∀ i : ℕ, i < t.to_sphereLike.length → (∀ j : ℕ, j < e.to_sphereLike.length → t.length ≠ i) →
      ∀ z : ↥(t.to_sphereLike.blowup_sequence_term i), z ∈ (t.to_sphereLike.center i).support →
        ∀ x' : ↥Y, g.base x' ≠ (t.to_sphereLike.stratum_inclusion i).base z := by
  intro i hi h_z_bound z hz x'
  have hi' : i < t.length := by
    rwa [scheme_tower.to_sphereLike_length] at hi
  have hz' : z ∈ (t.center i).support := by
    rwa [scheme_tower.to_sphereLike_center] at hz
  have kernel_nonzero := h_forall_lt_length i hi' z hz' x'
  rwa [scheme_tower.to_sphereLike_proj]

noncomputable def flat_lift_chain_map_construction {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : scheme_tower X)
    (h_forall_lt_length : ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z)
    (e : scheme_tower Y) (he : e.length = 0) :
    covering_data_ideal_sheaf_smooth_resolution g e.to_sphereLike t.to_sphereLike where
  idx := fun _ => t.length
  map := flat_lift_trivial_chain_map g t h_forall_lt_length e he
  idx_length_eq := nerve_length_eq_chain_length t
  idx_lt := trivial_length_implies_chain_bound t e he
  idx_strictly_increasing := trivial_length_contradiction t e he
  isPullback := flat_lift_trivial_is_pullback g t h_forall_lt_length e he
  step := flat_lift_trivial_step_commutes g t h_forall_lt_length e he
  h_comap_eq_center := flat_lift_trivial_center_compat g t h_forall_lt_length e he
  boundary_centers_not_top := trivial_chain_center_neq_top e he
  omitted := flat_lift_omitted_condition g t h_forall_lt_length e he

end no_preimage_in_centers

section Tail

private theorem chain_obj_preserved_under_extension {X' : Scheme.{u}} (s' : scheme_tower X')
    (n : scheme_tower (s'.obj s'.length)) (j : ℕ) (hj : j ≤ s'.to_sphereLike.length) :
    s'.to_sphereLike.blowup_sequence_term j = (s'.build_combined_tower n).to_sphereLike.blowup_sequence_term j := by
  rw [scheme_tower.to_sphereLike_length] at hj
  rw [scheme_tower.to_sphereLike_obj s' j, scheme_tower.to_sphereLike_obj (s'.build_combined_tower n) j,
    scheme_tower.concat_obj_leq_length s' n hj]

private theorem gaussian_rel_value_exp_bound {X' : Scheme.{u}} (s' : scheme_tower X')
    (n : scheme_tower (s'.obj s'.length)) (hn : n.length = 0) (j : ℕ) (hj : j ≤ s'.to_sphereLike.length) :
    j ≤ (s'.build_combined_tower n).to_sphereLike.length := by
  rw [scheme_tower.to_sphereLike_length] at hj
  rw [scheme_tower.to_sphereLike_length, scheme_tower.concat_length_eq, hn]
  omega

private noncomputable def clm_tail_pi_fin {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : scheme_tower X')
    (s : blowup_sequence X) (n : scheme_tower (s'.obj s'.length)) (hn : n.length = 0)
    (c : covering_data_ideal_sheaf_smooth_resolution φ (s'.build_combined_tower n).to_sphereLike s) (j : ℕ) (hj : j ≤ s'.to_sphereLike.length) :
    s'.to_sphereLike.blowup_sequence_term j ⟶ s.blowup_sequence_term (c.idx j) :=
  eqToHom (chain_obj_preserved_under_extension s' n j hj) ≫ c.map j (gaussian_rel_value_exp_bound s' n hn j hj)

private theorem chain_index_last_eq_target_length {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : scheme_tower X')
    (s : blowup_sequence X) (n : scheme_tower (s'.obj s'.length)) (hn : n.length = 0)
    (c : covering_data_ideal_sheaf_smooth_resolution φ (s'.build_combined_tower n).to_sphereLike s) : c.idx s'.to_sphereLike.length = s.length := by
  have h1 : (s'.build_combined_tower n).to_sphereLike.length = s'.to_sphereLike.length := by
    rw [scheme_tower.to_sphereLike_length, scheme_tower.to_sphereLike_length, scheme_tower.concat_length_eq, hn]
    omega
  rw [← h1]
  exact c.idx_length_eq

private theorem chain_index_strictly_below_target_length {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : scheme_tower X')
    (s : blowup_sequence X) (n : scheme_tower (s'.obj s'.length)) (hn : n.length = 0)
    (c : covering_data_ideal_sheaf_smooth_resolution φ (s'.build_combined_tower n).to_sphereLike s) :
    ∀ j : ℕ, j < s'.to_sphereLike.length → c.idx j < s.length := by
  intro j hj
  rw [scheme_tower.to_sphereLike_length] at hj
  have h : j < (s'.build_combined_tower n).to_sphereLike.length := by
    rw [scheme_tower.to_sphereLike_length, scheme_tower.concat_length_eq, hn]
    omega
  exact c.idx_lt j h

private theorem chain_index_strictly_monotone {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : scheme_tower X')
    (s : blowup_sequence X) (n : scheme_tower (s'.obj s'.length)) (hn : n.length = 0)
    (c : covering_data_ideal_sheaf_smooth_resolution φ (s'.build_combined_tower n).to_sphereLike s) :
    ∀ j : ℕ, j < s'.to_sphereLike.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  rw [scheme_tower.to_sphereLike_length] at hj
  refine c.idx_strictly_increasing j ?_
  rw [scheme_tower.to_sphereLike_length, scheme_tower.concat_length_eq, hn]
  omega

private theorem eq_to_hom_cancel_left {A B C : Scheme.{u}} (h : A = B) (h' : B = A)
    (g : A ⟶ C) : eqToHom h ≫ eqToHom h' ≫ g = g := by
  subst h
  simp

private theorem eq_to_hom_fixes_covering_map {X' : Scheme.{u}} (s' : scheme_tower X')
    (n : scheme_tower (s'.obj s'.length)) (j : ℕ) (hj : j ≤ s'.to_sphereLike.length) :
    eqToHom (chain_obj_preserved_under_extension s' n j hj) ≫ (s'.build_combined_tower n).to_sphereLike.stratum_inclusion j = s'.to_sphereLike.stratum_inclusion j := by
  have hjl : j ≤ s'.length := by rwa [scheme_tower.to_sphereLike_length] at hj
  have h1 : (s'.build_combined_tower n).to_sphereLike.stratum_inclusion j = (s'.build_combined_tower n).proj j :=
    scheme_tower.to_sphereLike_proj (s'.build_combined_tower n) j
  have h2 : s'.to_sphereLike.stratum_inclusion j = s'.proj j := scheme_tower.to_sphereLike_proj s' j
  rw [h1, h2, scheme_tower.proj_of_append_le_length s' n hjl]
  exact eq_to_hom_cancel_left _ _ _

private theorem chain_map_is_pullback_cech_nerve_flat_lift_2 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : scheme_tower X')
    (s : blowup_sequence X) (n : scheme_tower (s'.obj s'.length)) (hn : n.length = 0)
    (c : covering_data_ideal_sheaf_smooth_resolution φ (s'.build_combined_tower n).to_sphereLike s) :
    ∀ (j : ℕ) (hj : j ≤ s'.to_sphereLike.length),
      IsPullback (clm_tail_pi_fin φ s' s n hn c j hj) (s'.to_sphereLike.stratum_inclusion j) (s.stratum_inclusion (c.idx j)) φ := by
  intro j hj
  have hc := c.isPullback j (gaussian_rel_value_exp_bound s' n hn j hj)
  have hsq : CommSq (eqToHom (chain_obj_preserved_under_extension s' n j hj)) (s'.to_sphereLike.stratum_inclusion j)
      ((s'.build_combined_tower n).to_sphereLike.stratum_inclusion j) (𝟙 X') := by
    constructor
    rw [Category.comp_id]
    exact eq_to_hom_fixes_covering_map s' n j hj
  have hiso : IsPullback (eqToHom (chain_obj_preserved_under_extension s' n j hj)) (s'.to_sphereLike.stratum_inclusion j)
      ((s'.build_combined_tower n).to_sphereLike.stratum_inclusion j) (𝟙 X') := IsPullback.of_horiz_isIso hsq
  have h_index_bound_9 := hiso.paste_horiz hc
  rw [Category.id_comp] at h_index_bound_9
  exact h_index_bound_9

private theorem eq_to_hom_commute_scheme_morphism {A B A' B' : Scheme.{u}} (f : A ⟶ B) (f' : A' ⟶ B')
    (hA : A = A') (hB : B = B') (h : f' = eqToHom hA.symm ≫ f ≫ eqToHom hB) :
    f ≫ eqToHom hB = eqToHom hA ≫ f' := by
  subst hA
  subst hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  exact h.symm

private theorem chain_map_step_commutes {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : scheme_tower X')
    (s : blowup_sequence X) (n : scheme_tower (s'.obj s'.length)) (hn : n.length = 0)
    (c : covering_data_ideal_sheaf_smooth_resolution φ (s'.build_combined_tower n).to_sphereLike s) :
    ∀ (j : ℕ) (hj : j < s'.to_sphereLike.length),
      s'.to_sphereLike.blowup_sequence_step j ≫ clm_tail_pi_fin φ s' s n hn c j (le_of_lt hj) =
        clm_tail_pi_fin φ s' s n hn c (j + 1) hj ≫
          s.alg_indep_elim (le_of_lt (chain_index_strictly_monotone φ s' s n hn c j hj)) := by
  intro j hj
  have hjl : j < s'.length := by rwa [scheme_tower.to_sphereLike_length] at hj
  have hjc : j < (s'.build_combined_tower n).to_sphereLike.length := by
    rw [scheme_tower.to_sphereLike_length, scheme_tower.concat_length_eq, hn]
    omega
  have v_le_bound_expr : s'.to_sphereLike.blowup_sequence_step j ≫ eqToHom (chain_obj_preserved_under_extension s' n j (le_of_lt hj)) =
      eqToHom (chain_obj_preserved_under_extension s' n (j + 1) hj) ≫ (s'.build_combined_tower n).to_sphereLike.blowup_sequence_step j := by
    refine eq_to_hom_commute_scheme_morphism (s'.to_sphereLike.blowup_sequence_step j) ((s'.build_combined_tower n).to_sphereLike.blowup_sequence_step j)
      (chain_obj_preserved_under_extension s' n (j + 1) hj) (chain_obj_preserved_under_extension s' n j (le_of_lt hj)) ?_
    rw [scheme_tower.to_sphereLike_map, scheme_tower.to_sphereLike_map]
    exact scheme_tower.concat_map_lt_length s' n hjl
  have reduce_polynomial_identity_to_S : (s'.build_combined_tower n).to_sphereLike.blowup_sequence_step j ≫ c.map j (gaussian_rel_value_exp_bound s' n hn j (le_of_lt hj)) =
      c.map (j + 1) (gaussian_rel_value_exp_bound s' n hn (j + 1) hj) ≫
        s.alg_indep_elim (le_of_lt (chain_index_strictly_monotone φ s' s n hn c j hj)) := c.step j hjc
  show s'.to_sphereLike.blowup_sequence_step j ≫
      eqToHom (chain_obj_preserved_under_extension s' n j (le_of_lt hj)) ≫ c.map j (gaussian_rel_value_exp_bound s' n hn j (le_of_lt hj)) =
    (eqToHom (chain_obj_preserved_under_extension s' n (j + 1) hj) ≫ c.map (j + 1) (gaussian_rel_value_exp_bound s' n hn (j + 1) hj)) ≫
      s.alg_indep_elim (le_of_lt (chain_index_strictly_monotone φ s' s n hn c j hj))
  rw [← Category.assoc, v_le_bound_expr, Category.assoc, reduce_polynomial_identity_to_S, Category.assoc]

private theorem ideal_sheaf_comap_eq_to_hom_cancel {A B : Scheme.{u}} (h : A = B) (h' : B = A)
    (I : A.IdealSheafData) : (I.comap (eqToHom h')).comap (eqToHom h) = I := by
  subst h
  simp

private theorem chain_center_comap_pullback {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : scheme_tower X')
    (s : blowup_sequence X) (n : scheme_tower (s'.obj s'.length)) (hn : n.length = 0)
    (c : covering_data_ideal_sheaf_smooth_resolution φ (s'.build_combined_tower n).to_sphereLike s) :
    ∀ (j : ℕ) (hj : j < s'.to_sphereLike.length),
      s'.to_sphereLike.center j = (s.center (c.idx j)).comap (clm_tail_pi_fin φ s' s n hn c j (le_of_lt hj)) := by
  intro j hj
  have hjl : j < s'.length := by rwa [scheme_tower.to_sphereLike_length] at hj
  have hj' : j < (s'.build_combined_tower n).to_sphereLike.length := by
    rw [scheme_tower.to_sphereLike_length, scheme_tower.concat_length_eq, hn]
    omega
  have hc : (s'.build_combined_tower n).to_sphereLike.center j =
      (s.center (c.idx j)).comap (c.map j (gaussian_rel_value_exp_bound s' n hn j (le_of_lt hj))) :=
    c.h_comap_eq_center j hj'
  show s'.to_sphereLike.center j =
      (s.center (c.idx j)).comap
        (eqToHom (chain_obj_preserved_under_extension s' n j (le_of_lt hj)) ≫ c.map j (gaussian_rel_value_exp_bound s' n hn j (le_of_lt hj)))
  rw [Scheme.IdealSheafData.comap_comp, ← hc, scheme_tower.to_sphereLike_center s' j,
    scheme_tower.to_sphereLike_center (s'.build_combined_tower n) j, scheme_tower.center_of_append_below_length s' n hjl]
  exact (ideal_sheaf_comap_eq_to_hom_cancel _ _ _).symm

private theorem chain_center_proper_ideal {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : scheme_tower X')
    (s : blowup_sequence X) (n : scheme_tower (s'.obj s'.length)) (hn : n.length = 0)
    (c : covering_data_ideal_sheaf_smooth_resolution φ (s'.build_combined_tower n).to_sphereLike s) :
    ∀ j : ℕ, j < s'.to_sphereLike.length → s'.to_sphereLike.center j ≠ ⊤ := by
  intro j hj
  have hjl : j < s'.length := by rwa [scheme_tower.to_sphereLike_length] at hj
  have hjc : j < (s'.build_combined_tower n).to_sphereLike.length := by
    rw [scheme_tower.to_sphereLike_length, scheme_tower.concat_length_eq, hn]
    omega
  have kernel_nonzero := c.boundary_centers_not_top j hjc
  rw [scheme_tower.to_sphereLike_center, scheme_tower.center_of_append_below_length s' n hjl] at kernel_nonzero
  rw [scheme_tower.to_sphereLike_center]
  intro htop
  rw [htop] at kernel_nonzero
  exact kernel_nonzero (Scheme.IdealSheafData.comap_top _)

private theorem chain_omitted_points_not_in_image {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : scheme_tower X')
    (s : blowup_sequence X) (n : scheme_tower (s'.obj s'.length)) (hn : n.length = 0)
    (c : covering_data_ideal_sheaf_smooth_resolution φ (s'.build_combined_tower n).to_sphereLike s) :
    ∀ i : ℕ, i < s.length → (∀ j : ℕ, j < s'.to_sphereLike.length → c.idx j ≠ i) →
      ∀ z : ↥(s.blowup_sequence_term i), z ∈ (s.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ (s.stratum_inclusion i).base z := by
  intro i hi h_ultrafilter_empty
  refine c.omitted i hi ?_
  intro j hj
  refine h_ultrafilter_empty j ?_
  rw [scheme_tower.to_sphereLike_length, scheme_tower.concat_length_eq, hn] at hj
  rw [scheme_tower.to_sphereLike_length]
  omega

noncomputable def chain_map_from_covering_data {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : scheme_tower X')
    (s : blowup_sequence X) (n : scheme_tower (s'.obj s'.length)) (hn : n.length = 0)
    (c : covering_data_ideal_sheaf_smooth_resolution φ (s'.build_combined_tower n).to_sphereLike s) :
    covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s where
  idx := c.idx
  map := clm_tail_pi_fin φ s' s n hn c
  idx_length_eq := chain_index_last_eq_target_length φ s' s n hn c
  idx_lt := chain_index_strictly_below_target_length φ s' s n hn c
  idx_strictly_increasing := chain_index_strictly_monotone φ s' s n hn c
  isPullback := chain_map_is_pullback_cech_nerve_flat_lift_2 φ s' s n hn c
  step := chain_map_step_commutes φ s' s n hn c
  h_comap_eq_center := chain_center_comap_pullback φ s' s n hn c
  boundary_centers_not_top := chain_center_proper_ideal φ s' s n hn c
  omitted := chain_omitted_points_not_in_image φ s' s n hn c

end Tail

section Lifts

theorem pullback_snd_is_iso_when_comap_top {Y T T' : Scheme.{u}} {π : T' ⟶ T}
    {I : T.IdealSheafData} (hB : normalized_blowup π I) (u : Y ⟶ T) (htop : I.comap u = ⊤) :
    IsIso (pullback.snd π u) := by
  have e_le_c : locally_principal_ideal (I.comap u) := by
    rw [htop]
    exact top_ideal_sheaf_satisfies_property Y
  obtain ⟨k, hk, -⟩ := hB.unique_lifting_under Y u e_le_c
  have hw : k ≫ π = 𝟙 Y ≫ u := by rw [hk, Category.id_comp]
  have locally_principal_2 : locally_principal_ideal (I.comap (pullback.snd π u ≫ u)) := by
    have hc : I.comap (pullback.snd π u ≫ u) = (I.comap u).comap (pullback.snd π u) := by
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hc, htop]
    exact top_comap_satisfies_property _
  refine ⟨⟨pullback.lift k (𝟙 Y) hw, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      refine hB.away_ring_hom_ext locally_principal_2 ?_ pullback.condition
      rw [Category.assoc, hk]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  · rw [pullback.lift_snd]

theorem lift_through_pullback_when_comap_top {Y T T' : Scheme.{u}} {π : T' ⟶ T}
    {I : T.IdealSheafData} (hB : normalized_blowup π I) (u : Y ⟶ T) (htop : I.comap u = ⊤) :
    ∃ v : Y ⟶ T', IsPullback v (𝟙 Y) π u ∧ v ≫ π = u := by
  have hiso : IsIso (pullback.snd π u) := pullback_snd_is_iso_when_comap_top hB u htop
  refine ⟨inv (pullback.snd π u) ≫ pullback.fst π u, ?_, ?_⟩
  · refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (pullback.snd π u)).symm ?_ ?_
    · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.id_comp]
    · simp
    · simp
  · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]

theorem lift_covering_step {X Y : Scheme.{u}} (g : Y ⟶ X)
    (t : scheme_tower X) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) (htop : (t.center i).comap u = ⊤) :
    ∃ v : Y ⟶ t.obj (i + 1), IsPullback v (𝟙 Y) (t.proj (i + 1)) g ∧ v ≫ t.map i = u := by
  obtain ⟨v, ratio_le_sum_cross, hvc⟩ := lift_through_pullback_when_comap_top (t.blowup_map i hi) u htop
  refine ⟨v, ?_, hvc⟩
  have h_index_bound_9 := ratio_le_sum_cross.paste_vert hu
  simp only [Category.comp_id] at h_index_bound_9
  rw [scheme_tower.proj_succ]
  exact h_index_bound_9

theorem pullback_lift_from_comap_trivial {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X)
    (h : ∀ i : ℕ, i < t.length → ∀ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g →
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i ≤ t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g := by
  intro i
  induction i with
  | zero =>
      intro _
      exact ⟨g ≫ t.isoZero.inv, iso_zero_pullback g t⟩
  | succ i ih =>
      intro hi
      have hi' : i < t.length := by omega
      obtain ⟨u, hu⟩ := ih (le_of_lt hi')
      obtain ⟨v, ratio_le_sum_cross, -⟩ :=
        lift_covering_step g t i hi' u hu (h i hi' u hu)
      exact ⟨v, ratio_le_sum_cross⟩

theorem flat_pullback_lift_from_disjoint_support {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : scheme_tower X)
    (h_forall_lt_length : ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z) :
    ∀ i : ℕ, i ≤ t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g := by
  intro i hi
  exact ⟨(flat_lift_pullback_squares g t h_forall_lt_length i hi).1, (flat_lift_pullback_squares g t h_forall_lt_length i hi).2⟩

theorem pullback_comap_trivial_implies_disjoint_support {X Y T : Scheme.{u}} (g : Y ⟶ X) (π : T ⟶ X)
    (I : T.IdealSheafData) (u : Y ⟶ T) (hu : IsPullback u (𝟙 Y) π g)
    (htop : I.comap u = ⊤) :
    ∀ z : ↥T, z ∈ I.support → ∀ y : ↥Y, g.base y ≠ π.base z := by
  intro z hz y hy
  obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback z y hy.symm
  have h5 : (hu.isoPullback.inv ≫ u).base w = (pullback.fst π g).base w :=
    congrArg (fun f : pullback π g ⟶ T => f.base w) hu.isoPullback_inv_fst
  have h4 : u.base (hu.isoPullback.inv.base w) = z :=
    ((scheme_comp_base_apply hu.isoPullback.inv u w).symm.trans h5).trans hw1
  have hmem : hu.isoPullback.inv.base w ∈ (I.comap u).support :=
    Scheme.IdealSheafData.comap_support_iff.mpr (by rw [h4]; exact hz)
  have hsupp : (I.comap u).support = ⊥ :=
    (Scheme.IdealSheafData.support_eq_bot_iff _).mpr htop
  rw [hsupp] at hmem
  have tau_maps_into_o : hu.isoPullback.inv.base w ∈ ((⊥ : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := hmem
  rw [TopologicalSpace.Closeds.coe_bot] at tau_maps_into_o
  simp at tau_maps_into_o

theorem comap_trivial_pullback_implies_disjoint_support {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X)
    (h : ∀ i : ℕ, i < t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g ∧
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z := by
  intro i hi
  obtain ⟨u, hu, htop⟩ := h i hi
  exact pullback_comap_trivial_implies_disjoint_support g (t.proj i) (t.center i) u hu htop

theorem all_pullbacks_comap_trivial_implies_disjoint_support {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X)
    (h : ∀ i : ℕ, i < t.length → ∀ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g →
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z := by
  refine comap_trivial_pullback_implies_disjoint_support g t ?_
  intro i hi
  obtain ⟨u, hu⟩ := pullback_lift_from_comap_trivial g t h i (le_of_lt hi)
  exact ⟨u, hu, h i hi u hu⟩

end Lifts

section h_section_12

private theorem shifted_cover_support_preservation {X : Scheme.{u}} (s : scheme_tower X)
    (n : scheme_tower (s.obj s.length)) :
    ∀ (i : ℕ) (z : ↥(n.obj i)), z ∈ (n.center i).support →
      ∃ z' : ↥((s.build_combined_tower n).obj (s.length + i)),
        z' ∈ ((s.build_combined_tower n).center (s.length + i)).support ∧
          ((s.build_combined_tower n).proj (s.length + i)).base z' =
            (s.proj s.length).base ((n.proj i).base z) := by
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | h_place_pos
  · intro z hz
    simp only [Nat.add_zero]
    have hh : (s.build_combined_tower n).obj s.length = s.obj s.length :=
      scheme_tower.concat_obj_leq_length s n (le_refl s.length)
    refine ⟨(eqToHom hh.symm).base (n.isoZero.hom.base z), ?_, ?_⟩
    · rw [scheme_tower.center_of_append_at_length]
      refine Scheme.IdealSheafData.comap_support_iff.mpr ?_
      rw [eqToHom_trans_base, eqToHom_refl_base_id]
      refine Scheme.IdealSheafData.comap_support_iff.mpr ?_
      rw [iso_inv_base_hom_base_id]
      exact hz
    · rw [scheme_tower.proj_of_append_le_length s n (le_refl s.length), scheme_comp_base_apply,
        eqToHom_trans_base, eqToHom_refl_base_id, scheme_tower.proj_zero_2]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨i - 1, by omega⟩
    intro z hz
    have hgt : s.length < s.length + (k + 1) := by omega
    have h1 : (s.build_combined_tower n).obj (s.length + (k + 1)) =
        n.obj (s.length + (k + 1) - s.length) := scheme_tower.concat_obj_gt_length s n hgt
    have hsub : s.length + (k + 1) - s.length = k + 1 := by omega
    have hobj : n.obj (k + 1) = (s.build_combined_tower n).obj (s.length + (k + 1)) := by
      rw [h1, hsub]
    refine ⟨(eqToHom hobj).base z, ?_, ?_⟩
    · rw [scheme_tower.center_of_append_above_length s n hgt]
      refine Scheme.IdealSheafData.comap_support_iff.mpr ?_
      rw [eqToHom_trans_base]
      exact center_support_transport_eqToHom n hsub.symm _ z hz
    · rw [scheme_tower.proj_of_append_gt_length s n hgt, scheme_comp_base_apply, scheme_comp_base_apply,
        eqToHom_trans_base, proj_compat_eqToHom n hsub.symm]

private theorem compatibility_implies_cover_lift {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : scheme_tower X')
    (s : scheme_tower X) (n : scheme_tower (s.obj s.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (h_ultrafilter_empty : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.build_combined_tower n).obj i), z ∈ ((s.build_combined_tower n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.build_combined_tower n).proj i).base z) :
    no_preimage_in_centers c.top_stratum_inclusion n := by
  intro i hi z hz y second_component_3
  obtain ⟨z', hz', hp⟩ := shifted_cover_support_preservation s n i z hz
  have hst : s.to_sphereLike.stratum_inclusion s.to_sphereLike.length = s.proj s.length :=
    scheme_tower.to_sphereLike_proj s s.length
  have hw : c.top_stratum_inclusion ≫ s.to_sphereLike.stratum_inclusion s.to_sphereLike.length
      = s'.to_sphereLike.stratum_inclusion s'.to_sphereLike.length ≫ φ := c.covering_data_terminal_pullback.w
  have h0 := congrArg (fun f : s'.to_sphereLike.blowup_sequence_term s'.to_sphereLike.length ⟶ X => f.base y) hw
  have hA := scheme_comp_base_apply c.top_stratum_inclusion (s.to_sphereLike.stratum_inclusion s.to_sphereLike.length) y
  have hB := scheme_comp_base_apply (s'.to_sphereLike.stratum_inclusion s'.to_sphereLike.length) φ y
  have h1 : (s.to_sphereLike.stratum_inclusion s.to_sphereLike.length).base (c.top_stratum_inclusion.base y)
      = φ.base ((s'.to_sphereLike.stratum_inclusion s'.to_sphereLike.length).base y) :=
    hA.symm.trans (h0.trans hB)
  have h3 : (s.to_sphereLike.stratum_inclusion s.to_sphereLike.length).base (c.top_stratum_inclusion.base y)
      = (s.proj s.length).base (c.top_stratum_inclusion.base y) :=
    congrArg (fun f : s.obj s.length ⟶ X => f.base (c.top_stratum_inclusion.base y)) hst
  refine h_ultrafilter_empty (s.length + i) (Nat.le_add_right _ _) (by omega) z' hz'
      ((s'.to_sphereLike.stratum_inclusion s'.to_sphereLike.length).base y) ?_
  exact (h1.symm.trans h3).trans
    ((congrArg (fun w : ↥(s.obj s.length) => (s.proj s.length).base w) second_component_3).trans hp.symm)

private theorem cover_lift_exists_at_terminal {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X)
    (h_forall_lt_length : no_preimage_in_centers g t) :
    ∃ u : Y ⟶ t.obj t.length, IsPullback u (𝟙 Y) (t.proj t.length) g :=
  pullback_lift_from_comap_trivial g t
    (fun i hi u hu => ideal_comap_top_of_disjoint_support g (t.proj i) (t.center i) (h_forall_lt_length i hi) u hu)
    t.length le_rfl

private noncomputable def choose_terminal_pullback_lift {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X)
    (h_forall_lt_length : no_preimage_in_centers g t) : Y ⟶ t.obj t.length :=
  (cover_lift_exists_at_terminal g t h_forall_lt_length).choose

private theorem chosen_terminal_lift_is_pullback {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X)
    (h_forall_lt_length : no_preimage_in_centers g t) :
    IsPullback (choose_terminal_pullback_lift g t h_forall_lt_length) (𝟙 Y) (t.proj t.length) g :=
  (cover_lift_exists_at_terminal g t h_forall_lt_length).choose_spec

private noncomputable def trivial_cover_to_terminal_lift {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X)
    (h_forall_lt_length : no_preimage_in_centers g t) (e : scheme_tower Y) (he : e.length = 0)
    (j : ℕ) (hj : j ≤ e.to_sphereLike.length) : e.to_sphereLike.blowup_sequence_term j ⟶ t.to_sphereLike.blowup_sequence_term t.length :=
  eqToHom (trivial_chain_obj_zero_eq e he j hj) ≫ e.isoZero.hom ≫ choose_terminal_pullback_lift g t h_forall_lt_length ≫
    eqToHom (t.to_sphereLike_obj t.length).symm

private theorem trivial_cover_lift_is_pullback {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X)
    (h_forall_lt_length : no_preimage_in_centers g t) (e : scheme_tower Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j ≤ e.to_sphereLike.length),
      IsPullback (trivial_cover_to_terminal_lift g t h_forall_lt_length e he j hj) (e.to_sphereLike.stratum_inclusion j)
        (t.to_sphereLike.stratum_inclusion t.length) g := by
  have hlen : e.to_sphereLike.length = 0 := e.to_sphereLike_length.trans he
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hpb : IsPullback (choose_terminal_pullback_lift g t h_forall_lt_length) (𝟙 Y) (t.proj t.length) g :=
    chosen_terminal_lift_is_pullback g t h_forall_lt_length
  have hiso : IsPullback e.isoZero.hom e.isoZero.hom (𝟙 Y) (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have hcomp := hiso.paste_horiz hpb
  simp only [Category.id_comp] at hcomp
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : trivial_cover_to_terminal_lift g t h_forall_lt_length e he 0 hj =
      e.isoZero.hom ≫ choose_terminal_pullback_lift g t h_forall_lt_length := by
    show 𝟙 (e.obj 0) ≫ e.isoZero.hom ≫ choose_terminal_pullback_lift g t h_forall_lt_length ≫ 𝟙 (t.obj t.length) =
      e.isoZero.hom ≫ choose_terminal_pullback_lift g t h_forall_lt_length
    simp
  have hs : e.to_sphereLike.stratum_inclusion 0 = e.isoZero.hom :=
    (e.to_sphereLike_proj 0).trans e.proj_zero_2
  have hf : t.to_sphereLike.stratum_inclusion t.length = t.proj t.length := t.to_sphereLike_proj t.length
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, hs, hf]
  exact hcomp

private theorem trivial_cover_lift_step_commutes {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X)
    (h_forall_lt_length : no_preimage_in_centers g t) (e : scheme_tower Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.to_sphereLike.length),
      e.to_sphereLike.blowup_sequence_step j ≫ trivial_cover_to_terminal_lift g t h_forall_lt_length e he j (le_of_lt hj) =
        trivial_cover_to_terminal_lift g t h_forall_lt_length e he (j + 1) hj ≫
          t.to_sphereLike.alg_indep_elim (le_of_lt (trivial_length_contradiction t e he j hj)) := by
  intro j hj
  have hlen : e.to_sphereLike.length = 0 := e.to_sphereLike_length.trans he
  exact absurd hj (by rw [hlen]; exact Nat.not_lt_zero j)

private theorem trivial_cover_center_comap_eq {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X)
    (h_forall_lt_length : no_preimage_in_centers g t) (e : scheme_tower Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.to_sphereLike.length),
      e.to_sphereLike.center j =
        (t.to_sphereLike.center t.length).comap (trivial_cover_to_terminal_lift g t h_forall_lt_length e he j (le_of_lt hj)) := by
  have hlen : e.to_sphereLike.length = 0 := e.to_sphereLike_length.trans he
  intro j hj
  exact absurd hj (by omega)

private noncomputable def mk_cover_morphism_trivial_to_terminal {X Y : Scheme.{u}} (g : Y ⟶ X) (t : scheme_tower X)
    (h_forall_lt_length : no_preimage_in_centers g t) (e : scheme_tower Y) (he : e.length = 0) :
    covering_data_ideal_sheaf_smooth_resolution g e.to_sphereLike t.to_sphereLike where
  idx := fun _ => t.length
  map := trivial_cover_to_terminal_lift g t h_forall_lt_length e he
  idx_length_eq := nerve_length_eq_chain_length t
  idx_lt := trivial_length_implies_chain_bound t e he
  idx_strictly_increasing := trivial_length_contradiction t e he
  isPullback := trivial_cover_lift_is_pullback g t h_forall_lt_length e he
  step := trivial_cover_lift_step_commutes g t h_forall_lt_length e he
  h_comap_eq_center := trivial_cover_center_comap_eq g t h_forall_lt_length e he
  boundary_centers_not_top := trivial_chain_center_neq_top e he
  omitted := flat_lift_omitted_condition g t h_forall_lt_length e he

theorem shifted_cover_morphism_exists {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : scheme_tower X')
    (s : scheme_tower X) (n : scheme_tower (s.obj s.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (h_ultrafilter_empty : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.build_combined_tower n).obj i), z ∈ ((s.build_combined_tower n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.build_combined_tower n).proj i).base z) :
    Nonempty (covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike (s.build_combined_tower n).to_sphereLike) := by
  have h_forall_lt_length : no_preimage_in_centers c.top_stratum_inclusion n := compatibility_implies_cover_lift φ s' s n c h_ultrafilter_empty
  have hE : (trivial_filtration (s'.obj s'.length)).length = 0 :=
    trivial_filtration_length_zero (s'.obj s'.length)
  have e₀ : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion (trivial_filtration (s'.obj s'.length)).to_sphereLike n.to_sphereLike :=
    mk_cover_morphism_trivial_to_terminal c.top_stratum_inclusion n h_forall_lt_length (trivial_filtration (s'.obj s'.length)) hE
  exact ⟨chain_map_from_covering_data φ s' (s.build_combined_tower n).to_sphereLike (trivial_filtration (s'.obj s'.length)) hE
    (covering_data_ideal_sheaf_smooth_resolution.build_combined_tower s n s' (trivial_filtration (s'.obj s'.length)) c e₀)⟩

noncomputable def lift_comap_data_disjoint_support {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : scheme_tower X')
    (s : scheme_tower X) (n : scheme_tower (s.obj s.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (h_ultrafilter_empty : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.build_combined_tower n).obj i), z ∈ ((s.build_combined_tower n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.build_combined_tower n).proj i).base z) :
    covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike (s.build_combined_tower n).to_sphereLike :=
  (shifted_cover_morphism_exists φ s' s n c h_ultrafilter_empty).some

end h_section_12

end covering_data_ideal_sheaf_smooth_resolution

end ideal_sheaf_smooth_resolution

end
