import Mathlib
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

structure scheme_tower (X : Scheme.{u}) : Type (u + 1) where
  length : ℕ
  obj : ℕ → Scheme.{u}
  map : ∀ i : ℕ, obj (i + 1) ⟶ obj i
  isoZero : obj 0 ≅ X
  center : ∀ i : ℕ, (obj i).IdealSheafData
  blowup_map : ∀ i, i < length → normalized_blowup (map i) (center i)

namespace scheme_tower

variable {X : Scheme.{u}}

def proj (d : scheme_tower X) : ∀ i : ℕ, d.obj i ⟶ X
  | 0 => d.isoZero.hom
  | (i + 1) => d.map i ≫ proj d i

@[simp]
theorem proj_zero_2 (d : scheme_tower X) : proj d 0 = d.isoZero.hom := rfl

@[simp]
theorem proj_succ (d : scheme_tower X) (i : ℕ) :
    proj d (i + 1) = d.map i ≫ proj d i := rfl

private def proj_from (d : scheme_tower X) (i : ℕ) : ∀ k : ℕ, d.obj (i + k) ⟶ d.obj i
  | 0 => 𝟙 (d.obj i)
  | (k + 1) => d.map (i + k) ≫ proj_from d i k

private def proj_le (d : scheme_tower X) {i j : ℕ} (h : i ≤ j) : d.obj j ⟶ d.obj i :=
  eqToHom (congrArg d.obj (Nat.add_sub_cancel' h).symm) ≫ proj_from d i (j - i)

private theorem proj_from_zero_eq_id (d : scheme_tower X) (i k : ℕ)
    (h : d.obj i = d.obj (i + k)) (hk : k = 0) :
    eqToHom h ≫ proj_from d i k = 𝟙 (d.obj i) := by
  subst hk
  have h1 : proj_from d i 0 = 𝟙 (d.obj i) := rfl
  have h2 : eqToHom h = 𝟙 (d.obj i) := rfl
  rw [h1, h2]
  exact Category.id_comp (𝟙 (d.obj i))

private theorem proj_le_refl_eq_id (d : scheme_tower X) (i : ℕ) :
    proj_le d (le_refl i) = 𝟙 (d.obj i) :=
  proj_from_zero_eq_id d i (i - i)
    (congrArg d.obj (Nat.add_sub_cancel' (le_refl i)).symm) (Nat.sub_self i)

private theorem proj_from_zero (d : scheme_tower X) (i : ℕ) :
    proj_from d i 0 = 𝟙 (d.obj i) := rfl

private theorem proj_from_succ (d : scheme_tower X) (i k : ℕ) :
    proj_from d i (k + 1) = d.map (i + k) ≫ proj_from d i k := rfl

private theorem map_eqToHom_naturality (d : scheme_tower X) {n m : ℕ} (h : n = m) :
    d.map n ≫ eqToHom (congrArg d.obj h) =
      eqToHom (show d.obj (n + 1) = d.obj (m + 1) by rw [h]) ≫ d.map m := by
  subst h
  simp

private theorem proj_from_eqToHom_right (d : scheme_tower X) (i : ℕ) {k k' : ℕ} (h : k = k') :
    proj_from d i k =
      eqToHom (show d.obj (i + k) = d.obj (i + k') by rw [h]) ≫ proj_from d i k' := by
  subst h
  simp

private theorem proj_from_eqToHom_both (d : scheme_tower X) {i i' : ℕ} (h : i = i') (k : ℕ) :
    proj_from d i k =
      eqToHom (show d.obj (i + k) = d.obj (i' + k) by rw [h]) ≫ proj_from d i' k ≫
        eqToHom (show d.obj i' = d.obj i by rw [h]) := by
  subst h
  simp

private theorem proj_from_comp (d : scheme_tower X) (i a b : ℕ) :
    proj_from d (i + a) b ≫ proj_from d i a =
      eqToHom (congrArg d.obj (Nat.add_assoc i a b)) ≫ proj_from d i (a + b) := by
  induction b with
  | zero =>
      show proj_from d (i + a) 0 ≫ proj_from d i a
          = eqToHom (rfl : d.obj (i + a) = d.obj (i + a)) ≫ proj_from d i a
      rw [proj_from_zero, eqToHom_refl, Category.id_comp]
      exact Category.id_comp _
  | succ b ih =>
      rw [proj_from_succ, Category.assoc, ih, ← Category.assoc,
        map_eqToHom_naturality d (Nat.add_assoc i a b), Category.assoc]
      rfl

private theorem proj_le_eq_proj_from (d : scheme_tower X) {i j : ℕ} (h : i ≤ j) (k : ℕ)
    (hk : j = i + k) :
    proj_le d h = eqToHom (congrArg d.obj hk) ≫ proj_from d i k := by
  subst hk
  unfold proj_le
  rw [proj_from_eqToHom_right d i (show i + k - i = k by omega)]
  simp

private theorem proj_le_comp (d : scheme_tower X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    proj_le d hjl ≫ proj_le d hij = proj_le d (hij.trans hjl) := by
  rw [proj_le_eq_proj_from d hjl (l - j) (by omega), proj_le_eq_proj_from d hij (j - i) (by omega),
    proj_le_eq_proj_from d (hij.trans hjl) ((j - i) + (l - j)) (by omega),
    proj_from_eqToHom_both d (show j = i + (j - i) by omega) (l - j)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [proj_from_comp d i (j - i) (l - j)]
  simp

def is_scalar_tower_map (d : scheme_tower X) : ℕᵒᵖ ⥤ Scheme.{u} where
  obj n := d.obj n.unop
  map f := proj_le d (leOfHom f.unop)
  map_id n := proj_le_refl_eq_id d n.unop
  map_comp f g := (proj_le_comp d (leOfHom g.unop) (leOfHom f.unop)).symm

@[simp]
theorem to_op_obj_op (d : scheme_tower X) (i : ℕ) : d.is_scalar_tower_map.obj (op i) = d.obj i := rfl

private theorem map_at_one_eq_map (d : scheme_tower X) (i : ℕ) :
    proj_from d i 1 = d.map i := by
  show d.map (i + 0) ≫ proj_from d i 0 = d.map i
  exact Category.comp_id _

private theorem eqToHom_comp_transition (d : scheme_tower X) (i : ℕ) {k k' : ℕ} (h : k = k')
    (hobj : d.obj (i + k) = d.obj (i + k')) :
    eqToHom hobj ≫ proj_from d i k' = proj_from d i k := by
  subst h
  simp

private theorem succ_le_transition_eq_map (d : scheme_tower X) (i : ℕ) (h : i ≤ i + 1) :
    proj_le d h = d.map i := by
  have h1 : i + 1 - i = 1 := by omega
  have h2 := eqToHom_comp_transition d i h1
    (show d.obj (i + (i + 1 - i)) = d.obj (i + 1) by rw [h1])
  unfold proj_le
  rw [← h2, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  exact map_at_one_eq_map d i

@[simp]
theorem op_homOfLE_succ_map_eq_map (d : scheme_tower X) (i : ℕ) :
    d.is_scalar_tower_map.map (homOfLE (Nat.le_succ i)).op = d.map i :=
  succ_le_transition_eq_map d i (Nat.le_succ i)

theorem center_condition_from_op_map (d : scheme_tower X) (i : ℕ) (hi : i < d.length) :
    normalized_blowup (d.is_scalar_tower_map.map (homOfLE (Nat.le_succ i)).op) (d.center i) := by
  have h := d.blowup_map i hi
  rw [op_homOfLE_succ_map_eq_map]
  exact h

def to_sphereLike (d : scheme_tower X) : blowup_sequence X where
  length := d.length
  is_scalar_tower_map := d.is_scalar_tower_map
  isoZero := d.isoZero
  center := d.center
  blowup_map := fun i hi => center_condition_from_op_map d i hi

@[simp]
theorem to_sphereLike_length (d : scheme_tower X) : d.to_sphereLike.length = d.length := rfl

@[simp]
theorem to_sphereLike_inclusion (d : scheme_tower X) : d.to_sphereLike.is_scalar_tower_map = d.is_scalar_tower_map := rfl

theorem to_sphereLike_obj (d : scheme_tower X) (i : ℕ) : d.to_sphereLike.blowup_sequence_term i = d.obj i := rfl

@[simp]
theorem to_sphereLike_center (d : scheme_tower X) (i : ℕ) : d.to_sphereLike.center i = d.center i := rfl

@[simp]
theorem to_sphereLike_isoZero (d : scheme_tower X) : d.to_sphereLike.isoZero = d.isoZero := rfl

@[simp]
theorem to_sphereLike_map (d : scheme_tower X) (i : ℕ) : d.to_sphereLike.blowup_sequence_step i = d.map i :=
  op_homOfLE_succ_map_eq_map d i

@[simp]
theorem to_sphereLike_proj (d : scheme_tower X) (i : ℕ) : d.to_sphereLike.stratum_inclusion i = proj d i := by
  induction i with
  | zero =>
      have h0 : d.to_sphereLike.val_tendsto_inf (Nat.zero_le 0) = 𝟙 (d.to_sphereLike.blowup_sequence_term 0) :=
        d.to_sphereLike.is_scalar_tower_map.map_id (op 0)
      have h1 : d.to_sphereLike.stratum_inclusion 0 = d.to_sphereLike.val_tendsto_inf (Nat.zero_le 0) ≫ d.to_sphereLike.isoZero.hom :=
        blowup_sequence.cosimplicial_object_zeroth_map_formula d.to_sphereLike 0
      have h2 : d.to_sphereLike.stratum_inclusion 0 = d.to_sphereLike.isoZero.hom := by
        rw [h1, h0, Category.id_comp]
      exact h2
  | succ j ih =>
      have h2 : d.to_sphereLike.val_tendsto_inf (Nat.le_succ j) = d.map j :=
        (blowup_sequence.cosimplicial_object_transition_compat d.to_sphereLike (Nat.le_succ j)).trans (op_homOfLE_succ_map_eq_map d j)
      have h3 : d.to_sphereLike.val_tendsto_inf (Nat.le_succ j) ≫ d.to_sphereLike.stratum_inclusion j
          = d.to_sphereLike.stratum_inclusion (j + 1) :=
        blowup_sequence.stratum_inclusion_compat d.to_sphereLike (Nat.le_succ j)
      have h5 : d.to_sphereLike.val_tendsto_inf (Nat.le_succ j) ≫ d.to_sphereLike.stratum_inclusion j
          = d.map j ≫ proj d j := by
        rw [h2, ih]
        exact rfl
      exact h3.symm.trans h5

def to_diagram (s : blowup_sequence X) : scheme_tower X where
  length := s.length
  obj := s.blowup_sequence_term
  map := s.blowup_sequence_step
  isoZero := s.isoZero
  center := s.center
  blowup_map := fun i hi => s.cosimplicial_object_succ_center_commutative i hi

@[simp]
theorem to_diagram_length (s : blowup_sequence X) : (to_diagram s).length = s.length := rfl

@[simp]
theorem to_diagram_obj (s : blowup_sequence X) (i : ℕ) : (to_diagram s).obj i = s.blowup_sequence_term i := rfl

@[simp]
theorem shift_map_eq_original_map (s : blowup_sequence X) (i : ℕ) : (to_diagram s).map i = s.blowup_sequence_step i := rfl

@[simp]
theorem shift_center_eq_original_center (s : blowup_sequence X) (i : ℕ) : (to_diagram s).center i = s.center i := rfl

@[simp]
theorem shift_iso_zero_eq_original_iso_zero (s : blowup_sequence X) : (to_diagram s).isoZero = s.isoZero := rfl

theorem shift_proj_eq_original_proj (s : blowup_sequence X) (i : ℕ) : proj (to_diagram s) i = s.stratum_inclusion i := by
  induction i with
  | zero =>
    have h1 : s.is_scalar_tower_map.map (homOfLE (le_refl (0 : ℕ))).op = 𝟙 (s.is_scalar_tower_map.obj (Opposite.op 0)) :=
      s.is_scalar_tower_map.map_id (Opposite.op 0)
    have h2 : s.stratum_inclusion 0 = s.isoZero.hom := by
      rw [blowup_sequence.cosimplicial_object_zeroth_map_formula, blowup_sequence.cosimplicial_object_transition_compat, h1, Category.id_comp]
    exact h2.symm
  | succ i ih =>
    show (to_diagram s).map i ≫ proj (to_diagram s) i = s.stratum_inclusion (i + 1)
    rw [ih]
    show s.blowup_sequence_step i ≫ s.stratum_inclusion i = s.stratum_inclusion (i + 1)
    rw [blowup_sequence.cosimplicial_object_succ_transition, blowup_sequence.stratum_inclusion_compat]

end scheme_tower

def trivial_filtration (X : Scheme.{u}) : scheme_tower X where
  length := 0
  obj := fun _ => X
  map := fun _ => 𝟙 X
  isoZero := Iso.refl X
  center := fun _ => ⊤
  blowup_map := fun i hi => absurd hi (Nat.not_lt_zero i)

@[simp]
theorem trivial_filtration_length_zero (X : Scheme.{u}) : (trivial_filtration X).length = 0 := rfl

@[simp]
theorem trivial_filtration_obj_eq_X (X : Scheme.{u}) (i : ℕ) : (trivial_filtration X).obj i = X := rfl

@[simp]
theorem trivial_filtration_map_is_id (X : Scheme.{u}) (i : ℕ) : (trivial_filtration X).map i = 𝟙 X := rfl

@[simp]
theorem trivial_filtration_center_top (X : Scheme.{u}) (i : ℕ) : (trivial_filtration X).center i = ⊤ := rfl

@[simp]
theorem trivial_filtration_iso_zero_refl (X : Scheme.{u}) :
    (trivial_filtration X).isoZero = Iso.refl X := rfl

structure deformation_data_ideal_sheaf_smooth_resolution {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) extends scheme_tower X where
  proj : ∀ i : ℕ, toscheme_tower.obj i ⟶ X
  proj_zero : proj 0 = toscheme_tower.isoZero.hom
  proj_succ : ∀ i : ℕ, proj (i + 1) = toscheme_tower.map i ≫ proj i
  ideal : ∀ i : ℕ, (toscheme_tower.obj i).IdealSheafData
  boundary : ∀ i : ℕ, List (toscheme_tower.obj i).IdealSheafData
  derivation_closed_ideal_is_zero : ideal 0 = I.comap toscheme_tower.isoZero.hom
  boundary_zero : boundary 0 = E.map (fun D => D.comap toscheme_tower.isoZero.hom)
  h_tower_cond : ∀ i, i < toscheme_tower.length →
    ((toscheme_tower.center i).support : Set ↥(toscheme_tower.obj i)) ⊆ ideal_sheaf_vanishing_set (ideal i) m
  boundary_chart_smooth_morphism : ∀ i, i < toscheme_tower.length →
    AlgebraicGeometry.Smooth ((toscheme_tower.center i).subschemeι ≫ proj i ≫ p)
  boundary_chart_satisfies_condition : ∀ i, i < toscheme_tower.length →
    locally_generated_by_chart (proj i ≫ p) (toscheme_tower.center i) (boundary i)
  tower_index_bound : ∀ i, i < toscheme_tower.length →
    ideal_sheaf_data_comap (toscheme_tower.map i) (toscheme_tower.center i) ^ m * ideal (i + 1) =
      (ideal i).comap (toscheme_tower.map i)
  h_tower : ∀ i, i < toscheme_tower.length →
    boundary (i + 1) =
      (boundary i).map (ideal_sheaf_data_ker_of_morphism (toscheme_tower.map i) (toscheme_tower.center i)) ++
        [ideal_sheaf_data_comap (toscheme_tower.map i) (toscheme_tower.center i)]

namespace deformation_data_ideal_sheaf_smooth_resolution

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem proj_eq_2 (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) :
    d.proj i = scheme_tower.proj d.toscheme_tower i := by
  induction i with
  | zero =>
      rw [scheme_tower.proj_zero_2]
      exact d.proj_zero
  | succ i ih =>
      rw [d.proj_succ i, scheme_tower.proj_succ, ih]

theorem deformation_data_proj_eq_underlying_proj (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) :
    d.proj i = d.toscheme_tower.to_sphereLike.stratum_inclusion i :=
  (d.proj_eq_2 i).trans (scheme_tower.to_sphereLike_proj d.toscheme_tower i).symm

private theorem deformation_data_center_support_subset (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ)
    (hi : i < d.toscheme_tower.length) :
    ((d.toscheme_tower.center i).support : Set ↥(d.toscheme_tower.obj i)) ⊆
      ideal_sheaf_vanishing_set (d.ideal i) m :=
  d.h_tower_cond i hi

private theorem deformation_data_smoothness (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ)
    (hi : i < d.toscheme_tower.length) :
    AlgebraicGeometry.Smooth
      ((d.toscheme_tower.center i).subschemeι ≫ d.toscheme_tower.to_sphereLike.stratum_inclusion i ≫ p) := by
  have h := d.boundary_chart_smooth_morphism i hi
  rw [deformation_data_proj_eq_underlying_proj d i] at h
  exact h

private theorem deformation_data_boundary_condition (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ)
    (hi : i < d.toscheme_tower.length) :
    locally_generated_by_chart (d.toscheme_tower.to_sphereLike.stratum_inclusion i ≫ p) (d.toscheme_tower.center i)
      (d.boundary i) := by
  have h := d.boundary_chart_satisfies_condition i hi
  rw [d.deformation_data_proj_eq_underlying_proj i] at h
  exact h

private theorem ideal_sheaf_compatibility (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ)
    (hi : i < d.toscheme_tower.length) :
    ideal_sheaf_data_comap (d.toscheme_tower.to_sphereLike.blowup_sequence_step i)
          (show (d.toscheme_tower.to_sphereLike.blowup_sequence_term i).IdealSheafData from d.toscheme_tower.center i) ^ m *
        (show (d.toscheme_tower.to_sphereLike.blowup_sequence_term (i + 1)).IdealSheafData from d.ideal (i + 1)) =
      (show (d.toscheme_tower.to_sphereLike.blowup_sequence_term i).IdealSheafData from d.ideal i).comap
        (d.toscheme_tower.to_sphereLike.blowup_sequence_step i) := by
  have key := d.tower_index_bound i hi
  have h : d.toscheme_tower.to_sphereLike.blowup_sequence_step i = d.toscheme_tower.map i :=
    scheme_tower.to_sphereLike_map d.toscheme_tower i
  rw [h]
  exact key

private theorem boundary_succ_recurrence_tower_step_data_construction (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ)
    (hi : i < d.toscheme_tower.length) :
    d.boundary (i + 1) =
      (d.boundary i).map
          (ideal_sheaf_data_ker_of_morphism (d.toscheme_tower.to_sphereLike.blowup_sequence_step i) (d.toscheme_tower.center i)) ++
        [ideal_sheaf_data_comap (d.toscheme_tower.to_sphereLike.blowup_sequence_step i) (d.toscheme_tower.center i)] := by
  have key := d.h_tower i hi
  have h : d.toscheme_tower.to_sphereLike.blowup_sequence_step i = d.toscheme_tower.map i :=
    scheme_tower.to_sphereLike_map d.toscheme_tower i
  rw [h]
  exact key

def to_ideal_sheaf_data (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) : tower_with_ideal_data p I m E where
  toblowup_sequence := d.toscheme_tower.to_sphereLike
  ideal := d.ideal
  boundary := d.boundary
  derivation_closed_ideal_is_zero := d.derivation_closed_ideal_is_zero
  boundary_zero := d.boundary_zero
  boundary_chart_smooth_morphism := fun i hi => deformation_data_smoothness d i hi
  boundary_chart_satisfies_condition := fun i hi => deformation_data_boundary_condition d i hi
  h_tower_cond := fun i hi => deformation_data_center_support_subset d i hi
  tower_index_bound := fun i hi => ideal_sheaf_compatibility d i hi
  h_tower := fun i hi => boundary_succ_recurrence_tower_step_data_construction d i hi

@[simp]
theorem lift_preserves_chain (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) :
    d.to_ideal_sheaf_data.toblowup_sequence = d.toscheme_tower.to_sphereLike := rfl

@[simp]
theorem to_ideal_sheaf_data_length_eq (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) :
    d.to_ideal_sheaf_data.toblowup_sequence.length = d.toscheme_tower.length := rfl

theorem to_ideal_sheaf_data_obj_eq (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) :
    d.to_ideal_sheaf_data.toblowup_sequence.blowup_sequence_term i = d.toscheme_tower.obj i := rfl

@[simp]
theorem to_ideal_sheaf_data_ideal_eq (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) :
    d.to_ideal_sheaf_data.ideal i = d.ideal i := rfl

@[simp]
theorem to_ideal_sheaf_data_boundary_eq (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) :
    d.to_ideal_sheaf_data.boundary i = d.boundary i := rfl

@[simp]
theorem to_ideal_sheaf_data_center_eq (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) :
    d.to_ideal_sheaf_data.toblowup_sequence.center i = d.toscheme_tower.center i := rfl

theorem to_ideal_sheaf_data_map_eq (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) :
    d.to_ideal_sheaf_data.toblowup_sequence.blowup_sequence_step i = d.toscheme_tower.map i :=
  scheme_tower.to_sphereLike_map d.toscheme_tower i

theorem to_ideal_sheaf_data_proj_eq (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) :
    d.to_ideal_sheaf_data.toblowup_sequence.stratum_inclusion i = d.proj i :=
  (scheme_tower.to_sphereLike_proj d.toscheme_tower i).trans (d.proj_eq_2 i).symm

@[simp]
theorem to_ideal_sheaf_data_comp_proj_eq (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) :
    d.to_ideal_sheaf_data.composed_projection i = d.proj i ≫ p := by
  rw [tower_with_ideal_data.composed_projection_unfold, to_ideal_sheaf_data_proj_eq]
  rfl

@[simp]
theorem lift_preserves_field (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) :
    d.to_ideal_sheaf_data.terminal_ideal = d.ideal d.toscheme_tower.length := rfl

private theorem proj_zero_is_iso_zero_hom (s : tower_with_ideal_data p I m E) :
    s.toblowup_sequence.stratum_inclusion 0 = (scheme_tower.to_diagram s.toblowup_sequence).isoZero.hom := by
  have h1 : s.toblowup_sequence.is_scalar_tower_map.map (homOfLE (le_refl (0 : ℕ))).op
      = 𝟙 (s.toblowup_sequence.is_scalar_tower_map.obj (Opposite.op 0)) :=
    s.toblowup_sequence.is_scalar_tower_map.map_id (Opposite.op 0)
  show s.toblowup_sequence.stratum_inclusion 0 = s.toblowup_sequence.isoZero.hom
  rw [blowup_sequence.cosimplicial_object_zeroth_map_formula, blowup_sequence.cosimplicial_object_transition_compat, h1, Category.id_comp]

private theorem proj_succ_eq_map_comp_proj_tower_step_data_construction_3 (s : tower_with_ideal_data p I m E) (i : ℕ) :
    s.toblowup_sequence.stratum_inclusion (i + 1) =
      (scheme_tower.to_diagram s.toblowup_sequence).map i ≫ s.toblowup_sequence.stratum_inclusion i := by
  show s.toblowup_sequence.stratum_inclusion (i + 1)
      = s.toblowup_sequence.blowup_sequence_step i ≫ s.toblowup_sequence.stratum_inclusion i
  rw [blowup_sequence.cosimplicial_object_succ_transition, blowup_sequence.stratum_inclusion_compat]

def of_ideal_sheaf_data (s : tower_with_ideal_data p I m E) : deformation_data_ideal_sheaf_smooth_resolution p I m E where
  toscheme_tower := scheme_tower.to_diagram s.toblowup_sequence
  proj := fun i => s.toblowup_sequence.stratum_inclusion i
  proj_zero := proj_zero_is_iso_zero_hom s
  proj_succ := fun i => proj_succ_eq_map_comp_proj_tower_step_data_construction_3 s i
  ideal := s.ideal
  boundary := s.boundary
  derivation_closed_ideal_is_zero := s.derivation_closed_ideal_is_zero
  boundary_zero := s.boundary_zero
  h_tower_cond := fun i hi => s.h_tower_cond i hi
  boundary_chart_smooth_morphism := fun i hi => s.boundary_chart_smooth_morphism i hi
  boundary_chart_satisfies_condition := fun i hi => s.boundary_chart_satisfies_condition i hi
  tower_index_bound := fun i hi => s.tower_index_bound i hi
  h_tower := fun i hi => s.h_tower i hi

@[simp]
theorem tower_of_transform_eq_original (s : tower_with_ideal_data p I m E) :
    (of_ideal_sheaf_data s).toscheme_tower = scheme_tower.to_diagram s.toblowup_sequence := rfl

@[simp]
theorem tower_length_preserved (s : tower_with_ideal_data p I m E) :
    (of_ideal_sheaf_data s).toscheme_tower.length = s.toblowup_sequence.length := rfl

@[simp]
theorem proj_preserved (s : tower_with_ideal_data p I m E) (i : ℕ) :
    (of_ideal_sheaf_data s).proj i = s.toblowup_sequence.stratum_inclusion i := rfl

@[simp]
theorem map_preserved_tower_step_data_construction (s : tower_with_ideal_data p I m E) (i : ℕ) :
    (of_ideal_sheaf_data s).toscheme_tower.map i = s.toblowup_sequence.blowup_sequence_step i := rfl

@[simp]
theorem ideal_preserved (s : tower_with_ideal_data p I m E) (i : ℕ) :
    (of_ideal_sheaf_data s).ideal i = s.ideal i := rfl

@[simp]
theorem boundary_preserved (s : tower_with_ideal_data p I m E) (i : ℕ) :
    (of_ideal_sheaf_data s).boundary i = s.boundary i := rfl

@[simp]
theorem center_preserved (s : tower_with_ideal_data p I m E) (i : ℕ) :
    (of_ideal_sheaf_data s).toscheme_tower.center i = s.toblowup_sequence.center i := rfl

end deformation_data_ideal_sheaf_smooth_resolution

def trivial_tower_data {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : deformation_data_ideal_sheaf_smooth_resolution p I m E where
  toscheme_tower := trivial_filtration X
  proj := fun _ => 𝟙 X
  proj_zero := rfl
  proj_succ := fun _ => (Category.id_comp _).symm
  ideal := fun _ => I
  boundary := fun _ => E
  derivation_closed_ideal_is_zero := (Scheme.IdealSheafData.comap_id I).symm
  boundary_zero := by simp [Scheme.IdealSheafData.comap_id]
  h_tower_cond := fun i hi => absurd hi (Nat.not_lt_zero i)
  boundary_chart_smooth_morphism := fun i hi => absurd hi (Nat.not_lt_zero i)
  boundary_chart_satisfies_condition := fun i hi => absurd hi (Nat.not_lt_zero i)
  tower_index_bound := fun i hi => absurd hi (Nat.not_lt_zero i)
  h_tower := fun i hi => absurd hi (Nat.not_lt_zero i)

@[simp]
theorem trivial_tower_eq_empty_tower {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (trivial_tower_data p I m E).toscheme_tower = trivial_filtration X := rfl

@[simp]
theorem trivial_tower_length_zero_ideal_sheaf_smooth_resolution_2 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (trivial_tower_data p I m E).toscheme_tower.length = 0 := rfl

@[simp]
theorem trivial_tower_obj_is_X {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (trivial_tower_data p I m E).toscheme_tower.obj i = X := rfl

@[simp]
theorem trivial_tower_center_top {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (trivial_tower_data p I m E).toscheme_tower.center i = ⊤ := rfl

@[simp]
theorem trivial_tower_proj_identity {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (trivial_tower_data p I m E).proj i = 𝟙 X := rfl

@[simp]
theorem trivial_tower_ideal_eq_I {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (trivial_tower_data p I m E).ideal i = I := rfl

@[simp]
theorem trivial_tower_boundary_eq_E {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (trivial_tower_data p I m E).boundary i = E := rfl

@[simp]
theorem trivial_tower_complement_length_zero {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (trivial_tower_data p I m E).to_ideal_sheaf_data.toblowup_sequence.length = 0 := rfl

end ideal_sheaf_smooth_resolution
