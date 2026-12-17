import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.cosimplicial_transitions
import Background.koszul_transition_maps
import Background.ideal_sheaf_pullback
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace scheme_tower

variable {X : Scheme.{u}}

def val_tendsto_inf (d : scheme_tower X) {i i' : ℕ} (h : i ≤ i') : d.obj i' ⟶ d.obj i :=
  d.to_sphereLike.val_tendsto_inf h

theorem diagram_morphism_eq_underlying (d : scheme_tower X) {i i' : ℕ} (h : i ≤ i') :
    d.to_sphereLike.val_tendsto_inf h = d.val_tendsto_inf h := rfl

theorem diagram_morphism_comp (d : scheme_tower X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    d.val_tendsto_inf hjl ≫ d.val_tendsto_inf hij = d.val_tendsto_inf (hij.trans hjl) :=
  d.to_sphereLike.cosimplicial_object_transition_compose hij hjl

theorem diagram_morphism_refl_id (d : scheme_tower X) (i : ℕ) : d.val_tendsto_inf (le_refl i) = 𝟙 (d.obj i) := by
  exact d.to_sphereLike.iso_zero_at_zero_is_identity (le_refl i)

theorem diagram_morphism_succ_eq_map (d : scheme_tower X) (i : ℕ) : d.val_tendsto_inf (Nat.le_succ i) = d.map i := by
  have h1 : d.to_sphereLike.blowup_sequence_step i = d.map i := d.to_sphereLike_map i
  have h2 : d.to_sphereLike.blowup_sequence_step i = d.to_sphereLike.val_tendsto_inf (Nat.le_succ i) :=
    d.to_sphereLike.cosimplicial_object_succ_transition i
  exact h2.symm.trans h1

@[reassoc]
theorem diagram_morphism_zero_iso_proj (d : scheme_tower X) (n : ℕ) :
    d.val_tendsto_inf (Nat.zero_le n) ≫ d.isoZero.hom = d.proj n := by
  have h := d.to_sphereLike.cosimplicial_object_zeroth_map_formula n
  rw [scheme_tower.to_sphereLike_proj, scheme_tower.diagram_morphism_eq_underlying, scheme_tower.to_sphereLike_isoZero] at h
  exact h.symm

private theorem splice_obj_at_length_tower_diagram_isomorphism_2 (s : scheme_tower X) (t : scheme_tower (s.obj s.length)) :
    (s.build_combined_tower t).obj (s.length + 0) = s.obj s.length := by
  have h : s.length + 0 ≤ s.length := le_of_eq (Nat.add_zero _)
  exact (concat_obj_leq_length s t h).trans (congrArg s.obj (Nat.add_zero _))

private theorem splice_obj_beyond_length_tower_diagram_isomorphism_2 (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (i : ℕ) : (s.build_combined_tower t).obj (s.length + (i + 1)) = t.obj (i + 1) := by
  have h : s.length < s.length + (i + 1) := by omega
  have h2 : s.length + (i + 1) - s.length = i + 1 := by omega
  rw [concat_obj_gt_length s t h, h2]

def splice_iso_tower_diagram_isomorphism_2 (s : scheme_tower X) (t : scheme_tower (s.obj s.length)) :
    ∀ i : ℕ, (s.build_combined_tower t).obj (s.length + i) ≅ t.obj i
  | 0 => eqToIso (splice_obj_at_length_tower_diagram_isomorphism_2 s t) ≪≫ t.isoZero.symm
  | (i + 1) => eqToIso (splice_obj_beyond_length_tower_diagram_isomorphism_2 s t i)

private theorem splice_map_zero_compat {Y : Scheme.{u}} (d : scheme_tower Y) {U V : Scheme.{u}}
    (h1 : U = d.obj 1) (h2 : Y = V) (h3 : V = Y) (h4 : U = d.obj 1) :
    (eqToHom h1 ≫ d.map 0 ≫ d.isoZero.hom ≫ eqToHom h2) ≫ eqToHom h3 ≫ d.isoZero.inv =
      eqToHom h4 ≫ d.map 0 := by
  subst h2
  simp

private theorem splice_map_compat_eq {Y : Scheme.{u}} (d : scheme_tower Y) {a b : ℕ} (hab : a = b)
    {U V : Scheme.{u}} (hU : U = d.obj (a + 1)) (hV : V = d.obj a)
    (e1 : V = d.obj b) (e2 : U = d.obj (b + 1)) :
    (eqToHom hU ≫ d.map a ≫ eqToHom hV.symm) ≫ eqToHom e1 = eqToHom e2 ≫ d.map b := by
  subst hab
  subst hU
  subst hV
  simp

private theorem splice_map_naturality_zero (s : scheme_tower X) (t : scheme_tower (s.obj s.length)) :
    (s.build_combined_tower t).map s.length ≫ (splice_iso_tower_diagram_isomorphism_2 s t 0).hom =
      (splice_iso_tower_diagram_isomorphism_2 s t 1).hom ≫ t.map 0 := by
  rw [concat_map_at_length s t]
  exact splice_map_zero_compat t (concat_obj_boundary s t)
    (concat_obj_leq_length s t (le_refl s.length)).symm (splice_obj_at_length_tower_diagram_isomorphism_2 s t)
    (splice_obj_beyond_length_tower_diagram_isomorphism_2 s t 0)

private theorem splice_map_naturality_succ (s : scheme_tower X) (t : scheme_tower (s.obj s.length)) (k : ℕ) :
    (s.build_combined_tower t).map (s.length + (k + 1)) ≫ (splice_iso_tower_diagram_isomorphism_2 s t (k + 1)).hom =
      (splice_iso_tower_diagram_isomorphism_2 s t (k + 1 + 1)).hom ≫ t.map (k + 1) := by
  have hgt : s.length < s.length + (k + 1) := by omega
  have hab : s.length + (k + 1) - s.length = k + 1 := by omega
  rw [concat_map_gt_length s t hgt]
  exact splice_map_compat_eq t hab (concat_obj_succ_gt_length s t hgt) (concat_obj_gt_length s t hgt)
    (splice_obj_beyond_length_tower_diagram_isomorphism_2 s t k) (splice_obj_beyond_length_tower_diagram_isomorphism_2 s t (k + 1))

@[reassoc]
theorem splice_map_naturality (s : scheme_tower X) (t : scheme_tower (s.obj s.length)) (i : ℕ) :
    (s.build_combined_tower t).map (s.length + i) ≫ (splice_iso_tower_diagram_isomorphism_2 s t i).hom =
      (splice_iso_tower_diagram_isomorphism_2 s t (i + 1)).hom ≫ t.map i := by
  cases i with
  | zero => exact splice_map_naturality_zero s t
  | succ k => exact splice_map_naturality_succ s t k

@[reassoc]
theorem splice_morphism_naturality (s : scheme_tower X) (t : scheme_tower (s.obj s.length)) {i i' : ℕ}
    (h : i ≤ i') :
    (s.build_combined_tower t).val_tendsto_inf (Nat.add_le_add_left h s.length) ≫ (splice_iso_tower_diagram_isomorphism_2 s t i).hom =
      (splice_iso_tower_diagram_isomorphism_2 s t i').hom ≫ t.val_tendsto_inf h := by
  induction i', h using Nat.le_induction with
  | base =>
      rw [diagram_morphism_refl_id, diagram_morphism_refl_id, Category.id_comp, Category.comp_id]
  | succ n hn ih =>
      have e1 : (s.build_combined_tower t).val_tendsto_inf (Nat.le_succ (s.length + n)) ≫
            (s.build_combined_tower t).val_tendsto_inf (Nat.add_le_add_left hn s.length) =
          (s.build_combined_tower t).val_tendsto_inf (Nat.add_le_add_left (Nat.le_succ_of_le hn) s.length) :=
        (s.build_combined_tower t).diagram_morphism_comp (Nat.add_le_add_left hn s.length) (Nat.le_succ (s.length + n))
      have e2 : (s.build_combined_tower t).val_tendsto_inf (Nat.le_succ (s.length + n)) =
          (s.build_combined_tower t).map (s.length + n) :=
        (s.build_combined_tower t).diagram_morphism_succ_eq_map (s.length + n)
      have eval_rename_sum_inr_eq_aeval_map : t.val_tendsto_inf (Nat.le_succ n) ≫ t.val_tendsto_inf hn = t.val_tendsto_inf (Nat.le_succ_of_le hn) :=
        t.diagram_morphism_comp hn (Nat.le_succ n)
      have bounded_rational_projection_with_lifting_main_implication_chains : t.val_tendsto_inf (Nat.le_succ n) = t.map n := t.diagram_morphism_succ_eq_map n
      calc (s.build_combined_tower t).val_tendsto_inf (Nat.add_le_add_left (Nat.le_succ_of_le hn) s.length) ≫
            (splice_iso_tower_diagram_isomorphism_2 s t i).hom
          = ((s.build_combined_tower t).map (s.length + n) ≫
              (s.build_combined_tower t).val_tendsto_inf (Nat.add_le_add_left hn s.length)) ≫
              (splice_iso_tower_diagram_isomorphism_2 s t i).hom := by
            rw [← e2, e1]
        _ = (s.build_combined_tower t).map (s.length + n) ≫
              ((s.build_combined_tower t).val_tendsto_inf (Nat.add_le_add_left hn s.length) ≫ (splice_iso_tower_diagram_isomorphism_2 s t i).hom) :=
            Category.assoc _ _ _
        _ = (s.build_combined_tower t).map (s.length + n) ≫ ((splice_iso_tower_diagram_isomorphism_2 s t n).hom ≫ t.val_tendsto_inf hn) := by
            rw [ih]
        _ = ((s.build_combined_tower t).map (s.length + n) ≫ (splice_iso_tower_diagram_isomorphism_2 s t n).hom) ≫ t.val_tendsto_inf hn :=
            (Category.assoc _ _ _).symm
        _ = ((splice_iso_tower_diagram_isomorphism_2 s t (n + 1)).hom ≫ t.map n) ≫ t.val_tendsto_inf hn := by
            rw [splice_map_naturality]
        _ = (splice_iso_tower_diagram_isomorphism_2 s t (n + 1)).hom ≫ (t.map n ≫ t.val_tendsto_inf hn) := Category.assoc _ _ _
        _ = (splice_iso_tower_diagram_isomorphism_2 s t (n + 1)).hom ≫ t.val_tendsto_inf (Nat.le_succ_of_le hn) := by
            rw [← bounded_rational_projection_with_lifting_main_implication_chains, eval_rename_sum_inr_eq_aeval_map]

end scheme_tower

structure covering_data_ideal_sheaf_smooth_resolution {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : blowup_sequence X')
    (s : blowup_sequence X) where
  idx : ℕ → ℕ
  map : ∀ j : ℕ, j ≤ s'.length → (s'.blowup_sequence_term j ⟶ s.blowup_sequence_term (idx j))
  idx_length_eq : idx s'.length = s.length
  idx_lt : ∀ j : ℕ, j < s'.length → idx j < s.length
  idx_strictly_increasing : ∀ j : ℕ, j < s'.length → idx j < idx (j + 1)
  isPullback : ∀ (j : ℕ) (hj : j ≤ s'.length),
    IsPullback (map j hj) (s'.stratum_inclusion j) (s.stratum_inclusion (idx j)) φ
  step : ∀ (j : ℕ) (hj : j < s'.length),
    s'.blowup_sequence_step j ≫ map j (le_of_lt hj) =
      map (j + 1) hj ≫ s.val_tendsto_inf (le_of_lt (idx_strictly_increasing j hj))
  h_comap_eq_center : ∀ (j : ℕ) (hj : j < s'.length),
    s'.center j = (s.center (idx j)).comap (map j (le_of_lt hj))
  boundary_centers_not_top : ∀ j : ℕ, j < s'.length → s'.center j ≠ ⊤
  omitted : ∀ (i : ℕ), i < s.length → (∀ j : ℕ, j < s'.length → idx j ≠ i) →
    ∀ z : ↥(s.blowup_sequence_term i), z ∈ (s.center i).support → ∀ x' : ↥X',
      φ.base x' ≠ (s.stratum_inclusion i).base z

namespace covering_data_ideal_sheaf_smooth_resolution

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

def top_stratum_inclusion {s' : blowup_sequence X'} {s : blowup_sequence X} (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) :
    s'.blowup_sequence_term s'.length ⟶ s.blowup_sequence_term s.length :=
  c.map s'.length le_rfl ≫ eqToHom (congrArg s.blowup_sequence_term c.idx_length_eq)

private theorem pullback_eqToHom_index {A B Y : Scheme.{u}} {ψ : B ⟶ A} {t : blowup_sequence A}
    {n m : ℕ} (hn : n = m) (f : Y ⟶ t.blowup_sequence_term n) (g : Y ⟶ B)
    (h : IsPullback f g (t.stratum_inclusion n) ψ) :
    IsPullback (f ≫ eqToHom (congrArg t.blowup_sequence_term hn)) g (t.stratum_inclusion m) ψ := by
  subst hn
  rw [eqToHom_refl, Category.comp_id]
  exact h

theorem covering_data_terminal_pullback {s' : blowup_sequence X'} {s : blowup_sequence X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) :
    IsPullback c.top_stratum_inclusion (s'.stratum_inclusion s'.length) (s.stratum_inclusion s.length) φ := by
  show IsPullback (c.map s'.length le_rfl ≫ eqToHom (congrArg s.blowup_sequence_term c.idx_length_eq))
      (s'.stratum_inclusion s'.length) (s.stratum_inclusion s.length) φ
  exact pullback_eqToHom_index c.idx_length_eq _ _ (c.isPullback s'.length le_rfl)

private theorem covering_data_idx_strictly_monotone {s' : blowup_sequence X'} {s : blowup_sequence X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) :
    ∀ i j : ℕ, j ≤ s'.length → i < j → c.idx i < c.idx j := by
  intro i j
  induction j with
  | zero => intro _ h; exact absurd h (Nat.not_lt_zero i)
  | succ n ih =>
      intro hn hij
      have hn' : n < s'.length := Nat.lt_of_succ_le hn
      have reduce_polynomial_identity_to_S : c.idx n < c.idx (n + 1) := c.idx_strictly_increasing n hn'
      by_cases p_j_eq_two_false : i < n
      · exact lt_trans (ih (le_of_lt hn') p_j_eq_two_false) reduce_polynomial_identity_to_S
      · have h_level_bound_3 : i = n := by omega
        subst h_level_bound_3
        exact reduce_polynomial_identity_to_S

private theorem pullback_fst_snd_base_eq {Y Z W : Scheme.{u}} (f : Y ⟶ W) (g : Z ⟶ W)
    (x : ↥(pullback f g)) :
    f.base ((pullback.fst f g).base x) = g.base ((pullback.snd f g).base x) := by
  have h : (pullback.fst f g ≫ f).base x = (pullback.snd f g ≫ g).base x := by
    rw [pullback.condition]
  simpa using h

private theorem nontrivial_ideal_has_support_point {Y : Scheme.{u}} (J : Y.IdealSheafData) (h : J ≠ ⊤) :
    ∃ x : ↥Y, x ∈ J.support := by
  by_contra hc
  push Not at hc
  have hb : J.support = ⊥ := by
    ext y
    simpa using hc y
  exact h ((AlgebraicGeometry.Scheme.IdealSheafData.support_eq_bot_iff J).mp hb)

private def covering_data_pullback_iso {s' : blowup_sequence X'} {s : blowup_sequence X} (c : covering_data_ideal_sheaf_smooth_resolution φ s' s)
    (i : ℕ) (hi : i ≤ s'.length) : s'.blowup_sequence_term i ≅ pullback φ (s.stratum_inclusion (c.idx i)) :=
  ((c.isPullback i hi).flip).isoPullback

private theorem covering_data_pullback_iso_fst {s' : blowup_sequence X'} {s : blowup_sequence X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) (i : ℕ) (hi : i ≤ s'.length) :
    (covering_data_pullback_iso c i hi).hom ≫ pullback.fst φ (s.stratum_inclusion (c.idx i)) = s'.stratum_inclusion i :=
  IsPullback.isoPullback_hom_fst _

private theorem covering_data_pullback_iso_snd {s' : blowup_sequence X'} {s : blowup_sequence X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) (i : ℕ) (hi : i ≤ s'.length) :
    (covering_data_pullback_iso c i hi).hom ≫ pullback.snd φ (s.stratum_inclusion (c.idx i)) = c.map i hi :=
  IsPullback.isoPullback_hom_snd _

theorem covering_data_implies_relation {s' : blowup_sequence X'} {s : blowup_sequence X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) : stratification_lift φ s' s := by
  refine ⟨c.idx, fun i hi => covering_data_pullback_iso c i hi, c.idx_lt, covering_data_idx_strictly_monotone c, c.idx_length_eq,
    ?_, ?_, ?_, ?_⟩
  · intro i hi
    constructor
    · rintro ⟨x, hx⟩
      by_contra hcon
      push Not at hcon
      exact c.omitted i hi hcon _ (Scheme.IdealSheafData.comap_support_iff.mp hx) _
        (pullback_fst_snd_base_eq φ (s.stratum_inclusion i) x)
    · rintro ⟨j, hj, rfl⟩
      refine nontrivial_ideal_has_support_point _ ?_
      intro htop
      refine c.boundary_centers_not_top j hj ?_
      rw [c.h_comap_eq_center j hj, ← covering_data_pullback_iso_snd c j (le_of_lt hj),
        Scheme.IdealSheafData.comap_comp, htop,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_top]
  · intro i hi
    exact covering_data_pullback_iso_fst c i hi
  · intro i hi hr
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, covering_data_pullback_iso_fst, Category.assoc, blowup_sequence.pullback_fst_naturality,
        covering_data_pullback_iso_fst, blowup_sequence.cosimplicial_object_succ_transition, blowup_sequence.stratum_inclusion_compat]
    · rw [Category.assoc, covering_data_pullback_iso_snd, Category.assoc, blowup_sequence.pullback_snd_naturality,
        ← Category.assoc, covering_data_pullback_iso_snd]
      exact c.step i hi
  · intro i hi
    rw [covering_data_pullback_iso_snd]
    exact c.h_comap_eq_center i hi

theorem divisor_covering_idx_lt_length {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (j : ℕ) (hj : j < d'.length) :
    c.idx j < d.length := by
  have h : j < d'.to_sphereLike.length := by
    rw [scheme_tower.to_sphereLike_length]
    exact hj
  have h2 := c.idx_lt j h
  rwa [scheme_tower.to_sphereLike_length] at h2

theorem divisor_covering_idx_strictly_monotone {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (j : ℕ) (hj : j < d'.length) :
    c.idx j < c.idx (j + 1) :=
  c.idx_strictly_increasing j (by rw [scheme_tower.to_sphereLike_length]; exact hj)

theorem divisor_covering_idx_terminal {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) : c.idx d'.length = d.length := by
  simpa only [scheme_tower.to_sphereLike_length] using c.idx_length_eq

@[reassoc]
theorem divisor_covering_step_compat {d' : scheme_tower X'} {d : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ d'.to_sphereLike d.to_sphereLike) (j : ℕ) (hj : j < d'.length) :
    d'.map j ≫ c.map j (le_of_lt hj) =
      c.map (j + 1) hj ≫ d.val_tendsto_inf (le_of_lt (c.divisor_covering_idx_strictly_monotone j hj)) := by
  have hj' : j < d'.to_sphereLike.length := by
    rw [scheme_tower.to_sphereLike_length]
    exact hj
  have h := c.step j hj'
  rw [scheme_tower.to_sphereLike_map] at h
  exact h

section section_name_20

def concat_index_map (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (j : ℕ) : ℕ :=
  if j < s'.length then c.idx j else s.length + e.idx (j - s'.length)

theorem index_shift_first_segment (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (j : ℕ) (h : j < s'.length) :
    concat_index_map s t s' t' c e j = c.idx j := if_pos h

theorem index_shift_second_segment (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (j : ℕ) (h : s'.length ≤ j) :
    concat_index_map s t s' t' c e j = s.length + e.idx (j - s'.length) := if_neg (not_lt.2 h)

private theorem obj_index_compat_first (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (j : ℕ) (h : j < s'.length) :
    s.obj (c.idx j) = (s.build_combined_tower t).obj (concat_index_map s t s' t' c e j) := by
  rw [index_shift_first_segment s t s' t' c e j h]
  exact (scheme_tower.concat_obj_leq_length s t (le_of_lt (c.divisor_covering_idx_lt_length j h))).symm

private theorem obj_trivial_identity (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (j : ℕ) (h : s'.length ≤ j) :
    (s'.build_combined_tower t').obj j = (s'.build_combined_tower t').obj (s'.length + (j - s'.length)) := by
  have h2 : s'.length + (j - s'.length) = j := by omega
  rw [h2]

private theorem obj_index_compat_second (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (j : ℕ) (h : s'.length ≤ j) :
    (s.build_combined_tower t).obj (s.length + e.idx (j - s'.length)) =
      (s.build_combined_tower t).obj (concat_index_map s t s' t' c e j) := by
  rw [index_shift_second_segment s t s' t' c e j h]

private theorem sub_length_bounded_by_t_length (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (j : ℕ) (hj : j ≤ s'.length + t'.length) : j - s'.length ≤ t'.length := by
  omega

def morphism_first_segment (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (j : ℕ) (h : j < s'.length) :
    (s'.build_combined_tower t').obj j ⟶ (s.build_combined_tower t).obj (concat_index_map s t s' t' c e j) :=
  eqToHom (scheme_tower.concat_obj_leq_length s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
    eqToHom (obj_index_compat_first s t s' t' c e j h)

def morphism_second_segment (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (i : ℕ) (hi : i ≤ t'.length) :
    (s'.build_combined_tower t').obj (s'.length + i) ⟶ (s.build_combined_tower t).obj (s.length + e.idx i) :=
  (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s' t' i).hom ≫ e.map i hi ≫ (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t (e.idx i)).inv

def concat_map_morphism (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) :
    (s'.build_combined_tower t').obj j ⟶ (s.build_combined_tower t).obj (concat_index_map s t s' t' c e j) :=
  if h : j < s'.length then morphism_first_segment s t s' t' c e j h
  else
    eqToHom (obj_trivial_identity s' t' j (not_lt.1 h)) ≫
      morphism_second_segment s t s' t' c e (j - s'.length) (sub_length_bounded_by_t_length s' t' j hj) ≫
      eqToHom (obj_index_compat_second s t s' t' c e j (not_lt.1 h))

private theorem index_shift_total_length (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) :
    concat_index_map s t s' t' c e (s'.length + t'.length) = s.length + t.length := by
  rw [index_shift_second_segment s t s' t' c e (s'.length + t'.length) (Nat.le_add_right _ _)]
  have h : s'.length + t'.length - s'.length = t'.length := by omega
  rw [h, e.divisor_covering_idx_terminal]

private theorem index_shift_bounded (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    concat_index_map s t s' t' c e j < s.length + t.length := by
  by_cases h : j < s'.length
  · rw [index_shift_first_segment s t s' t' c e j h]
    have hc := c.divisor_covering_idx_lt_length j h
    omega
  · have independent_on_Z : s'.length ≤ j := not_lt.1 h
    rw [index_shift_second_segment s t s' t' c e j independent_on_Z]
    have hlt : j - s'.length < t'.length := by omega
    have he := e.divisor_covering_idx_lt_length (j - s'.length) hlt
    omega

private theorem index_shift_strictly_monotone (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    concat_index_map s t s' t' c e j < concat_index_map s t s' t' c e (j + 1) := by
  by_cases h : j < s'.length
  · rw [index_shift_first_segment s t s' t' c e j h]
    by_cases h2 : j + 1 < s'.length
    · rw [index_shift_first_segment s t s' t' c e (j + 1) h2]
      exact c.divisor_covering_idx_strictly_monotone j h
    · rw [index_shift_second_segment s t s' t' c e (j + 1) (by omega)]
      have hlt : c.idx j < s.length := c.divisor_covering_idx_lt_length j h
      omega
  · have independent_on_Z : s'.length ≤ j := by omega
    rw [index_shift_second_segment s t s' t' c             e j independent_on_Z,
      index_shift_second_segment s t s' t' c e             (j + 1) (by omega)]
    have hsub : j + 1 - s'.length =     (j - s'.length) + 1 := by omega
    rw [hsub]
    have hlt : j - s'.length < t'.length := by omega
    have reduce_polynomial_identity_to_S : e.idx (j - s'.length) < e.idx ((j - s'.length) + 1) :=
      e.divisor_covering_idx_strictly_monotone (j - s'.length)         hlt
    omega

private theorem is_pullback_precompose_iso {A A' B Y Z : Scheme.{u}} (u : A' ≅ A)
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z} (h : IsPullback f g k ψ) :
    IsPullback (u.hom ≫ f) (u.hom ≫ g) k ψ := by
  have h1 : IsPullback u.hom (u.hom ≫ g) g (𝟙 Y) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h2 := h1.paste_horiz h
  simpa using h2

private theorem is_pullback_postcompose_iso {A B B' Y Z : Scheme.{u}} (v : B ≅ B')
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z} (h : IsPullback f g k ψ) :
    IsPullback (f ≫ v.hom) g (v.inv ≫ k) ψ := by
  have h1 : IsPullback v.hom k (v.inv ≫ k) (𝟙 Z) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h2 := h.paste_horiz h1
  simpa using h2

private theorem pullback_iso_transfer {A A' B B' Y Z : Scheme.{u}} (u : A' ≅ A) (v : B ≅ B')
    {f : A ⟶ B} {g : A ⟶ Y} {k : B ⟶ Z} {ψ : Y ⟶ Z}
    {F : A' ⟶ B'} {G : A' ⟶ Y} {K : B' ⟶ Z} (h : IsPullback f g k ψ)
    (hF : F = u.hom ≫ f ≫ v.hom) (hG : G = u.hom ≫ g) (hK : K = v.inv ≫ k) :
    IsPullback F G K ψ := by
  subst hF
  subst hG
  subst hK
  exact is_pullback_precompose_iso u (is_pullback_postcompose_iso v h)

private theorem assoc_five_morphisms_cech_nerve_flat_lift_2 {A B C D E F : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C)
    (f : C ⟶ D) (g : D ⟶ E) (w : E ⟶ F) :
    p ≫ (q ≫ f ≫ g) ≫ w = (p ≫ q) ≫ f ≫ g ≫ w := by
  simp

private theorem proj_zero_of_concat {Y : Scheme.{u}} (a : scheme_tower Y)
    (b : scheme_tower (a.obj a.length)) :
    (a.build_combined_tower b).proj (a.length + 0) =
      (scheme_tower.splice_iso_tower_diagram_isomorphism_2 a b 0).hom ≫ b.proj 0 ≫ a.proj a.length := by
  have h1 := scheme_tower.proj_of_append_le_length a b (le_refl a.length)
  have h2 : (scheme_tower.splice_iso_tower_diagram_isomorphism_2 a b 0).hom =
      eqToHom (scheme_tower.splice_obj_at_length_tower_diagram_isomorphism_2 a b) ≫ b.isoZero.inv := rfl
  show (a.build_combined_tower b).proj a.length =
      (scheme_tower.splice_iso_tower_diagram_isomorphism_2 a b 0).hom ≫ b.proj 0 ≫ a.proj a.length
  rw [h1, h2, b.proj_zero_2]
  simp

private theorem proj_succ_of_concat {Y : Scheme.{u}} (a : scheme_tower Y)
    (b : scheme_tower (a.obj a.length)) (n : ℕ) :
    (a.build_combined_tower b).proj (a.length + (n + 1)) =
      (scheme_tower.splice_iso_tower_diagram_isomorphism_2 a b (n + 1)).hom ≫ b.proj (n + 1) ≫ a.proj a.length := by
  have hgt : a.length < a.length + (n + 1) := by omega
  have hsub : a.length + (n + 1) - a.length = n + 1 := by omega
  have h1 := scheme_tower.proj_of_append_gt_length a b hgt
  have h2 := scheme_tower.proj_eq_to_hom_of_eq b hsub
  have h3 : (scheme_tower.splice_iso_tower_diagram_isomorphism_2 a b (n + 1)).hom =
      eqToHom (scheme_tower.splice_obj_beyond_length_tower_diagram_isomorphism_2 a b n) := rfl
  rw [h1, h2, h3]
  simp

private theorem proj_of_concat {Y : Scheme.{u}} (a : scheme_tower Y)
    (b : scheme_tower (a.obj a.length)) (i : ℕ) :
    (a.build_combined_tower b).proj (a.length + i) =
      (scheme_tower.splice_iso_tower_diagram_isomorphism_2 a b i).hom ≫ b.proj i ≫ a.proj a.length := by
  cases i with
  | zero => exact proj_zero_of_concat a b
  | succ n => exact proj_succ_of_concat a b n

private theorem face_within_a_of_concat {Y : Scheme.{u}} (a : scheme_tower Y)
    (b : scheme_tower (a.obj a.length)) {n i : ℕ} (hni : n = i) (hi : i ≤ a.length)
    (hobj : a.obj i = (a.build_combined_tower b).obj n) :
    (a.build_combined_tower b).to_sphereLike.stratum_inclusion n = eqToHom hobj.symm ≫ a.to_sphereLike.stratum_inclusion i := by
  subst hni
  have h1 := scheme_tower.proj_of_append_le_length a b hi
  simp only [scheme_tower.to_sphereLike_proj, h1]
  rfl

private theorem face_beyond_a_of_concat {Y : Scheme.{u}} (a : scheme_tower Y)
    (b : scheme_tower (a.obj a.length)) {n i : ℕ} (hni : n = a.length + i)
    (hobj : (a.build_combined_tower b).obj n = (a.build_combined_tower b).obj (a.length + i)) :
    (a.build_combined_tower b).to_sphereLike.stratum_inclusion n =
      (eqToHom hobj ≫ (scheme_tower.splice_iso_tower_diagram_isomorphism_2 a b i).hom) ≫
        b.to_sphereLike.stratum_inclusion i ≫ a.to_sphereLike.stratum_inclusion a.length := by
  subst hni
  simp only [scheme_tower.to_sphereLike_proj, proj_of_concat a b i, eqToHom_refl, Category.id_comp]
  rfl

private theorem is_pullback_of_concat_morphism (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) :
    IsPullback (concat_map_morphism s t s' t' c e j hj) ((s'.build_combined_tower t').to_sphereLike.stratum_inclusion j)
      ((s.build_combined_tower t).to_sphereLike.stratum_inclusion (concat_index_map s t s' t' c e j)) φ := by
  by_cases h : j < s'.length
  · have height_invariance_under_field_embedding : concat_map_morphism s t s' t' c e j hj = morphism_first_segment s t s' t' c e j h := dif_pos h
    have hidx : concat_index_map s t s' t' c e j = c.idx j := index_shift_first_segment s t s' t' c e j h
    have hobj : s.obj (c.idx j) = (s.build_combined_tower t).obj (concat_index_map s t s' t' c e j) :=
      obj_index_compat_first s t s' t' c e j h
    refine pullback_iso_transfer (eqToIso (scheme_tower.concat_obj_leq_length s' t' (le_of_lt h)))
      (eqToIso hobj) (c.isPullback j (le_of_lt h)) ?_ ?_ ?_
    · exact height_invariance_under_field_embedding
    · exact face_within_a_of_concat s' t' (show j = j from rfl) (le_of_lt h)
        (scheme_tower.concat_obj_leq_length s' t' (le_of_lt h)).symm
    · exact face_within_a_of_concat s t hidx (le_of_lt (c.divisor_covering_idx_lt_length j h)) hobj
  · have independent_on_Z : s'.length ≤ j := not_lt.1 h
    have hji : j = s'.length + (j - s'.length) := by omega
    have hidx : concat_index_map s t s' t' c e j = s.length + e.idx (j - s'.length) :=
      index_shift_second_segment s t s' t' c e j independent_on_Z
    have height_invariance_under_field_embedding : concat_map_morphism s t s' t' c e j hj =
        eqToHom (obj_trivial_identity s' t' j independent_on_Z) ≫
          morphism_second_segment s t s' t' c e (j - s'.length) (sub_length_bounded_by_t_length s' t' j hj) ≫
          eqToHom (obj_index_compat_second s t s' t' c e j independent_on_Z) := dif_neg h
    refine pullback_iso_transfer
      (eqToIso (obj_trivial_identity s' t' j independent_on_Z) ≪≫
        scheme_tower.splice_iso_tower_diagram_isomorphism_2 s' t' (j - s'.length))
      ((scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t (e.idx (j - s'.length))).symm ≪≫
        eqToIso (obj_index_compat_second s t s' t' c e j independent_on_Z))
      ((e.isPullback (j - s'.length) (sub_length_bounded_by_t_length s' t' j hj)).paste_vert
        c.covering_data_terminal_pullback) ?_ ?_ ?_
    · rw [height_invariance_under_field_embedding]
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
      exact assoc_five_morphisms_cech_nerve_flat_lift_2 _ _ _ _ _
    · exact face_beyond_a_of_concat s' t' hji (obj_trivial_identity s' t' j independent_on_Z)
    · exact face_beyond_a_of_concat s t hidx (obj_index_compat_second s t s' t' c e j independent_on_Z).symm

private theorem assoc_five_morphisms_cech_nerve_flat_lift_3 {A B C D E F : Scheme.{u}}
    (f1 : A ⟶ B) (f2 : B ⟶ C) (parametric_hypotheses_imply_cardinality_bound : C ⟶ D) (pair_four_eq_and : D ⟶ E) (pair_five_eq_ex : E ⟶ F) :
    f1 ≫ f2 ≫ parametric_hypotheses_imply_cardinality_bound ≫ pair_four_eq_and ≫ pair_five_eq_ex = f1 ≫ (f2 ≫ parametric_hypotheses_imply_cardinality_bound) ≫ pair_four_eq_and ≫ pair_five_eq_ex := by
  rw [Category.assoc]

private def map_of_truncated_morphism {s' : scheme_tower X'} {s : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike) (j : ℕ) (hj : j ≤ s'.length) :
    s'.obj j ⟶ s.obj (c.idx j) := c.map j hj

private def map_of_second_truncated_morphism {s' : scheme_tower X'} {s : scheme_tower X}
    {t' : scheme_tower (s'.obj s'.length)} {t : scheme_tower (s.obj s.length)}
    {c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike}
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (i : ℕ) (hi : i ≤ t'.length) :
    t'.obj i ⟶ t.obj (e.idx i) := e.map i hi

private theorem comm_square_map_of_truncated_morphism {s' : scheme_tower X'} {s : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike) (j : ℕ) (hj : j < s'.length) :
    s'.map j ≫ map_of_truncated_morphism c j (le_of_lt hj) =
      map_of_truncated_morphism c (j + 1) hj ≫ s.val_tendsto_inf (le_of_lt (c.divisor_covering_idx_strictly_monotone j hj)) :=
  c.divisor_covering_step_compat j hj

private theorem comm_square_map_postcomposed {s' : scheme_tower X'} {s : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike) (j : ℕ) (hj : j < s'.length)
    {W : Scheme.{u}} (g : s.obj (c.idx j) ⟶ W) :
    s'.map j ≫ map_of_truncated_morphism c j (le_of_lt hj) ≫ g =
      map_of_truncated_morphism c (j + 1) hj ≫ s.val_tendsto_inf (le_of_lt (c.divisor_covering_idx_strictly_monotone j hj)) ≫ g := by
  rw [← Category.assoc, comm_square_map_of_truncated_morphism, Category.assoc]

private theorem eq_indices_component_map {s' : scheme_tower X'} {s : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike) {a b : ℕ} (hab : a = b)
    (ha : a ≤ s'.length) (hb : b ≤ s'.length)
    (eval_fst_ring_hom : s'.obj a = s'.obj b) (E2 : s.obj (c.idx b) = s.obj (c.idx a)) :
    map_of_truncated_morphism c a ha = eqToHom eval_fst_ring_hom ≫ map_of_truncated_morphism c b hb ≫ eqToHom E2 := by
  subst hab
  simp

private theorem last_component_map_identity {s' : scheme_tower X'} {s : scheme_tower X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (E : s.obj (c.idx s'.length) = s.obj s.length) :
    c.top_stratum_inclusion = map_of_truncated_morphism c s'.length le_rfl ≫ eqToHom E := rfl

private theorem comm_square_map_of_second_morphism {s' : scheme_tower X'} {s : scheme_tower X}
    {t' : scheme_tower (s'.obj s'.length)} {t : scheme_tower (s.obj s.length)}
    {c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike}
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (i : ℕ) (hi : i < t'.length) :
    t'.map i ≫ map_of_second_truncated_morphism e i (le_of_lt hi) =
      map_of_second_truncated_morphism e (i + 1) hi ≫ t.val_tendsto_inf (le_of_lt (e.divisor_covering_idx_strictly_monotone i hi)) :=
  e.divisor_covering_step_compat i hi

private theorem comm_square_map_second_postcomposed {s' : scheme_tower X'} {s : scheme_tower X}
    {t' : scheme_tower (s'.obj s'.length)} {t : scheme_tower (s.obj s.length)}
    {c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike}
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (i : ℕ) (hi : i < t'.length)
    {W : Scheme.{u}} (g : t.obj (e.idx i) ⟶ W) :
    t'.map i ≫ map_of_second_truncated_morphism e i (le_of_lt hi) ≫ g =
      map_of_second_truncated_morphism e (i + 1) hi ≫ t.val_tendsto_inf (le_of_lt (e.divisor_covering_idx_strictly_monotone i hi)) ≫ g := by
  rw [← Category.assoc, comm_square_map_of_second_morphism, Category.assoc]

private theorem zero_component_map_compatibility {s' : scheme_tower X'} {s : scheme_tower X}
    {t' : scheme_tower (s'.obj s'.length)} {t : scheme_tower (s.obj s.length)}
    {c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike}
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) :
    map_of_second_truncated_morphism e 0 (Nat.zero_le _) ≫ t.val_tendsto_inf (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom =
      t'.isoZero.hom ≫ c.top_stratum_inclusion := by
  have e1 : t.val_tendsto_inf (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom = t.to_sphereLike.stratum_inclusion (e.idx 0) :=
    (scheme_tower.diagram_morphism_zero_iso_proj t (e.idx 0)).trans
      (scheme_tower.to_sphereLike_proj t (e.idx 0)).symm
  have e2 : t'.to_sphereLike.stratum_inclusion 0 = t'.isoZero.hom :=
    (scheme_tower.to_sphereLike_proj t' 0).trans (scheme_tower.proj_zero_2 t')
  have hw := (e.isPullback 0 (Nat.zero_le _)).w
  have A : map_of_second_truncated_morphism e 0 (Nat.zero_le _) ≫ t.val_tendsto_inf (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom =
      e.map 0 (Nat.zero_le _) ≫ t.to_sphereLike.stratum_inclusion (e.idx 0) :=
    congrArg (fun g => e.map 0 (Nat.zero_le _) ≫ g) e1
  have B : t'.to_sphereLike.stratum_inclusion 0 ≫ c.top_stratum_inclusion = t'.isoZero.hom ≫ c.top_stratum_inclusion :=
    congrArg (fun g => g ≫ c.top_stratum_inclusion) e2
  exact A.trans (hw.trans B)

private theorem iso_zero_compatibility {s' : scheme_tower X'} {s : scheme_tower X}
    {t' : scheme_tower (s'.obj s'.length)} {t : scheme_tower (s.obj s.length)}
    {c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike}
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) {W : Scheme.{u}}
    (g : s.obj s.length ⟶ W) :
    map_of_second_truncated_morphism e 0 (Nat.zero_le _) ≫ t.val_tendsto_inf (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom ≫ g =
      t'.isoZero.hom ≫ c.top_stratum_inclusion ≫ g := by
  have h := zero_component_map_compatibility e
  calc map_of_second_truncated_morphism e 0 (Nat.zero_le _) ≫ t.val_tendsto_inf (Nat.zero_le (e.idx 0)) ≫ t.isoZero.hom ≫ g
      = (map_of_second_truncated_morphism e 0 (Nat.zero_le _) ≫ t.val_tendsto_inf (Nat.zero_le (e.idx 0)) ≫
          t.isoZero.hom) ≫ g := by
        simp only [Category.assoc]
    _ = (t'.isoZero.hom ≫ c.top_stratum_inclusion) ≫ g := congrArg (fun m => m ≫ g) h
    _ = t'.isoZero.hom ≫ c.top_stratum_inclusion ≫ g := Category.assoc _ _ _

private theorem transition_eq_to_hom_congr {Y : Scheme.{u}} (d : scheme_tower Y) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b')
    (eval_fst_ring_hom : d.obj b = d.obj b') (E2 : d.obj a' = d.obj a) :
    d.val_tendsto_inf h = eqToHom eval_fst_ring_hom ≫ d.val_tendsto_inf h' ≫ eqToHom E2 := by
  subst ha
  subst hb
  simp

private theorem shift_transition_decomposition {Y : Scheme.{u}} (s : scheme_tower Y)
    (t : scheme_tower (s.obj s.length)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ s.length) :
    (s.build_combined_tower t).val_tendsto_inf hab =
      eqToHom (scheme_tower.concat_obj_leq_length s t hb) ≫ s.val_tendsto_inf hab ≫
        eqToHom (scheme_tower.concat_obj_leq_length s t (le_trans hab hb)).symm := by
  revert hb
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      rw [scheme_tower.diagram_morphism_refl_id, scheme_tower.diagram_morphism_refl_id]
      simp
  | succ m hm ih =>
      intro hb
      have h_m_lt_card : m < s.length := hb
      have hm' : m ≤ s.length := le_of_lt h_m_lt_card
      rw [← scheme_tower.diagram_morphism_comp (s.build_combined_tower t) hm (Nat.le_succ m), scheme_tower.diagram_morphism_succ_eq_map,
        scheme_tower.concat_map_lt_length s t h_m_lt_card, ih hm', ← scheme_tower.diagram_morphism_comp s hm (Nat.le_succ m),
        ← scheme_tower.diagram_morphism_succ_eq_map s m]
      simp

private theorem shift_inv_transition_commute {Y : Scheme.{u}} (s : scheme_tower Y)
    (t : scheme_tower (s.obj s.length)) {a b : ℕ} (h : a ≤ b) (hd : s.length + a ≤ s.length + b) :
    (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t b).inv ≫ (s.build_combined_tower t).val_tendsto_inf hd =
      t.val_tendsto_inf h ≫ (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t a).inv := by
  have key := scheme_tower.splice_morphism_naturality s t h
  calc (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t b).inv ≫ (s.build_combined_tower t).val_tendsto_inf hd
      = (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t b).inv ≫
          ((s.build_combined_tower t).val_tendsto_inf hd ≫ (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t a).hom) ≫
            (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t a).inv := by simp
    _ = (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t b).inv ≫
          ((scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t b).hom ≫ t.val_tendsto_inf h) ≫
            (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t a).inv := by rw [key]
    _ = t.val_tendsto_inf h ≫ (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t a).inv := by simp

private theorem shift_inv_transition_postcompose {Y : Scheme.{u}} (s : scheme_tower Y)
    (t : scheme_tower (s.obj s.length)) {a b : ℕ} (h : a ≤ b) (hd : s.length + a ≤ s.length + b)
    {W : Scheme.{u}} (g : (s.build_combined_tower t).obj (s.length + a) ⟶ W) :
    (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t b).inv ≫ (s.build_combined_tower t).val_tendsto_inf hd ≫ g =
      t.val_tendsto_inf h ≫ (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t a).inv ≫ g := by
  rw [← Category.assoc, shift_inv_transition_commute s t h hd, Category.assoc]

private theorem shift_inv_transition_zero_decomp {Y : Scheme.{u}} (s : scheme_tower Y)
    (t : scheme_tower (s.obj s.length)) {m i : ℕ} (hm : m ≤ s.length) (h : m ≤ s.length + i) :
    (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t i).inv ≫ (s.build_combined_tower t).val_tendsto_inf h =
      t.val_tendsto_inf (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.val_tendsto_inf hm ≫
        eqToHom (scheme_tower.concat_obj_leq_length s t hm).symm := by
  have h2 : (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t 0).inv =
      t.isoZero.hom ≫ eqToHom (scheme_tower.concat_obj_leq_length s t (le_refl s.length)).symm := rfl
  have h1 : (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t i).inv ≫ (s.build_combined_tower t).val_tendsto_inf (Nat.le_add_right s.length i) =
      t.val_tendsto_inf (Nat.zero_le i) ≫ (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t 0).inv :=
    shift_inv_transition_commute s t (Nat.zero_le i) (Nat.le_add_right s.length i)
  have h3 : (s.build_combined_tower t).val_tendsto_inf hm =
      eqToHom (scheme_tower.concat_obj_leq_length s t (le_refl s.length)) ≫ s.val_tendsto_inf hm ≫
        eqToHom (scheme_tower.concat_obj_leq_length s t hm).symm :=
    shift_transition_decomposition s t hm (le_refl s.length)
  calc (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t i).inv ≫ (s.build_combined_tower t).val_tendsto_inf h
      = (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t i).inv ≫
          (s.build_combined_tower t).val_tendsto_inf (Nat.le_add_right s.length i) ≫ (s.build_combined_tower t).val_tendsto_inf hm := by
        rw [scheme_tower.diagram_morphism_comp]
    _ = (t.val_tendsto_inf (Nat.zero_le i) ≫ (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t 0).inv) ≫
          (s.build_combined_tower t).val_tendsto_inf hm := by
        rw [← Category.assoc, h1]
    _ = t.val_tendsto_inf (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.val_tendsto_inf hm ≫
          eqToHom (scheme_tower.concat_obj_leq_length s t hm).symm := by
        rw [h2, h3]
        simp

private theorem shift_inv_transition_zero_postcompose {Y : Scheme.{u}} (s : scheme_tower Y)
    (t : scheme_tower (s.obj s.length)) {m i : ℕ} (hm : m ≤ s.length) (h : m ≤ s.length + i)
    {W : Scheme.{u}} (g : (s.build_combined_tower t).obj m ⟶ W) :
    (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t i).inv ≫ (s.build_combined_tower t).val_tendsto_inf h ≫ g =
      t.val_tendsto_inf (Nat.zero_le i) ≫ t.isoZero.hom ≫ s.val_tendsto_inf hm ≫
        eqToHom (scheme_tower.concat_obj_leq_length s t hm).symm ≫ g := by
  rw [← Category.assoc, shift_inv_transition_zero_decomp s t hm h]
  simp

private theorem shift_zero_hom_eq {Y : Scheme.{u}} (s : scheme_tower Y)
    (t : scheme_tower (s.obj s.length)) :
    (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t 0).hom =
      eqToHom (scheme_tower.splice_obj_at_length_tower_diagram_isomorphism_2 s t) ≫ t.isoZero.inv := rfl

private def shift_morphism_map (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (i : ℕ) (hi : i ≤ t'.length) :
    (s'.build_combined_tower t').obj (s'.length + i) ⟶ (s.build_combined_tower t).obj (s.length + e.idx i) :=
  (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s' t' i).hom ≫ map_of_second_truncated_morphism e i hi ≫
    (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t (e.idx i)).inv

private theorem shift_morphism_map_well_defined (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) {j r q : ℕ} (hr : r = q)
    (r_le_bound : r ≤ t'.length) (hq : q ≤ t'.length)
    (A : (s'.build_combined_tower t').obj j = (s'.build_combined_tower t').obj (s'.length + r))
    (B : (s.build_combined_tower t).obj (s.length + e.idx r) = (s.build_combined_tower t).obj (concat_index_map s t s' t' c e j))
    (eval_fst_ring_hom : (s'.build_combined_tower t').obj j = (s'.build_combined_tower t').obj (s'.length + q))
    (E2 : (s.build_combined_tower t).obj (s.length + e.idx q) =
      (s.build_combined_tower t).obj (concat_index_map s t s' t' c e j)) :
    eqToHom A ≫ shift_morphism_map s t s' t' c e r r_le_bound ≫ eqToHom B =
      eqToHom eval_fst_ring_hom ≫ shift_morphism_map s t s' t' c e q hq ≫ eqToHom E2 := by
  subst hr
  rfl

private theorem concat_morphism_first_part (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) (h : j < s'.length)
    (A : (s'.build_combined_tower t').obj j = s'.obj j)
    (B : s.obj (c.idx j) = (s.build_combined_tower t).obj (concat_index_map s t s' t' c e j)) :
    concat_map_morphism s t s' t' c e j hj = eqToHom A ≫ map_of_truncated_morphism c j (le_of_lt h) ≫ eqToHom B :=
  dif_pos h

private theorem concat_morphism_second_part (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) (s' : scheme_tower X')
    (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (j q : ℕ)
    (hj : j ≤ s'.length + t'.length) (independent_on_Z : s'.length ≤ j) (h_j_in_q : j - s'.length = q)
    (hq : q ≤ t'.length)
    (eval_fst_ring_hom : (s'.build_combined_tower t').obj j = (s'.build_combined_tower t').obj (s'.length + q))
    (E2 : (s.build_combined_tower t).obj (s.length + e.idx q) =
      (s.build_combined_tower t).obj (concat_index_map s t s' t' c e j)) :
    concat_map_morphism s t s' t' c e j hj =
      eqToHom eval_fst_ring_hom ≫ shift_morphism_map s t s' t' c e q hq ≫ eqToHom E2 := by
  have h0 : concat_map_morphism s t s' t' c e j hj =
      eqToHom (obj_trivial_identity s' t' j independent_on_Z) ≫
        shift_morphism_map s t s' t' c e (j - s'.length) (sub_length_bounded_by_t_length s' t' j hj) ≫
        eqToHom (obj_index_compat_second s t s' t' c e j independent_on_Z) := dif_neg (not_lt.2 independent_on_Z)
  exact h0.trans (shift_morphism_map_well_defined s t s' t' c e h_j_in_q (sub_length_bounded_by_t_length s' t' j hj) hq
    (obj_trivial_identity s' t' j independent_on_Z) (obj_index_compat_second s t s' t' c e j independent_on_Z) eval_fst_ring_hom E2)

private theorem concat_morphism_naturality (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (j : ℕ)
    (hj : j < s'.length + t'.length)
    (hd : concat_index_map s t s' t' c e j ≤ concat_index_map s t s' t' c e (j + 1)) :
    (s'.build_combined_tower t').map j ≫ concat_map_morphism s t s' t' c e j (le_of_lt hj) =
      concat_map_morphism s t s' t' c e (j + 1) hj ≫ (s.build_combined_tower t).val_tendsto_inf hd := by
  by_cases hlt : j < s'.length
  · by_cases h1 : j + 1 < s'.length
    · have hcj : c.idx j < s.length := c.divisor_covering_idx_lt_length j hlt
      have hc1 : c.idx (j + 1) < s.length := c.divisor_covering_idx_lt_length (j + 1) h1
      have hmono : c.idx j ≤ c.idx (j + 1) := le_of_lt (c.divisor_covering_idx_strictly_monotone j hlt)
      rw [scheme_tower.concat_map_lt_length s' t' hlt,
        concat_morphism_first_part s t s' t' c e j (le_of_lt hj) hlt
          (scheme_tower.concat_obj_leq_length s' t' (le_of_lt hlt))
          (obj_index_compat_first s t s' t' c e j hlt),
        concat_morphism_first_part s t s' t' c e (j + 1) hj h1
          (scheme_tower.concat_obj_leq_length s' t' (le_of_lt h1))
          (obj_index_compat_first s t s' t' c e (j + 1) h1),
        transition_eq_to_hom_congr (s.build_combined_tower t) (index_shift_first_segment s t s' t' c e j hlt)
          (index_shift_first_segment s t s' t' c e (j + 1) h1) hd hmono
          (congrArg (s.build_combined_tower t).obj (index_shift_first_segment s t s' t' c e (j + 1) h1))
          (congrArg (s.build_combined_tower t).obj (index_shift_first_segment s t s' t' c e j hlt)).symm,
        shift_transition_decomposition s t hmono (le_of_lt hc1)]
      simp [comm_square_map_postcomposed c j hlt]
    · have hjn : j + 1 = s'.length := by omega
      have hcj : c.idx j < s.length := c.divisor_covering_idx_lt_length j hlt
      have h_idx_eq_length : c.idx s'.length = s.length := c.divisor_covering_idx_terminal
      have h_idx_eq_length_2 : c.idx (j + 1) = s.length := by rw [hjn]; exact h_idx_eq_length
      have h_index_pos : concat_index_map s t s' t' c e j = c.idx j := index_shift_first_segment s t s' t' c e j hlt
      have hidx1 : concat_index_map s t s' t' c e  (j + 1) = s.length + e.idx 0 := by
        rw [index_shift_second_segment s t s' t' c e         (j + 1) (le_of_eq hjn.symm),
          show j + 1 - s'.length = 0 by omega]
      have h_moller_cond : c.idx j ≤ s.length + e.idx 0 :=
        le_trans (le_of_lt hcj) (Nat.le_add_right _ _)
      rw [scheme_tower.concat_map_lt_length s' t' hlt,
        concat_morphism_first_part s t s' t' c               e j (le_of_lt hj) hlt
          (scheme_tower.concat_obj_leq_length s' t'          (le_of_lt hlt))
          (obj_index_compat_first s t s' t' c e          j hlt),
        concat_morphism_second_part s t s'                    t' c e (j + 1) 0 hj (le_of_eq hjn.symm)
          (show j + 1 - s'.length = 0 by omega) (Nat.zero_le _)
          (congrArg (s'.build_combined_tower t').obj (show j + 1 = s'.length + 0 by omega))
          (congrArg (s.build_combined_tower t).obj hidx1.symm),
        transition_eq_to_hom_congr (s.build_combined_tower t) h_index_pos hidx1 hd h_moller_cond
          (congrArg (s.build_combined_tower t).obj hidx1)
          (congrArg (s.build_combined_tower t).obj h_index_pos).symm]
      simp only [shift_morphism_map, shift_zero_hom_eq,        Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      rw [shift_inv_transition_zero_postcompose                         s t (le_of_lt hcj) h_moller_cond, iso_zero_compatibility e,
        comm_square_map_postcomposed c j hlt,
        eq_indices_component_map c hjn hlt le_rfl (congrArg s'.obj hjn)
          (congrArg (fun n => s.obj (c.idx n)) hjn.symm),
        transition_eq_to_hom_congr s (rfl : c.idx j = c.idx  j) h_idx_eq_length_2
          (le_of_lt (c.divisor_covering_idx_strictly_monotone j          hlt)) (le_of_lt hcj)
          (congrArg s.obj h_idx_eq_length_2) rfl,
        last_component_map_identity c (congrArg s.obj         h_idx_eq_length)]
      simp
      all_goals exact assoc_five_morphisms_cech_nerve_flat_lift_3 _ _         _ _ _
  · have independent_on_Z : s'.length ≤ j := not_lt.1 hlt
    obtain ⟨q, rfl⟩ : ∃ q, j = s'.length + q := ⟨j - s'.length, by omega⟩
    have integral_valued_implies_bounded_denominator : q < t'.length := by omega
    have hmono : e.idx q < e.idx (q + 1) := e.divisor_covering_idx_strictly_monotone q integral_valued_implies_bounded_denominator
    have concat_index_eq : concat_index_map s t s' t' c e (s'.length + q) = s.length + e.idx q := by
      rw [index_shift_second_segment s t s' t' c e (s'.length + q) (Nat.le_add_right _ _),
        show s'.length + q - s'.length = q by omega]
    have h_concat_index_2 : concat_index_map s t s' t' c e (s'.length + q + 1) = s.length + e.idx (q + 1) := by
      rw [index_shift_second_segment s t s' t' c e (s'.length + q + 1) (by omega),
        show s'.length + q + 1 - s'.length = q + 1 by omega]
    rw [concat_morphism_second_part s t s' t' c e (s'.length + q) q (le_of_lt hj)
        (Nat.le_add_right _ _)
        (show s'.length + q - s'.length = q by omega) (le_of_lt integral_valued_implies_bounded_denominator) rfl
        (congrArg (s.build_combined_tower t).obj concat_index_eq.symm),
      concat_morphism_second_part s t s' t' c e (s'.length + q + 1) (q + 1) hj (by omega)
        (show s'.length + q + 1 - s'.length = q + 1 by omega) integral_valued_implies_bounded_denominator rfl
        (congrArg (s.build_combined_tower t).obj h_concat_index_2.symm),
      transition_eq_to_hom_congr (s.build_combined_tower t) concat_index_eq h_concat_index_2 hd
        (show s.length + e.idx q ≤ s.length + e.idx (q + 1) by omega)
        (congrArg (s.build_combined_tower t).obj h_concat_index_2) (congrArg (s.build_combined_tower t).obj concat_index_eq).symm]
    simp only [shift_morphism_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [scheme_tower.splice_map_naturality_assoc, comm_square_map_second_postcomposed e q integral_valued_implies_bounded_denominator,
      shift_inv_transition_postcompose s t (le_of_lt hmono)]

private theorem concat_morphism_naturality_v2 (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    (s'.build_combined_tower t').to_sphereLike.blowup_sequence_step j ≫ concat_map_morphism s t s' t' c e j (le_of_lt hj) =
      concat_map_morphism s t s' t' c e (j + 1) hj ≫
        (s.build_combined_tower t).to_sphereLike.val_tendsto_inf (le_of_lt (index_shift_strictly_monotone s t s' t' c e j hj)) := by
  rw [scheme_tower.to_sphereLike_map]
  exact concat_morphism_naturality s t s' t' c e j hj _

private theorem iso_cancel_right {A B C D : Scheme.{u}} (g : A ⟶ B) (m : B ⟶ C) (ι : D ≅ C) :
    (g ≫ m ≫ ι.inv) ≫ ι.hom = g ≫ m := by
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem eq_to_hom_cancel_cech_nerve_flat_lift_3 {A B C D : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C)
    (h1 : C = D) (h2 : D = C) :
    (g ≫ f ≫ eqToHom h1) ≫ eqToHom h2 = g ≫ f := by
  subst h1
  simp only [eqToHom_refl, Category.comp_id]

private theorem shift_map_compatibility (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (i : ℕ) (hi : i ≤ t'.length) :
    morphism_second_segment s t s' t' c e i hi ≫ (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t (e.idx i)).hom =
      (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s' t' i).hom ≫ e.map i hi :=
  iso_cancel_right (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s' t' i).hom (e.map i hi)
    (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t (e.idx i))

private theorem center_comap_eq {Y : Scheme.{u}} (d : scheme_tower Y) {a b : ℕ}
    (hab : a = b) {W : Scheme.{u}} (hW : W = d.obj a) (hW' : W = d.obj b) :
    (d.center a).comap (eqToHom hW) = (d.center b).comap (eqToHom hW') := by
  subst hab
  rfl

private theorem center_comap_eq_of_index_eq_composed {Y : Scheme.{u}} (d : scheme_tower Y) {a b : ℕ}
    (hab : a = b) {Z Z' W : Scheme.{u}} (p : Z ⟶ Z') (f : Z' ⟶ W)
    (hW : W = d.obj a) (hW' : W = d.obj b) :
    (d.center a).comap (p ≫ f ≫ eqToHom hW) = (d.center b).comap (p ≫ f ≫ eqToHom hW') := by
  subst hab
  rfl

private theorem center_comap_eq_of_index_eq_symm {Y : Scheme.{u}} (d : scheme_tower Y) {a b : ℕ}
    (hab : b = a) {Z : Scheme.{u}} (v : Z ⟶ d.obj b) (q : d.obj b = d.obj a) :
    (d.center a).comap (v ≫ eqToHom q) = (d.center b).comap v := by
  subst hab
  simp

private theorem shift_center_eq_comap_shift_hom (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (n : ℕ) :
    (s.build_combined_tower t).center (s.length + n) =
      (t.center n).comap (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t n).hom := by
  cases n with
  | zero =>
    refine Eq.trans (scheme_tower.center_of_append_at_length s t) ?_
    exact (Scheme.IdealSheafData.comap_comp (t.center 0)
      (eqToHom (scheme_tower.concat_obj_leq_length s t (le_refl s.length))) t.isoZero.inv).symm
  | succ k =>
    have hlt : s.length < s.length + (k + 1) := by omega
    have hsub : s.length + (k + 1) - s.length = k + 1 := by omega
    refine Eq.trans (scheme_tower.center_of_append_above_length s t hlt) ?_
    exact center_comap_eq t hsub (scheme_tower.concat_obj_gt_length s t hlt)
      (scheme_tower.splice_obj_beyond_length_tower_diagram_isomorphism_2 s t k)

private theorem transition_map_eq_to_hom_commute (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) {a b : ℕ} (hab : a = b)
    (ha : a ≤ t'.length) (hb : b ≤ t'.length) {W : Scheme.{u}}
    (h1 : (s'.build_combined_tower t').obj (s'.length + b) = (s'.build_combined_tower t').obj (s'.length + a))
    (h2 : (s.build_combined_tower t).obj (s.length + e.idx a) = W)
    (h2' : (s.build_combined_tower t).obj (s.length + e.idx b) = W) :
    eqToHom h1 ≫ morphism_second_segment s t s' t' c e a ha ≫ eqToHom h2 =
      morphism_second_segment s t s' t' c e b hb ≫ eqToHom h2' := by
  subst hab
  rw [eqToHom_refl, Category.id_comp]

private theorem decomposition_cech_nerve_flat_lift (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (j : ℕ)
    (hj : j ≤ s'.length + t'.length) (h : j < s'.length) :
    concat_map_morphism s t s' t' c e j hj =
      eqToHom (scheme_tower.concat_obj_leq_length s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
        eqToHom (obj_index_compat_first s t s' t' c e j h) := dif_pos h

private theorem shift_center_comap_transition (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (j : ℕ)
    (hj : j < s'.length + t'.length) :
    (s'.build_combined_tower t').to_sphereLike.center j =
      ((s.build_combined_tower t).to_sphereLike.center (concat_index_map s t s' t' c e j)).comap
        (concat_map_morphism s t s' t' c e j (le_of_lt hj)) := by
  show (s'.build_combined_tower t').center j =
      ((s.build_combined_tower t).center (concat_index_map s t s' t' c e j)).comap
        (concat_map_morphism s t s' t' c e j (le_of_lt hj))
  by_cases h : j < s'.length
  · have hci : c.idx j < s.length := c.divisor_covering_idx_lt_length j h
    have h_concat_index : concat_index_map s t s' t' c e j = c.idx j := index_shift_first_segment s t s' t' c e j h
    have hc : s'.center j = (s.center (c.idx j)).comap (c.map j (le_of_lt h)) :=
      c.h_comap_eq_center j (by rw [scheme_tower.to_sphereLike_length]; exact h)
    have monomial_in_a : (eqToHom (scheme_tower.concat_obj_leq_length s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) ≫
          eqToHom (scheme_tower.concat_obj_leq_length s t (le_of_lt hci)).symm) ≫
          eqToHom (scheme_tower.concat_obj_leq_length s t (le_of_lt hci)) =
        eqToHom (scheme_tower.concat_obj_leq_length s' t' (le_of_lt h)) ≫ c.map j (le_of_lt h) :=
      eq_to_hom_cancel_cech_nerve_flat_lift_3 _ _ _ _
    rw [decomposition_cech_nerve_flat_lift s t s' t' c e j (le_of_lt hj) h,
      center_comap_eq_of_index_eq_composed (s.build_combined_tower t) h_concat_index
        (eqToHom (scheme_tower.concat_obj_leq_length s' t' (le_of_lt h))) (c.map j (le_of_lt h))
        (obj_index_compat_first s t s' t' c e j h)
        (scheme_tower.concat_obj_leq_length s t (le_of_lt hci)).symm,
      scheme_tower.center_of_append_below_length s t hci, ← Scheme.IdealSheafData.comap_comp, monomial_in_a,
      scheme_tower.center_of_append_below_length s' t' h, hc]
    exact (Scheme.IdealSheafData.comap_comp _ _ _).symm
  · have independent_on_Z : s'.length ≤ j := not_lt.1 h
    obtain ⟨i, rfl⟩ : ∃ i, j = s'.length + i := ⟨j - s'.length, by omega⟩
    have is_match_at : i < t'.length := by omega
    have h_le_length_2 : i ≤ t'.length := le_of_lt is_match_at
    have hsub : s'.length + i - s'.length = i := by omega
    have hidx : concat_index_map s t s' t' c e (s'.length + i) = s.length + e.idx i := by
      rw [index_shift_second_segment s t s' t' c e (s'.length + i) independent_on_Z, hsub]
    have h_concat_map_eq : concat_map_morphism s t s' t' c e (s'.length + i) (le_of_lt hj) =
        eqToHom (obj_trivial_identity s' t' (s'.length + i) independent_on_Z) ≫
          morphism_second_segment s t s' t' c e (s'.length + i - s'.length)
            (sub_length_bounded_by_t_length s' t' (s'.length + i) (le_of_lt hj)) ≫
          eqToHom (obj_index_compat_second s t s' t' c e (s'.length + i) independent_on_Z) :=
      dif_neg (not_lt.2 independent_on_Z)
    have hshift := transition_map_eq_to_hom_commute s t s' t' c e hsub
      (sub_length_bounded_by_t_length s' t' (s'.length + i) (le_of_lt hj)) h_le_length_2
      (obj_trivial_identity s' t' (s'.length + i) independent_on_Z)
      (obj_index_compat_second s t s' t' c e (s'.length + i) independent_on_Z)
      (congrArg (s.build_combined_tower t).obj hidx.symm)
    have centralizer_adjoin_approx : morphism_second_segment s t s' t' c e i h_le_length_2 ≫ (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t (e.idx i)).hom =
        (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s' t' i).hom ≫ e.map i h_le_length_2 :=
      shift_map_compatibility s t s' t' c e i h_le_length_2
    have center_eq_comap_3 : t'.center i = (t.center (e.idx i)).comap (e.map i h_le_length_2) :=
      e.h_comap_eq_center i (by rw [scheme_tower.to_sphereLike_length]; exact is_match_at)
    rw [h_concat_map_eq, hshift,
      center_comap_eq_of_index_eq_symm (s.build_combined_tower t) hidx.symm (morphism_second_segment s t s' t' c e i h_le_length_2)
        (congrArg (s.build_combined_tower t).obj hidx.symm),
      shift_center_eq_comap_shift_hom s t (e.idx i), ← Scheme.IdealSheafData.comap_comp, centralizer_adjoin_approx,
      shift_center_eq_comap_shift_hom s' t' i, center_eq_comap_3]
    exact (Scheme.IdealSheafData.comap_comp _ _ _).symm

private theorem comap_iso_preserves_not_top {Y Z : Scheme.{u}} (g : Y ≅ Z) (J : Z.IdealSheafData)
    (left_kernel_of_one_minus_eps : J ≠ ⊤) : J.comap g.hom ≠ ⊤ := by
  obtain ⟨x, hx⟩ := nontrivial_ideal_has_support_point J left_kernel_of_one_minus_eps
  have h1 : (g.inv ≫ g.hom).base x ∈ J.support := by
    rw [g.inv_hom_id]
    simpa using hx
  have h2 : g.hom.base (g.inv.base x) ∈ J.support := by simpa using h1
  exact AlgebraicGeometry.Scheme.IdealSheafData.ne_top_of_mem_support (J.comap g.hom)
    (g.inv.base x) (AlgebraicGeometry.Scheme.IdealSheafData.comap_support_iff.mpr h2)

private theorem ideal_sheaf_comap_eq_ne_top {Y Z : Scheme.{u}} (h : Y = Z) (J : Z.IdealSheafData)
    (left_kernel_of_one_minus_eps : J ≠ ⊤) : J.comap (eqToHom h) ≠ ⊤ :=
  comap_iso_preserves_not_top (eqToIso h) J left_kernel_of_one_minus_eps

private theorem shift_center_ne_top (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (j : ℕ)
    (hj : j < s'.length + t'.length) : (s'.build_combined_tower t').to_sphereLike.center j ≠ ⊤ := by
  show (s'.build_combined_tower t').center j ≠ ⊤
  rcases lt_trichotomy j s'.length with h | h | h
  · have kernel_nonzero : s'.center j ≠ ⊤ :=
      c.boundary_centers_not_top j (by rw [scheme_tower.to_sphereLike_length]; exact h)
    rw [scheme_tower.center_of_append_below_length s' t' h]
    exact ideal_sheaf_comap_eq_ne_top _ _ kernel_nonzero
  · subst h
    have ht : 0 < t'.length := by omega
    have h0 : t'.center 0 ≠ ⊤ :=
      e.boundary_centers_not_top 0 (by rw [scheme_tower.to_sphereLike_length]; exact ht)
    have h2' : (t'.center 0).comap t'.isoZero.inv ≠ ⊤ :=
      comap_iso_preserves_not_top t'.isoZero.symm (t'.center 0) h0
    rw [scheme_tower.center_of_append_at_length s' t']
    exact ideal_sheaf_comap_eq_ne_top _ _ h2'
  · have hsub : j - s'.length < t'.length := by omega
    have kernel_nonzero : t'.center (j - s'.length) ≠ ⊤ :=
      e.boundary_centers_not_top (j - s'.length) (by rw [scheme_tower.to_sphereLike_length]; exact hsub)
    rw [scheme_tower.center_of_append_above_length s' t' h]
    exact ideal_sheaf_comap_eq_ne_top _ _ kernel_nonzero

private theorem pullback_base_surjective_point {A A' Z Z' : Scheme.{u}} {p : A' ⟶ A} {q : A' ⟶ Z'}
    {f : A ⟶ Z} {g : Z' ⟶ Z} (h : IsPullback p q f g) (a : ↥A) (b : ↥Z')
    (hab : f.base a = g.base b) : ∃ a' : ↥A', p.base a' = a := by
  obtain ⟨w, hw1, h_preimage_3⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback a b hab
  refine ⟨h.isoPullback.inv.base w, ?_⟩
  have h2 : h.isoPullback.hom ≫ pullback.fst f g = p := h.isoPullback_hom_fst
  have key : h.isoPullback.inv ≫ p = pullback.fst f g := by
    calc h.isoPullback.inv ≫ p
        = h.isoPullback.inv ≫ h.isoPullback.hom ≫ pullback.fst f g := by rw [h2]
      _ = pullback.fst f g := by rw [Iso.inv_hom_id_assoc]
  calc p.base (h.isoPullback.inv.base w)
      = (h.isoPullback.inv ≫ p).base w := rfl
    _ = (pullback.fst f g).base w := by rw [key]
    _ = a := hw1

private theorem support_membership_center {Y : Scheme.{u}} (d : scheme_tower Y) (i : ℕ)
    (w : ↥(d.to_sphereLike.blowup_sequence_term i)) (hw : w ∈ (d.center i).support) :
    w ∈ (d.to_sphereLike.center i).support := by
  rw [scheme_tower.to_sphereLike_center]
  exact hw

private theorem shift_proj_zero_commute {Y : Scheme.{u}} (s : scheme_tower Y)
    (t : scheme_tower (s.obj s.length))
    (h1 : (s.build_combined_tower t).obj (s.length + 0) = s.obj (s.length + 0))
    (h2 : (s.build_combined_tower t).obj (s.length + 0) = s.obj s.length) :
    eqToHom h1 ≫ s.proj (s.length + 0) = eqToHom h2 ≫ s.proj s.length := rfl

private theorem shift_proj_decomposition {Y : Scheme.{u}} (s : scheme_tower Y)
    (t : scheme_tower (s.obj s.length)) (n : ℕ) :
    (s.build_combined_tower t).proj (s.length + n) =
      (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t n).hom ≫ t.proj n ≫ s.proj s.length := by
  induction n with
  | zero =>
      have hA : (scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t 0).hom ≫ t.proj 0 ≫ s.proj s.length =
          eqToHom (scheme_tower.splice_obj_at_length_tower_diagram_isomorphism_2 s t) ≫ s.proj s.length := by
        rw [shift_zero_hom_eq, scheme_tower.proj_zero_2, Category.assoc, Iso.inv_hom_id_assoc]
      exact ((scheme_tower.proj_of_append_le_length s t (le_of_eq (Nat.add_zero s.length))).trans
        (shift_proj_zero_commute s t _ _)).trans hA.symm
  | succ n ih =>
      have hs : (s.build_combined_tower t).proj (s.length + (n + 1)) =
          (s.build_combined_tower t).map (s.length + n) ≫ (s.build_combined_tower t).proj (s.length + n) :=
        scheme_tower.proj_succ (s.build_combined_tower t) (s.length + n)
      rw [hs, ih, scheme_tower.splice_map_naturality_assoc, ← Category.assoc (t.map n),
        ← scheme_tower.proj_succ]

private theorem support_point_not_in_image (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) (i : ℕ)
    (hi : i < s.length + t.length)
    (h_ultrafilter_empty : ∀ j : ℕ, j < s'.length + t'.length → concat_index_map s t s' t' c e j ≠ i)
    (z : ↥((s.build_combined_tower t).to_sphereLike.blowup_sequence_term i)) (hz : z ∈ ((s.build_combined_tower t).to_sphereLike.center i).support)
    (x' : ↥X') :
    φ.base x' ≠ ((s.build_combined_tower t).to_sphereLike.stratum_inclusion i).base z := by
  intro heq
  have coeff_complex_height_bound : z ∈ ((s.build_combined_tower t).center i).support := by
    rw [scheme_tower.to_sphereLike_center] at hz
    exact hz
  have h_poly_eq_zero : φ.base x' = ((s.build_combined_tower t).proj i).base z :=
    heq.trans (congrArg (fun m : (s.build_combined_tower t).to_sphereLike.blowup_sequence_term i ⟶ X => m.base z)
      (scheme_tower.to_sphereLike_proj (s.build_combined_tower t) i))
  by_cases hlt : i < s.length
  · have hobj : (s.build_combined_tower t).obj i = s.obj i := scheme_tower.concat_obj_leq_length s t (le_of_lt hlt)
    rw [scheme_tower.center_of_append_below_length s t hlt] at coeff_complex_height_bound
    have hzs : (eqToHom hobj).base z ∈ (s.center i).support :=
      Scheme.IdealSheafData.comap_support_iff.mp coeff_complex_height_bound
    have heq2 : φ.base x' = (s.proj i).base ((eqToHom hobj).base z) :=
      (h_poly_eq_zero.trans (congrArg (fun m : (s.build_combined_tower t).obj i ⟶ X => m.base z)
          (scheme_tower.proj_of_append_le_length s t (le_of_lt hlt)))).trans rfl
    refine c.omitted i ?_ ?_ ((eqToHom hobj).base z) ?_ x' ?_
    · rw [scheme_tower.to_sphereLike_length]
      exact hlt
    · intro j hj hji
      rw [scheme_tower.to_sphereLike_length] at hj
      exact h_ultrafilter_empty j (by omega) ((index_shift_first_segment s t s' t' c e j hj).trans hji)
    · exact support_membership_center s i _ hzs
    · exact heq2.trans (congrArg (fun m : s.obj i ⟶ X => m.base ((eqToHom hobj).base z))
        (scheme_tower.to_sphereLike_proj s i)).symm
  · have independent_on_Z : s.length ≤ i := not_lt.1 hlt
    obtain ⟨n, rfl⟩ : ∃ n, i = s.length + n := ⟨i - s.length, by omega⟩
    have hn : n < t.length := by omega
    rw [shift_center_eq_comap_shift_hom s t n] at coeff_complex_height_bound
    have hzt : ((scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t n).hom).base z ∈ (t.center n).support :=
      Scheme.IdealSheafData.comap_support_iff.mp coeff_complex_height_bound
    have heq2 : φ.base x' =
        (s.proj s.length).base ((t.proj n).base (((scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t n).hom).base z)) :=
      (h_poly_eq_zero.trans (congrArg (fun m : (s.build_combined_tower t).obj (s.length + n) ⟶ X => m.base z)
          (shift_proj_decomposition s t n))).trans rfl
    have aeval_homogeneous_scaling_span_integrality_transcendence : (s.to_sphereLike.stratum_inclusion s.to_sphereLike.length).base
        ((t.proj n).base (((scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t n).hom).base z)) = φ.base x' :=
      (congrArg (fun m : s.obj s.length ⟶ X =>
          m.base ((t.proj n).base (((scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t n).hom).base z)))
        (scheme_tower.to_sphereLike_proj s s.to_sphereLike.length)).trans heq2.symm
    obtain ⟨a', ha'⟩ := pullback_base_surjective_point c.covering_data_terminal_pullback
      ((t.proj n).base (((scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t n).hom).base z)) x' aeval_homogeneous_scaling_span_integrality_transcendence
    refine e.omitted n ?_ ?_ (((scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t n).hom).base z) ?_ a' ?_
    · rw [scheme_tower.to_sphereLike_length]
      exact hn
    · intro m hm hmn
      rw [scheme_tower.to_sphereLike_length] at hm
      refine h_ultrafilter_empty (s'.length + m) (by omega) ?_
      rw [index_shift_second_segment s t s' t' c e (s'.length + m) (Nat.le_add_right _ _),
        show s'.length + m - s'.length = m by omega, hmn]
    · exact support_membership_center t n _ hzt
    · exact ha'.trans (congrArg (fun m : t.obj n ⟶ s.obj s.length =>
        m.base (((scheme_tower.splice_iso_tower_diagram_isomorphism_2 s t n).hom).base z))
        (scheme_tower.to_sphereLike_proj t n)).symm

def build_combined_tower (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (s' : scheme_tower X') (t' : scheme_tower (s'.obj s'.length))
    (c : covering_data_ideal_sheaf_smooth_resolution φ s'.to_sphereLike s.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) :
    covering_data_ideal_sheaf_smooth_resolution φ (s'.build_combined_tower t').to_sphereLike (s.build_combined_tower t).to_sphereLike where
  idx := concat_index_map s t s' t' c e
  map := concat_map_morphism s t s' t' c e
  idx_length_eq := index_shift_total_length s t s' t' c e
  idx_lt := index_shift_bounded s t s' t' c e
  idx_strictly_increasing := index_shift_strictly_monotone s t s' t' c e
  isPullback := is_pullback_of_concat_morphism s t s' t' c e
  step := concat_morphism_naturality_v2 s t s' t' c e
  h_comap_eq_center := shift_center_comap_transition s t s' t' c e
  boundary_centers_not_top := shift_center_ne_top s t s' t' c e
  omitted := support_point_not_in_image s t s' t' c e

end section_name_20

end covering_data_ideal_sheaf_smooth_resolution

theorem stratification_lift.lift_implies_morphism_exists {X X' : Scheme.{u}} {φ : X' ⟶ X}
    {s' : blowup_sequence X'} {s : blowup_sequence X} (h : stratification_lift φ s' s) :
    Nonempty (covering_data_ideal_sheaf_smooth_resolution φ s' s) := by
  obtain ⟨idx, e, hlt, hmono, hlen, hsup, hfst, reduce_polynomial_identity_to_S, center_eq_comap_3⟩ := h
  refine ⟨{
    idx := idx
    map := fun j hj => (e j hj).hom ≫ pullback.snd φ (s.stratum_inclusion (idx j))
    idx_length_eq := hlen
    idx_lt := hlt
    idx_strictly_increasing := fun j hj => hmono j (j + 1) hj (Nat.lt_succ_self j)
    isPullback := ?_
    step := ?_
    h_comap_eq_center := ?_
    boundary_centers_not_top := ?_
    omitted := ?_ }⟩
  · intro j hj
    have hp : IsPullback ((e j hj).hom ≫ pullback.snd φ (s.stratum_inclusion (idx j)))
        ((e j hj).hom ≫ pullback.fst φ (s.stratum_inclusion (idx j))) (s.stratum_inclusion (idx j)) φ :=
      covering_data_ideal_sheaf_smooth_resolution.is_pullback_precompose_iso (e j hj)
        (IsPullback.of_hasPullback φ (s.stratum_inclusion (idx j))).flip
    rw [hfst j hj] at hp
    exact hp
  · intro j hj
    have hr : idx j ≤ idx (j + 1) := le_of_lt (hmono j (j + 1) hj (Nat.lt_succ_self j))
    have pfaffian_as_determinant_of_submatrix : (s'.blowup_sequence_step j ≫ (e j (le_of_lt hj)).hom) ≫
          pullback.snd φ (s.stratum_inclusion (idx j)) =
        ((e (j + 1) hj).hom ≫ s.pullback_stratum_map φ hr) ≫ pullback.snd φ (s.stratum_inclusion (idx j)) :=
      congrArg (fun m => m ≫ pullback.snd φ (s.stratum_inclusion (idx j))) (reduce_polynomial_identity_to_S j hj hr)
    calc s'.blowup_sequence_step j ≫ ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.stratum_inclusion (idx j)))
        = (s'.blowup_sequence_step j ≫ (e j (le_of_lt hj)).hom) ≫
            pullback.snd φ (s.stratum_inclusion (idx j)) := (Category.assoc _ _ _).symm
      _ = ((e (j + 1) hj).hom ≫ s.pullback_stratum_map φ hr) ≫
            pullback.snd φ (s.stratum_inclusion (idx j)) := pfaffian_as_determinant_of_submatrix
      _ = (e (j + 1) hj).hom ≫
            (s.pullback_stratum_map φ hr ≫ pullback.snd φ (s.stratum_inclusion (idx j))) := Category.assoc _ _ _
      _ = (e (j + 1) hj).hom ≫
            (pullback.snd φ (s.stratum_inclusion (idx (j + 1))) ≫ s.val_tendsto_inf hr) := by
              rw [blowup_sequence.pullback_snd_naturality]
      _ = ((e (j + 1) hj).hom ≫ pullback.snd φ (s.stratum_inclusion (idx (j + 1)))) ≫
            s.val_tendsto_inf hr := (Category.assoc _ _ _).symm
  · exact center_eq_comap_3
  · intro j hj htop
    obtain ⟨x, hx⟩ := (hsup (idx j) (hlt j hj)).mpr ⟨j, hj, rfl⟩
    refine AlgebraicGeometry.Scheme.IdealSheafData.ne_top_of_mem_support _ x hx ?_
    have h1 : (s.center (idx j)).comap
        ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.stratum_inclusion (idx j))) = ⊤ :=
      (center_eq_comap_3 j hj).symm.trans htop
    have h2 : ((s.center (idx j)).comap
          ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.stratum_inclusion (idx j)))).comap
          (e j (le_of_lt hj)).inv =
        (⊤ : (s'.blowup_sequence_term j).IdealSheafData).comap (e j (le_of_lt hj)).inv := by
      rw [h1]
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id_assoc,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_top] at h2
    exact h2
  · intro i hi h_ultrafilter_empty z hz x' heq
    obtain ⟨w, _, exists_lift_with_decomposition⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback x' z heq
    have hmem : w ∈ ((s.center i).comap (pullback.snd φ (s.stratum_inclusion i))).support := by
      have hw : (pullback.snd φ (s.stratum_inclusion i)).base w ∈ (s.center i).support := by
        rw [exists_lift_with_decomposition]
        exact hz
      exact AlgebraicGeometry.Scheme.IdealSheafData.comap_support_iff.mpr hw
    obtain ⟨j, hj, hji⟩ := (hsup i hi).mp ⟨w, hmem⟩
    exact h_ultrafilter_empty j hj hji

theorem lift_preserves_relation_same_field {k : Type u} [Field k] {X X' : Scheme.{u}} (φ : X' ⟶ X)
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData}
    {p' : X' ⟶ Spec (CommRingCat.of k)} {I' : X'.IdealSheafData} {m' : ℕ}
    {E' : List X'.IdealSheafData}
    (S : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (T : deformation_data_ideal_sheaf_smooth_resolution (S.proj S.toscheme_tower.length ≫ p) (S.ideal S.toscheme_tower.length) m
      (S.boundary S.toscheme_tower.length))
    (S' : deformation_data_ideal_sheaf_smooth_resolution p' I' m' E')
    (T' : deformation_data_ideal_sheaf_smooth_resolution (S'.proj S'.toscheme_tower.length ≫ p') (S'.ideal S'.toscheme_tower.length)
      m' (S'.boundary S'.toscheme_tower.length))
    (hinv : ideal_sheaf_data_compat_class.{u})
    (c : covering_data_ideal_sheaf_smooth_resolution φ S'.toscheme_tower.to_sphereLike S.toscheme_tower.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion T'.toscheme_tower.to_sphereLike T.toscheme_tower.to_sphereLike) :
    stratification_lift φ (S'.build_combined_tower T' hinv).to_ideal_sheaf_data.toblowup_sequence
      (S.build_combined_tower T hinv).to_ideal_sheaf_data.toblowup_sequence := by
  have C : covering_data_ideal_sheaf_smooth_resolution φ (S'.toscheme_tower.build_combined_tower T'.toscheme_tower).to_sphereLike
      (S.toscheme_tower.build_combined_tower T.toscheme_tower).to_sphereLike :=
    covering_data_ideal_sheaf_smooth_resolution.build_combined_tower S.toscheme_tower T.toscheme_tower S'.toscheme_tower T'.toscheme_tower c e
  have h1 : (S.build_combined_tower T hinv).to_ideal_sheaf_data.toblowup_sequence =
      (S.toscheme_tower.build_combined_tower T.toscheme_tower).to_sphereLike :=
    deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_chain (S.build_combined_tower T hinv)
  have h2 : (S'.build_combined_tower T' hinv).to_ideal_sheaf_data.toblowup_sequence =
      (S'.toscheme_tower.build_combined_tower T'.toscheme_tower).to_sphereLike :=
    deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_chain (S'.build_combined_tower T' hinv)
  rw [h1, h2]
  exact C.covering_data_implies_relation

theorem lift_preserves_relation_diff_field {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}} (φ : X' ⟶ X)
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData}
    {p' : X' ⟶ Spec (CommRingCat.of k')} {I' : X'.IdealSheafData} {m' : ℕ}
    {E' : List X'.IdealSheafData}
    (S : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (T : deformation_data_ideal_sheaf_smooth_resolution (S.proj S.toscheme_tower.length ≫ p) (S.ideal S.toscheme_tower.length) m
      (S.boundary S.toscheme_tower.length))
    (S' : deformation_data_ideal_sheaf_smooth_resolution p' I' m' E')
    (T' : deformation_data_ideal_sheaf_smooth_resolution (S'.proj S'.toscheme_tower.length ≫ p') (S'.ideal S'.toscheme_tower.length)
      m' (S'.boundary S'.toscheme_tower.length))
    (hinv : ideal_sheaf_data_compat_class.{u})
    (c : covering_data_ideal_sheaf_smooth_resolution φ S'.toscheme_tower.to_sphereLike S.toscheme_tower.to_sphereLike)
    (e : covering_data_ideal_sheaf_smooth_resolution c.top_stratum_inclusion T'.toscheme_tower.to_sphereLike T.toscheme_tower.to_sphereLike) :
    stratification_lift φ (S'.build_combined_tower T' hinv).to_ideal_sheaf_data.toblowup_sequence
      (S.build_combined_tower T hinv).to_ideal_sheaf_data.toblowup_sequence := by
  have C : covering_data_ideal_sheaf_smooth_resolution φ (S'.toscheme_tower.build_combined_tower T'.toscheme_tower).to_sphereLike
      (S.toscheme_tower.build_combined_tower T.toscheme_tower).to_sphereLike :=
    covering_data_ideal_sheaf_smooth_resolution.build_combined_tower S.toscheme_tower T.toscheme_tower S'.toscheme_tower T'.toscheme_tower c e
  have h1 : (S.build_combined_tower T hinv).to_ideal_sheaf_data.toblowup_sequence =
      (S.toscheme_tower.build_combined_tower T.toscheme_tower).to_sphereLike :=
    deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_chain (S.build_combined_tower T hinv)
  have h2 : (S'.build_combined_tower T' hinv).to_ideal_sheaf_data.toblowup_sequence =
      (S'.toscheme_tower.build_combined_tower T'.toscheme_tower).to_sphereLike :=
    deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_chain (S'.build_combined_tower T' hinv)
  rw [h1, h2]
  exact C.covering_data_implies_relation

end ideal_sheaf_smooth_resolution

end
