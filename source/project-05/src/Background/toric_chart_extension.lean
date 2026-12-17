import Mathlib
import Background.ideal_sheaf_lifting
import Background.ideal_sheaf_comap_support
import Background.closed_immersion_pullback
import Background.ideal_sheaf_comap
import Background.ideal_sheaf_cover_invariants
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.iterated_blowup_schemes
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace deformation_data_ideal_sheaf_smooth_resolution

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def toric_chart_step (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (h : diagram_step_good_condition s) :
    deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) :=
  make_tower_data (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)
    (diagram_step_ideal_sheaf s) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem toric_chart_step_length_one (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (h : diagram_step_good_condition s) :
    (toric_chart_step s h).length = 1 :=
  tower_data_length h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem extend_obj_zero_eq_last (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (h : diagram_step_good_condition s) :
    (toric_chart_step s h).obj 0 = s.obj s.length :=
  tower_data_obj_zero h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem extend_obj_succ_eq_proj (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (h : diagram_step_good_condition s) (i : ℕ) :
    (toric_chart_step s h).obj (i + 1) = ideal_sheaf_blowup (diagram_step_ideal_sheaf s) :=
  tower_data_obj_succ h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 i

@[simp]
theorem extend_center_zero_eq_center (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (h : diagram_step_good_condition s) :
    (toric_chart_step s h).center 0 = diagram_step_ideal_sheaf s :=
  tower_center_zero_eq_Z h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem extend_map_zero_eq_proj (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (h : diagram_step_good_condition s) :
    (toric_chart_step s h).map 0 = ideal_sheaf_blowup.proj (diagram_step_ideal_sheaf s) :=
  tower_map_zero_eq_proj h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem extend_proj_one_eq_proj (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (h : diagram_step_good_condition s) :
    (toric_chart_step s h).proj 1 = ideal_sheaf_blowup.proj (diagram_step_ideal_sheaf s) :=
  tower_proj_one_eq_proj h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem extend_ideal_one_formula (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (h : diagram_step_good_condition s) :
    (toric_chart_step s h).ideal 1 =
      twisted_gl_map ((s.ideal s.length).comap (ideal_sheaf_blowup.proj (diagram_step_ideal_sheaf s)))
        ((diagram_step_ideal_sheaf s).comap (ideal_sheaf_blowup.proj (diagram_step_ideal_sheaf s))) m :=
  ideal_one_eq_comap_ideal h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem extend_boundary_one_formula (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (h : diagram_step_good_condition s) :
    (toric_chart_step s h).boundary 1 =
      List.map (ideal_sheaf_data_ker_of_morphism (ideal_sheaf_blowup.proj (diagram_step_ideal_sheaf s)) (diagram_step_ideal_sheaf s))
          (s.boundary s.length) ++
        [ideal_sheaf_data_comap (ideal_sheaf_blowup.proj (diagram_step_ideal_sheaf s)) (diagram_step_ideal_sheaf s)] :=
  boundary_one_eq_map_append h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem extend_iso_zero_hom (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (h : diagram_step_good_condition s) :
    (toric_chart_step s h).isoZero.hom = eqToHom (extend_obj_zero_eq_last s h) := by
  rfl

theorem extend_iso_zero_inv (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (h : diagram_step_good_condition s) :
    (toric_chart_step s h).isoZero.inv = eqToHom (extend_obj_zero_eq_last s h).symm :=
  rfl

theorem extend_with_inv_eq (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (h : diagram_step_good_condition s) :
    diagram_step_advance hinv s = s.build_combined_tower (toric_chart_step s h) hinv := by
  unfold diagram_step_advance toric_chart_step
  rw [dif_pos h]

theorem extend_with_inv_length (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (h : diagram_step_good_condition s) :
    (diagram_step_advance hinv s).length = s.length + 1 := by
  rw [extend_with_inv_eq hinv s h, concat_length_eq, toric_chart_step_length_one]

theorem extend_index_condition_iff (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (n : ℕ) :
    iterate_length_stabilized hinv s n ↔ ¬ diagram_step_good_condition (diagram_iterate hinv s n) := by
  constructor
  · intro h reduce_polynomial_identity_to_S
    have hl := extend_with_inv_length hinv (diagram_iterate hinv s n) reduce_polynomial_identity_to_S
    have h' : (diagram_step_advance hinv (diagram_iterate hinv s n)).length
        = (diagram_iterate hinv s n).length := h
    rw [hl] at h'
    omega
  · intro h
    show (diagram_step_advance hinv (diagram_iterate hinv s n)).length
        = (diagram_iterate hinv s n).length
    unfold diagram_step_advance
    rw [dif_neg h]

theorem extend_with_inv_obj_last (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (h : diagram_step_good_condition s) :
    (diagram_step_advance hinv s).obj (s.length + 1) = ideal_sheaf_blowup (diagram_step_ideal_sheaf s) := by
  have hlt : s.length < s.length + 1 := Nat.lt_succ_self s.length
  rw [extend_with_inv_eq hinv s h, concat_obj_gt_length s (toric_chart_step s h) hinv hlt]
  have he : s.length + 1 - s.length = 0 + 1 := by omega
  rw [he, extend_obj_succ_eq_proj s h 0]

theorem extend_with_inv_ideal_last (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (h : diagram_step_good_condition s) :
    (diagram_step_advance hinv s).ideal (s.length + 1) =
      (twisted_gl_map ((s.ideal s.length).comap (ideal_sheaf_blowup.proj (diagram_step_ideal_sheaf s)))
          ((diagram_step_ideal_sheaf s).comap (ideal_sheaf_blowup.proj (diagram_step_ideal_sheaf s))) m).comap
        (eqToHom (extend_with_inv_obj_last hinv s h)) := by
  have key : ∀ d : deformation_data_ideal_sheaf_smooth_resolution p I m E, d = s.build_combined_tower (toric_chart_step s h) hinv →
      ∀ hobj : d.obj (s.length + 1) = ideal_sheaf_blowup (diagram_step_ideal_sheaf s),
        d.ideal (s.length + 1) =
          (twisted_gl_map ((s.ideal s.length).comap (ideal_sheaf_blowup.proj (diagram_step_ideal_sheaf s)))
              ((diagram_step_ideal_sheaf s).comap (ideal_sheaf_blowup.proj (diagram_step_ideal_sheaf s))) m).comap (eqToHom hobj) := by
    rintro d rfl hobj
    rewrite [combined_tower_ideal_eq, boundary_succ_eq_comap, extend_ideal_one_formula]
    rfl
  exact key (diagram_step_advance hinv s) (extend_with_inv_eq hinv s h)
    (extend_with_inv_obj_last hinv s h)

private theorem extend_boundary_last_private (hinv : ideal_sheaf_data_compat_class.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (h : diagram_step_good_condition s) (d : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (hd : d = s.build_combined_tower (toric_chart_step s h) hinv)
    (e : d.obj (s.length + 1) = ideal_sheaf_blowup (diagram_step_ideal_sheaf s)) :
    d.boundary (s.length + 1) =
      List.map (fun D => D.comap (eqToHom e))
        (List.map (ideal_sheaf_data_ker_of_morphism (ideal_sheaf_blowup.proj (diagram_step_ideal_sheaf s)) (diagram_step_ideal_sheaf s))
            (s.boundary s.length) ++
          [ideal_sheaf_data_comap (ideal_sheaf_blowup.proj (diagram_step_ideal_sheaf s)) (diagram_step_ideal_sheaf s)]) := by
  subst hd
  refine Eq.trans (boundary_of_glitching s (toric_chart_step s h) hinv (s.length + 1)) ?_
  refine Eq.trans (boundary_list_succ_eq_map s (toric_chart_step s h)) ?_
  exact congrArg
    (List.map (fun D : (ideal_sheaf_blowup (diagram_step_ideal_sheaf s)).IdealSheafData => D.comap (eqToHom e)))
    (extend_boundary_one_formula s h)

theorem extend_with_inv_boundary_last (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (h : diagram_step_good_condition s) :
    (diagram_step_advance hinv s).boundary (s.length + 1) =
      List.map (fun D => D.comap (eqToHom (extend_with_inv_obj_last hinv s h)))
        (List.map (ideal_sheaf_data_ker_of_morphism (ideal_sheaf_blowup.proj (diagram_step_ideal_sheaf s)) (diagram_step_ideal_sheaf s))
            (s.boundary s.length) ++
          [ideal_sheaf_data_comap (ideal_sheaf_blowup.proj (diagram_step_ideal_sheaf s)) (diagram_step_ideal_sheaf s)]) :=
  extend_boundary_last_private hinv s h (diagram_step_advance hinv s)
    (extend_with_inv_eq hinv s h) (extend_with_inv_obj_last hinv s h)

private theorem obj_shift_compatibility (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (t : deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (i j : ℕ) (hi : s.length < i) (hj : i - s.length = j)
    (hobj : (s.tow_closure_append_def t).obj i = t.obj j) :
    s.pushout_proj_to_target t i = eqToHom hobj ≫ t.proj j ≫ s.proj s.length := by
  subst hj
  exact pushout_proj_beyond_source_length s t hi

theorem extend_one_proj_eq (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (h : diagram_step_good_condition s) :
    (diagram_step_advance hinv s).proj (s.length + 1) =
      eqToHom (extend_with_inv_obj_last hinv s h) ≫ ideal_sheaf_blowup.proj (diagram_step_ideal_sheaf s) ≫ s.proj s.length := by
  have key : ∀ d : deformation_data_ideal_sheaf_smooth_resolution p I m E, d = s.build_combined_tower (toric_chart_step s h) hinv →
      ∀ hobj : d.obj (s.length + 1) = ideal_sheaf_blowup (diagram_step_ideal_sheaf s),
        d.proj (s.length + 1) =
          eqToHom hobj ≫ ideal_sheaf_blowup.proj (diagram_step_ideal_sheaf s) ≫ s.proj s.length := by
    rintro d rfl hobj
    rewrite [combined_tower_proj_eq,
      obj_shift_compatibility s (toric_chart_step s h) (s.length + 1) 1 (by omega) (by omega)
        (pushout_obj_at_source_length_succ s (toric_chart_step s h)),
      extend_proj_one_eq_proj]
    rfl
  exact key (diagram_step_advance hinv s) (extend_with_inv_eq hinv s h)
    (extend_with_inv_obj_last hinv s h)

end deformation_data_ideal_sheaf_smooth_resolution

section h_section_15

variable {k : Type u} [Field k] {X : Scheme.{u}}

def minimal_termination_step (hinv : ideal_sheaf_data_compat_class.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) : ℕ :=
  sInf {n : ℕ | deformation_data_ideal_sheaf_smooth_resolution.iterate_length_stabilized hinv (trivial_tower_data p I m E) n}

theorem minimal_step_satisfies_predicate (hinv : ideal_sheaf_data_compat_class.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData)
    (hex : ∃ n : ℕ, deformation_data_ideal_sheaf_smooth_resolution.iterate_length_stabilized hinv (trivial_tower_data p I m E) n) :
    deformation_data_ideal_sheaf_smooth_resolution.iterate_length_stabilized hinv (trivial_tower_data p I m E) (minimal_termination_step hinv p I m E) := by
  exact Nat.sInf_mem hex

theorem below_minimal_no_termination (hinv : ideal_sheaf_data_compat_class.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (n : ℕ) (hn : n < minimal_termination_step hinv p I m E) :
    deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition
      (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n) := by
  have hn' : n < sInf {j : ℕ | deformation_data_ideal_sheaf_smooth_resolution.iterate_length_stabilized hinv (trivial_tower_data p I m E) j} := hn
  have h_not_good_condition : ¬ deformation_data_ideal_sheaf_smooth_resolution.iterate_length_stabilized hinv (trivial_tower_data p I m E) n := by
    intro hmem
    have hle : sInf {j : ℕ | deformation_data_ideal_sheaf_smooth_resolution.iterate_length_stabilized hinv (trivial_tower_data p I m E) j} ≤ n :=
      Nat.sInf_le hmem
    exact absurd hle (not_le.mpr hn')
  by_contra reduce_polynomial_identity_to_S
  exact h_not_good_condition
    ((deformation_data_ideal_sheaf_smooth_resolution.extend_index_condition_iff hinv (trivial_tower_data p I m E) n).mpr reduce_polynomial_identity_to_S)

theorem minimal_step_unique (hinv : ideal_sheaf_data_compat_class.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (n : ℕ)
    (h_not_good_condition : deformation_data_ideal_sheaf_smooth_resolution.iterate_length_stabilized hinv (trivial_tower_data p I m E) n)
    (reduce_polynomial_identity_to_S : ∀ j < n, deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition
      (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) j)) :
    minimal_termination_step hinv p I m E = n := by
  have kernel_nonzero : ∃ j : ℕ, deformation_data_ideal_sheaf_smooth_resolution.iterate_length_stabilized hinv (trivial_tower_data p I m E) j := ⟨n, h_not_good_condition⟩
  have h1 : minimal_termination_step hinv p I m E ≤ n := Nat.sInf_le h_not_good_condition
  refine le_antisymm h1 ?_
  by_contra hlt
  push Not at hlt
  have hmem : deformation_data_ideal_sheaf_smooth_resolution.iterate_length_stabilized hinv (trivial_tower_data p I m E)
      (minimal_termination_step hinv p I m E) := Nat.sInf_mem kernel_nonzero
  exact ((deformation_data_ideal_sheaf_smooth_resolution.extend_index_condition_iff hinv _ _).mp hmem) (reduce_polynomial_identity_to_S _ hlt)

theorem canonical_extension_eq_iterate (hinv : ideal_sheaf_data_compat_class.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) :
    find_stabilized_iteration hinv p I m E =
      deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E)
        (minimal_termination_step hinv p I m E) :=
  rfl

private theorem iterate_length_add {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : ideal_sheaf_data_compat_class.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (n : ℕ) :
    (∀ j < n, deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s j)) →
      (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s n).length = s.length + n := by
  induction n with
  | zero =>
      intro _
      rw [deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate_zero, Nat.add_zero]
  | succ n ih =>
      intro reduce_polynomial_identity_to_S
      have h2 : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s n) :=
        reduce_polynomial_identity_to_S n (Nat.lt_succ_self n)
      have h1 := ih (fun j hj => reduce_polynomial_identity_to_S j (Nat.lt_succ_of_lt hj))
      have e1 : (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s (n + 1)).length
          = (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s n).length + 1 := by
        rw [deformation_data_ideal_sheaf_smooth_resolution.iterate_step_recurrence,
          deformation_data_ideal_sheaf_smooth_resolution.extend_with_inv_length hinv _ h2]
      omega

theorem canonical_extension_length (hinv : ideal_sheaf_data_compat_class.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) :
    (find_stabilized_iteration hinv p I m E).length = minimal_termination_step hinv p I m E := by
  have h := iterate_length_add hinv (trivial_tower_data p I m E)
    (minimal_termination_step hinv p I m E)
    (fun j hj => below_minimal_no_termination hinv p I m E j hj)
  rw [canonical_extension_eq_iterate, h, trivial_tower_length_zero_ideal_sheaf_smooth_resolution_2, Nat.zero_add]

private theorem extend_agrees_up_to_length {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : ideal_sheaf_data_compat_class.{u})
    (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) (hi : i ≤ d.length) :
    (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d).obj i = d.obj i := by
  by_cases h : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition d
  · rw [deformation_data_ideal_sheaf_smooth_resolution.extend_with_inv_eq hinv d h]
    exact deformation_data_ideal_sheaf_smooth_resolution.concat_obj_leq_length d (deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h) hinv hi
  · have hs : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d = d := by
      unfold deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance
      rw [dif_neg h]
    rw [hs]

private theorem extend_length_ge {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : ideal_sheaf_data_compat_class.{u})
    (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) :
    d.length ≤ (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d).length := by
  by_cases h : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition d
  · rw [deformation_data_ideal_sheaf_smooth_resolution.extend_with_inv_length hinv d h]
    omega
  · have hs : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d = d := by
      unfold deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance
      rw [dif_neg h]
    exact le_of_eq (by rw [hs])

private theorem iterate_length_and_agreement {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : ideal_sheaf_data_compat_class.{u})
    (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (j : ℕ) :
    d.length ≤ (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv d j).length ∧
      ∀ i ≤ d.length, (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv d j).obj i = d.obj i := by
  induction j with
  | zero =>
      refine ⟨?_, ?_⟩
      · exact le_of_eq (by rw [deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate_zero])
      · intro i _
        rw [deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate_zero]
  | succ j ih =>
      refine ⟨?_, ?_⟩
      · refine le_trans ih.1 ?_
        rw [deformation_data_ideal_sheaf_smooth_resolution.iterate_step_recurrence]
        exact extend_length_ge hinv (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv d j)
      · intro i hi
        rw [deformation_data_ideal_sheaf_smooth_resolution.iterate_step_recurrence,
          extend_agrees_up_to_length hinv (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv d j) i
            (le_trans hi ih.1)]
        exact ih.2 i hi

private theorem iterate_add_compose {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : ideal_sheaf_data_compat_class.{u})
    (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (a b : ℕ) :
    deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv d (a + b) =
      deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv d a) b := by
  induction b with
  | zero => rw [Nat.add_zero, deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate_zero]
  | succ b ih =>
      rw [← Nat.add_assoc, deformation_data_ideal_sheaf_smooth_resolution.iterate_step_recurrence,
        deformation_data_ideal_sheaf_smooth_resolution.iterate_step_recurrence, ih]

theorem canonical_extension_obj_at_n (hinv : ideal_sheaf_data_compat_class.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ minimal_termination_step hinv p I m E) :
    (find_stabilized_iteration hinv p I m E).obj n =
      (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n).obj
        (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n).length := by
  have hlen : (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n).length = n := by
    have h := iterate_length_add hinv (trivial_tower_data p I m E) n
      (fun j hj => below_minimal_no_termination hinv p I m E j (lt_of_lt_of_le hj hn))
    rw [trivial_tower_length_zero_ideal_sheaf_smooth_resolution_2, Nat.zero_add] at h
    exact h
  rw [hlen]
  have hsplit : minimal_termination_step hinv p I m E = n + (minimal_termination_step hinv p I m E - n) := by
    omega
  rw [canonical_extension_eq_iterate, hsplit, iterate_add_compose hinv (trivial_tower_data p I m E) n
    (minimal_termination_step hinv p I m E - n)]
  exact (iterate_length_and_agreement hinv
    (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n)
    (minimal_termination_step hinv p I m E - n)).2 n (le_of_eq hlen.symm)

private theorem comap_eq_to_hom_roundtrip {V W : Scheme.{u}} (h : V = W)
    (J : W.IdealSheafData) :
    (J.comap (eqToHom h)).comap (eqToHom h.symm) = J := by
  subst h
  simp

private theorem iterate_step_relation {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (j : ℕ) :
    (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s j).diagram_prefix_relation
      (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s (j + 1)) := by
  by_cases h : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s j)
  · rw [deformation_data_ideal_sheaf_smooth_resolution.iterate_step_recurrence,
      deformation_data_ideal_sheaf_smooth_resolution.extend_with_inv_eq hinv _ h]
    exact deformation_data_ideal_sheaf_smooth_resolution.extend_via_inverse _ _ hinv
  · have hs : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s j)
        = deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s j := by
      unfold deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance
      rw [dif_neg h]
    rw [deformation_data_ideal_sheaf_smooth_resolution.iterate_step_recurrence, hs]
    exact deformation_data_ideal_sheaf_smooth_resolution.diagram_prefix_relation.Le_refl _

private theorem chain_relation_preserved {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) {i j : ℕ} (hij : i ≤ j) :
    (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s i).diagram_prefix_relation
      (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s j) := by
  induction j with
  | zero =>
      obtain rfl : i = 0 := Nat.le_zero.mp hij
      exact deformation_data_ideal_sheaf_smooth_resolution.diagram_prefix_relation.Le_refl _
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hij with h | h
      · subst h
        exact deformation_data_ideal_sheaf_smooth_resolution.diagram_prefix_relation.Le_refl _
      · exact (ih (Nat.lt_succ_iff.mp h)).trans (iterate_step_relation hinv s n)

private theorem ideal_comap_eq_to_hom {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (A B : deformation_data_ideal_sheaf_smooth_resolution p I m E) (n : ℕ) (hlen : A.length = n)
    (hpre : A.diagram_prefix_relation B) (hobj : B.obj n = A.obj A.length) :
    B.ideal n = (A.ideal A.length).comap (eqToHom hobj) := by
  subst hlen
  rw [hpre.ideal_eq A.length le_rfl]
  exact (comap_eq_to_hom_roundtrip (hpre.obj_eq A.length le_rfl) (B.ideal A.length)).symm

theorem ideal_of_extended_chain (hinv : ideal_sheaf_data_compat_class.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ minimal_termination_step hinv p I m E) :
    (find_stabilized_iteration hinv p I m E).ideal n =
      ((deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n).ideal
          (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n).length).comap
        (eqToHom (canonical_extension_obj_at_n hinv p I m E n hn)) := by
  have reduce_polynomial_identity_to_S : ∀ j < n, deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition
      (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) j) :=
    fun j hj => below_minimal_no_termination hinv p I m E j (lt_of_lt_of_le hj hn)
  have hlen : (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n).length = n := by
    rw [iterate_length_add hinv (trivial_tower_data p I m E) n reduce_polynomial_identity_to_S,
      trivial_tower_length_zero_ideal_sheaf_smooth_resolution_2, Nat.zero_add]
  have hpre : (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n).diagram_prefix_relation
      (find_stabilized_iteration hinv p I m E) := by
    rw [canonical_extension_eq_iterate]
    exact chain_relation_preserved hinv (trivial_tower_data p I m E) hn
  exact ideal_comap_eq_to_hom
    (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n)
    (find_stabilized_iteration hinv p I m E) n hlen hpre (canonical_extension_obj_at_n hinv p I m E n hn)

private theorem comap_eq_to_hom_id {Y : Scheme.{u}} (q : Y = Y) (Z : Y.IdealSheafData) :
    Z.comap (eqToHom q) = Z := by
  simp

private theorem map_comap_eq_to_hom_id {Y : Scheme.{u}} (q : Y = Y) (L : List Y.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom q)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ih, comap_eq_to_hom_id]

private theorem comap_eq_to_hom_trans {A B C : Scheme.{u}} (hAB : A = B) (hBC : B = C) (hAC : A = C)
    (D : C.IdealSheafData) :
    (D.comap (eqToHom hBC)).comap (eqToHom hAB) = D.comap (eqToHom hAC) := by
  cases hAB
  cases hBC
  simp only [comap_eq_to_hom_id]

private theorem list_map_comap_assoc {A B C : Scheme.{u}} (hAB : A = B) (hBC : B = C)
    (hAC : A = C) (L : List C.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap (eqToHom hAB))
        (List.map (fun D : C.IdealSheafData => D.comap (eqToHom hBC)) L)
      = List.map (fun D : C.IdealSheafData => D.comap (eqToHom hAC)) L := by
  induction L with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih, comap_eq_to_hom_trans hAB hBC hAC]

private theorem boundary_comap_eq_to_hom (hinv : ideal_sheaf_data_compat_class.{u})
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (h : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition s) (i : ℕ) (hi : i ≤ s.length)
    (ho : (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv s).obj i = s.obj i) :
    (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv s).boundary i =
      List.map (fun D => D.comap (eqToHom ho)) (s.boundary i) := by
  have key : ∀ d : deformation_data_ideal_sheaf_smooth_resolution p I m E,
      d = s.build_combined_tower (deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step s h) hinv →
      ∀ ho' : d.obj i = s.obj i,
        d.boundary i = List.map (fun D => D.comap (eqToHom ho')) (s.boundary i) := by
    rintro d rfl ho'
    refine Eq.trans
      (deformation_data_ideal_sheaf_smooth_resolution.boundary_of_glitching s (deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step s h) hinv i) ?_
    exact deformation_data_ideal_sheaf_smooth_resolution.boundary_list_le_length s (deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step s h) hi
  exact key (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv s)
    (deformation_data_ideal_sheaf_smooth_resolution.extend_with_inv_eq hinv s h) ho

private theorem boundary_comap_inductive (hinv : ideal_sheaf_data_compat_class.{u})
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) (hi : i ≤ s.length) (d : ℕ) :
    (∀ j < d, deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s j)) →
      ∀ ho : (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s d).obj i = s.obj i,
        (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s d).boundary i =
          List.map (fun D => D.comap (eqToHom ho)) (s.boundary i) := by
  induction d with
  | zero =>
      intro _ ho
      exact (map_comap_eq_to_hom_id ho (s.boundary i)).symm
  | succ d ih =>
      intro reduce_polynomial_identity_to_S ho
      have h2 : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s d) :=
        reduce_polynomial_identity_to_S d (Nat.lt_succ_self d)
      have hlen : (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s d).length = s.length + d :=
        iterate_length_add hinv s d (fun j hj => reduce_polynomial_identity_to_S j (Nat.lt_succ_of_lt hj))
      have hi' : i ≤ (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s d).length := by omega
      have h_diagram_advance : (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv
            (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s d)).obj i
          = (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s d).obj i :=
        extend_agrees_up_to_length hinv (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s d) i hi'
      have h_diagram_obj_eq : (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s d).obj i = s.obj i :=
        Eq.trans h_diagram_advance.symm ho
      have h_convex_bound := boundary_comap_eq_to_hom hinv
        (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv s d) h2 i hi' h_diagram_advance
      have decay_bounds := ih (fun j hj => reduce_polynomial_identity_to_S j (Nat.lt_succ_of_lt hj)) h_diagram_obj_eq
      exact Eq.trans h_convex_bound
        (Eq.trans (congrArg (List.map (fun D => D.comap (eqToHom h_diagram_advance))) decay_bounds)
          (list_map_comap_assoc h_diagram_advance h_diagram_obj_eq ho (s.boundary i)))

private theorem boundary_comap_length_eq
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (d t : deformation_data_ideal_sheaf_smooth_resolution p I m E) (n L : ℕ) (hL : L = n)
    (hb : ∀ ho : d.obj n = t.obj n,
      d.boundary n = List.map (fun D => D.comap (eqToHom ho)) (t.boundary n))
    (H : d.obj n = t.obj L) :
    d.boundary n = List.map (fun D => D.comap (eqToHom H)) (t.boundary L) := by
  subst hL
  exact hb H

theorem boundary_of_extended_chain_ideal_sheaf_smooth_resolution (hinv : ideal_sheaf_data_compat_class.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ minimal_termination_step hinv p I m E) :
    (find_stabilized_iteration hinv p I m E).boundary n =
      List.map (fun D => D.comap (eqToHom (canonical_extension_obj_at_n hinv p I m E n hn)))
        ((deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n).boundary
          (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n).length) := by
  have h_good_condition : ∀ j < n, deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition
      (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) j) :=
    fun j hj => below_minimal_no_termination hinv p I m E j (lt_of_lt_of_le hj hn)
  have hlen : (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n).length = n := by
    rw [iterate_length_add hinv (trivial_tower_data p I m E) n h_good_condition,
      trivial_tower_length_zero_ideal_sheaf_smooth_resolution_2, Nat.zero_add]
  have h1 : n + (minimal_termination_step hinv p I m E - n) = minimal_termination_step hinv p I m E := by omega
  have hseq : find_stabilized_iteration hinv p I m E =
      deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv
        (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n)
        (minimal_termination_step hinv p I m E - n) := by
    have h2 : deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E)
        (n + (minimal_termination_step hinv p I m E - n))
        = deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv
            (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n)
            (minimal_termination_step hinv p I m E - n) :=
      iterate_add_compose hinv (trivial_tower_data p I m E) n (minimal_termination_step hinv p I m E - n)
    rw [h1] at h2
    exact Eq.trans (canonical_extension_eq_iterate hinv p I m E) h2
  have diagram_good : ∀ j < minimal_termination_step hinv p I m E - n, deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition
      (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv
        (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n) j) := by
    intro j hj
    have h3 : deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv
        (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n) j
        = deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) (n + j) :=
      (iterate_add_compose hinv (trivial_tower_data p I m E) n j).symm
    rw [h3]
    exact below_minimal_no_termination hinv p I m E (n + j) (by omega)
  have key : ∀ d : deformation_data_ideal_sheaf_smooth_resolution p I m E,
      d = deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv
            (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n)
            (minimal_termination_step hinv p I m E - n) →
      ∀ ho : d.obj n = (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n).obj n,
        d.boundary n = List.map (fun D => D.comap (eqToHom ho))
          ((deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n).boundary n) := by
    rintro d rfl ho
    exact boundary_comap_inductive hinv
      (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n) n (by omega)
      (minimal_termination_step hinv p I m E - n) diagram_good ho
  exact boundary_comap_length_eq (find_stabilized_iteration hinv p I m E)
    (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n) n
    (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n).length hlen
    (key (find_stabilized_iteration hinv p I m E) hseq) (canonical_extension_obj_at_n hinv p I m E n hn)

private theorem center_independent_of_construction {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (t : deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : ideal_sheaf_data_compat_class.{u}) (i : ℕ) :
    (s.build_combined_tower t hinv).center i = (s.tow_closure_append_def t).center i :=
  rfl

private theorem center_comap_eq_to_hom {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : ideal_sheaf_data_compat_class.{u})
    (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) (hi : i < d.length)
    (e : (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d).obj i = d.obj i) :
    (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d).center i = (d.center i).comap (eqToHom e) := by
  by_cases h : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition d
  · have key : ∀ D : deformation_data_ideal_sheaf_smooth_resolution p I m E,
        D = d.build_combined_tower (deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h) hinv →
        ∀ scaled_product_param : D.obj i = d.obj i, D.center i = (d.center i).comap (eqToHom scaled_product_param) := by
      rintro D rfl scaled_product_param
      refine Eq.trans
        (center_independent_of_construction d (deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h) hinv i) ?_
      exact deformation_data_ideal_sheaf_smooth_resolution.pushout_center_below_source_length d (deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h) hi
    exact key (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d)
      (deformation_data_ideal_sheaf_smooth_resolution.extend_with_inv_eq hinv d h) e
  · have hs : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d = d := by
      unfold deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance
      rw [dif_neg h]
    have key : ∀ D : deformation_data_ideal_sheaf_smooth_resolution p I m E, D = d →
        ∀ scaled_product_param : D.obj i = d.obj i, D.center i = (d.center i).comap (eqToHom scaled_product_param) := by
      rintro D rfl scaled_product_param
      exact (comap_eq_to_hom_id scaled_product_param _).symm
    exact key (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d) hs e

private theorem center_comap_subchain {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : ideal_sheaf_data_compat_class.{u})
    (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) (hi : i < d.length) (j : ℕ) :
    ∀ e : (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv d j).obj i = d.obj i,
      (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv d j).center i = (d.center i).comap (eqToHom e) := by
  induction j with
  | zero =>
      intro e
      exact (comap_eq_to_hom_id e (d.center i)).symm
  | succ j ih =>
      intro e
      have e2 : (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv d j).obj i = d.obj i :=
        (iterate_length_and_agreement hinv d j).2 i (le_of_lt hi)
      have hij : i < (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv d j).length :=
        lt_of_lt_of_le hi (iterate_length_and_agreement hinv d j).1
      have e1 : (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv
            (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv d j)).obj i
          = (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv d j).obj i :=
        extend_agrees_up_to_length hinv (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv d j) i (le_of_lt hij)
      refine Eq.trans
        (center_comap_eq_to_hom hinv (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv d j) i hij e1) ?_
      rw [ih e2]
      exact comap_eq_to_hom_trans e1 e2 e (d.center i)

private theorem center_terminal_comap {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : ideal_sheaf_data_compat_class.{u})
    (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (h : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition d) (i : ℕ) (hi : i = d.length)
    (e : (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d).obj i = d.obj d.length) :
    (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d).center i =
      (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_ideal_sheaf d).comap (eqToHom e) := by
  subst hi
  have key : ∀ D : deformation_data_ideal_sheaf_smooth_resolution p I m E,
      D = d.build_combined_tower (deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h) hinv →
      ∀ scaled_product_param : D.obj d.length = d.obj d.length,
        D.center d.length = (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_ideal_sheaf d).comap (eqToHom scaled_product_param) := by
    rintro D rfl scaled_product_param
    have hc : (d.tow_closure_append_def (deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h)).obj d.length
        = d.obj d.length :=
      deformation_data_ideal_sheaf_smooth_resolution.tow_closure_append_obj_le_length d (deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h) (le_refl d.length)
    have eval_rename_sum_inr_eq_aeval_map : (d.tow_closure_append_def (deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h)).obj d.length
        = (deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h).obj 0 :=
      hc.trans (deformation_data_ideal_sheaf_smooth_resolution.extend_obj_zero_eq_last d h).symm
    have s1 : (d.build_combined_tower (deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h) hinv).center d.length
        = (((deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h).center 0).comap
            (deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h).isoZero.inv).comap (eqToHom hc) :=
      deformation_data_ideal_sheaf_smooth_resolution.pushout_center_at_source_length d (deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h)
    have s2 : (((deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h).center 0).comap
            (deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h).isoZero.inv).comap (eqToHom hc)
        = (((deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h).center 0).comap
            (eqToHom (deformation_data_ideal_sheaf_smooth_resolution.extend_obj_zero_eq_last d h).symm)).comap (eqToHom hc) := by
      rw [deformation_data_ideal_sheaf_smooth_resolution.extend_iso_zero_inv]
    have main_theorem_chain_2_main_implication_chains : (((deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h).center 0).comap
                                                      (eqToHom (deformation_data_ideal_sheaf_smooth_resolution.extend_obj_zero_eq_last d h).symm)).comap (eqToHom hc)
        = ((deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h).center 0).comap (eqToHom eval_rename_sum_inr_eq_aeval_map) :=
      comap_eq_to_hom_trans hc (deformation_data_ideal_sheaf_smooth_resolution.extend_obj_zero_eq_last d h).symm eval_rename_sum_inr_eq_aeval_map
        ((deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h).center 0)
    have main_theorem_chain_3_main_implication_chains : ((deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step d h).center 0).comap (eqToHom eval_rename_sum_inr_eq_aeval_map)
        = (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_ideal_sheaf d).comap (eqToHom scaled_product_param) := by
      rw [deformation_data_ideal_sheaf_smooth_resolution.extend_center_zero_eq_center]
      rfl
    exact s1.trans (s2.trans (main_theorem_chain_2_main_implication_chains.trans main_theorem_chain_3_main_implication_chains))
  exact key (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d)
    (deformation_data_ideal_sheaf_smooth_resolution.extend_with_inv_eq hinv d h) e

private theorem center_terminal_length_eq {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : ideal_sheaf_data_compat_class.{u})
    (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (n : ℕ) (hlen : d.length = n)
    (h : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition d) (r : ℕ) (D : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (hD : D = deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d) r)
    (scaled_product_param : D.obj n = d.obj d.length) :
    D.center n = (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_ideal_sheaf d).comap (eqToHom scaled_product_param) := by
  subst hD
  have l_ne_one : (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d).length = n + 1 := by
    rw [deformation_data_ideal_sheaf_smooth_resolution.extend_with_inv_length hinv d h, hlen]
  have hn1 : n < (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d).length := by omega
  have e1 : (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv
        (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d) r).obj n
      = (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d).obj n :=
    (iterate_length_and_agreement hinv (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d) r).2 n
      (le_of_lt hn1)
  have h_diagram_obj : (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d).obj n = d.obj d.length :=
    (extend_agrees_up_to_length hinv d n (le_of_eq hlen.symm)).trans (congrArg d.obj hlen.symm)
  rw [center_comap_subchain hinv (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv d) n hn1 r e1,
    center_terminal_comap hinv d h n hlen.symm h_diagram_obj]
  exact comap_eq_to_hom_trans e1 h_diagram_obj scaled_product_param (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_ideal_sheaf d)

theorem center_eq_comap_of_lt (hinv : ideal_sheaf_data_compat_class.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n < minimal_termination_step hinv p I m E) :
    (find_stabilized_iteration hinv p I m E).center n =
      (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_ideal_sheaf
          (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n)).comap
        (eqToHom (canonical_extension_obj_at_n hinv p I m E n (Nat.le_of_lt hn))) := by
  have hlen : (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n).length = n := by
    have h := iterate_length_add hinv (trivial_tower_data p I m E) n
      (fun j hj => below_minimal_no_termination hinv p I m E j (lt_trans hj hn))
    rw [trivial_tower_length_zero_ideal_sheaf_smooth_resolution_2, Nat.zero_add] at h
    exact h
  have reduce_polynomial_identity_to_S : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition
      (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n) :=
    below_minimal_no_termination hinv p I m E n hn
  have hsplit : minimal_termination_step hinv p I m E
      = (n + 1) + (minimal_termination_step hinv p I m E - (n + 1)) := by
    omega
  have h1 : deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E)
        (minimal_termination_step hinv p I m E)
      = deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E)
          ((n + 1) + (minimal_termination_step hinv p I m E - (n + 1))) := by
    rw [← hsplit]
  have hseq : find_stabilized_iteration hinv p I m E =
      deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv
        (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv
          (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n))
        (minimal_termination_step hinv p I m E - (n + 1)) := by
    rw [canonical_extension_eq_iterate, h1,
      iterate_add_compose hinv (trivial_tower_data p I m E) (n + 1)
        (minimal_termination_step hinv p I m E - (n + 1)),
      deformation_data_ideal_sheaf_smooth_resolution.iterate_step_recurrence]
  exact center_terminal_length_eq hinv
    (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E) n) n
    hlen reduce_polynomial_identity_to_S (minimal_termination_step hinv p I m E - (n + 1)) (find_stabilized_iteration hinv p I m E) hseq
    (canonical_extension_obj_at_n hinv p I m E n (Nat.le_of_lt hn))

end h_section_15

namespace deformation_data_ideal_sheaf_smooth_resolution

section diophantine_sieve_existence

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def minimal_index (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) : ℕ :=
  sInf {n : ℕ | iterate_length_stabilized hinv s n}

theorem minimal_index_def (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) :
    minimal_index hinv s = sInf {n : ℕ | iterate_length_stabilized hinv s n} :=
  rfl

def next_truncation (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) :
    deformation_data_ideal_sheaf_smooth_resolution p I m E :=
  diagram_iterate hinv s (minimal_index hinv s)

theorem next_truncation_def (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) :
    next_truncation hinv s = diagram_iterate hinv s (minimal_index hinv s) :=
  rfl

theorem top_implies_not_special (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (h : diagram_step_ideal_sheaf s = ⊤) : ¬ diagram_step_good_condition s :=
  fun hs => hs.1 h

theorem minimal_index_zero_if_not_special (hinv : ideal_sheaf_data_compat_class.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (h : ¬ diagram_step_good_condition s) : minimal_index hinv s = 0 := by
  have h0 : iterate_length_stabilized hinv s 0 := (extend_index_condition_iff hinv s 0).mpr h
  show sInf {n : ℕ | iterate_length_stabilized hinv s n} = 0
  exact Nat.le_zero.mp (Nat.sInf_le h0)

theorem next_truncation_id_if_not_special (hinv : ideal_sheaf_data_compat_class.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (h : ¬ diagram_step_good_condition s) : next_truncation hinv s = s := by
  have h0 : minimal_index hinv s = 0 := minimal_index_zero_if_not_special hinv s h
  show diagram_iterate hinv s (minimal_index hinv s) = s
  rw [h0, diagram_iterate_zero]

theorem next_truncation_id_if_top (hinv : ideal_sheaf_data_compat_class.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (h : diagram_step_ideal_sheaf s = ⊤) : next_truncation hinv s = s :=
  next_truncation_id_if_not_special hinv s (top_implies_not_special s h)

private theorem truncation_shift (hinv : ideal_sheaf_data_compat_class.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (j : ℕ) :
    diagram_iterate hinv (diagram_step_advance hinv s) j = diagram_iterate hinv s (j + 1) := by
  induction j with
  | zero =>
      show diagram_step_advance hinv s = diagram_iterate hinv s (0 + 1)
      rw [iterate_step_recurrence, diagram_iterate_zero]
  | succ j ih =>
      have h1 : diagram_iterate hinv (diagram_step_advance hinv s) (j + 1)
          = diagram_step_advance hinv (diagram_iterate hinv (diagram_step_advance hinv s) j) :=
        iterate_step_recurrence hinv (diagram_step_advance hinv s) j
      have h2 : diagram_iterate hinv s (j + 1 + 1)
          = diagram_step_advance hinv (diagram_iterate hinv s (j + 1)) :=
        iterate_step_recurrence hinv s (j + 1)
      rw [h1, h2, ih]

private theorem predicate_shift_tower_step_data_construction (hinv : ideal_sheaf_data_compat_class.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (j : ℕ) :
    iterate_length_stabilized hinv (diagram_step_advance hinv s) j ↔ iterate_length_stabilized hinv s (j + 1) := by
  have e1 : diagram_iterate hinv (diagram_step_advance hinv s) (j + 1)
      = diagram_iterate hinv s (j + 1 + 1) :=
    truncation_shift hinv s (j + 1)
  have e2 : diagram_iterate hinv (diagram_step_advance hinv s) j
      = diagram_iterate hinv s (j + 1) := truncation_shift hinv s j
  show (diagram_iterate hinv (diagram_step_advance hinv s) (j + 1)).length
      = (diagram_iterate hinv (diagram_step_advance hinv s) j).length ↔
    (diagram_iterate hinv s (j + 1 + 1)).length = (diagram_iterate hinv s (j + 1)).length
  rw [e1, e2]

theorem next_truncation_predecessor (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (h : diagram_step_good_condition s) (hex : ∃ n : ℕ, iterate_length_stabilized hinv s n) :
    next_truncation hinv s = next_truncation hinv (diagram_step_advance hinv s) := by
  have hmem : iterate_length_stabilized hinv s (minimal_index hinv s) := Nat.sInf_mem hex
  have kernel_nonzero : minimal_index hinv s ≠ 0 := by
    intro h0
    have h1 : ¬ diagram_step_good_condition (diagram_iterate hinv s (minimal_index hinv s)) :=
      (extend_index_condition_iff hinv s (minimal_index hinv s)).mp hmem
    rw [h0] at h1
    exact h1 h
  have hN : minimal_index hinv s = (minimal_index hinv s - 1) + 1 := by omega
  have tau_maps_into_o : iterate_length_stabilized hinv s ((minimal_index hinv s - 1) + 1) := by
    rw [← hN]
    exact hmem
  have iterate_stabilized : iterate_length_stabilized hinv (diagram_step_advance hinv s) (minimal_index hinv s - 1) :=
    (predicate_shift_tower_step_data_construction hinv s (minimal_index hinv s - 1)).mpr tau_maps_into_o
  have padic_val_bound : minimal_index hinv (diagram_step_advance hinv s) ≤ minimal_index hinv s - 1 :=
    Nat.sInf_le iterate_stabilized
  have exists_entropy_bound : ∃ j : ℕ, iterate_length_stabilized hinv (diagram_step_advance hinv s) j :=
    ⟨minimal_index hinv s - 1, iterate_stabilized⟩
  have pair_in_set : iterate_length_stabilized hinv (diagram_step_advance hinv s) (minimal_index hinv (diagram_step_advance hinv s)) :=
    Nat.sInf_mem exists_entropy_bound
  have h_iterate_stabilized : iterate_length_stabilized hinv s (minimal_index hinv (diagram_step_advance hinv s) + 1) :=
    (predicate_shift_tower_step_data_construction hinv s (minimal_index hinv (diagram_step_advance hinv s))).mp
      pair_in_set
  have h_card_sum_2 : minimal_index hinv s ≤ minimal_index hinv (diagram_step_advance hinv s) + 1 :=
    Nat.sInf_le h_iterate_stabilized
  have q_exists : minimal_index hinv (diagram_step_advance hinv s) = minimal_index hinv s - 1 := by omega
  show diagram_iterate hinv s (minimal_index hinv s)
      = diagram_iterate hinv (diagram_step_advance hinv s) (minimal_index hinv (diagram_step_advance hinv s))
  rw [q_exists, truncation_shift hinv s (minimal_index hinv s - 1), ← hN]

theorem next_truncation_step (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (h : diagram_step_good_condition s) (hex : ∃ n : ℕ, iterate_length_stabilized hinv s n) :
    next_truncation hinv s = next_truncation hinv (s.build_combined_tower (toric_chart_step s h) hinv) := by
  rw [← extend_with_inv_eq hinv s h]
  exact next_truncation_predecessor hinv s h hex

theorem next_truncation_decreasing (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) :
    s.diagram_prefix_relation (next_truncation hinv s) := by
  rw [next_truncation_def]
  have h := chain_relation_preserved hinv s (Nat.zero_le (minimal_index hinv s))
  rwa [diagram_iterate_zero] at h

end diophantine_sieve_existence

end deformation_data_ideal_sheaf_smooth_resolution

section h_section_20

variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem bound_eq_minimal_index (hinv : ideal_sheaf_data_compat_class.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    minimal_termination_step hinv p I m E =
      deformation_data_ideal_sheaf_smooth_resolution.minimal_index hinv (trivial_tower_data p I m E) :=
  rfl

theorem center_eq_next_truncation (hinv : ideal_sheaf_data_compat_class.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    find_stabilized_iteration hinv p I m E =
      deformation_data_ideal_sheaf_smooth_resolution.next_truncation hinv (trivial_tower_data p I m E) :=
  rfl

theorem ideal_sheaf_refinement_eq_composition (hinv : ideal_sheaf_data_compat_class.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition (trivial_tower_data p I m E))
    (hex : ∃ n : ℕ, deformation_data_ideal_sheaf_smooth_resolution.iterate_length_stabilized hinv (trivial_tower_data p I m E) n) :
    find_stabilized_iteration hinv p I m E =
      deformation_data_ideal_sheaf_smooth_resolution.next_truncation hinv
        ((trivial_tower_data p I m E).build_combined_tower
          (deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step (trivial_tower_data p I m E) h) hinv) := by
  rw [center_eq_next_truncation]
  exact deformation_data_ideal_sheaf_smooth_resolution.next_truncation_step hinv (trivial_tower_data p I m E) h hex

theorem ideal_sheaf_data_refinement_eq_self_neg (hinv : ideal_sheaf_data_compat_class.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : ¬ deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition (trivial_tower_data p I m E)) :
    find_stabilized_iteration hinv p I m E = trivial_tower_data p I m E := by
  rw [center_eq_next_truncation]
  exact deformation_data_ideal_sheaf_smooth_resolution.next_truncation_id_if_not_special hinv (trivial_tower_data p I m E) h

theorem ideal_sheaf_data_refinement_eq_self_top (hinv : ideal_sheaf_data_compat_class.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_ideal_sheaf (trivial_tower_data p I m E) = ⊤) :
    find_stabilized_iteration hinv p I m E = trivial_tower_data p I m E :=
  ideal_sheaf_data_refinement_eq_self_neg hinv p I m E
    (deformation_data_ideal_sheaf_smooth_resolution.top_implies_not_special (trivial_tower_data p I m E) h)

end h_section_20

end ideal_sheaf_smooth_resolution

end
