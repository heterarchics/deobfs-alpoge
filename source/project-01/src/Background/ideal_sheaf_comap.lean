import Mathlib
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_cover_invariants
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem comap_eq_to_hom_id {X : Scheme.{u}} (h : X = X) (J : X.IdealSheafData) :
    J.comap (eqToHom h) = J := by
  simp

private theorem ideal_sheaf_comap_trans_eq_to_hom {X Y Z : Scheme.{u}} (h1 : X = Y) (h2 : Y = Z)
    (J : Z.IdealSheafData) :
    (J.comap (eqToHom h2)).comap (eqToHom h1) = J.comap (eqToHom (h1.trans h2)) := by
  subst h1
  subst h2
  simp

private theorem map_comap_eq_to_hom_id {X : Scheme.{u}} (h : X = X) (L : List X.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ih, comap_eq_to_hom_id]

private theorem list_map_comap_eq_to_hom_trans {X Y Z : Scheme.{u}} (h1 : X = Y) (h2 : Y = Z)
    (L : List Z.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h1)) (List.map (fun D => D.comap (eqToHom h2)) L)
      = List.map (fun D => D.comap (eqToHom (h1.trans h2))) L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, ih, ideal_sheaf_comap_trans_eq_to_hom]

private theorem scheme_morphism_eq_to_hom_swap {A B C : Scheme.{u}} (f : A ⟶ C) (g : B ⟶ C) (h : A = B)
    (hg : g = eqToHom h.symm ≫ f) : f = eqToHom h ≫ g := by
  subst h
  simp only [eqToHom_refl, Category.id_comp] at hg ⊢
  exact hg.symm

private theorem center_comap_eq_to_hom_of_eq {X : Scheme.{u}} {d d' : scheme_tower X} (hd : d = d')
    (i : ℕ) (hobj : d.obj i = d'.obj i) :
    d.center i = (d'.center i).comap (eqToHom hobj) := by
  subst hd
  exact (comap_eq_to_hom_id hobj _).symm

private theorem map_commutes_eq_to_hom_of_eq {X : Scheme.{u}} {d d' : scheme_tower X} (hd : d = d')
    (i : ℕ) (h0 : d.obj i = d'.obj i) (h1 : d.obj (i + 1) = d'.obj (i + 1)) :
    d.map i ≫ eqToHom h0 = eqToHom h1 ≫ d'.map i := by
  subst hd
  simp

private theorem eq_to_hom_morphism_composition {A B A' B' A'' B'' : Scheme.{u}}
    (f : A ⟶ B) (M : A'' ⟶ B'') (N : A' ⟶ B')
    (c0 : B'' = B') (c1 : A'' = A') (a : A' = A) (b : B = B')
    (kernel_preservation_bounded_height_polynomials_and_eigenform_exi : B = B'') (hi1 : A = A'')
    (chart_map_fderiv_chain_rule : M ≫ eqToHom c0 = eqToHom c1 ≫ N)
    (L : N = eqToHom a ≫ f ≫ eqToHom b) :
    f ≫ eqToHom kernel_preservation_bounded_height_polynomials_and_eigenform_exi = eqToHom hi1 ≫ M := by
  subst b
  subst c0
  subst a
  subst c1
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at chart_map_fderiv_chain_rule L ⊢
  exact L.symm.trans chart_map_fderiv_chain_rule.symm

namespace deformation_data_ideal_sheaf_smooth_resolution

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

structure diagram_prefix_relation (s t : deformation_data_ideal_sheaf_smooth_resolution p I m E) : Prop where
  length_le : s.length ≤ t.length
  obj_eq : ∀ i ≤ s.length, s.obj i = t.obj i
  proj_eq : ∀ (i : ℕ) (hi : i ≤ s.length), s.proj i = eqToHom (obj_eq i hi) ≫ t.proj i
  ideal_eq : ∀ (i : ℕ) (hi : i ≤ s.length),
    s.ideal i = (t.ideal i).comap (eqToHom (obj_eq i hi))
  aeval_gj_formula : ∀ (i : ℕ) (hi : i ≤ s.length),
    s.boundary i = List.map (fun D => D.comap (eqToHom (obj_eq i hi))) (t.boundary i)
  center_eq : ∀ (i : ℕ) (hi : i < s.length),
    s.center i = (t.center i).comap (eqToHom (obj_eq i (Nat.le_of_lt hi)))
  map_eq : ∀ (i : ℕ) (hi : i < s.length),
    s.map i ≫ eqToHom (obj_eq i (Nat.le_of_lt hi)) =
      eqToHom (obj_eq (i + 1) (Nat.succ_le_of_lt hi)) ≫ t.map i

theorem diagram_prefix_relation.Le_refl (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) : s.diagram_prefix_relation s := by
  refine ⟨le_rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp
  · intro i hi
    exact (comap_eq_to_hom_id _ _).symm
  · intro i hi
    exact (map_comap_eq_to_hom_id _ _).symm
  · intro i hi
    exact (comap_eq_to_hom_id _ _).symm
  · intro i hi
    simp

theorem diagram_prefix_relation.trans {s t r : deformation_data_ideal_sheaf_smooth_resolution p I m E} (h : s.diagram_prefix_relation t)
    (h' : t.diagram_prefix_relation r) : s.diagram_prefix_relation r := by
  have hlen : s.length ≤ t.length := h.length_le
  have hobj : ∀ i ≤ s.length, s.obj i = r.obj i := fun i hi =>
    (h.obj_eq i hi).trans (h'.obj_eq i (hi.trans hlen))
  refine ⟨hlen.trans h'.length_le, hobj, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [h.proj_eq i hi, h'.proj_eq i (hi.trans hlen), ← Category.assoc, eqToHom_trans]
  · intro i hi
    rw [h.ideal_eq i hi, h'.ideal_eq i (hi.trans hlen), ideal_sheaf_comap_trans_eq_to_hom]
  · intro i hi
    rw [h.aeval_gj_formula i hi, h'.aeval_gj_formula i (hi.trans hlen), list_map_comap_eq_to_hom_trans]
  · intro i hi
    rw [h.center_eq i hi, h'.center_eq i (lt_of_lt_of_le hi hlen), ideal_sheaf_comap_trans_eq_to_hom]
  · intro i hi
    have hi' : i < t.length := lt_of_lt_of_le hi hlen
    rw [← eqToHom_trans (h.obj_eq i (Nat.le_of_lt hi)) (h'.obj_eq i (Nat.le_of_lt hi')),
      ← eqToHom_trans (h.obj_eq (i + 1) (Nat.succ_le_of_lt hi))
        (h'.obj_eq (i + 1) (Nat.succ_le_of_lt hi')),
      ← Category.assoc, h.map_eq i hi, Category.assoc, h'.map_eq i hi', ← Category.assoc]

theorem extend_via_inverse (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (t : deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : ideal_sheaf_data_compat_class.{u}) : s.diagram_prefix_relation (s.build_combined_tower t hinv) := by
  have hobj : ∀ i ≤ s.length, s.obj i = (s.build_combined_tower t hinv).obj i := fun i hi =>
    (s.concat_obj_leq_length t hinv hi).symm
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : (s.build_combined_tower t hinv).toscheme_tower = s.tow_closure_append_def t := s.combined_tower_tower_list_eq t hinv
  refine ⟨?_, hobj, ?_, ?_, ?_, ?_, ?_⟩
  · rw [deformation_data_ideal_sheaf_smooth_resolution.concat_length_eq]
    exact Nat.le_add_right _ _
  · intro i hi
    have key : (s.build_combined_tower t hinv).proj i = eqToHom (hobj i hi).symm ≫ s.proj i := by
      rw [s.combined_tower_proj_eq t hinv i]
      exact s.pushout_proj_within_source_length t hi
    exact scheme_morphism_eq_to_hom_swap (s.proj i) ((s.build_combined_tower t hinv).proj i) (hobj i hi) key
  · intro i hi
    have key : (s.build_combined_tower t hinv).ideal i = (s.ideal i).comap (eqToHom (hobj i hi).symm) := by
      rw [s.combined_tower_ideal_eq t hinv i]
      exact s.pushout_ideal_within_source_length t hi
    rw [key, ideal_sheaf_comap_trans_eq_to_hom, comap_eq_to_hom_id]
  · intro i hi
    have key : (s.build_combined_tower t hinv).boundary i =
        List.map (fun D => D.comap (eqToHom (hobj i hi).symm)) (s.boundary i) := by
      rw [s.boundary_of_glitching t hinv i]
      exact s.boundary_list_le_length t hi
    rw [key, list_map_comap_eq_to_hom_trans, map_comap_eq_to_hom_id]
  · intro i hi
    rw [center_comap_eq_to_hom_of_eq homogeneous_poly_eval_bound_galois_valuation_analytic_structure i (congrArg (fun d => scheme_tower.obj d i) homogeneous_poly_eval_bound_galois_valuation_analytic_structure),
      s.pushout_center_below_source_length t hi, ideal_sheaf_comap_trans_eq_to_hom, ideal_sheaf_comap_trans_eq_to_hom, comap_eq_to_hom_id]
  · intro i hi
    have c0 : (s.build_combined_tower t hinv).obj i = (s.tow_closure_append_def t).obj i :=
      congrArg (fun d => scheme_tower.obj d i) homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    have c1 : (s.build_combined_tower t hinv).obj (i + 1) = (s.tow_closure_append_def t).obj (i + 1) :=
      congrArg (fun d => scheme_tower.obj d (i + 1)) homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    exact eq_to_hom_morphism_composition (s.map i) ((s.build_combined_tower t hinv).map i) ((s.tow_closure_append_def t).map i)
      c0 c1 _ _ _ _ (map_commutes_eq_to_hom_of_eq homogeneous_poly_eval_bound_galois_valuation_analytic_structure i c0 c1) (s.pushout_map_below_source_length t hi)

end deformation_data_ideal_sheaf_smooth_resolution

section Invariants

def ideal_sheaf_data_from_section (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    (s.obj s.length).IdealSheafData :=
  decomposition_second_component (s.boundary s.length) (s.ideal s.length)

def section_multiplicity_bound (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) : ℕ :=
  global_bound_of_ideal_sheaf (ideal_sheaf_data_from_section T s)

def mult_bound_nonempty_condition (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) : Prop :=
  T.mult ≤ section_multiplicity_bound T s ∧
    (ideal_sheaf_vanishing_set (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)).Nonempty

theorem mult_bound_nonempty_iff (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    mult_bound_nonempty_condition T s ↔
      T.mult ≤ section_multiplicity_bound T s ∧
        (ideal_sheaf_vanishing_set (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)).Nonempty :=
  Iff.rfl

def ideal_power_exponent (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) : ℕ :=
  bound_on_set_of_ideal_sheaf (ideal_sheaf_data_from_section T s) (ideal_sheaf_vanishing_set (s.ideal s.length) T.mult)

def ideal_power_nontrivial (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) : Prop :=
  1 ≤ ideal_power_exponent T s

theorem ideal_power_nontrivial_iff (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    ideal_power_nontrivial T s ↔ 1 ≤ ideal_power_exponent T s :=
  Iff.rfl

def combined_ideal_sheaf_data (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    (s.obj s.length).IdealSheafData :=
  ideal_sheaf_data_from_section T s ^ T.mult ⊔ s.ideal s.length ^ ideal_power_exponent T s

theorem construction_dim_equals_full_dim (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    (update_resolution_data T s J μ).dim = scheme_dim (s.obj s.length) :=
  rfl

end Invariants

section Call

def apply_recursive_condition (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → S.ultrafilter_limit_homomorphism)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (update_resolution_data T s J μ).dim ≤ T.dim) :
    tower_with_ideal_data (s.proj s.length ≫ T.stratum_inclusion) J μ (s.boundary s.length) :=
  rc (update_resolution_data T s J μ) hd

theorem recursive_step_dim_bounded (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → S.ultrafilter_limit_homomorphism)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (update_resolution_data T s J μ).dim ≤ T.dim) :
    conditional_resolution_step hinv T rc s J μ = extend_resolution_with_inversion hinv s J μ (apply_recursive_condition T rc s J μ hd) := by
  unfold conditional_resolution_step apply_recursive_condition
  rw [dif_pos hd]

theorem recursive_step_dim_unbounded (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → S.ultrafilter_limit_homomorphism)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : ¬ (update_resolution_data T s J μ).dim ≤ T.dim) :
    conditional_resolution_step hinv T rc s J μ = s := by
  unfold conditional_resolution_step
  rw [dif_neg hd]

theorem recursive_step_with_extension (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → S.ultrafilter_limit_homomorphism)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (update_resolution_data T s J μ).dim ≤ T.dim)
    (hm : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (apply_recursive_condition T rc s J μ hd)).toscheme_tower.tower_conditions
      (s.proj s.length ≫ T.stratum_inclusion) (s.ideal s.length) T.mult (s.boundary s.length)) :
    conditional_resolution_step hinv T rc s J μ =
      s.build_combined_tower
        ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (apply_recursive_condition T rc s J μ hd)).toscheme_tower.build_tower_object
          (s.proj s.length ≫ T.stratum_inclusion) (s.ideal s.length) T.mult (s.boundary s.length) hm)
        hinv := by
  have hr : try_extend_resolution_step s J μ (apply_recursive_condition T rc s J μ hd) =
      some ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (apply_recursive_condition T rc s J μ hd)).toscheme_tower.build_tower_object
        (s.proj s.length ≫ T.stratum_inclusion) (s.ideal s.length) T.mult (s.boundary s.length) hm) := by
    unfold try_extend_resolution_step
    exact dif_pos hm
  rw [recursive_step_dim_bounded hinv T rc s J μ hd]
  unfold extend_resolution_with_inversion
  rw [hr]

end Call

section cocycle_weight_difference

variable (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
  (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → S.ultrafilter_limit_homomorphism)

def canonical_recursive_step (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary :=
  conditional_resolution_step hinv T rc s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)

def combined_recursive_step (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary :=
  conditional_resolution_step hinv T rc s (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s)

theorem ideal_sheaf_seq_zero_eq_initial :
    iterate_resolution_sequence hinv T rc 0 = trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary :=
  rfl

theorem ideal_sheaf_seq_succ_when_active (f : ℕ) (h : mult_bound_nonempty_condition T (iterate_resolution_sequence hinv T rc f)) :
    iterate_resolution_sequence hinv T rc (f + 1) = canonical_recursive_step hinv T rc (iterate_resolution_sequence hinv T rc f) := by
  rw [iterate_resolution_sequence]
  exact if_pos h

theorem ideal_sheaf_seq_succ_when_inactive (f : ℕ) (h : ¬ mult_bound_nonempty_condition T (iterate_resolution_sequence hinv T rc f)) :
    iterate_resolution_sequence hinv T rc (f + 1) = iterate_resolution_sequence hinv T rc f := by
  rw [iterate_resolution_sequence]
  exact if_neg h

theorem ideal_sheaf_seq_constant_after_inactive (f : ℕ) (h : ¬ mult_bound_nonempty_condition T (iterate_resolution_sequence hinv T rc f)) :
    ∀ g, f ≤ g → iterate_resolution_sequence hinv T rc g = iterate_resolution_sequence hinv T rc f := by
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hn' : ¬ mult_bound_nonempty_condition T (iterate_resolution_sequence hinv T rc n) := by
      rw [ih]
      exact h
    rw [ideal_sheaf_seq_succ_when_inactive hinv T rc n hn']
    exact ih

theorem ideal_sheaf_seq_constant_after_first_inactive (F : ℕ)
    (h : ∃ f ≤ F, ¬ mult_bound_nonempty_condition T (iterate_resolution_sequence hinv T rc f)) :
    ∀ g, F ≤ g → iterate_resolution_sequence hinv T rc g = iterate_resolution_sequence hinv T rc F := by
  obtain ⟨f, in_tsch_eval, hf⟩ := h
  intro g hg
  have key := ideal_sheaf_seq_constant_after_inactive hinv T rc f hf
  rw [key g (in_tsch_eval.trans hg), key F in_tsch_eval]

theorem ideal_sheaf_seq_reaches_stabilization :
    resolve_to_stabilization hinv T rc =
      iterate_resolution_sequence hinv T rc (global_bound_of_ideal_sheaf (decomposition_second_component T.boundary T.ideal) + 1) :=
  rfl

theorem ideal_sheaf_dual_seq_zero_eq_initial (s₀ : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    iterate_multiplicity_resolution hinv T rc s₀ 0 = s₀ :=
  rfl

theorem ideal_sheaf_dual_seq_succ_when_active (s₀ : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (f : ℕ) (h : ideal_power_nontrivial T (iterate_multiplicity_resolution hinv T rc s₀ f)) :
    iterate_multiplicity_resolution hinv T rc s₀ (f + 1) =
      combined_recursive_step hinv T rc (iterate_multiplicity_resolution hinv T rc s₀ f) := by
  rw [iterate_multiplicity_resolution]
  exact if_pos h

theorem ideal_sheaf_dual_seq_succ_when_inactive
    (s₀ : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (f : ℕ) (h : ¬ ideal_power_nontrivial T (iterate_multiplicity_resolution hinv T rc s₀ f)) :
    iterate_multiplicity_resolution hinv T rc s₀ (f + 1) = iterate_multiplicity_resolution hinv T rc s₀ f := by
  rw [iterate_multiplicity_resolution]
  exact if_neg h

theorem ideal_sheaf_dual_seq_constant_after_inactive
    (s₀ : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (f : ℕ) (h : ¬ ideal_power_nontrivial T (iterate_multiplicity_resolution hinv T rc s₀ f)) :
    ∀ g, f ≤ g → iterate_multiplicity_resolution hinv T rc s₀ g = iterate_multiplicity_resolution hinv T rc s₀ f := by
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hn' : ¬ ideal_power_nontrivial T (iterate_multiplicity_resolution hinv T rc s₀ n) := by
      rw [ih]
      exact h
    rw [ideal_sheaf_dual_seq_succ_when_inactive hinv T rc s₀ n hn']
    exact ih

theorem ideal_sheaf_dual_seq_constant_after_first_inactive
    (s₀ : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) (F : ℕ)
    (h : ∃ f ≤ F, ¬ ideal_power_nontrivial T (iterate_multiplicity_resolution hinv T rc s₀ f)) :
    ∀ g, F ≤ g → iterate_multiplicity_resolution hinv T rc s₀ g = iterate_multiplicity_resolution hinv T rc s₀ F := by
  obtain ⟨f, in_tsch_eval, hf⟩ := h
  intro g hg
  have key := ideal_sheaf_dual_seq_constant_after_inactive hinv T rc s₀ f hf
  rw [key g (in_tsch_eval.trans hg), key F in_tsch_eval]

theorem ideal_sheaf_dual_reaches_stabilization :
    resolve_multiplicity_sequence hinv T rc =
      iterate_multiplicity_resolution hinv T rc (resolve_to_stabilization hinv T rc)
        (ideal_power_exponent T (resolve_to_stabilization hinv T rc) + 1) :=
  rfl

theorem ideal_sheaf_final_construction :
    final_resolution_with_inversion hinv T rc =
      (resolve_multiplicity_sequence hinv T rc).build_combined_tower
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
          (resolve_structure_from_data hinv
            (update_resolution_data T (resolve_multiplicity_sequence hinv T rc)
              ((resolve_multiplicity_sequence hinv T rc).ideal (resolve_multiplicity_sequence hinv T rc).length) T.mult)))
        hinv :=
  rfl

theorem ideal_sheaf_final_eq_projection (h : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty) :
    resolution_main_result hinv T rc = (final_resolution_with_inversion hinv T rc).to_ideal_sheaf_data := by
  unfold resolution_main_result
  rw [if_neg h.ne_empty]

end cocycle_weight_difference

end ideal_sheaf_smooth_resolution

end
