import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.cosimplicial_transitions
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace ideal_sheaf_smooth_resolution

namespace blowup_sequence

variable {X : Scheme.{u}}

private theorem filtration_iso_trivial_bound (s : blowup_sequence X) {i : ℕ} (h : i ≤ i) :
    IsIso (s.val_tendsto_inf h) := by
  have he : (homOfLE h : i ⟶ i).op = 𝟙 (Opposite.op i) := rfl
  have fiber_product_construction : s.val_tendsto_inf h = 𝟙 (s.blowup_sequence_term i) := by
    rw [blowup_sequence.cosimplicial_object_transition_compat, he]
    exact s.is_scalar_tower_map.map_id (Opposite.op i)
  rw [fiber_product_construction]
  infer_instance

theorem filtration_iso_full_trivial_range (s : blowup_sequence X) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ s.length) (h : ∀ i, a ≤ i → i < b → s.center i = ⊤) :
    IsIso (s.val_tendsto_inf hab) := by
  revert hb h
  induction b, hab using Nat.le_induction with
  | base =>
    intro _ _
    exact filtration_iso_trivial_bound s _
  | succ b hab ih =>
    intro hb h
    have hbl : b ≤ s.length := le_trans (Nat.le_succ b) hb
    have hlt : b < s.length := lt_of_lt_of_le (Nat.lt_succ_self b) hb
    have center_eq_comap_3 : s.center b = ⊤ := h b hab (Nat.lt_succ_self b)
    have : IsIso (s.val_tendsto_inf hab) :=
      ih hbl fun i hi hib => h i hi (Nat.lt_succ_of_lt hib)
    have hB : normalized_blowup (s.blowup_sequence_step b) (s.center b) := s.cosimplicial_object_succ_center_commutative b hlt
    rw [center_eq_comap_3] at hB
    have : IsIso (s.val_tendsto_inf (Nat.le_succ b)) := by
      have h4 := hB.is_iso_of_top_admissible
      rw [s.cosimplicial_object_succ_transition b] at h4
      exact h4
    have h3 : IsIso (s.val_tendsto_inf (Nat.le_succ b) ≫ s.val_tendsto_inf hab) := inferInstance
    rw [s.cosimplicial_object_transition_compose hab (Nat.le_succ b)] at h3
    exact h3

theorem filtration_exists_nontrivial_center (s : blowup_sequence X) (a : ℕ) :
    ∃ i, a ≤ i ∧ (s.center i ≠ ⊤ ∨ s.length ≤ i) :=
  ⟨max a s.length, le_max_left _ _, Or.inr (le_max_right _ _)⟩

noncomputable def filtration_first_nontrivial_index (s : blowup_sequence X) (a : ℕ) : ℕ :=
  @Nat.find _ (fun _ => Classical.propDecidable _) (s.filtration_exists_nontrivial_center a)

theorem filtration_first_nontrivial_spec (s : blowup_sequence X) (a : ℕ) :
    a ≤ s.filtration_first_nontrivial_index a ∧ (s.center (s.filtration_first_nontrivial_index a) ≠ ⊤ ∨ s.length ≤ s.filtration_first_nontrivial_index a) :=
  @Nat.find_spec _ (fun _ => Classical.propDecidable _) (s.filtration_exists_nontrivial_center a)

theorem filtration_first_nontrivial_ge (s : blowup_sequence X) (a : ℕ) : a ≤ s.filtration_first_nontrivial_index a :=
  (s.filtration_first_nontrivial_spec a).1

theorem filtration_first_nontrivial_property (s : blowup_sequence X) (a : ℕ) :
    s.center (s.filtration_first_nontrivial_index a) ≠ ⊤ ∨ s.length ≤ s.filtration_first_nontrivial_index a :=
  (s.filtration_first_nontrivial_spec a).2

theorem filtration_first_nontrivial_min (s : blowup_sequence X) {a i : ℕ} (hi : a ≤ i)
    (h : s.center i ≠ ⊤ ∨ s.length ≤ i) : s.filtration_first_nontrivial_index a ≤ i :=
  @Nat.find_min' _ (fun _ => Classical.propDecidable _) (s.filtration_exists_nontrivial_center a) i ⟨hi, h⟩

theorem filtration_first_nontrivial_le_length (s : blowup_sequence X) {a : ℕ} (h : a ≤ s.length) :
    s.filtration_first_nontrivial_index a ≤ s.length :=
  s.filtration_first_nontrivial_min h (Or.inr le_rfl)

theorem filtration_before_nontrivial_is_trivial (s : blowup_sequence X) {a i : ℕ} (hai : a ≤ i)
    (h : i < s.filtration_first_nontrivial_index a) : s.center i = ⊤ := by
  by_contra hc
  exact absurd (s.filtration_first_nontrivial_min hai (Or.inl hc)) (not_le.mpr h)

noncomputable def filtration_iterated_first_nontrivial (s : blowup_sequence X) (j : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (s.filtration_first_nontrivial_index 0) (fun _ ih => s.filtration_first_nontrivial_index (ih + 1)) j

@[simp] theorem boundary_zero_eq_lower (s : blowup_sequence X) : s.filtration_iterated_first_nontrivial 0 = s.filtration_first_nontrivial_index 0 := rfl

@[simp] theorem boundary_succ_eq_upper_succ (s : blowup_sequence X) (j : ℕ) :
    s.filtration_iterated_first_nontrivial (j + 1) = s.filtration_first_nontrivial_index (s.filtration_iterated_first_nontrivial j + 1) := rfl

theorem boundary_strictly_increasing (s : blowup_sequence X) (j : ℕ) : s.filtration_iterated_first_nontrivial j < s.filtration_iterated_first_nontrivial (j + 1) := by
  have h := s.filtration_first_nontrivial_ge (s.filtration_iterated_first_nontrivial j + 1)
  rw [boundary_succ_eq_upper_succ]
  exact h

theorem boundary_succ_at_least_succ (s : blowup_sequence X) (j : ℕ) :
    s.filtration_iterated_first_nontrivial j + 1 ≤ s.filtration_iterated_first_nontrivial (j + 1) :=
  s.boundary_strictly_increasing j

theorem boundary_strict_mono (s : blowup_sequence X) : StrictMono s.filtration_iterated_first_nontrivial :=
  strictMono_nat_of_lt_succ s.boundary_strictly_increasing

theorem boundary_monotone (s : blowup_sequence X) : Monotone s.filtration_iterated_first_nontrivial :=
  s.boundary_strict_mono.monotone

theorem boundary_ge_index (s : blowup_sequence X) (j : ℕ) : j ≤ s.filtration_iterated_first_nontrivial j :=
  s.boundary_strict_mono.le_apply

theorem center_defined_or_past_length (s : blowup_sequence X) (j : ℕ) :
    s.center (s.filtration_iterated_first_nontrivial j) ≠ ⊤ ∨ s.length ≤ s.filtration_iterated_first_nontrivial j := by
  cases j with
  | zero => exact s.filtration_first_nontrivial_property 0
  | succ j => exact s.filtration_first_nontrivial_property (s.filtration_iterated_first_nontrivial j + 1)

theorem center_top_before_first_boundary (s : blowup_sequence X) {i : ℕ} (h : i < s.filtration_iterated_first_nontrivial 0) :
    s.center i = ⊤ :=
  s.filtration_before_nontrivial_is_trivial (Nat.zero_le i) h

theorem center_top_between_boundaries (s : blowup_sequence X) {i j : ℕ} (h1 : s.filtration_iterated_first_nontrivial j < i)
    (h2 : i < s.filtration_iterated_first_nontrivial (j + 1)) : s.center i = ⊤ :=
  s.filtration_before_nontrivial_is_trivial h1 h2

theorem boundary_exceeds_length (s : blowup_sequence X) : ∃ j, s.length ≤ s.filtration_iterated_first_nontrivial j :=
  ⟨s.length, s.boundary_ge_index s.length⟩

noncomputable def first_boundary_ge_length (s : blowup_sequence X) : ℕ :=
  @Nat.find _ (fun _ => Classical.propDecidable _) s.boundary_exceeds_length

theorem first_boundary_ge_length_prop (s : blowup_sequence X) :
    s.length ≤ s.filtration_iterated_first_nontrivial s.first_boundary_ge_length :=
  @Nat.find_spec _ (fun _ => Classical.propDecidable _) s.boundary_exceeds_length

private theorem boundary_le_length_if_prior_below (s : blowup_sequence X) (j : ℕ)
    (h : ∀ i, i < j → s.filtration_iterated_first_nontrivial i < s.length) : s.filtration_iterated_first_nontrivial j ≤ s.length := by
  cases j with
  | zero =>
      show s.filtration_first_nontrivial_index 0 ≤ s.length
      exact s.filtration_first_nontrivial_le_length (Nat.zero_le _)
  | succ j =>
      have hj : s.filtration_iterated_first_nontrivial j < s.length := h j (Nat.lt_succ_self j)
      show s.filtration_first_nontrivial_index (s.filtration_iterated_first_nontrivial j + 1) ≤ s.length
      exact s.filtration_first_nontrivial_le_length hj

theorem first_boundary_eq_length (s : blowup_sequence X) : s.filtration_iterated_first_nontrivial s.first_boundary_ge_length = s.length := by
  refine le_antisymm (boundary_le_length_if_prior_below s s.first_boundary_ge_length ?_)
    s.first_boundary_ge_length_prop
  intro i hi
  have exists_orthogonal_nilpotent_element := @Nat.find_min _ (fun _ => Classical.propDecidable _)
    s.boundary_exceeds_length i hi
  exact not_le.mp exists_orthogonal_nilpotent_element

theorem boundary_below_length_before_critical (s : blowup_sequence X) {j : ℕ} (h : j < s.first_boundary_ge_length) :
    s.filtration_iterated_first_nontrivial j < s.length := by
  have h' : ¬ (s.length ≤ s.filtration_iterated_first_nontrivial j) :=
    @Nat.find_min _ (fun _ => Classical.propDecidable _) s.boundary_exceeds_length j h
  exact not_le.mp h'

theorem index_bound_by_length (s : blowup_sequence X) {j : ℕ} (h : j ≤ s.first_boundary_ge_length) :
    s.filtration_iterated_first_nontrivial j ≤ s.length := by
  cases j with
  | zero => exact s.filtration_first_nontrivial_le_length (Nat.zero_le _)
  | succ i =>
    have hi : i < s.first_boundary_ge_length := lt_of_lt_of_le (Nat.lt_succ_self i) h
    have hlt : s.filtration_iterated_first_nontrivial i + 1 ≤ s.length := s.boundary_below_length_before_critical hi
    exact s.filtration_first_nontrivial_le_length hlt

theorem center_ne_top_below_length (s : blowup_sequence X) {j : ℕ} (h : j < s.first_boundary_ge_length) :
    s.center (s.filtration_iterated_first_nontrivial j) ≠ ⊤ := by
  rcases s.center_defined_or_past_length j with hc | hc
  · exact hc
  · exact absurd hc (not_le.mpr (s.boundary_below_length_before_critical h))

theorem iso_at_zero_index (s : blowup_sequence X) :
    IsIso (s.val_tendsto_inf (Nat.zero_le (s.filtration_iterated_first_nontrivial 0))) := by
  refine s.filtration_iso_full_trivial_range (Nat.zero_le (s.filtration_iterated_first_nontrivial 0)) ?_ ?_
  · exact s.filtration_first_nontrivial_le_length (Nat.zero_le _)
  · intro i _ hi
    exact s.center_top_before_first_boundary hi

theorem iso_at_successor_index (s : blowup_sequence X) {j : ℕ} (h : j < s.first_boundary_ge_length) :
    IsIso (s.val_tendsto_inf (s.boundary_succ_at_least_succ j)) := by
  refine s.filtration_iso_full_trivial_range (s.boundary_succ_at_least_succ j)
    (s.index_bound_by_length (Nat.succ_le_of_lt h)) ?_
  intro i hi hib
  exact s.center_top_between_boundaries (Nat.lt_of_succ_le hi) hib

noncomputable def iso_zero_to_X (s : blowup_sequence X) : s.blowup_sequence_term (s.filtration_iterated_first_nontrivial 0) ≅ X :=
  haveI : IsIso (s.val_tendsto_inf (Nat.zero_le (s.filtration_iterated_first_nontrivial 0))) := s.iso_at_zero_index
  (asIso (s.val_tendsto_inf (Nat.zero_le (s.filtration_iterated_first_nontrivial 0)))).trans s.isoZero

theorem iso_zero_hom_eq_morphism (s : blowup_sequence X) :
    s.iso_zero_to_X.hom = s.stratum_inclusion (s.filtration_iterated_first_nontrivial 0) := by
  rw [cosimplicial_object_zeroth_map_formula]
  rfl

noncomputable def op_functor_composed (s : blowup_sequence X) : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Monotone.functor s.boundary_monotone).op ⋙ s.is_scalar_tower_map

private theorem center_compatibility_filtration_transition_isomorphism (s : blowup_sequence X) (i : ℕ) (hi : i < s.first_boundary_ge_length) :
    normalized_blowup (s.op_functor_composed.map (homOfLE (Nat.le_succ i)).op) (s.center (s.filtration_iterated_first_nontrivial i)) := by
  have : IsIso (s.val_tendsto_inf (s.boundary_succ_at_least_succ i)) := s.iso_at_successor_index hi
  have hB : normalized_blowup (s.blowup_sequence_step (s.filtration_iterated_first_nontrivial i)) (s.center (s.filtration_iterated_first_nontrivial i)) :=
    s.cosimplicial_object_succ_center_commutative (s.filtration_iterated_first_nontrivial i) (s.boundary_below_length_before_critical hi)
  have hcomp := hB.admissible_composed_with_iso (asIso (s.val_tendsto_inf (s.boundary_succ_at_least_succ i)))
  have heq : (asIso (s.val_tendsto_inf (s.boundary_succ_at_least_succ i))).hom ≫ s.blowup_sequence_step (s.filtration_iterated_first_nontrivial i)
      = s.val_tendsto_inf (s.boundary_monotone (Nat.le_succ i)) := by
    rw [blowup_sequence.cosimplicial_object_succ_transition]
    exact s.cosimplicial_object_transition_compose (Nat.le_succ (s.filtration_iterated_first_nontrivial i)) (s.boundary_succ_at_least_succ i)
  rw [heq] at hcomp
  show normalized_blowup (s.val_tendsto_inf (s.boundary_monotone (Nat.le_succ i))) (s.center (s.filtration_iterated_first_nontrivial i))
  exact hcomp

noncomputable def cover_refinement (s : blowup_sequence X) : blowup_sequence X where
  length := s.first_boundary_ge_length
  is_scalar_tower_map := s.op_functor_composed
  isoZero := s.iso_zero_to_X
  center := fun j => s.center (s.filtration_iterated_first_nontrivial j)
  blowup_map := s.center_compatibility_filtration_transition_isomorphism

@[simp] theorem reindex_length (s : blowup_sequence X) : s.cover_refinement.length = s.first_boundary_ge_length := rfl

@[simp] theorem reindex_object_eq (s : blowup_sequence X) (j : ℕ) :
    s.cover_refinement.blowup_sequence_term j = s.blowup_sequence_term (s.filtration_iterated_first_nontrivial j) := rfl

@[simp] theorem reindex_center_eq (s : blowup_sequence X) (j : ℕ) :
    s.cover_refinement.center j = s.center (s.filtration_iterated_first_nontrivial j) := rfl

theorem reindex_iso_zero_eq (s : blowup_sequence X) : s.cover_refinement.isoZero = s.iso_zero_to_X := rfl

theorem reindex_transition_eq (s : blowup_sequence X) {j j' : ℕ} (h : j ≤ j') :
    s.cover_refinement.val_tendsto_inf h = s.val_tendsto_inf (s.boundary_monotone h) := by
  rw [blowup_sequence.cosimplicial_object_transition_compat, blowup_sequence.cosimplicial_object_transition_compat]
  rfl

theorem reindex_succ_transition_eq (s : blowup_sequence X) (j : ℕ) :
    s.cover_refinement.blowup_sequence_step j = s.val_tendsto_inf (s.boundary_monotone (Nat.le_succ j)) := by
  rw [blowup_sequence.cosimplicial_object_succ_transition, reindex_transition_eq]

theorem reindex_center_ne_top (s : blowup_sequence X) {j : ℕ} (h : j < s.cover_refinement.length) :
    s.cover_refinement.center j ≠ ⊤ := by
  exact s.center_ne_top_below_length h

theorem top_of_top_eq_top (s : blowup_sequence X) : s.cover_refinement.top = s.top :=
  congrArg s.blowup_sequence_term s.first_boundary_eq_length

private theorem map_congr_nat_eq (s : blowup_sequence X) {a b : ℕ} (h : a = b) :
    s.stratum_inclusion a = eqToHom (congrArg s.blowup_sequence_term h) ≫ s.stratum_inclusion b := by
  subst h
  simp

theorem underlying_map_comp_index (s : blowup_sequence X) (j : ℕ) :
    s.cover_refinement.stratum_inclusion j = s.stratum_inclusion (s.filtration_iterated_first_nontrivial j) := by
  have h0 : s.cover_refinement.isoZero.hom = s.stratum_inclusion (s.filtration_iterated_first_nontrivial 0) := s.iso_zero_hom_eq_morphism
  rw [cosimplicial_object_zeroth_map_formula, reindex_transition_eq, h0]
  exact s.stratum_inclusion_compat _

theorem val_eqToHom_compat (s : blowup_sequence X) :
    s.cover_refinement.top_stratum_inclusion = eqToHom s.top_of_top_eq_top ≫ s.top_stratum_inclusion := by
  have h0 : s.cover_refinement.isoZero.hom = s.stratum_inclusion (s.filtration_iterated_first_nontrivial 0) := s.iso_zero_hom_eq_morphism
  have h1 : s.cover_refinement.top_stratum_inclusion = s.stratum_inclusion (s.filtration_iterated_first_nontrivial s.cover_refinement.length) := by
    rw [cosimplicial_object_last_map_eq_top, cosimplicial_object_zeroth_map_formula, reindex_transition_eq, h0]
    exact s.stratum_inclusion_compat _
  rw [h1, cosimplicial_object_last_map_eq_top]
  exact map_congr_nat_eq s s.first_boundary_eq_length

theorem val_as_map_at_index (s : blowup_sequence X) :
    s.cover_refinement.top_stratum_inclusion = s.stratum_inclusion (s.filtration_iterated_first_nontrivial s.first_boundary_ge_length) := by
  rw [cosimplicial_object_last_map_eq_top]
  exact s.underlying_map_comp_index _

theorem symm_eqToHom_val_compat (s : blowup_sequence X) :
    eqToHom s.top_of_top_eq_top.symm ≫ s.cover_refinement.top_stratum_inclusion = s.top_stratum_inclusion := by
  rw [val_eqToHom_compat, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

theorem preserves_membership (s : blowup_sequence X) {S : Set X} (h : s.strata_in_set S) :
    s.cover_refinement.strata_in_set S := by
  intro j hj x hx
  have hx' : x ∈ (s.center (s.filtration_iterated_first_nontrivial j)).support := hx
  have h2 := h (s.filtration_iterated_first_nontrivial j) (s.boundary_below_length_before_critical hj) x hx'
  rw [underlying_map_comp_index]
  exact h2

end blowup_sequence

end ideal_sheaf_smooth_resolution
