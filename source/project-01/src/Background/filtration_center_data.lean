import Mathlib
import Background.filtration_nontrivial_index
import Background.pushforward_ideal_filtration
import Background.cosimplicial_transitions
import Background.scheme_tower_limits
import Background.single_step_resolution
import Background.scheme_iso_vanishing_ideal
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

namespace blowup_sequence

private theorem center_data_value_le {X' X : Scheme.{u}} (t : blowup_sequence X')
    (s : blowup_sequence X) (hlen : t.length = s.length)
    (center_eq_comap_3 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (a : ℕ) :
    t.filtration_first_nontrivial_index a ≤ s.filtration_first_nontrivial_index a := by
  refine t.filtration_first_nontrivial_min (s.filtration_first_nontrivial_ge a) ?_
  rcases s.filtration_first_nontrivial_property a with hd | hd
  · by_cases hlt : s.filtration_first_nontrivial_index a < s.length
    · exact Or.inl fun hc => hd ((center_eq_comap_3 _ hlt).mp hc)
    · exact Or.inr (by omega)
  · exact Or.inr (by omega)

theorem center_data_value_eq {X' X : Scheme.{u}} (t : blowup_sequence X') (s : blowup_sequence X)
    (hlen : t.length = s.length)
    (center_eq_comap_3 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (a : ℕ) :
    t.filtration_first_nontrivial_index a = s.filtration_first_nontrivial_index a :=
  le_antisymm (center_data_value_le t s hlen center_eq_comap_3 a)
    (center_data_value_le s t hlen.symm (fun i hi => (center_eq_comap_3 i (by omega)).symm) a)

theorem center_data_indexed_eq {X' X : Scheme.{u}} (t : blowup_sequence X') (s : blowup_sequence X)
    (hlen : t.length = s.length)
    (center_eq_comap_3 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (j : ℕ) :
    t.filtration_iterated_first_nontrivial j = s.filtration_iterated_first_nontrivial j := by
  induction j with
  | zero =>
      rw [boundary_zero_eq_lower, boundary_zero_eq_lower]
      exact center_data_value_eq t s hlen center_eq_comap_3 0
  | succ j ih =>
      rw [boundary_succ_eq_upper_succ, boundary_succ_eq_upper_succ, ih]
      exact center_data_value_eq t s hlen center_eq_comap_3 _

private theorem center_data_total_le {X' X : Scheme.{u}} (t : blowup_sequence X')
    (s : blowup_sequence X) (hlen : t.length = s.length)
    (center_eq_comap_3 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) :
    t.first_boundary_ge_length ≤ s.first_boundary_ge_length := by
  by_contra hc
  push Not at hc
  have h1 : t.filtration_iterated_first_nontrivial s.first_boundary_ge_length < t.length := t.boundary_below_length_before_critical hc
  have h2 : s.filtration_iterated_first_nontrivial s.first_boundary_ge_length = s.length := s.first_boundary_eq_length
  have h3 := center_data_indexed_eq t s hlen center_eq_comap_3 s.first_boundary_ge_length
  omega

theorem center_data_total_eq {X' X : Scheme.{u}} (t : blowup_sequence X') (s : blowup_sequence X)
    (hlen : t.length = s.length)
    (center_eq_comap_3 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) :
    t.first_boundary_ge_length = s.first_boundary_ge_length :=
  le_antisymm (center_data_total_le t s hlen center_eq_comap_3)
    (center_data_total_le s t hlen.symm (fun i hi => (center_eq_comap_3 i (by omega)).symm))

private theorem center_data_eq_to_hom_transport {X : Scheme.{u}} (s : blowup_sequence X) {a b : ℕ} (h : a ≤ b)
    (h' : a = b) : s.alg_indep_elim h = eqToHom (congrArg s.blowup_sequence_term h'.symm) := by
  subst h'
  rw [s.cosimplicial_object_transition_refl_id h, eqToHom_refl]

private theorem cover_transition_naturality {X : Scheme.{u}} (s : blowup_sequence X) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b') :
    eqToHom (congrArg s.blowup_sequence_term hb) ≫ s.alg_indep_elim h' = s.alg_indep_elim h ≫ eqToHom (congrArg s.blowup_sequence_term ha) := by
  subst ha
  subst hb
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem cover_diag_naturality {X : Scheme.{u}} (s : blowup_sequence X) {a b : ℕ} (h : a = b) :
    eqToHom (congrArg s.blowup_sequence_term h) ≫ s.stratum_inclusion b = s.stratum_inclusion a := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

private theorem cover_center_comap_eqToHom {X : Scheme.{u}} (s : blowup_sequence X) {a b : ℕ} (h : a = b) :
    (s.center b).comap (eqToHom (congrArg s.blowup_sequence_term h)) = s.center a := by
  subst h
  simp

theorem cover_refinement_exists {X : Scheme.{u}} (t : blowup_sequence X)
    (h : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) : t.cover_refinement.filtration_isomorphic t := by
  have hnext : ∀ a : ℕ, t.filtration_first_nontrivial_index a = a := by
    intro a
    refine le_antisymm (t.filtration_first_nontrivial_min le_rfl ?_) (t.filtration_first_nontrivial_ge a)
    by_cases ha : a < t.length
    · exact Or.inl (h a ha)
    · exact Or.inr (by omega)
  have h_frobenius_prop_2 : ∀ j : ℕ, t.filtration_iterated_first_nontrivial j = j := by
    intro j
    induction j with
    | zero => rw [t.boundary_zero_eq_lower, hnext]
    | succ j ih => rw [t.boundary_succ_eq_upper_succ, hnext, ih]
  have boundary_eq : t.cover_refinement.length = t.length := by
    have h2 := t.first_boundary_eq_length
    rw [h_frobenius_prop_2] at h2
    exact h2
  have h1 : (eqToIso (congrArg t.blowup_sequence_term (h_frobenius_prop_2 0))).hom ≫ t.isoZero.hom = t.cover_refinement.isoZero.hom := by
    rw [t.reindex_iso_zero_eq, t.iso_zero_hom_eq_morphism, t.cosimplicial_object_zeroth_map_formula,
      t.center_data_eq_to_hom_transport _ (h_frobenius_prop_2 0).symm]
    rfl
  have h2 : ∀ i : ℕ, i < t.cover_refinement.length →
      (eqToIso (congrArg t.blowup_sequence_term (h_frobenius_prop_2 (i + 1)))).hom ≫ t.blowup_sequence_step i
        = t.cover_refinement.blowup_sequence_step i ≫ (eqToIso (congrArg t.blowup_sequence_term (h_frobenius_prop_2 i))).hom := by
    intro i _
    rw [t.reindex_succ_transition_eq, t.cosimplicial_object_succ_transition]
    exact t.cover_transition_naturality (h_frobenius_prop_2 i) (h_frobenius_prop_2 (i + 1)) _ _
  have h3 : ∀ i : ℕ, i < t.cover_refinement.length →
      (t.center i).comap (eqToIso (congrArg t.blowup_sequence_term (h_frobenius_prop_2 i))).hom = t.cover_refinement.center i := by
    intro i _
    exact t.cover_center_comap_eqToHom (h_frobenius_prop_2 i)
  unfold blowup_sequence.filtration_isomorphic
  exact ⟨boundary_eq, fun i _ => eqToIso (congrArg t.blowup_sequence_term (h_frobenius_prop_2 i)), h1, h2, h3⟩

theorem cover_refinement_refines {X : Scheme.{u}} (t : blowup_sequence X) :
    t.cover_refinement.cover_refinement.filtration_isomorphic t.cover_refinement :=
  t.cover_refinement.cover_refinement_exists (fun _ hi => t.reindex_center_ne_top hi)

end blowup_sequence

private theorem isPullback_eqToHom_transport {P Y X Z X' Z' : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (hX : X = X') (morphism_evaluation_at_points : Z = Z') {f' : X' ⟶ Z'}
    (hf : eqToHom hX ≫ f' = f ≫ eqToHom morphism_evaluation_at_points) :
    IsPullback (fst ≫ eqToHom hX) snd f' (g ≫ eqToHom morphism_evaluation_at_points) := by
  subst hX
  subst morphism_evaluation_at_points
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf ⊢
  rw [hf]
  exact h

private theorem cover_center_comap_morphism {X' X : Scheme.{u}} (t : blowup_sequence X')
    (s : blowup_sequence X) {a b : ℕ} (hab : a = b) (f : t.blowup_sequence_term a ⟶ s.blowup_sequence_term a)
    (hf : t.center a = (s.center a).comap f) :
    t.center a = (s.center b).comap (f ≫ eqToHom (congrArg s.blowup_sequence_term hab)) := by
  subst hab
  simp only [eqToHom_refl, Category.comp_id]
  exact hf

theorem morphism_respects_complexes.cover_refinement {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g] {t : blowup_sequence X'} {s : blowup_sequence X}
    (h : morphism_respects_complexes g t s) :
    morphism_respects_complexes g t.cover_refinement s.cover_refinement := by
  have hiff : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤) :=
    fun i hi => h.center_top_iff_under_surjective_map i hi
  have hlen : t.length = s.length := h.respects_complex_length_eq
  have h_frobenius_prop_2 : ∀ j : ℕ, t.filtration_iterated_first_nontrivial j = s.filtration_iterated_first_nontrivial j := blowup_sequence.center_data_indexed_eq t s hlen hiff
  have boundary_eq : t.first_boundary_ge_length = s.first_boundary_ge_length := blowup_sequence.center_data_total_eq t s hlen hiff
  unfold morphism_respects_complexes at h ⊢
  obtain ⟨-, σ, house_zero_eq_zero_house_function_and_theta_polynomials, reduce_polynomial_identity_to_S, center_eq_comap_3⟩ := h
  have forall_index_leq := tower_limit_pullback g t s t.length σ house_zero_eq_zero_house_function_and_theta_polynomials reduce_polynomial_identity_to_S
  have h_equiv := tower_pullback_lift t s t.length σ reduce_polynomial_identity_to_S
  have h1 : (σ (t.filtration_iterated_first_nontrivial 0) (t.index_bound_by_length (Nat.zero_le _)) ≫
        eqToHom (congrArg s.blowup_sequence_term (h_frobenius_prop_2 0))) ≫ s.cover_refinement.isoZero.hom
      = t.cover_refinement.isoZero.hom ≫ g := by
    rw [s.reindex_iso_zero_eq, t.reindex_iso_zero_eq, s.iso_zero_hom_eq_morphism, t.iso_zero_hom_eq_morphism,
      Category.assoc, blowup_sequence.cover_diag_naturality s (h_frobenius_prop_2 0)]
    exact (forall_index_leq (t.filtration_iterated_first_nontrivial 0) (t.index_bound_by_length (Nat.zero_le _))).w
  have h2 : ∀ j : ℕ, ∀ hj : j < t.cover_refinement.length,
      IsPullback
        (σ (t.filtration_iterated_first_nontrivial (j + 1)) (t.index_bound_by_length hj) ≫
          eqToHom (congrArg s.blowup_sequence_term (h_frobenius_prop_2 (j + 1))))
        (t.cover_refinement.blowup_sequence_step j) (s.cover_refinement.blowup_sequence_step j)
        (σ (t.filtration_iterated_first_nontrivial j) (t.index_bound_by_length (le_of_lt hj)) ≫
          eqToHom (congrArg s.blowup_sequence_term (h_frobenius_prop_2 j))) := by
    intro j hj
    rw [t.reindex_succ_transition_eq, s.reindex_succ_transition_eq]
    exact isPullback_eqToHom_transport
      (h_equiv (t.filtration_iterated_first_nontrivial j) (t.filtration_iterated_first_nontrivial (j + 1)) (t.boundary_monotone (Nat.le_succ j))
        (t.index_bound_by_length hj))
      (congrArg s.blowup_sequence_term (h_frobenius_prop_2 (j + 1))) (congrArg s.blowup_sequence_term (h_frobenius_prop_2 j))
      (blowup_sequence.cover_transition_naturality s (h_frobenius_prop_2 j) (h_frobenius_prop_2 (j + 1))
        (t.boundary_monotone (Nat.le_succ j)) (s.boundary_monotone (Nat.le_succ j)))
  have h3 : ∀ j : ℕ, ∀ hj : j < t.cover_refinement.length,
      t.cover_refinement.center j = (s.cover_refinement.center j).comap
        (σ (t.filtration_iterated_first_nontrivial j) (t.index_bound_by_length (le_of_lt hj)) ≫
          eqToHom (congrArg s.blowup_sequence_term (h_frobenius_prop_2 j))) := by
    intro j hj
    exact cover_center_comap_morphism t s (h_frobenius_prop_2 j)
      (σ (t.filtration_iterated_first_nontrivial j) (t.index_bound_by_length (le_of_lt hj)))
      (center_eq_comap_3 (t.filtration_iterated_first_nontrivial j) (t.boundary_below_length_before_critical hj))
  exact ⟨boundary_eq, fun j hj => σ (t.filtration_iterated_first_nontrivial j) (t.index_bound_by_length hj) ≫
    eqToHom (congrArg s.blowup_sequence_term (h_frobenius_prop_2 j)), h1, h2, h3⟩

private theorem cover_implies {X : Scheme.{u}} {B B' : blowup_sequence X}
    (h : B.filtration_isomorphic B') : morphism_respects_complexes (𝟙 X) B B' := by
  unfold blowup_sequence.filtration_isomorphic at h
  unfold morphism_respects_complexes
  obtain ⟨hlen, e, house_zero_eq_zero_house_function_and_theta_polynomials, reduce_polynomial_identity_to_S, center_eq_comap_3⟩ := h
  refine ⟨hlen, fun i hi => (e i hi).hom, ?_, ?_, ?_⟩
  · rw [Category.comp_id]
    exact house_zero_eq_zero_house_function_and_theta_polynomials
  · intro i hi
    exact IsPullback.of_horiz_isIso ⟨reduce_polynomial_identity_to_S i hi⟩
  · intro i hi
    exact (center_eq_comap_3 i hi).symm

theorem blowup_sequence.filtration_isomorphic.cover_refinement {X : Scheme.{u}} {t₁ t₂ : blowup_sequence X}
    (h : t₁.filtration_isomorphic t₂) : t₁.cover_refinement.filtration_isomorphic t₂.cover_refinement :=
  ((cover_implies h).cover_refinement).unique_2
    (cover_implies (blowup_sequence.filtration_isomorphic_to_self t₂.cover_refinement))

end ideal_sheaf_smooth_resolution
