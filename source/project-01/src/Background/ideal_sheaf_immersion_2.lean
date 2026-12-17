import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.filtration_nontrivial_index
import Background.filtration_scheme_iso
import Background.pushforward_ideal_filtration
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem map_ideal_sheaf_top_is_top {S X : Scheme.{u}} (σ : S ⟶ X) :
    pushforward_ideal σ (⊤ : S.IdealSheafData) = ⊤ := by
  have hemp : IsEmpty ↥(⊤ : S.IdealSheafData).subscheme := inferInstance
  have hqc : QuasiCompact ((⊤ : S.IdealSheafData).subschemeι ≫ σ) := by
    constructor
    intro U _ _
    convert isCompact_empty
    exact Set.eq_empty_of_isEmpty _
  rw [pushforward_ideal_unfold, ← Scheme.IdealSheafData.support_eq_bot_iff]
  have hs := Scheme.Hom.support_ker ((⊤ : S.IdealSheafData).subschemeι ≫ σ)
  rw [Set.range_eq_empty, closure_empty] at hs
  refine SetLike.coe_injective ?_
  rw [hs]
  simp

private theorem map_ideal_sheaf_top_iff_top_closed {S X : Scheme.{u}} (σ : S ⟶ X) [IsClosedImmersion σ]
    (I : S.IdealSheafData) : pushforward_ideal σ I = ⊤ ↔ I = ⊤ := by
  constructor
  · intro hI
    have h2 : (pushforward_ideal σ I).comap σ = I := pushforward_comap_eq_id_closed_immersion_def σ I
    rw [hI] at h2
    rw [← h2]
    simp
  · rintro rfl
    exact map_ideal_sheaf_top_is_top σ

private theorem cover_diag_naturality {Sc : Scheme.{u}} (t : blowup_sequence Sc) {a a' : ℕ} (ha : a = a') :
    eqToHom (congrArg t.blowup_sequence_term ha) ≫ t.stratum_inclusion a' = t.stratum_inclusion a := by
  subst ha
  simp

private theorem eq_to_hom_commute_transition {Sc A C : Scheme.{u}} (t : blowup_sequence Sc) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b')
    (g : C ⟶ t.blowup_sequence_term b) (f : A ⟶ t.blowup_sequence_term a) (u : C ⟶ A)
    (H : g ≫ t.alg_indep_elim hab = u ≫ f) :
    (g ≫ eqToHom (congrArg t.blowup_sequence_term hb)) ≫ t.alg_indep_elim hab'
      = u ≫ (f ≫ eqToHom (congrArg t.blowup_sequence_term ha)) := by
  subst ha
  subst hb
  simpa using H

private theorem closed_immersion_eq_to_hom_comp {Sc A : Scheme.{u}} (t : blowup_sequence Sc) {a a' : ℕ}
    (ha : a = a') (f : A ⟶ t.blowup_sequence_term a) (hf : IsClosedImmersion f) :
    IsClosedImmersion (f ≫ eqToHom (congrArg t.blowup_sequence_term ha)) := by
  subst ha
  simpa using hf

private theorem center_eq_to_hom_comp {Sc A : Scheme.{u}} (t : blowup_sequence Sc)
    (I : A.IdealSheafData) {a a' : ℕ} (ha : a = a') (f : A ⟶ t.blowup_sequence_term a)
    (hf : t.center a = pushforward_ideal f I) :
    t.center a' = pushforward_ideal (f ≫ eqToHom (congrArg t.blowup_sequence_term ha)) I := by
  subst ha
  simpa using hf

private theorem ker_eq_to_hom_comp {Sc A C : Scheme.{u}} (t : blowup_sequence Sc)
    {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b')
    (g : C ⟶ t.blowup_sequence_term b) (f : A ⟶ t.blowup_sequence_term a)
    (H : g.ker = ideal_sheaf_data_ker_of_morphism (t.alg_indep_elim hab) (t.center a) f.ker) :
    (g ≫ eqToHom (congrArg t.blowup_sequence_term hb)).ker
      = ideal_sheaf_data_ker_of_morphism (t.alg_indep_elim hab') (t.center a') (f ≫ eqToHom (congrArg t.blowup_sequence_term ha)).ker := by
  subst ha
  subst hb
  simpa using H

theorem lift_compatible_with_closed_immersion {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (B : blowup_sequence S) (t : blowup_sequence X)
    (hN : ∀ i : ℕ, i ≤ t.length → IsLocallyNoetherian (t.blowup_sequence_term i))
    (h : filtration_descends_along_closed_immersion j B t) :
    filtration_descends_along_closed_immersion j B.cover_refinement t.cover_refinement := by
  obtain ⟨hlen, σ, hci, h0, hsq, center_eq_comap_3, existence_of_differentiable_determinant_function⟩ := h
  have posDef_trivial_identity : ∀ i : ℕ, i < B.length → (B.center i = ⊤ ↔ t.center i = ⊤) := by
    intro i hi
    have := hci i hi.le
    rw [center_eq_comap_3 i hi]
    exact (map_ideal_sheaf_top_iff_top_closed (σ i hi.le) (B.center i)).symm
  have h_filtration_eq : B.filtration_iterated_first_nontrivial = t.filtration_iterated_first_nontrivial :=
    blowup_sequence.eq_of_center_equiv_filtration_transition_isomorphism_3 B t hlen posDef_trivial_identity
  have boundary_eq : B.first_boundary_ge_length = t.first_boundary_ge_length :=
    blowup_sequence.eq_of_center_equiv_filtration_transition_isomorphism_4 B t hlen posDef_trivial_identity
  have h_frobenius_prop_2 : ∀ i : ℕ, B.filtration_iterated_first_nontrivial i = t.filtration_iterated_first_nontrivial i := fun i => congrFun h_filtration_eq i
  have h_equiv : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ B.length),
      σ b hb ≫ t.alg_indep_elim hab = B.alg_indep_elim hab ≫ σ a (le_trans hab hb) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base =>
        intro hb
        rw [t.cosimplicial_object_transition_refl_id, B.cosimplicial_object_transition_refl_id, Category.comp_id, Category.id_comp]
    | succ b hab ih =>
        intro hb
        have hbl : b < B.length := hb
        have e1 : t.blowup_sequence_step b ≫ t.alg_indep_elim hab = t.alg_indep_elim (le_trans hab (Nat.le_succ b)) := by
          rw [blowup_sequence.cosimplicial_object_succ_transition]
          exact t.cosimplicial_object_transition_compose hab (Nat.le_succ b)
        have e2 : B.blowup_sequence_step b ≫ B.alg_indep_elim hab = B.alg_indep_elim (le_trans hab (Nat.le_succ b)) := by
          rw [blowup_sequence.cosimplicial_object_succ_transition]
          exact B.cosimplicial_object_transition_compose hab (Nat.le_succ b)
        rw [← e1, ← Category.assoc, hsq b hbl, Category.assoc, ih hbl.le, ← Category.assoc, e2]
  have forall_index_leq : ∀ (i : ℕ) (hi : i ≤ B.length),
      σ i hi ≫ t.stratum_inclusion i = B.stratum_inclusion i ≫ j := by
    intro i hi
    have hd := h_equiv 0 i (Nat.zero_le i) hi
    rw [blowup_sequence.cosimplicial_object_zeroth_map_formula, blowup_sequence.cosimplicial_object_zeroth_map_formula, ← Category.assoc (σ i hi), hd]
    simp only [Category.assoc, h0]
  have key : ∀ (a c : ℕ) (hac : a + 1 ≤ c), (∀ d : ℕ, a + 1 ≤ d → d < c → t.center d = ⊤) →
      ∀ (hc : c ≤ B.length) (ha : a < B.length),
      (σ c hc).ker
        = ideal_sheaf_data_ker_of_morphism (t.alg_indep_elim (Nat.le_of_succ_le hac)) (t.center a) (σ a ha.le).ker := by
    intro a c hac
    induction c, hac using Nat.le_induction with
    | base =>
        intro _ hc ha
        have hk := existence_of_differentiable_determinant_function a ha
        rw [blowup_sequence.cosimplicial_object_succ_transition] at hk
        exact hk
    | succ c hac ih =>
        intro htop hc ha
        have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : c < B.length := hc
        have hc' : c ≤ B.length := le_of_lt nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
        have center_top_2 : ∀ d : ℕ, a + 1 ≤ d → d < c → t.center d = ⊤ :=
          fun d moller_column_decomposition modular_difference_expression_derivative => htop d moller_column_decomposition (Nat.lt_succ_of_lt modular_difference_expression_derivative)
        have center_top_x : t.center c = ⊤ := htop c hac (Nat.lt_succ_self c)
        have : IsLocallyNoetherian (t.blowup_sequence_term c) := hN c (by omega)
        have : IsLocallyNoetherian (t.blowup_sequence_term (c + 1)) := hN (c + 1) (by omega)
        have h_inductive_step_5 := ih center_top_2 hc' ha
        have hk := existence_of_differentiable_determinant_function c nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
        rw [center_top_x, comap_eq_constructed_comap_quasi_compact (t.blowup_sequence_step c) ((σ c nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.le).ker), h_inductive_step_5] at hk
        have hiso : IsIso (t.blowup_sequence_step c) := by
          have hB := t.cosimplicial_object_succ_center_commutative c (by omega)
          rw [center_top_x] at hB
          exact hB.is_iso_of_top_admissible
        have hbl : normalized_blowup (t.alg_indep_elim (Nat.le_of_succ_le hac)) (t.center a) := by
          have : IsIso (t.alg_indep_elim hac) := t.filtration_iso_full_trivial_range hac (by omega) center_top_2
          have hB : normalized_blowup (t.blowup_sequence_step a) (t.center a) := t.cosimplicial_object_succ_center_commutative a (by omega)
          have hcomp := hB.admissible_composed_with_iso (asIso (t.alg_indep_elim hac))
          have heq2 : (asIso (t.alg_indep_elim hac)).hom ≫ t.blowup_sequence_step a
              = t.alg_indep_elim (Nat.le_of_succ_le hac) := by
            rw [blowup_sequence.cosimplicial_object_succ_transition]
            exact t.cosimplicial_object_transition_compose (Nat.le_succ a) hac
          rw [heq2] at hcomp
          exact hcomp
        have heq : t.blowup_sequence_step c ≫ t.alg_indep_elim (Nat.le_of_succ_le hac)
            = t.alg_indep_elim (Nat.le_of_succ_le (le_trans hac (Nat.le_succ c))) := by
          rw [blowup_sequence.cosimplicial_object_succ_transition]
          exact t.cosimplicial_object_transition_compose (Nat.le_of_succ_le hac) (Nat.le_succ c)
        rw [hk, ← comap_iso_compatibility (t.blowup_sequence_step c) (t.alg_indep_elim (Nat.le_of_succ_le hac))
          (t.center a) ((σ a ha.le).ker) hbl, heq]
  have h1 : ∀ (i : ℕ) (hi : i ≤ B.first_boundary_ge_length),
      IsClosedImmersion (σ (B.filtration_iterated_first_nontrivial i) (B.index_bound_by_length hi) ≫
        eqToHom (congrArg t.blowup_sequence_term (h_frobenius_prop_2 i))) := by
    intro i hi
    exact closed_immersion_eq_to_hom_comp t (h_frobenius_prop_2 i) _ (hci _ _)
  have h2 : (σ (B.filtration_iterated_first_nontrivial 0) (B.index_bound_by_length (Nat.zero_le B.first_boundary_ge_length)) ≫
      eqToHom (congrArg t.blowup_sequence_term (h_frobenius_prop_2 0))) ≫ t.cover_refinement.isoZero.hom
      = B.cover_refinement.isoZero.hom ≫ j := by
    simp only [blowup_sequence.reindex_iso_zero_eq, blowup_sequence.iso_zero_hom_eq_morphism]
    rw [Category.assoc, cover_diag_naturality t (h_frobenius_prop_2 0)]
    exact forall_index_leq (B.filtration_iterated_first_nontrivial 0) (B.index_bound_by_length (Nat.zero_le B.first_boundary_ge_length))
  have h3 : ∀ (i : ℕ) (hi : i < B.first_boundary_ge_length),
      (σ (B.filtration_iterated_first_nontrivial (i + 1)) (B.index_bound_by_length hi) ≫
          eqToHom (congrArg t.blowup_sequence_term (h_frobenius_prop_2 (i + 1)))) ≫ t.cover_refinement.blowup_sequence_step i
        = B.cover_refinement.blowup_sequence_step i ≫
          (σ (B.filtration_iterated_first_nontrivial i) (B.index_bound_by_length (le_of_lt hi)) ≫
            eqToHom (congrArg t.blowup_sequence_term (h_frobenius_prop_2 i))) := by
    intro i hi
    simp only [blowup_sequence.reindex_succ_transition_eq]
    exact eq_to_hom_commute_transition t (h_frobenius_prop_2 i) (h_frobenius_prop_2 (i + 1))
      (B.boundary_monotone (Nat.le_succ i) : B.filtration_iterated_first_nontrivial i ≤ B.filtration_iterated_first_nontrivial (i + 1))
      (t.boundary_monotone (Nat.le_succ i) : t.filtration_iterated_first_nontrivial i ≤ t.filtration_iterated_first_nontrivial (i + 1)) _ _ _
      (h_equiv (B.filtration_iterated_first_nontrivial i) (B.filtration_iterated_first_nontrivial (i + 1))
        (B.boundary_monotone (Nat.le_succ i) : B.filtration_iterated_first_nontrivial i ≤ B.filtration_iterated_first_nontrivial (i + 1))
        (B.index_bound_by_length hi))
  have h4 : ∀ (i : ℕ) (hi : i < B.first_boundary_ge_length),
      t.cover_refinement.center i = pushforward_ideal (σ (B.filtration_iterated_first_nontrivial i) (B.index_bound_by_length (le_of_lt hi)) ≫
        eqToHom (congrArg t.blowup_sequence_term (h_frobenius_prop_2 i))) (B.cover_refinement.center i) := by
    intro i hi
    simp only [blowup_sequence.reindex_center_eq]
    exact center_eq_to_hom_comp t (B.center (B.filtration_iterated_first_nontrivial i)) (h_frobenius_prop_2 i) _
      (center_eq_comap_3 (B.filtration_iterated_first_nontrivial i) (B.boundary_below_length_before_critical hi))
  have h5 : ∀ (i : ℕ) (hi : i < B.first_boundary_ge_length),
      (σ (B.filtration_iterated_first_nontrivial (i + 1)) (B.index_bound_by_length hi) ≫
          eqToHom (congrArg t.blowup_sequence_term (h_frobenius_prop_2 (i + 1)))).ker
        = ideal_sheaf_data_ker_of_morphism (t.cover_refinement.blowup_sequence_step i) (t.cover_refinement.center i)
          (σ (B.filtration_iterated_first_nontrivial i) (B.index_bound_by_length (le_of_lt hi)) ≫
            eqToHom (congrArg t.blowup_sequence_term (h_frobenius_prop_2 i))).ker := by
    intro i hi
    have h_center_trivial : ∀ d : ℕ, B.filtration_iterated_first_nontrivial i + 1 ≤ d → d < B.filtration_iterated_first_nontrivial (i + 1) → t.center d = ⊤ := by
      intro d moller_column_decomposition modular_difference_expression_derivative
      have h_val_lt_one_5 : d < B.length := lt_of_lt_of_le modular_difference_expression_derivative (B.index_bound_by_length hi)
      exact (posDef_trivial_identity d h_val_lt_one_5).1 (B.center_top_between_boundaries (Nat.lt_of_succ_le moller_column_decomposition) modular_difference_expression_derivative)
    simp only [blowup_sequence.reindex_succ_transition_eq, blowup_sequence.reindex_center_eq]
    exact ker_eq_to_hom_comp t (h_frobenius_prop_2 i) (h_frobenius_prop_2 (i + 1))
      (B.boundary_monotone (Nat.le_succ i))
      (t.boundary_monotone (Nat.le_succ i)) _ _
      (key (B.filtration_iterated_first_nontrivial i) (B.filtration_iterated_first_nontrivial (i + 1)) (B.boundary_succ_at_least_succ i) h_center_trivial
        (B.index_bound_by_length hi) (B.boundary_below_length_before_critical hi))
  exact ⟨boundary_eq, fun i hi => σ (B.filtration_iterated_first_nontrivial i) (B.index_bound_by_length hi) ≫
    eqToHom (congrArg t.blowup_sequence_term (h_frobenius_prop_2 i)), h1, h2, h3, h4, h5⟩

end ideal_sheaf_smooth_resolution
