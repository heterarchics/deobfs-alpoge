import Mathlib
import Background.scheme_ideal_sheaf_2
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

private theorem support_nonempty_iff_ne_top {A : Scheme.{u}} (I : A.IdealSheafData) :
    (∃ x, x ∈ I.support) ↔ I ≠ ⊤ := by
  constructor
  · rintro ⟨x, hx⟩ rfl
    rw [Scheme.IdealSheafData.support_top] at hx
    exact hx
  · intro kernel_nonzero
    by_contra hc
    push Not at hc
    exact kernel_nonzero ((Scheme.IdealSheafData.support_eq_bot_iff I).mp
      (SetLike.ext fun x => iff_of_false (hc x) (fun hmem => hmem)))

private theorem ideal_sheaf_comap_trivial_iff_trivial {A B : Scheme.{u}} (e : A ≅ B) (J : B.IdealSheafData) :
    J.comap e.hom = ⊤ ↔ J = ⊤ := by
  constructor
  · intro left_kernel_of_one_minus_eps
    have h1 : (J.comap e.hom).comap e.inv = J := by
      rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]
    rw [← h1, left_kernel_of_one_minus_eps]
    simp
  · rintro rfl
    simp

namespace blowup_sequence

variable {X : Scheme.{u}}

theorem sequence_index_composition (s : blowup_sequence X) (j : ℕ) :
    s.cover_refinement.stratum_inclusion j = s.stratum_inclusion (s.filtration_iterated_first_nontrivial j) := by
  have h0 : s.cover_refinement.isoZero.hom = s.stratum_inclusion (s.filtration_iterated_first_nontrivial 0) := s.iso_zero_hom_eq_morphism
  rw [cosimplicial_object_zeroth_map_formula, reindex_transition_eq, h0]
  exact s.stratum_inclusion_compat (s.boundary_monotone (Nat.zero_le j))

theorem sequence_nontrivial_center_has_preimage (s : blowup_sequence X) {i : ℕ} (hi : i < s.length)
    (h : s.center i ≠ ⊤) :
    ∃ j, j < s.first_boundary_ge_length ∧ s.filtration_iterated_first_nontrivial j = i := by
  have hex : ∃ n, i < s.filtration_iterated_first_nontrivial n :=
    ⟨s.first_boundary_ge_length, by rw [s.first_boundary_eq_length]; exact hi⟩
  obtain ⟨n, hn1, hn2, hn3⟩ :
      ∃ n, i < s.filtration_iterated_first_nontrivial n ∧ (∀ m, m < n → ¬ (i < s.filtration_iterated_first_nontrivial m)) ∧ n ≤ s.first_boundary_ge_length :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm,
      Nat.find_le (by rw [s.first_boundary_eq_length]; exact hi)⟩
  cases n with
  | zero => exact absurd (s.center_top_before_first_boundary hn1) h
  | succ m =>
      have hmi : s.filtration_iterated_first_nontrivial m ≤ i := not_lt.mp (hn2 m (Nat.lt_succ_self m))
      refine ⟨m, by omega, ?_⟩
      rcases eq_or_lt_of_le hmi with heq | hlt
      · exact heq
      · exact absurd (s.center_top_between_boundaries hlt hn1) h

end blowup_sequence

namespace morphism_respects_complexes

theorem weak_morphism_implies_morphism {X' X : Scheme.{u}} {φ : X' ⟶ X}
    {t : blowup_sequence X'} {s : blowup_sequence X}
    (h : morphism_respects_complexes φ t s) :
    stratification_lift φ t.cover_refinement s := by
  obtain ⟨hlen, σ, house_zero_eq_zero_house_function_and_theta_polynomials, reduce_polynomial_identity_to_S, center_eq_comap_3⟩ := h
  have h_forall_index_2 : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (σ i hi) (t.stratum_inclusion i) (s.stratum_inclusion i) φ :=
    tower_limit_pullback φ t s t.length σ house_zero_eq_zero_house_function_and_theta_polynomials reduce_polynomial_identity_to_S
  have forall_ab_le : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ t.length),
      IsPullback (σ b hb) (t.val_tendsto_inf hab) (s.val_tendsto_inf hab) (σ a (hab.trans hb)) :=
    tower_pullback_lift t s t.length σ reduce_polynomial_identity_to_S
  obtain ⟨e, he1, e2_intertwining⟩ :
      ∃ e : ∀ i : ℕ, i ≤ t.cover_refinement.length →
          (t.cover_refinement.blowup_sequence_term i ≅ Limits.pullback φ (s.stratum_inclusion (t.filtration_iterated_first_nontrivial i))),
        (∀ (i : ℕ) (hi : i ≤ t.cover_refinement.length),
            (e i hi).hom ≫ Limits.pullback.fst φ (s.stratum_inclusion (t.filtration_iterated_first_nontrivial i))
              = t.stratum_inclusion (t.filtration_iterated_first_nontrivial i)) ∧
        (∀ (i : ℕ) (hi : i ≤ t.cover_refinement.length),
            (e i hi).hom ≫ Limits.pullback.snd φ (s.stratum_inclusion (t.filtration_iterated_first_nontrivial i))
              = σ (t.filtration_iterated_first_nontrivial i)
                  (t.index_bound_by_length (show i ≤ t.first_boundary_ge_length from hi))) := by
    refine ⟨fun i hi => ((h_forall_index_2 (t.filtration_iterated_first_nontrivial i)
        (t.index_bound_by_length (show i ≤ t.first_boundary_ge_length from hi))).flip).isoPullback, ?_, ?_⟩
    · intro i hi
      exact ((h_forall_index_2 (t.filtration_iterated_first_nontrivial i)
        (t.index_bound_by_length (show i ≤ t.first_boundary_ge_length from hi))).flip).isoPullback_hom_fst
    · intro i hi
      exact ((h_forall_index_2 (t.filtration_iterated_first_nontrivial i)
        (t.index_bound_by_length (show i ≤ t.first_boundary_ge_length from hi))).flip).isoPullback_hom_snd
  refine ⟨t.filtration_iterated_first_nontrivial, e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := t.boundary_below_length_before_critical hi
    omega
  · intro i j _ hij
    exact t.boundary_strict_mono hij
  · exact t.first_boundary_eq_length.trans hlen
  · intro i hi
    have hi' : i < t.length := by omega
    have hcomap : ((s.center i).comap (Limits.pullback.snd φ (s.stratum_inclusion i))).comap
        (((h_forall_index_2 i hi'.le).flip).isoPullback.hom) = t.center i := by
      rw [← Scheme.IdealSheafData.comap_comp,
        ((h_forall_index_2 i hi'.le).flip).isoPullback_hom_snd]
      exact (center_eq_comap_3 i hi').symm
    rw [support_nonempty_iff_ne_top]
    constructor
    · intro kernel_nonzero
      refine t.sequence_nontrivial_center_has_preimage hi' ?_
      intro htop
      exact kernel_nonzero ((ideal_sheaf_comap_trivial_iff_trivial _ _).mp (hcomap.trans htop))
    · rintro ⟨j, hj, rfl⟩
      intro htop
      refine t.center_ne_top_below_length hj ?_
      rw [← hcomap, htop]
      simp
  · intro i hi
    rw [he1 i hi, t.sequence_index_composition]
  · intro i hi hr
    have main_hypothesis_chain_two_unconditional : t.filtration_iterated_first_nontrivial (i + 1) ≤ t.length :=
      t.index_bound_by_length (show i + 1 ≤ t.first_boundary_ge_length from hi)
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc, he1, s.cosimplicial_object_pullback_fst_compat, he1, t.reindex_succ_transition_eq i]
      exact t.stratum_inclusion_compat (t.boundary_monotone (Nat.le_succ i))
    · rw [Category.assoc, Category.assoc, e2_intertwining, s.cosimplicial_object_pullback_snd_compat, ← Category.assoc, e2_intertwining,
        t.reindex_succ_transition_eq i]
      exact (forall_ab_le (t.filtration_iterated_first_nontrivial i) (t.filtration_iterated_first_nontrivial (i + 1))
        (t.boundary_monotone (Nat.le_succ i)) main_hypothesis_chain_two_unconditional).w.symm
  · intro i hi
    rw [e2_intertwining i hi.le]
    exact center_eq_comap_3 (t.filtration_iterated_first_nontrivial i) (t.boundary_below_length_before_critical hi)

end morphism_respects_complexes

end ideal_sheaf_smooth_resolution
