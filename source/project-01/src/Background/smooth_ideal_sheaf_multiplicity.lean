import Mathlib
import Background.pushforward_ideal_filtration
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_operations
import Background.ideal_sheaf_scheme_properties
import Background.stalk_ideal_germ
import Background.ideal_sheaf_jacobian_2
import Background.center_pullback_lift
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_power_iteration
import Background.closed_immersion_pullback
import Background.ideal_sheaf_stalk_iso
import Background.ideal_sheaf_pullback_iso
import Background.etale_ideal_chain_extension
import Background.ideal_sheaf_scheme_gluing
import Background.smooth_ideal_sheaf_tower
import Background.kernel_radical_support
import Background.generic_freeness_sheaf
import Background.iso_comap_blowup
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace smooth_ideal_main_results

theorem main_result_122 : ideal_sheaf_comap_congruence_prop.{u} := main_result_placeholder_ideal_sheaf_smooth_resolution

theorem smooth_subscheme_support_ordering : ∀ (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData),
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
    ∀ J : X.IdealSheafData,
      (((Z.support : Set ↥X)) ⊆ ((J.support : Set ↥X))) → J ≤ Z :=
  minimal_support_prop_holds

theorem locally_noetherian_in_tower : ∀ (T : torsion_data.{u}), T.good_hypotheses → ∀ (s : T.ultrafilter_limit_homomorphism) (i : ℕ),
    i ≤ s.length → AlgebraicGeometry.IsLocallyNoetherian (s.blowup_sequence_term i) := by
  intro T hT s i hi
  have : AlgebraicGeometry.IsNoetherian (s.blowup_sequence_term i) :=
    tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds hT s i hi
  infer_instance

theorem multiplicity_comap_smooth_smooth_ideal_main_results : ∀ (T : torsion_data.{u}), T.good_hypotheses → ∀ (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
    ∀ [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion]
      [AlgebraicGeometry.LocallyOfFiniteType q],
    ideal_sheaf_power_condition T.base T.stratum_inclusion T.ideal T.mult →
    ideal_sheaf_power_condition T.base q (T.ideal.comap h) T.mult := by
  intro T hT Y q f _ hq _ _ h_u_exists_4
  subst hq
  have : AlgebraicGeometry.Smooth T.stratum_inclusion := hT.smooth
  refine ideal_sheaf_power_condition_intro T.base (f ≫ T.stratum_inclusion) ?_
  intro i hi
  rw [smooth_rank_stratification_comap T.base T.stratum_inclusion f i T.ideal,
    ← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_pow]
  exact Scheme.IdealSheafData.comap_mono f (ideal_sheaf_power_condition.two_pow_q_le_C T.base T.stratum_inclusion h_u_exists_4 hi)

theorem smooth_ideal_sheaf_inequality_holds : smooth_ideal_sheaf_inequality_prop.{u} := by
  intro k _ _ X X₁ p _ _ π Z E morphism_evaluation_at_points hπ _ _ _ A μ hμ hA A₁ hA₁
  have hct : A₁ = integral_closure_ideal_ideal_sheaf_smooth_resolution π Z A μ hπ hA :=
    integral_closure_unique π Z A μ hπ hA A₁ hA₁
  have key := smooth_composition_under_vanishing_conditions k p π Z E morphism_evaluation_at_points hπ A μ hA
    (μ - 1) (Nat.sub_le μ 1)
  have hsub : μ - (μ - 1) = 1 := by omega
  rw [hsub, pow_one] at key
  simp only [iterate_ideal_sheaf_op_unfold]
  rw [hct]
  exact key

theorem chain_ideal_extension_holds : chain_ideal_extension.{u} :=
  smooth_ideal_sheaf_inequality_implies_ideal_extension smooth_ideal_sheaf_inequality_holds

theorem ideal_membership_from_local_data :
    ∀ (T : torsion_data.{u}) (s : T.ultrafilter_limit_homomorphism) (i : ℕ), i ≤ s.length → ∀ x : ↥(s.blowup_sequence_term i),
      x ∈ ideal_sheaf_vanishing_set (s.ideal i) T.mult →
      (s.stratum_inclusion i).base x ∈ ideal_sheaf_vanishing_set T.ideal T.mult := by
  intro T s i
  induction i with
  | zero =>
      intro _ x hx
      rw [s.derivation_closed_ideal_is_zero, nth_level_comap_preimage] at hx
      rw [blowup_sequence.tower_iso_zero_at_zero]
      exact hx
  | succ n ih =>
      intro hn x hx
      have hn' : n < s.length := hn
      have h1 : (s.blowup_sequence_step n).base x ∈ ideal_sheaf_vanishing_set (s.ideal n) T.mult :=
        nonvanishing_locus_pullback.nonvanishing_locus_pullback_subset (s.blowup_sequence_step n) (s.center n)
          (s.cosimplicial_object_succ_center_commutative n hn') (s.ideal n) (s.ideal (n + 1)) T.mult
          (s.tower_index_bound n hn') (s.h_tower_cond n hn') hx
      have h2 := ih (le_of_lt hn') _ h1
      rw [tower_with_ideal_data.tower_succ_base_compatibility]
      exact h2

theorem ideal_membership_from_center_support : ∀ (T : torsion_data.{u}), T.good_hypotheses → ∀ (s : T.ultrafilter_limit_homomorphism) (i : ℕ),
    i < s.length → ∀ x : ↥(s.blowup_sequence_term i),
      x ∈ (((s.center i).support : Set ↥(s.blowup_sequence_term i))) →
      (s.stratum_inclusion i).base x ∈ ideal_sheaf_vanishing_set T.ideal T.mult := by
  intro T hT s i hi x hx
  exact ideal_membership_from_local_data T s i (le_of_lt hi) x (s.h_tower_cond i hi hx)

theorem tower_morphism_implies : ∀ (X' X : Scheme.{u}) (φ : X' ⟶ X) (s' : blowup_sequence X')
    (s : blowup_sequence X), stratification_lift φ s' s →
    (∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.blowup_sequence_term i))).Nonempty) →
    (∀ i : ℕ, i < s.length → ∀ x ∈ (((s.center i).support : Set ↥(s.blowup_sequence_term i))),
      (s.stratum_inclusion i).base x ∈ Set.range φ.base) →
    morphism_respects_complexes φ s' s := by
  intro X' X φ s' s hpb kernel_nonzero aeval_eq_scaled
  exact hpb.tower_morphism_implies (pullback_center_support_nonempty φ s kernel_nonzero aeval_eq_scaled)

end smooth_ideal_main_results

end ideal_sheaf_smooth_resolution

end
