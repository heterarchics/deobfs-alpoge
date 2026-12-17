import Mathlib
import Background.pushforward_ideal_filtration
import Background.cosimplicial_transitions
import Background.scheme_tower_limits
import Background.single_step_resolution
import Background.scheme_iso_vanishing_ideal
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

private theorem comap_support_iff {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData)
    (x : ↥A) : x ∈ (I.comap f).support ↔ f.base x ∈ I.support := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
  exact Iff.rfl

private theorem pullback_support_surjective_equiv {W V Y T : Scheme.{u}} (u : V ⟶ Y) (c : W ⟶ V)
    [AlgebraicGeometry.Surjective c] (g : T ⟶ Y) (I : T.IdealSheafData) :
    (∃ x, x ∈ (I.comap (Limits.pullback.snd (c ≫ u) g)).support) ↔
      (∃ x, x ∈ (I.comap (Limits.pullback.snd u g)).support) := by
  obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ :
      ∃ q : Limits.pullback (c ≫ u) g ⟶ Limits.pullback u g,
        q ≫ Limits.pullback.fst u g = Limits.pullback.fst (c ≫ u) g ≫ c ∧
          q ≫ Limits.pullback.snd u g = Limits.pullback.snd (c ≫ u) g :=
    ⟨Limits.pullback.lift (Limits.pullback.fst (c ≫ u) g ≫ c)
        (Limits.pullback.snd (c ≫ u) g)
        (by rw [Category.assoc]; exact Limits.pullback.condition),
      Limits.pullback.lift_fst _ _ _, Limits.pullback.lift_snd _ _ _⟩
  have hA : IsPullback (Limits.pullback.fst (c ≫ u) g) q c (Limits.pullback.fst u g) := by
    refine IsPullback.of_bot ?_ integral_valued_implies_bounded_denominator.symm (IsPullback.of_hasPullback u g)
    rw [norm_inv_two_rat_le_one]
    exact IsPullback.of_hasPullback (c ≫ u) g
  have hqs : AlgebraicGeometry.Surjective q := by
    rw [← hA.isoPullback_hom_snd]
    infer_instance
  have hbase : ∀ x : ↥(Limits.pullback (c ≫ u) g),
      (Limits.pullback.snd (c ≫ u) g).base x =
        (Limits.pullback.snd u g).base (q.base x) := by
    intro x
    rw [← norm_inv_two_rat_le_one]
    simp
  constructor
  · rintro ⟨x, hx⟩
    rw [comap_support_iff] at hx
    refine ⟨q.base x, ?_⟩
    rw [comap_support_iff, ← hbase x]
    exact hx
  · rintro ⟨y, hy⟩
    rw [comap_support_iff] at hy
    obtain ⟨x, hx⟩ := hqs.surj y
    refine ⟨x, ?_⟩
    rw [comap_support_iff, hbase x, hx]
    exact hy

namespace stratification_lift

theorem composition_of {W V Y : Scheme.{u}} {u : V ⟶ Y} {c : W ⟶ V}
    [AlgebraicGeometry.Surjective c]
    {s : blowup_sequence Y} {s' : blowup_sequence V} {t : blowup_sequence W}
    (h : stratification_lift u s' s) (hc : morphism_respects_complexes c t s') :
    stratification_lift (c ≫ u) t s := by
  unfold ideal_sheaf_smooth_resolution.stratification_lift at h ⊢
  unfold ideal_sheaf_smooth_resolution.morphism_respects_complexes at hc
  obtain ⟨r, e, hr1, norm_inv_two_real_le_one, h_cubic_identity, h_r_le_r_pow4, h_e_exists_4, h_factor_4, h_last_witness⟩ := h
  obtain ⟨hlen, σ, house_zero_eq_zero_house_function_and_theta_polynomials, reduce_polynomial_identity_to_S, cover_by_balls⟩ := hc
  have hle : ∀ i : ℕ, i ≤ t.length → i ≤ s'.length := by
    intro i hi
    omega
  have hsq : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (σ i hi) (t.stratum_inclusion i) (s'.stratum_inclusion i) c :=
    tower_limit_pullback c t s' t.length σ house_zero_eq_zero_house_function_and_theta_polynomials reduce_polynomial_identity_to_S
  have h_index_bound_10 : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (t.stratum_inclusion i)
        (σ i hi ≫ (e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.stratum_inclusion (r i)))
        (c ≫ u) (s.stratum_inclusion (r i)) := by
    intro i hi
    have hcomm : s'.stratum_inclusion i ≫ u =
        ((e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.stratum_inclusion (r i))) ≫
          s.stratum_inclusion (r i) := by
      rw [← h_e_exists_4 i (hle i hi), Category.assoc, Category.assoc, Limits.pullback.condition]
    exact (hsq i hi).flip.paste_vert
      (IsPullback.of_iso_pullback ⟨hcomm⟩ (e i (hle i hi)) (h_e_exists_4 i (hle i hi)) rfl)
  have h_forall_2 : ∀ (i : ℕ) (hi : i ≤ t.length),
      ((h_index_bound_10 i hi).isoPullback).hom ≫
          Limits.pullback.fst (c ≫ u) (s.stratum_inclusion (r i)) = t.stratum_inclusion i :=
    fun i hi => (h_index_bound_10 i hi).isoPullback_hom_fst
  have h_index_bound_8 : ∀ (i : ℕ) (hi : i ≤ t.length),
      ((h_index_bound_10 i hi).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.stratum_inclusion (r i)) =
        σ i hi ≫ (e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.stratum_inclusion (r i)) :=
    fun i hi => (h_index_bound_10 i hi).isoPullback_hom_snd
  have h_lift_consistency_2 : ∀ (i : ℕ) (hi : i ≤ t.length) {Z : Scheme.{u}} (k : s.blowup_sequence_term (r i) ⟶ Z),
      ((h_index_bound_10 i hi).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.stratum_inclusion (r i)) ≫ k =
        σ i hi ≫ (e i (hle i hi)).hom ≫
          Limits.pullback.snd u (s.stratum_inclusion (r i)) ≫ k := by
    intro i hi Z k
    rw [← Category.assoc, h_index_bound_8, Category.assoc, Category.assoc]
  have hc1 : ∀ i < t.length, r i < s.length := by
    intro i hi
    exact hr1 i (by omega)
  have norm_inv_two_complex_le_one : ∀ (i j : ℕ), j ≤ t.length → i < j → r i < r j := by
    intro i j hj hij
    exact norm_inv_two_real_le_one i j (by omega) hij
  have hc3 : r t.length = s.length := by
    rw [hlen]
    exact h_cubic_identity
  have h_c_sq_bound : ∀ i < s.length,
      (∃ x, x ∈ ((s.center i).comap
        (Limits.pullback.snd (c ≫ u) (s.stratum_inclusion i))).support) ↔
        ∃ j < t.length, r j = i := by
    intro i hi
    refine (pullback_support_surjective_equiv u c (s.stratum_inclusion i) (s.center i)).trans ?_
    refine (h_r_le_r_pow4 i hi).trans ?_
    constructor
    · rintro ⟨j, hj, hji⟩
      exact ⟨j, by omega, hji⟩
    · rintro ⟨j, hj, hji⟩
      exact ⟨j, by omega, hji⟩
  have h_c6_eq : ∀ (i : ℕ) (hi : i < t.length) (h_r_le_r_prime : r i ≤ r (i + 1)),
      t.blowup_sequence_step i ≫ ((h_index_bound_10 i (Nat.le_of_lt hi)).isoPullback).hom =
        ((h_index_bound_10 (i + 1) hi).isoPullback).hom ≫ s.pullback_stratum_map (c ≫ u) h_r_le_r_prime := by
    intro i hi h_r_le_r_prime
    apply Limits.pullback.hom_ext
    · simp only [Category.assoc, blowup_sequence.cosimplicial_object_pullback_fst_compat, h_forall_2]
      rw [t.cosimplicial_object_succ_transition]
      exact t.stratum_inclusion_compat _
    · simp only [Category.assoc, blowup_sequence.cosimplicial_object_pullback_snd_compat, h_index_bound_8, h_lift_consistency_2]
      rw [← Category.assoc, ← (reduce_polynomial_identity_to_S i hi).w, Category.assoc,
        ← Category.assoc (s'.blowup_sequence_step i), h_factor_4 i (by omega) h_r_le_r_prime, Category.assoc,
        blowup_sequence.cosimplicial_object_pullback_snd_compat]
  have h_cost_monotone_3 : ∀ (i : ℕ) (hi : i < t.length),
      t.center i = (s.center (r i)).comap
        (((h_index_bound_10 i (Nat.le_of_lt hi)).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.stratum_inclusion (r i))) := by
    intro i hi
    rw [cover_by_balls i hi, h_last_witness i (by omega), h_index_bound_8,
      ← Scheme.IdealSheafData.comap_comp]
  exact ⟨r, fun i hi => (h_index_bound_10 i hi).isoPullback, hc1, norm_inv_two_complex_le_one, hc3, h_c_sq_bound, h_forall_2, h_c6_eq, h_cost_monotone_3⟩

end stratification_lift

end ideal_sheaf_smooth_resolution
