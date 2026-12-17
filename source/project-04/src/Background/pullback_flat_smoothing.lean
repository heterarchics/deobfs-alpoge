import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_lifting
import Background.pushforward_ideal_filtration
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support
import Background.saturation_ideal_localization
import Background.ideal_sheaf_pullback_5
import Background.scheme_tower_limits
import Background.ideal_sheaf_localization
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace ideal_sheaf_smooth_resolution

private theorem flat_of_is_pullback_right {A B C D : Scheme.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D}
    (sq : IsPullback a b c d) (hd : AlgebraicGeometry.Flat d) :
    AlgebraicGeometry.Flat a := by
  have := hd
  have : AlgebraicGeometry.Flat (pullback.snd d c) := inferInstance
  rw [← sq.flip.isoPullback_hom_snd]
  infer_instance

private theorem closed_immersion_of_pullback {A B C D : Scheme.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D}
    (sq : IsPullback a b c d) (hd : IsClosedImmersion d) : IsClosedImmersion a := by
  have := hd
  have : IsClosedImmersion (pullback.snd d c) := inferInstance
  rw [← sq.flip.isoPullback_hom_snd]
  infer_instance

theorem trunc_compatibility_with_morphism {S X : Scheme.{u}} (s : blowup_sequence S) (t : blowup_sequence X)
    (L : ℕ) (j : S ⟶ X) (σ : ∀ i : ℕ, i ≤ L → (s.blowup_sequence_term i ⟶ t.blowup_sequence_term i))
    (house_zero_eq_zero_house_function_and_theta_polynomials : σ 0 (Nat.zero_le _) ≫ t.isoZero.hom = s.isoZero.hom ≫ j)
    (reduce_polynomial_identity_to_S : ∀ i : ℕ, ∀ hi : i < L,
      σ (i + 1) hi ≫ t.blowup_sequence_step i = s.blowup_sequence_step i ≫ σ i hi.le) :
    ∀ b : ℕ, ∀ hb : b ≤ L, σ b hb ≫ t.stratum_inclusion b = s.stratum_inclusion b ≫ j := by
  intro b
  induction b with
  | zero =>
    intro hb
    rw [blowup_sequence.tower_iso_zero_at_zero, blowup_sequence.tower_iso_zero_at_zero]
    exact house_zero_eq_zero_house_function_and_theta_polynomials
  | succ n ih =>
    intro hb
    have hn : n < L := hb
    have h1 := reduce_polynomial_identity_to_S n hn
    rw [blowup_sequence.cosimplicial_object_succ_zeroth_map, blowup_sequence.cosimplicial_object_succ_zeroth_map, ← Category.assoc, h1,
      Category.assoc, ih hn.le, Category.assoc]

namespace filtration_descends_along_closed_immersion

theorem formal_smoothing_pullback_stable {S X S' X' : Scheme.{u}}
    (j : S ⟶ X) (j' : S' ⟶ X') (g : X' ⟶ X) (p : S' ⟶ S)
    [IsClosedImmersion j] [IsClosedImmersion j'] [AlgebraicGeometry.Flat g]
    (hsq : IsPullback j' p g j)
    (s : blowup_sequence S) (t : blowup_sequence X) (s' : blowup_sequence S') (t' : blowup_sequence X')
    (infimum_bound : ∀ i : ℕ, i ≤ t.length → IsLocallyNoetherian (t.blowup_sequence_term i))
    (h_noetherian_lift : ∀ i : ℕ, i ≤ t'.length → IsLocallyNoetherian (t'.blowup_sequence_term i))
    (h_push_eq_2 : filtration_descends_along_closed_immersion j s t)
    (hs' : morphism_respects_complexes p s' s)
    (ht' : morphism_respects_complexes g t' t) :
    filtration_descends_along_closed_immersion j' s' t' := by
  obtain ⟨take_length_eq, σ, h_extra_71, h_sigma_exists_2, h_decomp_result, h_sigma_bound_2, h_last_component_14⟩ := h_push_eq_2
  obtain ⟨h_drop_len, τ, g_nonzero_tau, fin_d_bound, hs_last_component⟩ := hs'
  obtain ⟨ht_witness, ρ, h_delta_bound_4, h_rho, h_last_component_3⟩ := ht'
  have hA : ∀ i : ℕ, i ≤ s'.length → i ≤ s.length := fun i hi => by omega
  have hB : ∀ i : ℕ, i ≤ s'.length → i ≤ t'.length := fun i hi => by omega
  have valuation_ring_structure := tower_limit_pullback g t' t t'.length ρ h_delta_bound_4 h_rho
  have Ps := tower_limit_pullback p s' s s'.length τ g_nonzero_tau fin_d_bound
  have h_sigma_in_s := trunc_compatibility_with_morphism s t s.length j σ h_sigma_exists_2 h_decomp_result
  have h_flat_13 : ∀ i : ℕ, ∀ hi : i ≤ t'.length, AlgebraicGeometry.Flat (ρ i hi) := fun i hi =>
    flat_of_is_pullback_right (valuation_ring_structure i hi) inferInstance
  have hw : ∀ i : ℕ, ∀ hi : i ≤ s'.length,
      (τ i hi ≫ σ i (hA i hi)) ≫ t.stratum_inclusion i = (s'.stratum_inclusion i ≫ j') ≫ g := by
    intro i hi
    rw [Category.assoc, h_sigma_in_s i (hA i hi), ← Category.assoc, (Ps i hi).w, Category.assoc,
      ← hsq.w, Category.assoc]
  obtain ⟨σ', h_sigma_prop_2, h_sigma_exists⟩ :
      ∃ σ' : ∀ i : ℕ, i ≤ s'.length → (s'.blowup_sequence_term i ⟶ t'.blowup_sequence_term i),
        (∀ i : ℕ, ∀ hi : i ≤ s'.length,
          σ' i hi ≫ ρ i (hB i hi) = τ i hi ≫ σ i (hA i hi)) ∧
        (∀ i : ℕ, ∀ hi : i ≤ s'.length,
          σ' i hi ≫ t'.stratum_inclusion i = s'.stratum_inclusion i ≫ j') :=
    ⟨fun i hi => (valuation_ring_structure i (hB i hi)).lift (τ i hi ≫ σ i (hA i hi)) (s'.stratum_inclusion i ≫ j') (hw i hi),
      fun i hi => (valuation_ring_structure i (hB i hi)).lift_fst _ _ (hw i hi),
      fun i hi => (valuation_ring_structure i (hB i hi)).lift_snd _ _ (hw i hi)⟩
  have nilpotency : ∀ i : ℕ, ∀ hi : i ≤ s'.length,
      IsPullback (σ' i hi) (τ i hi) (ρ i (hB i hi)) (σ i (hA i hi)) := by
    intro i hi
    refine IsPullback.of_right ?_ (h_sigma_prop_2 i hi) (valuation_ring_structure i (hB i hi)).flip
    rw [h_sigma_exists i hi, h_sigma_in_s i (hA i hi)]
    exact ((Ps i hi).flip).paste_horiz hsq
  have ci_bound : ∀ i : ℕ, ∀ hi : i ≤ s'.length, IsClosedImmersion (σ' i hi) := fun i hi =>
    closed_immersion_of_pullback (nilpotency i hi) (h_extra_71 i (hA i hi))
  have hzero' : σ' 0 (Nat.zero_le _) ≫ t'.isoZero.hom = s'.isoZero.hom ≫ j' := by
    have h := h_sigma_exists 0 (Nat.zero_le _)
    rwa [blowup_sequence.tower_iso_zero_at_zero, blowup_sequence.tower_iso_zero_at_zero] at h
  have h_index_bound_2 : ∀ i : ℕ, ∀ hi : i < s'.length,
      σ' (i + 1) hi ≫ t'.blowup_sequence_step i = s'.blowup_sequence_step i ≫ σ' i hi.le := by
    intro i hi
    have is_match_at : i < t'.length := by omega
    have his : i < s.length := by omega
    refine (valuation_ring_structure i (hB i hi.le)).hom_ext ?_ ?_
    · simp only [Category.assoc]
      rw [← (h_rho i is_match_at).w, h_sigma_prop_2 i hi.le, ← Category.assoc, h_sigma_prop_2 (i + 1) hi,
        Category.assoc, h_decomp_result i his, ← Category.assoc, (fin_d_bound i hi).w, Category.assoc]
    · simp only [Category.assoc]
      rw [← blowup_sequence.cosimplicial_object_succ_zeroth_map, h_sigma_exists (i + 1) hi, h_sigma_exists i hi.le,
        blowup_sequence.cosimplicial_object_succ_zeroth_map, Category.assoc]
  have forall_lt_length_2 : ∀ i : ℕ, ∀ hi : i < s'.length,
      t'.center i = pushforward_ideal (σ' i hi.le) (s'.center i) := by
    intro i hi
    have is_match_at : i < t'.length := by omega
    have his : i < s.length := by omega
    have := h_extra_71 i (hA i hi.le)
    have : QuasiCompact (σ i (hA i hi.le)) := inferInstance
    have := h_flat_13 i (hB i hi.le)
    rw [h_last_component_3 i is_match_at, hs_last_component i hi, h_sigma_bound_2 i his, ← map_equals_pushforward_ideal, ← map_equals_pushforward_ideal]
    exact ideal_map_comap_pullback_square (nilpotency i hi.le).flip (s.center i)
  have additive_surjective_kernel_lattice : ∀ i : ℕ, ∀ hi : i < s'.length,
      (σ' (i + 1) hi).ker =
        ideal_sheaf_data_ker_of_morphism (t'.blowup_sequence_step i) (t'.center i) (σ' i hi.le).ker := by
    intro i hi
    have is_match_at : i < t'.length := by omega
    have his : i < s.length := by omega
    have h_i_lt_length : i < t.length := by omega
    have := h_extra_71 i (hA i hi.le)
    have := h_extra_71 (i + 1) (hA (i + 1) hi)
    have := ci_bound i hi.le
    have := ci_bound (i + 1) hi
    have := h_flat_13 i (hB i hi.le)
    have := h_flat_13 (i + 1) (hB (i + 1) hi)
    have : IsLocallyNoetherian (t.blowup_sequence_term (i + 1)) := infimum_bound (i + 1) (by omega)
    have : IsLocallyNoetherian (t'.blowup_sequence_term (i + 1)) := h_noetherian_lift (i + 1) (by omega)
    rw [pullback_ker_comap_eq (nilpotency (i + 1) hi).flip,
      pullback_ker_comap_eq (nilpotency i hi.le).flip, h_last_component_14 i his, h_last_component_3 i is_match_at]
    exact blowup_comap_flat_pullback_noetherian (t.blowup_sequence_step i)
      (ρ i (hB i hi.le)) (t'.blowup_sequence_step i) (ρ (i + 1) (hB (i + 1) hi)) (h_rho i is_match_at)
      (t.center i) (σ i (hA i hi.le)).ker (t.cosimplicial_object_succ_center_commutative i h_i_lt_length)
  have hlen : s'.length = t'.length := by omega
  exact And.intro hlen (Exists.intro σ' ⟨ci_bound, hzero', h_index_bound_2, forall_lt_length_2, additive_surjective_kernel_lattice⟩)

end filtration_descends_along_closed_immersion

end ideal_sheaf_smooth_resolution
