import Mathlib
import Background.pushforward_ideal_filtration
import Background.cosimplicial_transitions
import Background.koszul_transition_maps
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem strictly_increasing_surjection_is_identity (L L' : ℕ) (r : ℕ → ℕ)
    (h1 : ∀ i, i < L' → r i < L)
    (h2 : ∀ i j, j ≤ L' → i < j → r i < r j)
    (h3 : r L' = L)
    (hsurj : ∀ i, i < L → ∃ j, j < L' ∧ r j = i) :
    ∀ i, i ≤ L' → r i = i := by
  have hA : ∀ i, i ≤ L' → i ≤ r i := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have reduce_polynomial_identity_to_S := h2 n (n + 1) hn (Nat.lt_succ_self n)
      have decay_bounds := ih (Nat.le_of_succ_le hn)
      omega
  have key : ∀ i, (∀ j, j < i → j ≤ L' → r j ≤ j) → i ≤ L' → r i ≤ i := by
    intro i ih hi
    by_contra hcon
    have hlt : i < r i := by omega
    have hle : r i ≤ L := by
      rcases Nat.lt_or_ge i L' with hc | hc
      · exact le_of_lt (h1 i hc)
      · have q_exists : i = L' := le_antisymm hi hc
        subst q_exists
        exact le_of_eq h3
    obtain ⟨j, h_s_lt_j_plus_l, hrj⟩ := hsurj i (by omega)
    have h_degree_bound_5 : j ≤ r j := hA j (le_of_lt h_s_lt_j_plus_l)
    rcases Nat.lt_or_ge j i with hji | hji
    · have hij := ih j hji (le_of_lt h_s_lt_j_plus_l)
      omega
    · have q_exists : j = i := by omega
      subst q_exists
      omega
  have hB' : ∀ n i, i ≤ n → i ≤ L' → r i ≤ i := by
    intro n
    induction n with
    | zero =>
      intro i hi ik_le_jk_plus_lk
      exact key i (fun j hj _ => by omega) ik_le_jk_plus_lk
    | succ n ih =>
      intro i hi ik_le_jk_plus_lk
      exact key i (fun j _ h_s_lt_j_plus_l => ih j (by omega) h_s_lt_j_plus_l) ik_le_jk_plus_lk
  intro i hi
  exact le_antisymm (hB' i i le_rfl hi) (hA i hi)

private theorem consecutive_center_pullback {X X' : Scheme.{u}} (s : blowup_sequence X)
    (φ : X' ⟶ X) (i j j' : ℕ) (hj : j = i) (hj' : j' = i + 1) (hjj' : j ≤ j')
    (hij : i ≤ j) (hij' : i + 1 ≤ j') :
    IsPullback (pullback.snd φ (s.stratum_inclusion j') ≫ s.alg_indep_elim hij')
      (s.pullback_stratum_map φ hjj') (s.blowup_sequence_step i)
      (pullback.snd φ (s.stratum_inclusion j) ≫ s.alg_indep_elim hij) := by
  subst hj
  subst hj'
  simp only [blowup_sequence.iso_zero_at_zero_is_identity, Category.comp_id]
  exact s.is_pullback_succ_square φ _

private theorem center_comap_equal_when_index_equal {X W V : Scheme.{u}} (s : blowup_sequence X) {i j : ℕ}
    (hij : i ≤ j) (hji : j = i) (f : W ⟶ V) (g : V ⟶ s.blowup_sequence_term j) :
    (s.center j).comap (f ≫ g) = (s.center i).comap (f ≫ g ≫ s.alg_indep_elim hij) := by
  subst hji
  rw [blowup_sequence.iso_zero_at_zero_is_identity, Category.comp_id]

private theorem nontrivial_ideal_support_nonempty {Y : Scheme.{u}} (I : Y.IdealSheafData) (h : I ≠ ⊤) :
    ((I.support : Set ↥Y)).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro he
  apply h
  have hbot : I.support = ⊥ := SetLike.ext' (by rw [he]; rfl)
  exact (Scheme.IdealSheafData.support_eq_bot_iff I).mp hbot

theorem pullback_center_support_nonempty {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : blowup_sequence X)
    (kernel_nonzero : ∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.blowup_sequence_term i))).Nonempty)
    (aeval_eq_scaled : ∀ i : ℕ, i < s.length → ∀ x ∈ ((s.center i).support : Set ↥(s.blowup_sequence_term i)),
      (s.stratum_inclusion i).base x ∈ Set.range (⇑φ.base)) :
    ∀ i : ℕ, i < s.length →
      ((((s.center i).comap (pullback.snd φ (s.stratum_inclusion i))).support :
        Set ↥(pullback φ (s.stratum_inclusion i)))).Nonempty := by
  intro i hi
  obtain ⟨x, hx⟩ := kernel_nonzero i hi
  obtain ⟨y, hy⟩ := aeval_eq_scaled i hi x hx
  obtain ⟨z, coordinate_satisfies_H, hz2⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := φ) (g := s.stratum_inclusion i) y x hy
  refine ⟨z, ?_⟩
  have hmem : (pullback.snd φ (s.stratum_inclusion i)) z ∈ ((s.center i).support : Set ↥(s.blowup_sequence_term i)) := by
    rw [hz2]; exact hx
  rw [Scheme.IdealSheafData.support_comap]
  exact hmem

theorem stratification_lift.respects_complex_length_eq {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : blowup_sequence X'}
    {s : blowup_sequence X} (h : stratification_lift φ s' s)
    (h_theta_surj_bounded : ∀ i : ℕ, i < s.length →
      ((((s.center i).comap (pullback.snd φ (s.stratum_inclusion i))).support :
        Set ↥(pullback φ (s.stratum_inclusion i)))).Nonempty) :
    s'.length = s.length := by
  obtain ⟨r, _, h1, h2, h3, h4, _, _, _⟩ := h
  have hsurj : ∀ i, i < s.length → ∃ j, j < s'.length ∧ r j = i := by
    intro i hi
    obtain ⟨x, hx⟩ := h_theta_surj_bounded i hi
    exact (h4 i hi).mp ⟨x, hx⟩
  have fiber_product_construction := strictly_increasing_surjection_is_identity s.length s'.length r h1 h2 h3 hsurj
  have hfin := fiber_product_construction s'.length le_rfl
  omega

theorem stratification_lift.tower_morphism_implies {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : blowup_sequence X'}
    {s : blowup_sequence X} (h : stratification_lift φ s' s)
    (h_theta_surj_bounded : ∀ i : ℕ, i < s.length →
      ((((s.center i).comap (pullback.snd φ (s.stratum_inclusion i))).support :
        Set ↥(pullback φ (s.stratum_inclusion i)))).Nonempty) :
    morphism_respects_complexes φ s' s := by
  obtain ⟨r, e, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := h
  have hsurj : ∀ i, i < s.length → ∃ j, j < s'.length ∧ r j = i := by
    intro i hi
    obtain ⟨x, hx⟩ := h_theta_surj_bounded i hi
    exact (h4 i hi).mp ⟨x, hx⟩
  have fiber_product_construction : ∀ i, i ≤ s'.length → r i = i :=
    strictly_increasing_surjection_is_identity s.length s'.length r h1 h2 h3 hsurj
  have hlen : s'.length = s.length := by
    have hfin := fiber_product_construction s'.length le_rfl
    omega
  refine ⟨hlen, fun i hi => (e i hi).hom ≫ pullback.snd φ (s.stratum_inclusion (r i)) ≫
      s.alg_indep_elim (le_of_eq (fiber_product_construction i hi).symm), ?_, ?_, ?_⟩
  · have h0 := h5 0 (Nat.zero_le s'.length)
    simp only [Category.assoc]
    rw [← s.tower_iso_zero_at_zero, s.stratum_inclusion_compat, ← pullback.condition,
      ← Category.assoc, h0, s'.tower_iso_zero_at_zero]
  · intro i hi
    have h_le_length_2 : i ≤ s'.length := le_of_lt hi
    have hi1 : i + 1 ≤ s'.length := hi
    have r_le_bound : r i ≤ r (i + 1) := le_of_lt (h2 i (i + 1) hi1 (Nat.lt_succ_self i))
    have lower_bound_on_T : IsPullback (e (i + 1) hi).hom (s'.blowup_sequence_step i) (s.pullback_stratum_map φ r_le_bound)
        (e i h_le_length_2).hom := by
      refine IsPullback.of_horiz_isIso ⟨?_⟩
      exact (reduction_coordinate_height_dichotomy i hi r_le_bound).symm
    have norm_diff_squared_bound : IsPullback
        (pullback.snd φ (s.stratum_inclusion (r (i + 1))) ≫ s.alg_indep_elim (le_of_eq (fiber_product_construction (i + 1) hi1).symm))
        (s.pullback_stratum_map φ r_le_bound) (s.blowup_sequence_step i)
        (pullback.snd φ (s.stratum_inclusion (r i)) ≫ s.alg_indep_elim (le_of_eq (fiber_product_construction i h_le_length_2).symm)) :=
      consecutive_center_pullback s φ i (r i) (r (i + 1)) (fiber_product_construction i h_le_length_2) (fiber_product_construction (i + 1) hi1) r_le_bound
        (le_of_eq (fiber_product_construction i h_le_length_2).symm) (le_of_eq (fiber_product_construction (i + 1) hi1).symm)
    exact lower_bound_on_T.paste_horiz norm_diff_squared_bound
  · intro i hi
    have h_le_length_2 : i ≤ s'.length := le_of_lt hi
    rw [h7 i hi]
    exact center_comap_equal_when_index_equal s (le_of_eq (fiber_product_construction i h_le_length_2).symm) (fiber_product_construction i h_le_length_2) (e i h_le_length_2).hom
      (pullback.snd φ (s.stratum_inclusion (r i)))

theorem stratification_lift.lift_preserves_length_under_surjective {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Surjective φ] {s' : blowup_sequence X'} {s : blowup_sequence X}
    (h : stratification_lift φ s' s) (hc : ∀ i : ℕ, i < s.length → s.center i ≠ ⊤) :
    s'.length = s.length := by
  refine h.respects_complex_length_eq ?_
  refine pullback_center_support_nonempty φ s
    (fun i hi => nontrivial_ideal_support_nonempty (s.center i) (hc i hi)) ?_
  intro i _ x _
  exact φ.surjective _

theorem stratification_lift.lift_implies_equivalence_under_surjective {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Surjective φ] {s' : blowup_sequence X'} {s : blowup_sequence X}
    (h : stratification_lift φ s' s) (hc : ∀ i : ℕ, i < s.length → s.center i ≠ ⊤) :
    morphism_respects_complexes φ s' s := by
  refine h.tower_morphism_implies ?_
  refine pullback_center_support_nonempty φ s
    (fun i hi => nontrivial_ideal_support_nonempty (s.center i) (hc i hi)) ?_
  intro i _ x _
  exact φ.surjective _

end ideal_sheaf_smooth_resolution
