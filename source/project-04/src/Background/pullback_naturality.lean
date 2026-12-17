import Mathlib
import Background.pushforward_ideal_filtration
import Background.cosimplicial_transitions
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem atlas_iso_induction_all_charts {X' : Scheme.{u}} {s' s'' : blowup_sequence X'}
    (ε : ∀ i : ℕ, i ≤ s'.length → (s'.blowup_sequence_term i ≅ s''.blowup_sequence_term i))
    (h0 : (ε 0 (Nat.zero_le _)).hom ≫ s''.isoZero.hom = s'.isoZero.hom)
    (hst : ∀ i : ℕ, ∀ hi : i < s'.length,
      (ε (i + 1) hi).hom ≫ s''.blowup_sequence_step i = s'.blowup_sequence_step i ≫ (ε i hi.le).hom) :
    ∀ i : ℕ, ∀ hi : i ≤ s'.length, (ε i hi).hom ≫ s''.stratum_inclusion i = s'.stratum_inclusion i := by
  intro i
  induction i with
  | zero =>
    intro hi
    rw [s''.tower_iso_zero_at_zero, s'.tower_iso_zero_at_zero]
    exact h0
  | succ n ih =>
    intro hi
    rw [s''.cosimplicial_object_succ_zeroth_map n, s'.cosimplicial_object_succ_zeroth_map n, ← Category.assoc,
      hst n hi, Category.assoc, ih (Nat.le_of_succ_le hi)]

private def pullback_eq_iso_of_index_eq {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : blowup_sequence X) {a b : ℕ}
    (h : a = b) :
    Limits.pullback φ (s.stratum_inclusion a) ≅ Limits.pullback φ (s.stratum_inclusion b) :=
  eqToIso (by rw [h])

private theorem pullback_eq_iso_fst_compat {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : blowup_sequence X)
    {a b : ℕ} (h : a = b) :
    (pullback_eq_iso_of_index_eq φ s h).hom ≫ Limits.pullback.fst φ (s.stratum_inclusion b)
      = Limits.pullback.fst φ (s.stratum_inclusion a) := by
  subst h
  simp [pullback_eq_iso_of_index_eq]

private theorem pullback_morphism_naturality {X X' : Scheme.{u}} (φ : X' ⟶ X)
    (s : blowup_sequence X) {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b') :
    (pullback_eq_iso_of_index_eq φ s hb).hom ≫ s.pullback_stratum_map φ hab'
      = s.pullback_stratum_map φ hab ≫ (pullback_eq_iso_of_index_eq φ s ha).hom := by
  subst ha
  subst hb
  have hpr : hab = hab' := rfl
  subst hpr
  simp [pullback_eq_iso_of_index_eq]

private theorem center_comap_pullback_eq_of_eq {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : blowup_sequence X) {a b : ℕ}
    (h : a = b) {W : Scheme.{u}} (g : W ⟶ Limits.pullback φ (s.stratum_inclusion a)) :
    (s.center b).comap (g ≫ (pullback_eq_iso_of_index_eq φ s h).hom ≫ Limits.pullback.snd φ (s.stratum_inclusion b))
      = (s.center a).comap (g ≫ Limits.pullback.snd φ (s.stratum_inclusion a)) := by
  subst h
  simp [pullback_eq_iso_of_index_eq]

private theorem strictly_increasing_sequences_le {n m L : ℕ} {r q : ℕ → ℕ} {P : ℕ → Prop}
    (norm_inv_two_real_le_one : ∀ i j : ℕ, j ≤ n → i < j → r i < r j)
    (integral_valued_implies_bounded_denominator : ∀ i, i < m → q i < L)
    (norm_inv_two_rat_le_one : ∀ i j : ℕ, j ≤ m → i < j → q i < q j)
    (h_r_le_r_pow4 : ∀ i, i < L → (P i ↔ ∃ j, j < n ∧ r j = i))
    (hq4 : ∀ i, i < L → (P i ↔ ∃ j, j < m ∧ q j = i)) :
    ∀ i, i < n → i < m → r i ≤ q i := by
  have main : ∀ k i : ℕ, i < k → i < n → i < m → r i ≤ q i := by
    intro k
    induction k with
    | zero => intro i hik; exact absurd hik (Nat.not_lt_zero i)
    | succ k ih =>
      intro i hik opaque_X_property_from_group_data hasFDeriv_im_of_hasDerivAt
      by_contra hcon
      push Not at hcon
      have h_q_ne_zero : q i < L := integral_valued_implies_bounded_denominator i hasFDeriv_im_of_hasDerivAt
      obtain ⟨j, hjn, hj⟩ := (h_r_le_r_pow4 (q i) h_q_ne_zero).mp ((hq4 (q i) h_q_ne_zero).mpr ⟨i, hasFDeriv_im_of_hasDerivAt, rfl⟩)
      have hji : j < i := by
        by_contra hc
        push Not at hc
        rcases Nat.eq_or_lt_of_le hc with h' | h'
        · rw [← h'] at hj
          omega
        · have hlt := norm_inv_two_real_le_one i j hjn.le h'
          omega
      have h1 : r j ≤ q j := ih j (by omega) (by omega) (by omega)
      have h2 : q j < q i := norm_inv_two_rat_le_one j i hasFDeriv_im_of_hasDerivAt.le hji
      omega
  intro i opaque_X_property_from_group_data hasFDeriv_im_of_hasDerivAt
  exact main (i + 1) i (Nat.lt_succ_self i) opaque_X_property_from_group_data hasFDeriv_im_of_hasDerivAt

private theorem strictly_increasing_sequences_unique {n m L : ℕ} {r q : ℕ → ℕ} {P : ℕ → Prop}
    (hr1 : ∀ i, i < n → r i < L)
    (norm_inv_two_real_le_one : ∀ i j : ℕ, j ≤ n → i < j → r i < r j)
    (hrn : r n = L)
    (h_r_le_r_pow4 : ∀ i, i < L → (P i ↔ ∃ j, j < n ∧ r j = i))
    (integral_valued_implies_bounded_denominator : ∀ i, i < m → q i < L)
    (norm_inv_two_rat_le_one : ∀ i j : ℕ, j ≤ m → i < j → q i < q j)
    (hqm : q m = L)
    (hq4 : ∀ i, i < L → (P i ↔ ∃ j, j < m ∧ q j = i)) :
    n = m ∧ ∀ i, i ≤ n → r i = q i := by
  have valuation_of_eval_bounded_by_one := strictly_increasing_sequences_le norm_inv_two_real_le_one integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one h_r_le_r_pow4 hq4
  have le_of_eq_negate_translate := strictly_increasing_sequences_le norm_inv_two_rat_le_one hr1 norm_inv_two_real_le_one hq4 h_r_le_r_pow4
  have heq : ∀ i, i < n → i < m → r i = q i := fun i h1 h2 =>
    le_antisymm (valuation_of_eval_bounded_by_one i h1 h2) (le_of_eq_negate_translate i h2 h1)
  have hnm : n = m := by
    rcases lt_trichotomy n m with hlt | goal_x | hgt
    · exfalso
      have ext_implies_cohomological_dimension_growth_bound : q n < L := integral_valued_implies_bounded_denominator n hlt
      obtain ⟨j, hjn, hj⟩ := (h_r_le_r_pow4 (q n) ext_implies_cohomological_dimension_growth_bound).mp ((hq4 (q n) ext_implies_cohomological_dimension_growth_bound).mpr ⟨n, hlt, rfl⟩)
      have ha : r j = q j := heq j hjn (hjn.trans hlt)
      have hb : q j < q n := norm_inv_two_rat_le_one j n hlt.le hjn
      omega
    · exact goal_x
    · exfalso
      have hrm : r m < L := hr1 m hgt
      obtain ⟨j, hjm, hj⟩ := (hq4 (r m) hrm).mp ((h_r_le_r_pow4 (r m) hrm).mpr ⟨m, hgt, rfl⟩)
      have ha : r j = q j := heq j (hjm.trans hgt) hjm
      have hb : r j < r m := norm_inv_two_real_le_one j m hgt.le hjm
      omega
  refine ⟨hnm, ?_⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with h | h
  · rw [h, hrn, hnm, hqm]
  · exact heq i h (by omega)

namespace stratification_lift

theorem lift_equiv_trans {X X' : Scheme.{u}} {φ : X' ⟶ X} {s : blowup_sequence X} {s' s'' : blowup_sequence X'}
    (h : stratification_lift φ s' s) (e : s'.filtration_isomorphic s'') : stratification_lift φ s'' s := by
  obtain ⟨r, E, hr1, norm_inv_two_real_le_one, h_cubic_identity, h_r_le_r_pow4, hfst, h_decomp_4, center_eq_comap_3⟩ := h
  obtain ⟨hlen, ε, h0, hst, hc⟩ := e
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ i : ℕ, i ≤ s''.length → i ≤ s'.length := fun i hi => le_of_le_of_eq hi hlen.symm
  have h_psi_prop_2 : ∀ i : ℕ, i < s''.length → i < s'.length := fun i hi => lt_of_lt_of_eq hi hlen.symm
  have hSM := atlas_iso_induction_all_charts ε h0 hst
  refine ⟨r, fun i hi => (ε i (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat i hi)).symm ≪≫ E i (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat i hi),
    fun i hi => hr1 i (h_psi_prop_2 i hi), fun i j hj hij => norm_inv_two_real_le_one i j (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat j hj) hij,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hlen]; exact h_cubic_identity
  · intro i hi
    rw [h_r_le_r_pow4 i hi, hlen]
  · intro i hi
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hfst i (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat i hi)]
    rw [← hSM i (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat i hi)]
    simp
  · intro i hi hr
    have h1 := h_decomp_4 i (h_psi_prop_2 i hi) hr
    have h2 := hst i (h_psi_prop_2 i hi)
    have key : s''.blowup_sequence_step i ≫ (ε i (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat i hi.le)).inv
        = (ε (i + 1) (h_psi_prop_2 i hi)).inv ≫ s'.blowup_sequence_step i := by
      rw [← Iso.cancel_iso_hom_left (ε (i + 1) (h_psi_prop_2 i hi)), ← Category.assoc, h2]
      simp
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, key, Category.assoc, h1, Category.assoc]
  · intro i hi
    have h1 := center_eq_comap_3 i (h_psi_prop_2 i hi)
    have h2 := hc i (h_psi_prop_2 i hi)
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [Scheme.IdealSheafData.comap_comp, ← h1, ← h2, ← Scheme.IdealSheafData.comap_comp,
      Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]

theorem lift_equiv_unique {X X' : Scheme.{u}} {φ : X' ⟶ X} {s : blowup_sequence X} {s' s'' : blowup_sequence X'}
    (h : stratification_lift φ s' s) (h' : stratification_lift φ s'' s) : s'.filtration_isomorphic s'' := by
  obtain ⟨r, E, hr1, norm_inv_two_real_le_one, h_cubic_identity, h_r_le_r_pow4, hfst, h_decomp_4, center_eq_comap_3⟩ := h
  obtain ⟨q, G, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one, hq3, hq4, h_decomp_13, scalar_decomposition_weight_step, h_last_17⟩ := h'
  obtain ⟨hnm, cubic_diophantine_bound_for_helper_fn⟩ := strictly_increasing_sequences_unique hr1 norm_inv_two_real_le_one h_cubic_identity h_r_le_r_pow4 integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one hq3 hq4
  refine ⟨hnm, fun i hi => E i hi ≪≫ pullback_eq_iso_of_index_eq φ s (cubic_diophantine_bound_for_helper_fn i hi) ≪≫
    (G i (le_of_le_of_eq hi hnm)).symm, ?_, ?_, ?_⟩
  · have h_min_spec : (G 0 (le_of_le_of_eq (Nat.zero_le _) hnm)).inv ≫ s''.stratum_inclusion 0
        = Limits.pullback.fst φ (s.stratum_inclusion (q 0)) := by
      rw [← h_decomp_13 0 (le_of_le_of_eq (Nat.zero_le _) hnm)]
      simp
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← s''.tower_iso_zero_at_zero, h_min_spec, pullback_eq_iso_fst_compat, hfst 0 (Nat.zero_le _),
      s'.tower_iso_zero_at_zero]
  · intro i hi
    have hr : r i ≤ r (i + 1) := (norm_inv_two_real_le_one i (i + 1) hi (Nat.lt_succ_self i)).le
    have hq' : q i ≤ q (i + 1) :=
      (norm_inv_two_rat_le_one i (i + 1) (le_of_le_of_eq hi hnm) (Nat.lt_succ_self i)).le
    have h1 := h_decomp_4 i hi hr
    have h2 := scalar_decomposition_weight_step i (lt_of_lt_of_eq hi hnm) hq'
    have h_inv_decomposition : (G (i + 1) (le_of_le_of_eq hi hnm)).inv ≫ s''.blowup_sequence_step i
        = s.pullback_stratum_map φ hq' ≫ (G i (le_of_le_of_eq (Nat.le_of_succ_le hi) hnm)).inv := by
      rw [← Iso.cancel_iso_hom_left (G (i + 1) (le_of_le_of_eq hi hnm)), ← Category.assoc,
        Iso.hom_inv_id, Category.id_comp, ← Category.assoc, ← h2]
      simp
    have hL2 := pullback_morphism_naturality φ s (cubic_diophantine_bound_for_helper_fn i (Nat.le_of_succ_le hi))
      (cubic_diophantine_bound_for_helper_fn (i + 1) hi) hr hq'
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, h_inv_decomposition]
    rw [reassoc_of% h1, reassoc_of% hL2]
  · intro i hi
    have h1 := center_eq_comap_3 i hi
    have h2 := h_last_17 i (lt_of_lt_of_eq hi hnm)
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [h2, h1, ← Scheme.IdealSheafData.comap_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact center_comap_pullback_eq_of_eq φ s (cubic_diophantine_bound_for_helper_fn i (Nat.le_of_succ_le hi)) _

end stratification_lift

end ideal_sheaf_smooth_resolution
