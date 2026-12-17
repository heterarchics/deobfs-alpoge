module
public import Proofs.valuation_integral_retraction

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.master_implication_to
open MvPolynomial valuation_subring_approximation_4

theorem finite_set_card_bound {Γ : Type} {s : Set Γ} (hs : s.Finite) {N : ℕ} (h : s.encard ≤ N) :
    hs.toFinset.card ≤ N := by
  rw [hs.encard_eq_coe_toFinset_card] at h
  exact_mod_cast h

theorem valuation_torsion_annihilation {S : number_field_setup} {O : ValuationSubring S.E} (R : integral_retraction_data_structure S O)
    (hunit : O.valuation (R.n : S.E) = 1) (p : ℕ) (hp : p.Prime) (h_selector_def : O.valuation (p : S.E) < 1)
    (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (h_card_avoidance : fixed_value_set_finite O p I) (w : S.G.pointed_stalk_hom S.E) (a : ℕ) (hG : w ∈ R.G₀) (hw : R.choice_admissibility w)
        (hpa : p ^ a • w = 0)
    (hτ : ∀ τ ∈ I, S.base_tag_true τ w - w ∈ R.S₀) : (R.n * p ^ h_card_avoidance.toFinset.card) • w ∈ R.S₀ := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hpn : ¬ p ∣ R.n := by
    rintro ⟨t, ht⟩
    have h : O.valuation (R.n : S.E) < 1 := by
      rw [ht, Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_of_natural_number_le_one_valuation_subring_approximation_2 O t)) h_selector_def
    rw [hunit] at h
    exact lt_irrefl _ h
  set X : ℕ → S.G.pointed_stalk_hom S.E := fun i => p ^ i • w with h_ratio_quantity_eq
  have homogeneous_mul : ∀ i, X i ∈ R.G₀ := fun i => R.G₀.nsmul_mem hG _
  have hXs : ∀ i, R.choice_admissibility (X i) := fun i => (filtration_data_structure_submodule_filtration_floor_decomposition.choice_admissibility.le_integer_shift _ hw _).1
  have recursive_relation : ∀ i, X (i + 1) = p • X i := fun i => by
    simp only [h_ratio_quantity_eq, pow_succ, smul_smul, mul_comm]
  have h_var_index : ∀ i, ∀ τ ∈ I, S.base_tag_true τ (X i) - X i ∈ R.S₀ := fun i τ h_height_bound_15 => by
    simp only [h_ratio_quantity_eq, map_nsmul, ← nsmul_sub]
    exact R.S₀.nsmul_mem (hτ τ h_height_bound_15) _
  obtain ⟨t, ht⟩ : p ^ a ∣ R.n ^ (p ^ a).totient - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ R.n_ne_zero))).1
      (Nat.ModEq.pow_totient (Nat.Coprime.pow_right a
        (Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hpn)))).symm
  have hj : (p ^ a).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.pos a)).ne'
  have hper : ∀ i, (R.n ^ (p ^ a).totient) • X i = X i := fun i => by
    have h1 : R.n ^ (p ^ a).totient = p ^ a * t + 1 := by
      have := Nat.one_le_iff_ne_zero.2 (pow_ne_zero (p ^ a).totient R.n_ne_zero)
      omega
    rw [h1, add_nsmul, one_nsmul, mul_comm, ← smul_smul, h_ratio_quantity_eq]
    simp only [smul_comm (p ^ a) (p ^ i) w, hpa, smul_zero, zero_add]
  set V : ℕ → O.ValueGroup := fun i => R.distance_p1X_2L (X i) with h_eval_3
  have hn : ∀ i, R.distance_p1X_2L (R.n • X i) = R.distance_p1X_2L (X i) := fun i => R.weight_invariant_under_periodic_scalar (hXs i) (homogeneous_mul i) hj
      (hper i)
  have reduce_polynomial_identity_to_S : ∀ i, V (i + 1) ≤ max (O.valuation (p : S.E)) (V i) * V i := fun i => by
    have h := R.weight_bound_for_n_scalar_p_multiple (hXs i) (homogeneous_mul i) p
    rw [← recursive_relation, hn (i + 1)] at h
    exact h
  have h_valuation_bound_5 : ∀ i, V i < 1 := fun i => lt_of_le_of_lt (R.bounded_by_size (hXs i) (homogeneous_mul i)) (hXs i).unit_valued_implies_size_lt_one
  have h_frobenius_defect_eq : ∀ i, V i ≠ 0 → V (i + 1) < V i := fun i h0 =>
    lt_of_le_of_lt (reduce_polynomial_identity_to_S i) (by
      simpa using mul_lt_mul_of_pos_right (max_lt h_selector_def (h_valuation_bound_5 i)) (zero_lt_iff.2 h0))
  have hz : ∀ i, V i = 0 → V (i + 1) = 0 := fun i h0 =>
    le_antisymm (by simpa [h0] using reduce_polynomial_identity_to_S i) zero_le
  have multi_index_state_construction : ∀ i, a ≤ i → V i = 0 := fun i hi => by
    have h_log_height_nonneg_4 : X i = 0 := by
      simp only [h_ratio_quantity_eq]
      rw [show p ^ i = p ^ (i - a) * p ^ a by rw [← pow_add, Nat.sub_add_cancel hi], ← smul_smul,
          hpa,
        smul_zero]
    simp only [h_eval_3, h_log_height_nonneg_4, R.vandermonde_product_zero_is_zero]
  have val_p_ne_zero : O.valuation (p : S.E) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact_mod_cast hp.ne_zero
  have ideal_restriction_norm_bound : ∀ i, V i ≠ 0 → O.valuation (p : S.E) ≤ V i := by
    intro i h0
    by_contra hcon
    push Not at hcon
    have key : ∀ k, V (i + k) ≠ 0 ∧ V (i + k) < O.valuation (p : S.E) := by
      intro k
      induction k with
      | zero => exact ⟨h0, hcon⟩
      | succ k ih =>
        have hl := R.weight_lower_bound_for_n_scalar_p_multiple (hXs (i + k)) (homogeneous_mul (i + k)) p (hn (i + k)) ih.2
        rw [← recursive_relation, hn (i + k + 1)] at hl
        refine ⟨fun norm_nonneg_z => ?_, lt_trans (h_frobenius_defect_eq _ ih.1) ih.2⟩
        have : O.valuation (p : S.E) * V (i + k) = 0 := le_antisymm (norm_nonneg_z ▸ hl) zero_le
        rcases mul_eq_zero.1 this with h | h
        · exact val_p_ne_zero h
        · exact ih.1 h
    exact (key a).1 (multi_index_state_construction (i + a) (by omega))
  have hmem : ∀ i, V i ≠ 0 → V i ∈ {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧
      ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ} := fun i h0 =>
    ⟨ideal_restriction_norm_bound i h0, (h_valuation_bound_5 i).le, R.exists_invariant_element_with_given_valuation I hI (hXs i) (homogeneous_mul i) (h_var_index i)⟩
  have hK := finite_strictly_decreasing_sequence_terminates V _ h_card_avoidance hmem h_frobenius_defect_eq hz
  set K := h_card_avoidance.toFinset.card
  have hps := R.normalize_preserves_hypothesis_and_size (hXs K) (homogeneous_mul K)
  have h0 : R.constant_1 (X K) = 0 := filtration_data_structure_submodule_filtration_floor_decomposition.choice_admissibility.unit_valued_size_zero_implies_eq_zero _ hps.1 hK
  have h := (R.normalize_satisfies_conditions (hXs K) (homogeneous_mul K)).2
  rw [h0, zero_sub, neg_mem_iff] at h
  rw [← smul_smul]
  exact h

end valuation_height_bounds_4.derivation_height_main.master_implication_to
