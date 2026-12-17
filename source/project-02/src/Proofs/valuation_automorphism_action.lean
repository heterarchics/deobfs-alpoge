import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

namespace valuation_automorphism_action

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E]

private theorem eq_of_radius_eq {P P' : valuation_subring_data_reduced_basis_valuation k E} (h : P.R = P'.R) : P = P' := by
  cases P; cases P'; cases h; rfl

private noncomputable abbrev alg_equiv_valuation_action : MulAction (E ≃ₐ[F] E) (valuation_subring_data_reduced_basis_valuation k E) where
  smul σ Q := Q.map_3 (FieldIsomorphism.alg_equiv_to_composite_equiv σ)
  one_smul Q := eq_of_radius_eq <| by
    ext x
    exact Iff.rfl
  mul_smul σ τ Q := eq_of_radius_eq <| by
    ext x
    exact Iff.rfl

attribute [local instance] alg_equiv_valuation_action

private theorem decay_preserved_under_scalar_mult [FiniteDimensional F E] (σ : E ≃ₐ[F] E) (Q : valuation_subring_data_reduced_basis_valuation k E) :
    (σ • Q).restrict_2 F = Q.restrict_2 F := eq_of_radius_eq <| by
  ext a
  change algebraMap F E a ∈ Q.R.comap _ ↔ algebraMap F E a ∈ Q.R
  simp [FieldIsomorphism.alg_equiv_to_composite_equiv]

private theorem evaluation_scalar_inv (image_subset_2 : frame_place_compatibility) [alg_closed_char_zero_with_transcendental_ext k E] (σ : E ≃ₐ[F] E) (Q : valuation_subring_data_reduced_basis_valuation k E)
    (f : E) : (σ • Q).to_fin_conversion (σ f) = Q.to_fin_conversion f :=
  (image_subset_2 k E E (FieldIsomorphism.alg_equiv_to_composite_equiv σ) Q f).1

private theorem valuation_rank_invariant_under_action (image_subset_2 : frame_place_compatibility) [alg_closed_char_zero_with_transcendental_ext k E] [FiniteDimensional F E]
    (σ : E ≃ₐ[F] E) (Q : valuation_subring_data_reduced_basis_valuation k E) : (σ • Q).restricted_degree F = Q.restricted_degree F := by
  unfold valuation_subring_data_reduced_basis_valuation.restricted_degree
  rw [decay_preserved_under_scalar_mult]
  have h := evaluation_scalar_inv image_subset_2 σ Q (algebraMap F E (Q.restrict_2 F).frame_K_of_other_place)
  rw [AlgEquiv.commutes] at h
  rw [h]

private theorem stabilizer_card_equals_rank (subordinate_pair_2 : galois_transitivity_on_places) (hSR : place_splitting_sum_equals_degree) (image_subset_2 : frame_place_compatibility)
    [FiniteDimensional F E] [IsGalois F E] [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k E] (Q : valuation_subring_data_reduced_basis_valuation k E) :
    Nat.card (MulAction.stabilizer (E ≃ₐ[F] E) Q) = Q.restricted_degree F := by
  obtain ⟨S, hS, hsum⟩ := hSR k F E (Q.restrict_2 F)
  have h_diff_det_hyp : ∀ Q' ∈ S, Q'.restricted_degree F = Q.restricted_degree F := by
    intro Q' hQ'
    obtain ⟨σ, rfl⟩ := subordinate_pair_2 k F E Q Q' ((hS Q').2 hQ').symm
    exact valuation_rank_invariant_under_action image_subset_2 σ Q
  rw [Finset.sum_congr rfl h_diff_det_hyp, Finset.sum_const, smul_eq_mul] at hsum
  have h_stability : MulAction.orbit (E ≃ₐ[F] E) Q = (S : Set (valuation_subring_data_reduced_basis_valuation k E)) := by
    ext Q'
    simp only [MulAction.mem_orbit_iff, Finset.mem_coe, ← hS]
    constructor
    · rintro ⟨σ, rfl⟩
      exact decay_preserved_under_scalar_mult σ Q
    · intro h
      exact subordinate_pair_2 k F E Q Q' h.symm
  have hidx := MulAction.index_stabilizer (E ≃ₐ[F] E) Q
  rw [h_stability, Set.ncard_coe_finset] at hidx
  have hmul := (MulAction.stabilizer (E ≃ₐ[F] E) Q).card_mul_index
  rw [hidx, IsGalois.card_aut_eq_finrank, ← hsum, mul_comm (S.card)] at hmul
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨Q, (hS Q).1 rfl⟩
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private theorem valuation_alt_zero_maps_to_zero (Q : valuation_subring_data_reduced_basis_valuation k E) : Q.to_fin_conversion 0 = 0 := by
  have h_set_eq_singleton : {n : ℕ | ∃ h : (0 : E) ∈ Q.R, (⟨0, h⟩ : Q.R) ∈ (IsLocalRing.maximalIdeal Q.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨Q.R.zero_mem, Submodule.zero_mem _⟩
  unfold valuation_subring_data_reduced_basis_valuation.to_fin_conversion valuation_subring_data_reduced_basis_valuation.maximal_ideal_power_membership_valuation_arithmetic_laurent_series
  split_ifs with h0
  · rw [h_set_eq_singleton, Nat.sSup_of_not_bddAbove not_bddAbove_univ, Nat.cast_zero]
  · exact absurd Q.R.zero_mem h0

section l_function_analytic

variable (h_tail_span : valuation_multiplicative_reduced_basis_valuation) (mult_to_add_valuation : valuation_additive_reduced_basis_valuation) (o_in_class : valuation_trivial_on_base_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext k E] (Q : valuation_subring_data_reduced_basis_valuation k E)
include h_tail_span o_in_class

omit h_tail_span in
private theorem height_one_valuation_one : Q.to_fin_conversion (1 : E) = 0 := by
  simpa using o_in_class k E Q 1 one_ne_zero

private theorem valuation_inv_negates {a : E} (ha : a ≠ 0) : Q.to_fin_conversion a⁻¹ = -Q.to_fin_conversion a := by
  have h := h_tail_span k E Q a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, height_one_valuation_one o_in_class] at h
  omega

private theorem val_neg_valuation_algebraic_properties_3 {n : ℤ} {a : E} (h : Q.upper_tail_sup n a) : Q.upper_tail_sup n (-a) := by
  unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup at *
  by_cases ha : a = 0
  · left
    simp [ha]
  right
  have hm1 : Q.to_fin_conversion (-1 : E) = 0 := by simpa using o_in_class k E Q (-1) (by norm_num)
  rw [neg_eq_neg_one_mul, h_tail_span k E Q _ _ (by norm_num) ha, hm1, zero_add]
  exact h.resolve_left ha

include mult_to_add_valuation in
private theorem val_sub_valuation_algebraic_properties_3 {n : ℤ} {a b : E} (ha : Q.upper_tail_sup n a) (hb : Q.upper_tail_sup n b) : Q.upper_tail_sup n (a - b) := by
  rw [sub_eq_add_neg]
  exact mult_to_add_valuation k E Q n a (-b) ha (val_neg_valuation_algebraic_properties_3 h_tail_span o_in_class Q hb)

omit o_in_class in
private theorem field_valuation_mul {m n : ℤ} {a b : E} (ha : Q.upper_tail_sup m a) (hb : Q.upper_tail_sup n b) :
    Q.upper_tail_sup (m + n) (a * b) := by
  unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup at *
  by_cases a0 : a = 0
  · left
    simp [a0]
  by_cases index_three : b = 0
  · left
    simp [index_three]
  right
  rw [h_tail_span k E Q a b a0 index_three]
  have := ha.resolve_left a0
  have := hb.resolve_left index_three
  omega

omit h_tail_span o_in_class [alg_closed_char_zero_with_transcendental_ext k E] in
private theorem val_mono_valuation_algebraic_properties_3 {m n : ℤ} {a : E} (hmn : m ≤ n) (h : Q.upper_tail_sup n a) : Q.upper_tail_sup m a := by
  unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup at *
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (hmn.trans h)

omit h_tail_span o_in_class [alg_closed_char_zero_with_transcendental_ext k E] in
private theorem valuation_all_powers_implies_zero {d : E} (h : ∀ j : ℕ, Q.upper_tail_sup j d) : d = 0 := by
  by_contra hd
  have h1 := (h ((Q.to_fin_conversion d).toNat + 1)).resolve_left hd
  have h2 := Int.self_le_toNat (Q.to_fin_conversion d)
  push_cast at h1
  omega

include mult_to_add_valuation in
private theorem valuation_sum_nonzero_valuation_automorphism_action {a b : E} (ha : Q.to_fin_conversion a = 1) (a0 : a ≠ 0) (hb : Q.upper_tail_sup 2 b) :
    a + b ≠ 0 ∧ Q.to_fin_conversion (a + b) = 1 := by
  have hnot : ¬ Q.upper_tail_sup 2 (a + b) := by
    intro h
    have h' : Q.upper_tail_sup 2 a := by simpa using val_sub_valuation_algebraic_properties_3 h_tail_span mult_to_add_valuation o_in_class Q h hb
    have := h'.resolve_left a0
    omega
  have hab : a + b ≠ 0 := fun h => hnot (Or.inl h)
  have h1 : Q.upper_tail_sup 1 (a + b) :=
    mult_to_add_valuation k E Q 1 a b (Or.inr ha.ge) (val_mono_valuation_algebraic_properties_3 Q (by norm_num) hb)
  refine ⟨hab, ?_⟩
  have := h1.resolve_left hab
  have : ¬ 2 ≤ Q.to_fin_conversion (a + b) := fun h => hnot (Or.inr h)
  omega

end l_function_analytic

section Fix

variable (image_subset_2 : frame_place_compatibility) (h_tail_span : valuation_multiplicative_reduced_basis_valuation) (mult_to_add_valuation : valuation_additive_reduced_basis_valuation) (o_in_class : valuation_trivial_on_base_reduced_basis_valuation) (h_moment_condition : valuation_residue_approximation)
  [alg_closed_char_zero_with_transcendental_ext k E] (Q : valuation_subring_data_reduced_basis_valuation k E)

include image_subset_2 in
private theorem valuation_invariant_under_symmetry {σ : E ≃ₐ[F] E} (hσ : σ • Q = Q) (f : E) : Q.to_fin_conversion (σ f) = Q.to_fin_conversion f := by
  have h := evaluation_scalar_inv image_subset_2 σ Q f
  rwa [hσ] at h

include image_subset_2 in
private theorem valuation_relation_preserved_under_symmetry {σ : E ≃ₐ[F] E} (hσ : σ • Q = Q) {n : ℤ} {a : E} (h : Q.upper_tail_sup n a) :
    Q.upper_tail_sup n (σ a) := by
  unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup at *
  rcases h with h | h
  · left
    simp [h]
  · right
    rwa [valuation_invariant_under_symmetry image_subset_2 Q hσ]

include image_subset_2 h_tail_span mult_to_add_valuation o_in_class h_moment_condition in
private theorem automorphism_is_identity_from_valuation_condition [FiniteDimensional F E] (z : E) (hz : Q.to_fin_conversion z = 1)
    (ρ : E ≃ₐ[F] E) (hρ : ρ • Q = Q) (h2 : Q.upper_tail_sup 2 (ρ z - z)) : ρ = 1 := by
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [valuation_alt_zero_maps_to_zero] at hz
    exact zero_ne_one hz
  have house_pow_le_pow_house : ∀ n : ℕ, (ρ ^ n) • Q = Q ∧ Q.upper_tail_sup 2 ((ρ ^ n) z - z) := by
    intro n
    induction n with
    | zero => exact ⟨one_smul _ Q, Or.inl (by simp)⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ', mul_smul, ih.1, hρ], ?_⟩
      have he : (ρ ^ (n + 1)) z - z = ρ ((ρ ^ n) z - z) + (ρ z - z) := by
        rw [pow_succ', AlgEquiv.mul_apply, map_sub]
        ring
      rw [he]
      exact mult_to_add_valuation k E Q 2 _ _ (valuation_relation_preserved_under_symmetry image_subset_2 Q hρ ih.2) h2
  set m := orderOf ρ with hm
  have hm0 : 0 < m := orderOf_pos ρ
  set w := ∑ n ∈ Finset.range m, (ρ ^ n) z with hw
  have norm_rho_w_lt : ρ w = w := by
    have h1 := Finset.sum_range_succ' (fun n => (ρ ^ n) z) m
    rw [Finset.sum_range_succ, pow_orderOf_eq_one, pow_zero] at h1
    rw [hw, map_sum]
    simp only [← AlgEquiv.mul_apply, ← pow_succ']
    exact (add_right_cancel h1).symm
  have hwz : w = algebraMap k E (m : k) * z + ∑ n ∈ Finset.range m, ((ρ ^ n) z - z) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, map_natCast, nsmul_eq_mul,
      hw]
    ring
  have main_conjunction_third_group_holds : (m : k) ≠ 0 := by
    have := (inferInstance : alg_closed_char_zero_with_transcendental_ext k E).char_zero_k
    exact_mod_cast hm0.ne'
  have h_convolution_2 : Q.to_fin_conversion (algebraMap k E (m : k) * z) = 1 := by
    rw [h_tail_span k E Q _ _ ((map_ne_zero _).mpr main_conjunction_third_group_holds) z0, o_in_class k E Q _ main_conjunction_third_group_holds, hz, zero_add]
  have hsum : Q.upper_tail_sup 2 (∑ n ∈ Finset.range m, ((ρ ^ n) z - z)) :=
    Finset.sum_induction _ (Q.upper_tail_sup 2) (fun a b ha hb => mult_to_add_valuation k E Q 2 a b ha hb) (Or.inl rfl)
      (fun n _ => (house_pow_le_pow_house n).2)
  obtain ⟨kronecker_delta_index, hw1⟩ := valuation_sum_nonzero_valuation_automorphism_action h_tail_span mult_to_add_valuation o_in_class Q h_convolution_2
    (mul_ne_zero ((map_ne_zero _).mpr main_conjunction_third_group_holds) z0) hsum
  rw [← hwz] at kronecker_delta_index hw1
  have hconst : ∀ c : k, ρ (algebraMap k E c) = algebraMap k E c := fun c => by
    rw [IsScalarTower.algebraMap_apply k F E, AlgEquiv.commutes]
  have reduce_polynomial_identity_to_S : ∀ j : ℕ, ∀ f : E, Q.upper_tail_sup 0 f → Q.upper_tail_sup j (ρ f - f) := by
    intro j
    induction j with
    | zero =>
      intro f hf
      simpa using val_sub_valuation_algebraic_properties_3 h_tail_span mult_to_add_valuation o_in_class Q (valuation_relation_preserved_under_symmetry image_subset_2 Q hρ hf) hf
    | succ j ih =>
      intro f hf
      have hc := h_moment_condition k E Q f hf
      obtain ⟨f1, hf1⟩ : ∃ f1, f1 = (f - algebraMap k E (Q.val f)) / w := ⟨_, rfl⟩
      have hfe : f = algebraMap k E (Q.val f) + w * f1 := by
        rw [hf1, mul_div_cancel₀ _ kronecker_delta_index]
        ring
      have h_upper_tail_sup_11 : Q.upper_tail_sup 0 f1 := by
        have hwi : Q.upper_tail_sup (-1) w⁻¹ := Or.inr (by rw [valuation_inv_negates h_tail_span o_in_class Q kronecker_delta_index, hw1])
        have := field_valuation_mul h_tail_span Q hc hwi
        rw [hf1, div_eq_mul_inv]
        simpa using this
      have key : ρ f - f = w * (ρ f1 - f1) := by
        rw [hfe, map_add, map_mul, norm_rho_w_lt, hconst]
        ring
      rw [key]
      have := field_valuation_mul h_tail_span Q (Or.inr hw1.ge : Q.upper_tail_sup 1 w) (ih f1 h_upper_tail_sup_11)
      push_cast
      rwa [add_comm]
  have hfix : ∀ f : E, Q.upper_tail_sup 0 f → ρ f = f := fun f hf =>
    sub_eq_zero.mp (valuation_all_powers_implies_zero Q fun j => reduce_polynomial_identity_to_S j f hf)
  ext f
  rw [AlgEquiv.one_apply]
  by_cases hf : Q.upper_tail_sup 0 f
  · exact hfix f hf
  have pair_zero_eq_encode_decode_state : f ≠ 0 := fun h => hf (Or.inl h)
  have hfi : Q.upper_tail_sup 0 f⁻¹ := by
    right
    have : Q.to_fin_conversion f < 0 := by
      by_contra h
      exact hf (Or.inr (not_lt.mp h))
    rw [valuation_inv_negates h_tail_span o_in_class Q pair_zero_eq_encode_decode_state]
    omega
  have := hfix f⁻¹ hfi
  rwa [map_inv₀, inv_inj] at this

include image_subset_2 h_tail_span mult_to_add_valuation o_in_class h_moment_condition in
private theorem automorphism_determined_by_valuation_ratio [FiniteDimensional F E] (z : E) (hz : Q.to_fin_conversion z = 1)
    (σ τ : E ≃ₐ[F] E) (hσ : σ • Q = Q) (hτ : τ • Q = Q)
    (frame_derivative_formula : Q.val (σ z / z) = Q.val (τ z / z)) : σ = τ := by
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [valuation_alt_zero_maps_to_zero] at hz
    exact zero_ne_one hz
  have hτi : τ⁻¹ • Q = Q := by rw [inv_smul_eq_iff, hτ]
  have hρ : (τ⁻¹ * σ) • Q = Q := by rw [mul_smul, hσ, hτi]
  have hunit : ∀ {φ : E ≃ₐ[F] E}, φ • Q = Q → Q.upper_tail_sup 0 (φ z / z) := by
    intro φ hφ
    right
    have phi_is_nonzero : φ z ≠ 0 := (map_ne_zero φ).mpr z0
    rw [div_eq_mul_inv, h_tail_span k E Q _ _ phi_is_nonzero (inv_ne_zero z0), valuation_inv_negates h_tail_span o_in_class Q z0,
      valuation_invariant_under_symmetry image_subset_2 Q hφ, hz]
    norm_num
  have hu := h_moment_condition k E Q _ (hunit hσ)
  have hv' := h_moment_condition k E Q _ (hunit hτ)
  rw [frame_derivative_formula] at hu
  have hd : Q.upper_tail_sup 1 (σ z / z - τ z / z) := by
    have := val_sub_valuation_algebraic_properties_3 h_tail_span mult_to_add_valuation o_in_class Q hu hv'
    simpa using this
  have h2 : Q.upper_tail_sup 2 (σ z - τ z) := by
    have := field_valuation_mul h_tail_span Q (Or.inr hz.ge : Q.upper_tail_sup 1 z) hd
    have he : z * (σ z / z - τ z / z) = σ z - τ z := by
      field_simp
    rw [he] at this
    simpa using this
  have h2' : Q.upper_tail_sup 2 ((τ⁻¹ * σ) z - z) := by
    have := valuation_relation_preserved_under_symmetry image_subset_2 Q hτi h2
    rwa [map_sub, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply] at this
  have := automorphism_is_identity_from_valuation_condition image_subset_2 h_tail_span mult_to_add_valuation o_in_class h_moment_condition Q z hz (τ⁻¹ * σ) hρ h2'
  exact (inv_mul_eq_one.mp this).symm

end Fix

end valuation_automorphism_action

theorem main_result_instance : prop_n_thirteen_hypothesis_implication_chain := by
  intro subordinate_pair_2 hSR _ image_subset_2 _ _ _ h_tail_span mult_to_add_valuation o_in_class _ h_moment_condition k F E _ _ _ _ _ _ _ _ _ _ _ Q z hz
  exact ⟨valuation_automorphism_action.stabilizer_card_equals_rank subordinate_pair_2 hSR image_subset_2 Q, fun σ τ hσ hτ frame_derivative_formula =>
    valuation_automorphism_action.automorphism_determined_by_valuation_ratio image_subset_2 h_tail_span mult_to_add_valuation o_in_class h_moment_condition Q z hz σ τ hσ hτ frame_derivative_formula⟩

end bounded_height_framework.reduced_basis_valuation
