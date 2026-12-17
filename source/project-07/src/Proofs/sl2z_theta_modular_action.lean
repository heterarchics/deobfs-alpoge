module
public import Proofs.stabilizer_generators
public import Proofs.sl2z_mod_p_invariance
import Proofs.sl2z_modular_forms
import Proofs.eisenstein_series_identities
import Proofs.weierstrass_p_injectivity
import Proofs.eisenstein_j_invariant_values

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix ModularGroup
open scoped MatrixGroups

section Helpers

private lemma sl2z_reduction_mul (p : ℕ) (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map (↑) * h.1.map (↑) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma sl2_mulVec_nonzero (p : ℕ) (g : SL(2, ℤ)) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := by
  intro h
  apply ha
  have h' := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simp only [mulVec_zero] at h'
  rwa [mulVec_mulVec, ← sl2z_reduction_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec] at h'

private lemma sl2z_neg_mulVec (p : ℕ) (g : SL(2, ℤ)) (a : Fin 2 → ZMod p) :
    ((-g).1.map ((↑) : ℤ → ZMod p)).mulVec a = -((g.1.map ((↑) : ℤ → ZMod p)).mulVec a) := by
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.map_neg _ Int.cast_neg, Matrix.neg_mulVec]

private lemma sl2z_one_mulVec_id (p : ℕ) (a : Fin 2 → ZMod p) :
    ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a = a := by
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]

private lemma theta_transformation_under_congruence {p c : ℕ} [Fact p.Prime] {U : SL(2, ℤ)} (hU : U ∈ stabilizer_generators c)
    (a : Fin 2 → ZMod p) :
    weierstrass_p_at_lattice_point p ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (special_point_in_upper_half_plane c) =
      sigma_denominator U (special_point_in_upper_half_plane c) ^ 2 * weierstrass_p_at_lattice_point p a (special_point_in_upper_half_plane c) := by
  have h := division_polynomial_transformation p U a (special_point_in_upper_half_plane c)
  rwa [(stabilizer_characterization_valuation_height_bounds_5 c U).2 hU] at h

private lemma distinct_theta_and_integrality (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3) {p c : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ stabilizer_generators c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a)
    (hj : modular_j_invariant_ratio (special_point_in_upper_half_plane c) ∈ cyclotomic_subring p) {U : SL(2, ℤ)}
    (hU : U ∈ stabilizer_generators c) (hU' : -U ∈ stabilizer_generators c) :
    weierstrass_p_at_lattice_point p b (special_point_in_upper_half_plane c) ≠
        weierstrass_p_at_lattice_point p ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (special_point_in_upper_half_plane c) ∧
      ∃ m : ℕ, IsIntegral (cyclotomic_subring p) ((p : ℂ) ^ m /
        eta_quotient_ratio p b ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (special_point_in_upper_half_plane c)) := by
  have h₀ := sl2_mulVec_nonzero p U ha
  have h₁ := hab U hU
  have h₂ : b ≠ -((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) := by
    rw [← sl2z_neg_mulVec]
    exact hab _ hU'
  exact ⟨invariant_separates_vectors p _ _ hb h₀ h₁ h₂ _,
    inverse_j_is_integral h_q_plus_one_bound hb h₀ h₁ h₂ hj⟩

private lemma distinct_theta_implies_nonzero_denom {p : ℕ} {a b : Fin 2 → ZMod p} {τ : ℍ}
    (h : weierstrass_p_at_lattice_point p b τ ≠ weierstrass_p_at_lattice_point p a τ) : eta_quotient_ratio p b a τ ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h)) (pow_ne_zero _ (discriminant_nonzero_valuation_height_bounds_5_3 τ))

private lemma u_ne_v_and_integrality_ratio {p : ℕ} [Fact p.Prime] {u v K W : ℂ} (c : ℕ)
    (hK : (6 : ℂ) ^ 48 = K * c) (hD : (u - v) ^ 12 = K * W) (hK0 : K ≠ 0) (h_w_nonneg : W ≠ 0) {m : ℕ}
    (hW : IsIntegral (cyclotomic_subring p) ((p : ℂ) ^ m / W)) :
    u ≠ v ∧ ∃ n : ℕ, IsIntegral (cyclotomic_subring p) ((6 * p : ℂ) ^ n / (u - v)) := by
  have hKW : K * W ≠ 0 := mul_ne_zero hK0 h_w_nonneg
  have hD0 : u - v ≠ 0 := fun h => hKW (by rw [← hD, h, zero_pow (by norm_num)])
  refine ⟨sub_ne_zero.1 hD0, m + 4, ?_⟩
  have hc : IsIntegral (cyclotomic_subring p)
      (((c * 6 ^ (12 * m) * p ^ (11 * m + 48) : ℕ)) : ℂ) := by
    exact isIntegral_natCast (R := cyclotomic_subring p) (B := ℂ) _
  refine IsIntegral.of_pow (n := 12) (by norm_num) ?_
  have e : ((6 * p : ℂ) ^ (m + 4) / (u - v)) ^ 12 =
      (((c * 6 ^ (12 * m) * p ^ (11 * m + 48) : ℕ)) : ℂ) * ((p : ℂ) ^ m / W) := by
    rw [div_pow, hD, mul_div_assoc', div_eq_div_iff hKW h_w_nonneg]
    push_cast
    linear_combination ((6 : ℂ) ^ (12 * m) * (p : ℂ) ^ (12 * m + 48) * W) * hK
  rw [e]
  exact hc.mul hW

end Helpers

private lemma theta_distinct_and_integrality_c0 (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3) {p : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ stabilizer_generators 0, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    scaled_weierstrass_triple 2 p b (special_point_in_upper_half_plane 0) ≠ scaled_weierstrass_triple 2 p a (special_point_in_upper_half_plane 0) ∧
      ∃ m : ℕ, IsIntegral (cyclotomic_subring p) ((6 * p : ℂ) ^ m /
        (scaled_weierstrass_triple 2 p b (special_point_in_upper_half_plane 0) - scaled_weierstrass_triple 2 p a (special_point_in_upper_half_plane 0))) := by
  have hj : modular_j_invariant_ratio (special_point_in_upper_half_plane 0) ∈ cyclotomic_subring p := by
    rw [special_point_at_zero_equals_rho, j_invariant_vanishes_at_rho]
    exact zero_mem _
  have h1 : (1 : SL(2, ℤ)) ∈ stabilizer_generators 0 := stabilizer_contains_identity 0
  have hm1 : (-1 : SL(2, ℤ)) ∈ stabilizer_generators 0 := by simp [stabilizer_generators]
  have hR : S * T ∈ stabilizer_generators 0 := by simp [stabilizer_generators]
  have hR' : -(S * T) ∈ stabilizer_generators 0 := by simp [stabilizer_generators]
  have hQ : T⁻¹ * S ∈ stabilizer_generators 0 := by simp [stabilizer_generators]
  have hQ' : -(T⁻¹ * S) ∈ stabilizer_generators 0 := by simp [stabilizer_generators]
  obtain ⟨ω, log_deriv_eq_one⟩ : ∃ ω : ℂ, (special_point_in_upper_half_plane 0 : ℂ) = ω := ⟨_, rfl⟩
  have hω : ω ^ 2 = -ω - 1 := by
    rw [← log_deriv_eq_one, special_point_at_zero_equals_rho]
    exact UpperHalfPlane.ρ_sq
  have hfR : sigma_denominator (S * T) (special_point_in_upper_half_plane 0) = ω + 1 := by
    simp [sigma_denominator, ModularGroup.coe_S, ModularGroup.coe_T, log_deriv_eq_one]
  have lin_indep : sigma_denominator (T⁻¹ * S) (special_point_in_upper_half_plane 0) = ω := by
    simp [sigma_denominator, ModularGroup.coe_S, log_deriv_eq_one]
  have h4 : ω ^ 4 = ω := by linear_combination (ω * (ω - 1)) * hω
  have omega_bound : ω - 1 ≠ 0 := by
    intro h
    have hasFDeriv_im_of_hasDerivAt := (special_point_in_upper_half_plane 0).im_pos
    rw [← UpperHalfPlane.coe_im, log_deriv_eq_one, sub_eq_zero.1 h] at hasFDeriv_im_of_hasDerivAt
    simp at hasFDeriv_im_of_hasDerivAt
  have h_c_sq_bound : eisenstein_g2_scaled (special_point_in_upper_half_plane 0) = 0 := by
    have h := (eisenstein_series_transformation (T⁻¹ * S) (special_point_in_upper_half_plane 0)).1
    rw [(stabilizer_characterization_valuation_height_bounds_5 0 _).2 hQ, lin_indep] at h
    have h' : (ω - 1) * eisenstein_g2_scaled (special_point_in_upper_half_plane 0) = 0 := by
      linear_combination (-1 : ℂ) * h - eisenstein_g2_scaled (special_point_in_upper_half_plane 0) * h4
    exact (mul_eq_zero.1 h').resolve_left omega_bound
  have hC : eisenstein_g3_scaled (special_point_in_upper_half_plane 0) ^ 2 = -(1728 * discriminant_j_invariant (special_point_in_upper_half_plane 0)) := by
    simp only [discriminant_j_invariant, h_c_sq_bound]
    ring
  have hΔ := discriminant_nonzero_valuation_height_bounds_5_3 (special_point_in_upper_half_plane 0)
  have hx1 := theta_transformation_under_congruence (p := p) hR a
  rw [hfR, show (ω + 1) ^ 2 = ω by linear_combination hω] at hx1
  have hx2 := theta_transformation_under_congruence (p := p) hQ a
  rw [lin_indep] at hx2
  obtain ⟨hne1, n1, hn1⟩ := distinct_theta_and_integrality h_q_plus_one_bound ha hb hab hj h1 hm1
  obtain ⟨hne2, shift_two, hn2⟩ := distinct_theta_and_integrality h_q_plus_one_bound ha hb hab hj hR hR'
  obtain ⟨h_valid_configuration, degree_triple, hn3⟩ := distinct_theta_and_integrality h_q_plus_one_bound ha hb hab hj hQ hQ'
  rw [sl2z_one_mulVec_id] at hne1 hn1
  have hW : IsIntegral (cyclotomic_subring p) ((p : ℂ) ^ (n1 + shift_two + degree_triple) /
      (eta_quotient_ratio p b a (special_point_in_upper_half_plane 0) *
        eta_quotient_ratio p b (((S * T).1.map ((↑) : ℤ → ZMod p)).mulVec a) (special_point_in_upper_half_plane 0) *
        eta_quotient_ratio p b (((T⁻¹ * S).1.map ((↑) : ℤ → ZMod p)).mulVec a) (special_point_in_upper_half_plane 0))) := by
    rw [pow_add, pow_add, mul_div_mul_comm, mul_div_mul_comm]
    exact (hn1.mul hn2).mul hn3
  have h_w_nonneg := mul_ne_zero (mul_ne_zero (distinct_theta_implies_nonzero_denom hne1)
    (distinct_theta_implies_nonzero_denom hne2)) (distinct_theta_implies_nonzero_denom h_valid_configuration)
  have hD : (scaled_weierstrass_triple 2 p b (special_point_in_upper_half_plane 0) - scaled_weierstrass_triple 2 p a (special_point_in_upper_half_plane 0)) ^ 12 =
      (1728 : ℂ) ^ 6 * (eta_quotient_ratio p b a (special_point_in_upper_half_plane 0) *
        eta_quotient_ratio p b (((S * T).1.map ((↑) : ℤ → ZMod p)).mulVec a) (special_point_in_upper_half_plane 0) *
        eta_quotient_ratio p b (((T⁻¹ * S).1.map ((↑) : ℤ → ZMod p)).mulVec a) (special_point_in_upper_half_plane 0)) := by
    simp only [scaled_weierstrass_triple, eta_quotient_ratio, hx1, hx2]
    generalize weierstrass_p_at_lattice_point p a (special_point_in_upper_half_plane 0) = X
    generalize weierstrass_p_at_lattice_point p b (special_point_in_upper_half_plane 0) = Y
    generalize eisenstein_g3_scaled (special_point_in_upper_half_plane 0) = C at hC ⊢
    generalize discriminant_j_invariant (special_point_in_upper_half_plane 0) = Δ at hC hΔ ⊢
    have hfac : (Y - X) * (Y - ω * X) * (Y - ω ^ 2 * X) = Y ^ 3 - X ^ 3 := by
      linear_combination (-X * Y ^ 2 + ω * X ^ 2 * Y - (ω - 1) * X ^ 3) * hω
    rw [show C * Y ^ 3 / Δ - C * X ^ 3 / Δ =
      C * ((Y - X) * (Y - ω * X) * (Y - ω ^ 2 * X)) / Δ by rw [hfac]; ring]
    rw [div_pow, mul_pow, show C ^ 12 = (C ^ 2) ^ 6 by ring, hC]
    generalize (1728 : ℂ) = k
    field_simp
  exact u_ne_v_and_integrality_ratio (2 ^ 12 * 3 ^ 30) (by norm_num) hD (by norm_num) h_w_nonneg hW

private lemma theta_distinct_and_integrality_c1 (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3) {p : ℕ} [Fact p.Prime] {c : ℕ} (hc : c ≠ 0)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ stabilizer_generators c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    scaled_weierstrass_triple 1 p b (special_point_in_upper_half_plane c) ≠ scaled_weierstrass_triple 1 p a (special_point_in_upper_half_plane c) ∧
      ∃ m : ℕ, IsIntegral (cyclotomic_subring p) ((6 * p : ℂ) ^ m /
        (scaled_weierstrass_triple 1 p b (special_point_in_upper_half_plane c) - scaled_weierstrass_triple 1 p a (special_point_in_upper_half_plane c))) := by
  have existence_special_eigenvector : special_point_in_upper_half_plane c = UpperHalfPlane.I := by simp [special_point_in_upper_half_plane, hc]
  have hj : modular_j_invariant_ratio (special_point_in_upper_half_plane c) ∈ cyclotomic_subring p := by
    rw [existence_special_eigenvector, equals_1728]
    exact_mod_cast natCast_mem (cyclotomic_subring p) 1728
  have h1 : (1 : SL(2, ℤ)) ∈ stabilizer_generators c := stabilizer_contains_identity c
  have hm1 : (-1 : SL(2, ℤ)) ∈ stabilizer_generators c := by simp [stabilizer_generators, hc]
  have hS : S ∈ stabilizer_generators c := by simp [stabilizer_generators, hc]
  have hS' : -S ∈ stabilizer_generators c := by simp [stabilizer_generators, hc]
  have bilinear_form_action_on_f_i : sigma_denominator S (special_point_in_upper_half_plane c) = Complex.I := by
    simp [sigma_denominator, ModularGroup.coe_S, existence_special_eigenvector]
  have i_pow_six : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Complex.I_sq]
    norm_num
  have h_c6_eq : eisenstein_g3_scaled (special_point_in_upper_half_plane c) = 0 := by
    have h := (eisenstein_series_transformation S (special_point_in_upper_half_plane c)).2.1
    rw [(stabilizer_characterization_valuation_height_bounds_5 c _).2 hS, bilinear_form_action_on_f_i, i_pow_six] at h
    linear_combination h / 2
  have hC : eisenstein_g2_scaled (special_point_in_upper_half_plane c) ^ 3 = 1728 * discriminant_j_invariant (special_point_in_upper_half_plane c) := by
    simp only [discriminant_j_invariant, h_c6_eq]
    ring
  have hΔ := discriminant_nonzero_valuation_height_bounds_5_3 (special_point_in_upper_half_plane c)
  have hx1 := theta_transformation_under_congruence (p := p) hS a
  rw [bilinear_form_action_on_f_i, Complex.I_sq] at hx1
  obtain ⟨hne1, n1, hn1⟩ := distinct_theta_and_integrality h_q_plus_one_bound ha hb hab hj h1 hm1
  obtain ⟨hne2, shift_two, hn2⟩ := distinct_theta_and_integrality h_q_plus_one_bound ha hb hab hj hS hS'
  rw [sl2z_one_mulVec_id] at hne1 hn1
  have hW : IsIntegral (cyclotomic_subring p) ((p : ℂ) ^ (n1 + shift_two) /
      (eta_quotient_ratio p b a (special_point_in_upper_half_plane c) *
        eta_quotient_ratio p b ((S.1.map ((↑) : ℤ → ZMod p)).mulVec a) (special_point_in_upper_half_plane c))) := by
    rw [pow_add, mul_div_mul_comm]
    exact hn1.mul hn2
  have h_w_nonneg := mul_ne_zero (distinct_theta_implies_nonzero_denom hne1) (distinct_theta_implies_nonzero_denom hne2)
  have hD : (scaled_weierstrass_triple 1 p b (special_point_in_upper_half_plane c) - scaled_weierstrass_triple 1 p a (special_point_in_upper_half_plane c)) ^ 12 =
      (1728 : ℂ) ^ 8 * (eta_quotient_ratio p b a (special_point_in_upper_half_plane c) *
        eta_quotient_ratio p b ((S.1.map ((↑) : ℤ → ZMod p)).mulVec a) (special_point_in_upper_half_plane c)) := by
    simp only [scaled_weierstrass_triple, eta_quotient_ratio, hx1]
    generalize weierstrass_p_at_lattice_point p a (special_point_in_upper_half_plane c) = X
    generalize weierstrass_p_at_lattice_point p b (special_point_in_upper_half_plane c) = Y
    generalize eisenstein_g2_scaled (special_point_in_upper_half_plane c) = C at hC ⊢
    generalize discriminant_j_invariant (special_point_in_upper_half_plane c) = Δ at hC hΔ ⊢
    rw [show C ^ 2 * Y ^ 2 / Δ - C ^ 2 * X ^ 2 / Δ =
      C ^ 2 * ((Y - X) * (Y - -1 * X)) / Δ by ring]
    rw [div_pow, mul_pow, show (C ^ 2) ^ 12 = (C ^ 3) ^ 8 by ring, hC]
    generalize (1728 : ℂ) = k
    field_simp
  exact u_ne_v_and_integrality_ratio (3 ^ 24) (by norm_num) hD (by norm_num) h_w_nonneg hW

theorem theta_distinct_and_integrality_general (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3) {p : ℕ}
    [Fact p.Prime] {c : ℕ} {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ stabilizer_generators c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    scaled_weierstrass_triple (index_select_by_c c) p b (special_point_in_upper_half_plane c) ≠ scaled_weierstrass_triple (index_select_by_c c) p a (special_point_in_upper_half_plane c) ∧
      ∃ m : ℕ, IsIntegral (cyclotomic_subring p) ((6 * p : ℂ) ^ m /
        (scaled_weierstrass_triple (index_select_by_c c) p b (special_point_in_upper_half_plane c) -
          scaled_weierstrass_triple (index_select_by_c c) p a (special_point_in_upper_half_plane c))) := by
  by_cases hc : c = 0
  · subst hc
    rw [show index_select_by_c 0 = 2 from rfl]
    exact theta_distinct_and_integrality_c0 h_q_plus_one_bound ha hb hab
  · rw [show index_select_by_c c = 1 by simp [index_select_by_c, hc]]
    exact theta_distinct_and_integrality_c1 h_q_plus_one_bound hc ha hb hab

end valuation_height_bounds_4
