module
public import Proofs.elliptic_torsion_specialization

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds PowerSeries WeierstrassCurve

open Classical in
private lemma c4_formula_short_weierstrass_valuation_height_bounds_5_2 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    (weierstrass_curve_modified W p T).c₄ =
      -48 * W.a₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + 2 * W.a₄) := by
  simp only [weierstrass_curve_modified, weierstrass_sum_a4_correction, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, h₁, h₂, h₃]
  ring_nf

open Classical in
private lemma c6_formula_short_weierstrass_valuation_height_bounds_5_2 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    (weierstrass_curve_modified W p T).c₆ = -864 * W.a₆ + 3024 * ∑ k ∈ Finset.Ico 1 p,
      (10 * (k • T).xRep 0 ^ 3 + 6 * W.a₄ * (k • T).xRep 0 + 4 * W.a₆) := by
  simp only [weierstrass_curve_modified, weierstrass_sum_a6_correction, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, h₁, h₂, h₃]
  ring_nf

private noncomputable def a4_from_j_invariant (K : Type) [Field K] (j₀ : ℤ) : K⟦X⟧ :=
  if j₀ = 1728 then -27 else -27 * X

private noncomputable def a6_from_j_invariant (K : Type) [Field K] (j₀ : ℤ) : K⟦X⟧ :=
  if j₀ = 1728 then -54 * X else -54

private lemma curve_from_j_invariant_coefficients (K : Type) [Field K] (j₀ : ℤ) :
    (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).a₁ = 0 ∧ (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).a₂ = 0 ∧
      (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).a₃ = 0 ∧
      (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).a₄ = HahnSeries.ofPowerSeries ℤ K (a4_from_j_invariant K j₀) ∧
      (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).a₆ = HahnSeries.ofPowerSeries ℤ K (a6_from_j_invariant K j₀) := by
  unfold weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 weierstrass_curve_j0_t a4_from_j_invariant a6_from_j_invariant
  split_ifs <;> simp [HahnSeries.ofPowerSeries_X, map_ofNat]

private lemma ell_invariants_at_zero (K : Type) [Field K] (j₀ : ℤ) :
    (weierstrass_curve_j0_t j₀ (0 : K)).a₁ = 0 ∧ (weierstrass_curve_j0_t j₀ (0 : K)).a₂ = 0 ∧
      (weierstrass_curve_j0_t j₀ (0 : K)).a₃ = 0 ∧
      (weierstrass_curve_j0_t j₀ (0 : K)).a₄ = constantCoeff (a4_from_j_invariant K j₀) ∧
      (weierstrass_curve_j0_t j₀ (0 : K)).a₆ = constantCoeff (a6_from_j_invariant K j₀) := by
  unfold weierstrass_curve_j0_t a4_from_j_invariant a6_from_j_invariant
  split_ifs <;> simp [map_ofNat]

open Classical in
private lemma constant_coeff_c4_c6_reduction {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (T : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).toAffine.Point) (T₀ : (weierstrass_curve_j0_t j₀ (0 : K)).toAffine.Point)
    (xs : ℕ → K⟦X⟧)
    (hxs : ∀ k : ℕ, 0 < k → k < p → (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (xs k))
    (h_const_coeff_eq : ∀ k : ℕ, 0 < k → k < p → constantCoeff (xs k) = (k • T₀).xRep 0) (C A : K⟦X⟧)
    (hC : (weierstrass_curve_modified (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀) p T).c₄ = HahnSeries.ofPowerSeries ℤ K C)
    (hA : (weierstrass_curve_modified (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A) :
    constantCoeff C = (weierstrass_curve_modified (weierstrass_curve_j0_t j₀ (0 : K)) p T₀).c₄ ∧
      constantCoeff A = (weierstrass_curve_modified (weierstrass_curve_j0_t j₀ (0 : K)) p T₀).c₆ := by
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := curve_from_j_invariant_coefficients K j₀
  obtain ⟨g₁, g₂, g₃, g₄, x_nnreal⟩ := ell_invariants_at_zero K j₀
  have hC' : C = -48 * a4_from_j_invariant K j₀ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * xs k ^ 2 + 2 * a4_from_j_invariant K j₀) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    have hsum : ∑ k ∈ Finset.Ico 1 p,
        (6 * (k • T).xRep 0 ^ 2 + 2 * HahnSeries.ofPowerSeries ℤ K (a4_from_j_invariant K j₀)) =
        ∑ k ∈ Finset.Ico 1 p, (6 * HahnSeries.ofPowerSeries ℤ K (xs k) ^ 2 +
          2 * HahnSeries.ofPowerSeries ℤ K (a4_from_j_invariant K j₀)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [hxs k hk₁ hk₂]
    rw [← hC, c4_formula_short_weierstrass_valuation_height_bounds_5_2 _ p T h₁ h₂ h₃, h₄, hsum]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
  have hA' : A = -864 * a6_from_j_invariant K j₀ + 3024 * ∑ k ∈ Finset.Ico 1 p,
      (10 * xs k ^ 3 + 6 * a4_from_j_invariant K j₀ * xs k + 4 * a6_from_j_invariant K j₀) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    have hsum : ∑ k ∈ Finset.Ico 1 p, (10 * (k • T).xRep 0 ^ 3 +
        6 * HahnSeries.ofPowerSeries ℤ K (a4_from_j_invariant K j₀) * (k • T).xRep 0 +
        4 * HahnSeries.ofPowerSeries ℤ K (a6_from_j_invariant K j₀)) =
        ∑ k ∈ Finset.Ico 1 p, (10 * HahnSeries.ofPowerSeries ℤ K (xs k) ^ 3 +
          6 * HahnSeries.ofPowerSeries ℤ K (a4_from_j_invariant K j₀) * HahnSeries.ofPowerSeries ℤ K (xs k) +
          4 * HahnSeries.ofPowerSeries ℤ K (a6_from_j_invariant K j₀)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [hxs k hk₁ hk₂]
    rw [← hA, c6_formula_short_weierstrass_valuation_height_bounds_5_2 _ p T h₁ h₂ h₃, h₄, h₆, hsum]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
  have hs₀ : ∀ f : K → K, ∑ k ∈ Finset.Ico 1 p, f (constantCoeff (xs k)) =
      ∑ k ∈ Finset.Ico 1 p, f ((k • T₀).xRep 0) := fun f =>
    Finset.sum_congr rfl fun k hk => by
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [h_const_coeff_eq k hk₁ hk₂]
  refine ⟨?_, ?_⟩
  · rw [hC', c4_formula_short_weierstrass_valuation_height_bounds_5_2 _ p T₀ g₁ g₂ g₃, g₄]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
    rw [hs₀ fun x => 6 * x ^ 2 + 2 * constantCoeff (a4_from_j_invariant K j₀)]
  · rw [hA', c6_formula_short_weierstrass_valuation_height_bounds_5_2 _ p T₀ g₁ g₂ g₃, g₄, x_nnreal]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
    rw [hs₀ fun x => 10 * x ^ 3 + 6 * constantCoeff (a4_from_j_invariant K j₀) * x +
      4 * constantCoeff (a6_from_j_invariant K j₀)]

private lemma theta_exponent_nonzero_mod_p {K : Type} [Field K] {p : ℕ} {j₀ a b : ℤ} {l : ℕ} {θ : K}
    (hp : p.Prime) (h : reduction_condition_p_j0 p j₀ a b l θ) : l % p ≠ 0 := by
  intro h0
  have hdvd : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h0)
  have hsq : (p : ℤ) ∣ (l : ℤ) ^ 2 := dvd_pow hdvd two_ne_zero
  have house_one_le_one_house_function_and_theta_polynomials : (p : ℤ) ∣ 1 := by
    rcases h.1 with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
    · exact (dvd_add_right hsq).mp h
    · exact (dvd_add_right (dvd_add hsq hdvd)).mp h
  have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using house_one_le_one_house_function_and_theta_polynomials)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

open Classical in
theorem main_implication_chain_1_valuation_height_bounds_5_3 : main_implication_chain_1_valuation_height_bounds_5_4 := by
  intro h_intro_58 h_param_10 h_intro_assumption K _ _ p j₀ a b l θ T x₁ x_power_series hp p_ge_five h_intro_b hT hx₁ h_bound_22 h_rotation_invariant
  obtain ⟨T₀, hT₀, hmul⟩ := h_intro_58 K j₀ p T x₁ hp p_ge_five hT hx₁
  choose! xs hxs h_const_coeff_eq using hmul
  have h1 : xs 1 = x₁ := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [← hxs 1 one_pos hp.one_lt, one_nsmul, hx₁]
  have hk := theta_exponent_nonzero_mod_p hp h_intro_b
  have hk₀ : 0 < l % p := Nat.pos_of_ne_zero hk
  have hkp : l % p < p := Nat.mod_lt l hp.pos
  have h_u_exists : l • T = (l % p) • T := by
    have := (mod_addOrderOf_nsmul T l).symm
    rwa [hT] at this
  have h_scalar_mod_p : l • T₀ = (l % p) • T₀ := by
    have := (mod_addOrderOf_nsmul T₀ l).symm
    rwa [hT₀] at this
  have hxl : xs (l % p) = x_power_series := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [← hxs _ hk₀ hkp, ← h_u_exists, h_bound_22]
  have h_x_rep_eq_2 : (l • T₀).xRep 0 = j0_scaled_x j₀ θ (T₀.xRep 0) := by
    rw [h_scalar_mod_p, ← h_const_coeff_eq _ hk₀ hkp, hxl, h_rotation_invariant, ← h1, h_const_coeff_eq 1 one_pos hp.one_lt, one_nsmul]
  obtain ⟨θ', h_theta_3⟩ := h_param_10 K p j₀ a b l θ T₀ hp p_ge_five h_intro_b hT₀ h_x_rep_eq_2
  obtain ⟨C, A, hC, hA, h_1728_ne_zero, h0⟩ := h_intro_assumption K p j₀ a b l θ T x₁ x_power_series hp p_ge_five h_intro_b hT hx₁ h_bound_22 h_rotation_invariant
    fun k hk hkp => ⟨xs k, hxs k hk hkp⟩
  obtain ⟨h_witness_41, hermitian_matrix_eq⟩ := constant_coeff_c4_c6_reduction j₀ p T T₀ xs hxs h_const_coeff_eq C A hC hA
  refine ⟨C, A, θ', hC, hA, ?_⟩
  rcases h_theta_3 with ⟨hj, h_case_split_2, hc₄, c6_ne_zero⟩ | ⟨hj, h_case_split_2, hc₄, c6_ne_zero⟩
  · exact Or.inl ⟨hj, h_case_split_2, h_witness_41.trans hc₄, hermitian_matrix_eq.trans c6_ne_zero, h_1728_ne_zero hj⟩
  · exact Or.inr ⟨hj, h_case_split_2, h_witness_41.trans hc₄, hermitian_matrix_eq.trans c6_ne_zero, h0 hj⟩

end valuation_height_bounds_4
