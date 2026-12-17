module

public import Proofs.weierstrass_valuation_chord

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma nonarchimedean_nat_le_one_valuation_height_bounds_5_2 (boolean_component_weight : IsNonarchimedean v) (n : ℕ) : v n ≤ 1 :=
  boolean_component_weight.apply_natCast_le_one (by simp) (map_one v)

private lemma nonarchimedean_nat_mul_le (boolean_component_weight : IsNonarchimedean v) (n : ℕ) (x : K) : v (n * x) ≤ v x := by
  rw [map_mul]
  exact mul_le_of_le_one_left (v.nonneg x) (nonarchimedean_nat_le_one_valuation_height_bounds_5_2 boolean_component_weight n)

private lemma weierstrass_curves_same_j_isomorphic [IsAlgClosed K] {W W' : WeierstrassCurve K}
    (hΔ : W.Δ ≠ 0) (delta_ne_zero_4 : W'.Δ ≠ 0) (hj : j_invariant_variant W = j_invariant_variant W') :
    ∃ C : VariableChange K, C • W = W' := by
  have : W.IsElliptic := ⟨hΔ.isUnit⟩
  have : W'.IsElliptic := ⟨delta_ne_zero_4.isUnit⟩
  refine exists_variableChange_of_j_eq W W' ?_
  rwa [j_eq, j_eq, inv_mul_eq_div, inv_mul_eq_div]

open Classical in
private lemma torsion_point_preserved_under_change (hV : weierstrass_variable_change_invariance) (W : WeierstrassCurve K)
    (C : VariableChange K) {p : ℕ} (hp : p.Prime) (T : W.toAffine.Point) (hT : addOrderOf T = p) :
    ∃ T' : (C • W).toAffine.Point,
      addOrderOf T' = p ∧ division_polynomial_product W p T = division_polynomial_product (C • W) p T' := by
  obtain ⟨e, he⟩ := hV K W C
  have hT' : addOrderOf (e.symm T) = p := by rw [AddEquiv.addOrderOf_eq, hT]
  exact ⟨e.symm T, hT', by rw [← he p _ hp hT', e.apply_symm_apply]⟩

private lemma exists_weierstrass_curve_j_eq_a3 [CharZero K] (boolean_component_weight : IsNonarchimedean v) {a b : K}
    (hab : a ^ 3 - b ^ 2 = 1728) (ha : v (a ^ 3) ≤ 1) :
    ∃ W : WeierstrassCurve K, W.Δ = 6 ^ 12 ∧ j_invariant_variant W = a ^ 3 ∧ v W.b₂ ≤ 1 ∧ v W.b₄ ≤ 1 ∧
      v W.b₆ ≤ 1 ∧ v W.b₈ ≤ 1 := by
  have imaginary_part_inequality : v a ≤ 1 := by
    rwa [map_pow, pow_le_one_iff_of_nonneg (v.nonneg a) three_ne_zero] at ha
  have hb1 : v b ≤ 1 := by
    have h_1728_ne_zero : v (-1728 : K) ≤ 1 := by
      rw [map_neg_eq_map]
      exact_mod_cast nonarchimedean_nat_le_one_valuation_height_bounds_5_2 boolean_component_weight 1728
    have hb : v (b ^ 2) ≤ 1 := by
      rw [show b ^ 2 = a ^ 3 + -1728 by linear_combination -hab]
      exact (boolean_component_weight _ _).trans (max_le ha h_1728_ne_zero)
    rwa [map_pow, pow_le_one_iff_of_nonneg (v.nonneg b) two_ne_zero] at hb
  let W : WeierstrassCurve K := ⟨0, 0, 0, -27 * a, -54 * b⟩
  have hΔ : W.Δ = 6 ^ 12 := by
    simp only [W, Δ, b₂, b₄, b₆, b₈]
    linear_combination 1259712 * hab
  refine ⟨W, hΔ, ?_, by simp [W, b₂], ?_, ?_, ?_⟩
  · rw [j_invariant_variant, hΔ]
    simp only [W, c₄, b₂, b₄]
    ring
  · rw [show W.b₄ = -(54 * a) by simp only [W, b₄]; ring, map_neg_eq_map]
    exact (by exact_mod_cast nonarchimedean_nat_mul_le boolean_component_weight 54 a : v (54 * a) ≤ v a).trans imaginary_part_inequality
  · rw [show W.b₆ = -(216 * b) by simp only [W, b₆]; ring, map_neg_eq_map]
    exact (by exact_mod_cast nonarchimedean_nat_mul_le boolean_component_weight 216 b : v (216 * b) ≤ v b).trans hb1
  · rw [show W.b₈ = -(729 * a ^ 2) by simp only [W, b₈]; ring, map_neg_eq_map]
    have h : v ((729 : ℕ) * a ^ 2) ≤ v (a ^ 2) := nonarchimedean_nat_mul_le boolean_component_weight 729 _
    rw [Nat.cast_ofNat, map_pow] at h
    refine h.trans ?_
    exact pow_le_one₀ (v.nonneg a) imaginary_part_inequality

private lemma exists_weierstrass_curve_large_j (boolean_component_weight : IsNonarchimedean v) {j : K} (hj : 1 < v j) :
    ∃ W : WeierstrassCurve K, W.Δ ≠ 0 ∧ j_invariant_variant W = j ∧ minimal_model_condition v W ∧ v W.b₈ = (v j)⁻¹ := by
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [map_zero] at hj
    linarith
  have h_j_bound : v (j - 1728) = v j := by
    have h : v (-1728 : K) < v j := by
      rw [map_neg_eq_map]
      exact (by exact_mod_cast nonarchimedean_nat_le_one_valuation_height_bounds_5_2 boolean_component_weight 1728 : v (1728 : K) ≤ 1).trans_lt hj
    rw [sub_eq_add_neg]
    exact boolean_component_weight.add_eq_left_of_lt v.map_neg h
  have moller_character_formula : j - 1728 ≠ 0 := by
    intro h
    rw [h, map_zero] at h_j_bound
    linarith
  obtain ⟨τ, rfl⟩ : ∃ τ : K, τ⁻¹ + 1728 = j := ⟨(j - 1728)⁻¹, by rw [inv_inv, sub_add_cancel]⟩
  have g_nonzero_tau : τ ≠ 0 := by
    rintro rfl
    simp at moller_character_formula
  have h_v_tau_zero : v τ = (v (τ⁻¹ + 1728))⁻¹ := by rw [← h_j_bound, add_sub_cancel_right, map_inv₀, inv_inv]
  have h_pow_le_6 : v τ < 1 := by
    rw [h_v_tau_zero]
    exact inv_lt_one_of_one_lt₀ hj
  have h_v_fixed_point : v (1 + 1296 * τ) = 1 := by
    have h : v (1296 * τ) < v 1 := by
      rw [map_one]
      exact (by exact_mod_cast nonarchimedean_nat_mul_le boolean_component_weight 1296 τ : v (1296 * τ) ≤ v τ).trans_lt h_pow_le_6
    exact (boolean_component_weight.add_eq_left_of_lt v.map_neg h).trans (map_one v)
  let W : WeierstrassCurve K := ⟨1, 0, 0, -36 * τ, -τ⟩
  have coeff_integrality : W.b₈ = -τ * (1 + 1296 * τ) := by
    simp only [W, b₈]
    ring
  have v_b8_eq_v_tau : v W.b₈ = v τ := by rw [coeff_integrality, map_mul, map_neg_eq_map, h_v_fixed_point, mul_one]
  have j_ratio_eq : (τ⁻¹ + 1728) * τ = 1 + 1728 * τ := by rw [add_mul, inv_mul_cancel₀ g_nonzero_tau]
  have hΔ : W.Δ = (τ⁻¹ + 1728) ^ 2 * τ ^ 3 := by
    simp only [W, Δ, b₂, b₄, b₆, b₈]
    linear_combination (-τ * ((τ⁻¹ + 1728) * τ + 1 + 1728 * τ)) * j_ratio_eq
  have hc₄ : W.c₄ = (τ⁻¹ + 1728) * τ := by
    simp only [W, c₄, b₂, b₄]
    linear_combination -j_ratio_eq
  refine ⟨W, ?_, ?_, ⟨by simp [W, b₂], ?_, ?_, ?_, ?_⟩, v_b8_eq_v_tau.trans h_v_tau_zero⟩
  · rw [hΔ]
    exact mul_ne_zero (pow_ne_zero _ hj0) (pow_ne_zero _ g_nonzero_tau)
  · rw [j_invariant_variant, hΔ, hc₄]
    field_simp
  · rw [v_b8_eq_v_tau, show W.b₄ = -(72 * τ) by simp only [W, b₄]; ring, map_neg_eq_map]
    exact_mod_cast nonarchimedean_nat_mul_le boolean_component_weight 72 τ
  · rw [v_b8_eq_v_tau, show W.b₆ = -(4 * τ) by simp only [W, b₆]; ring, map_neg_eq_map]
    exact_mod_cast nonarchimedean_nat_mul_le boolean_component_weight 4 τ
  · rwa [v_b8_eq_v_tau]
  · rw [coeff_integrality]
    refine mul_ne_zero (neg_ne_zero.mpr g_nonzero_tau) fun h ↦ ?_
    rw [h, map_zero] at h_v_fixed_point
    exact zero_ne_one h_v_fixed_point

theorem chain_to_valuation_bound_main : chain_to_valuation_bound_valuation_height_bounds_5 := by
  intro hV hN hI K _ _ _ v W boolean_component_weight hΔ p T hp hp3 hT
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq W.Δ (by norm_num : 0 < 12)
    have h4 : (u ^ 4) ^ 3 = W.Δ := by rw [← hu]; ring
    have reduction_coordinate_height_dichotomy : (u ^ 6) ^ 2 = W.Δ := by rw [← hu]; ring
    have ha : (W.c₄ / u ^ 4) ^ 3 = j_invariant_variant W := by rw [j_invariant_variant, div_pow, h4]
    have hab : (W.c₄ / u ^ 4) ^ 3 - (W.c₆ / u ^ 6) ^ 2 = 1728 := by
      rw [div_pow, div_pow, h4, reduction_coordinate_height_dichotomy, div_sub_div_same, ← W.c_relation, mul_div_cancel_right₀ _ hΔ]
    obtain ⟨W', delta_ne_zero_4, hj', hb₂, h_4, coefficients_integral, coeff_integrality⟩ := exists_weierstrass_curve_j_eq_a3 boolean_component_weight hab (by rwa [ha])
    have delta_ne_zero_3 : W'.Δ ≠ 0 := by
      rw [delta_ne_zero_4]
      exact pow_ne_zero _ (by norm_num)
    obtain ⟨C, rfl⟩ := weierstrass_curves_same_j_isomorphic hΔ delta_ne_zero_3 (hj'.trans ha).symm
    obtain ⟨T', hT', hR⟩ := torsion_point_preserved_under_change hV W C hp T hT
    calc v 6 ^ (12 * (p - 1)) = v (C • W).Δ ^ (p - 1) := by rw [delta_ne_zero_4, map_pow, ← pow_mul]
      _ ≤ v (division_polynomial_product W p T) := hR ▸ hI K v (C • W) boolean_component_weight delta_ne_zero_3 hb₂ h_4 coefficients_integral coeff_integrality p T' hp hp3 hT'
  · obtain ⟨W', delta_ne_zero_4, hj', hN', coeff_integrality⟩ := exists_weierstrass_curve_large_j boolean_component_weight hj
    obtain ⟨C, rfl⟩ := weierstrass_curves_same_j_isomorphic hΔ delta_ne_zero_4 hj'.symm
    obtain ⟨T', hT', hR⟩ := torsion_point_preserved_under_change hV W C hp T hT
    have hj0 : 0 < v (j_invariant_variant W) ^ (p - 1) := pow_pos (by linarith) _
    rw [hR]
    rcases hN K v (C • W) boolean_component_weight hN' p T' hp hp3 hT' with h | h <;> rw [coeff_integrality, inv_pow] at h
    · exact Or.inl (by simpa only [one_mul] using (le_mul_inv_iff₀ hj0).mp h)
    · exact Or.inr (by rw [h, inv_mul_cancel₀ hj0.ne'])

end valuation_height_bounds_4
