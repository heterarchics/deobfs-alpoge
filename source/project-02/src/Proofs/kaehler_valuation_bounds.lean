import Proofs.ratfunc_adjoin_instance
import Proofs.kaehler_differential_jacobian
import Proofs.formal_smoothness_derivations

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.schneider_transcendence_height

namespace bounded_height_framework.valuation_bound_main_theorem.valuation_subring_approximation_3

theorem kaehler_differential_tprod_formula (f w g : RatFunc ℚ) (hw : w ≠ 0) (hg : g ≠ 0)
    (hD : KaehlerDifferential.D ℚ (RatFunc ℚ) w = g • KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X) :
    omega_tprod ℚ 2 lift_to_extended_index f = (f * w ^ 2 / g ^ 2 / ∏ _e : Fin 2, ∏ _i : Fin 1, w) •
      (PiTensorProduct.tprod (RatFunc ℚ) fun _ : Fin 2 => kaehler_differential_wedge ℚ 1 fun _ : Fin 1 => w :
        tensor_exterior_power ℚ (RatFunc ℚ) 1 2) := by
  have h1 : kaehler_differential_wedge ℚ 1 (fun _ : Fin 1 => w) = g • kaehler_differential_wedge ℚ 1 lift_to_extended_index := by
    have := (exteriorPower.ιMulti (RatFunc ℚ) 1 (M := Ω[RatFunc ℚ⁄ℚ])).map_smul_univ (fun _ => g)
      (fun _ => KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X)
    simpa [kaehler_differential_wedge, lift_to_extended_index, hD] using this
  have h2 := (PiTensorProduct.tprod (RatFunc ℚ) (s := fun _ : Fin 2 => ⋀[RatFunc ℚ]^1 (Ω[RatFunc ℚ⁄ℚ]))).map_smul_univ
    (fun _ => g) (fun _ => kaehler_differential_wedge ℚ 1 lift_to_extended_index)
  rw [h1, omega_tprod, h2, smul_smul]
  congr 1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp

theorem valuation_of_unit_eq_one {L : Type} [Field L] (O : ValuationSubring L) {a b : L} (ha : a ∈ O) (hb : b ∈ O)
    (hab : a * b = 1) : O.valuation a = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 ha) ?_
  calc 1 = O.valuation a * O.valuation b := by rw [← map_mul, hab, map_one]
    _ ≤ O.valuation a * 1 := by gcongr; exact (O.valuation_le_one_iff _).2 hb
    _ = O.valuation a := mul_one _

theorem valuation_subring_x_condition (O : ValuationSubring (RatFunc ℚ)) (hX : RatFunc.X ∈ O) :
    test_equation.dominates_at_j O (0 : Fin 1) x_pow_6_minus_1 := by
  refine ⟨0, (0 : Fin 1), fun i => ?_, ?_, fun _ => le_rfl⟩
  · fin_cases i
    · simp [line_chart]
    · simpa [line_chart] using hX
  · show O.valuation x_pow_6_minus_1 = O.valuation (aeval line_chart.x x1_pow6_minus_x0_pow6 / line_chart.x 0 ^ 6)
    rw [aeval_maps_to_x_pow6_minus_1, line_chart.x_zero, one_pow, div_one]

theorem derivative_valuation_bound_valuation_subring_approximation_4 (O : ValuationSubring (RatFunc ℚ)) (f w g : RatFunc ℚ) (l : Option (Fin 1)) (hw : w ≠ 0)
    (hg : g ≠ 0)
    (hD : KaehlerDifferential.D ℚ (RatFunc ℚ) w = g • KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X)
    (hl : l.elim (O.valuation w = 1) fun j => test_equation.dominates_at_j O j w)
    (frame_derivative_formula : O.valuation (f * w ^ 2 / g ^ 2) ^ 2 ≤ ∏ _e : Fin 2, ∏ _i : Fin 1, O.valuation w ^ l.elim 0 test_equation.weight) :
    test_equation.is_integral_over_adjoin O (omega_tprod ℚ 2 lift_to_extended_index f) := by
  refine ⟨1, fun _ => f * w ^ 2 / g ^ 2, fun _ _ _ => w, fun _ _ _ => l, fun _ _ _ => ?_, fun _ => frame_derivative_formula, ?_⟩
  · cases l with
    | none => exact hl
    | some j => exact Or.inl hl
  · rw [Fin.sum_univ_one]
    exact kaehler_differential_tprod_formula f w g hw hg hD

theorem integral_lift_vanishing (i : Fin 2) (O : ValuationSubring (RatFunc ℚ))
    (hO : ∀ a : ℚ, algebraMap ℚ (RatFunc ℚ) a ∈ O) :
    test_equation.is_integral_over_adjoin O (omega_tprod ℚ 2 lift_to_extended_index (coeff i)) := by
  have hi : (i : ℕ) ≤ 1 := Nat.lt_succ_iff.1 i.2
  have hs : O.valuation x_pow_6_minus_1 ≠ 0 := (Valuation.ne_zero_iff _).2 x_pow_6_minus_1_ne_zero
  by_cases hX : RatFunc.X ∈ O
  · by_cases hX1 : O.valuation RatFunc.X = 1
    · have reduction_coordinate_height_dichotomy : O.valuation (6 : RatFunc ℚ) = 1 := by
        refine valuation_of_unit_eq_one O (b := algebraMap ℚ (RatFunc ℚ) 6⁻¹) ?_ (hO _) ?_
        · simp
        · simp
      refine derivative_valuation_bound_valuation_subring_approximation_4 O _ x_pow_6_minus_1 (6 * RatFunc.X ^ 5) (some 0) x_pow_6_minus_1_ne_zero
        (mul_ne_zero (by norm_num) (pow_ne_zero _ RatFunc.X_ne_zero)) ?_ (valuation_subring_x_condition O hX) ?_
      · rw [x_pow_6_minus_1, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, ← smul_assoc,
          nsmul_eq_mul]
        norm_num
      · simp [coeff, test_equation, map_mul, map_div₀, map_pow, hX1, reduction_coordinate_height_dichotomy]
        rw [sq (O.valuation x_pow_6_minus_1), ← mul_assoc, inv_mul_cancel₀ hs, one_mul, sq]
    · have hlt : O.valuation RatFunc.X < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hX) hX1
      have hw := Valuation.map_one_add_of_lt _ hlt
      refine derivative_valuation_bound_valuation_subring_approximation_4 O _ (1 + RatFunc.X) 1 none ((Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero))
        one_ne_zero (by simp) hw ?_
      have reduction_coordinate_height_dichotomy : O.valuation (RatFunc.X ^ 6) < O.valuation 1 := by
        rw [map_pow, map_one]
        exact pow_lt_one₀ zero_le hlt (by norm_num)
      have hs1 : O.valuation x_pow_6_minus_1 = 1 := by
        rw [x_pow_6_minus_1, Valuation.map_sub_eq_of_lt_right _ reduction_coordinate_height_dichotomy, map_one]
      simp [coeff, map_mul, map_div₀, map_pow, hw, hs1]
      exact pow_le_one₀ zero_le (pow_le_one₀ zero_le hlt.le)
  · have hgt : 1 < O.valuation RatFunc.X := lt_of_not_ge fun h => hX ((O.valuation_le_one_iff _).1 h)
    have hinv : O.valuation RatFunc.X⁻¹ < 1 := by
      rw [map_inv₀]
      exact (inv_lt_one₀ (zero_lt_one.trans hgt)).2 hgt
    have hw := Valuation.map_one_add_of_lt _ hinv
    refine derivative_valuation_bound_valuation_subring_approximation_4 O _ (1 + RatFunc.X⁻¹) (-RatFunc.X⁻¹ ^ 2) none
      ((Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)) (by simp [RatFunc.X_ne_zero])
      (by simp [Derivation.leibniz_inv]) hw ?_
    have reduction_coordinate_height_dichotomy : O.valuation 1 < O.valuation (RatFunc.X ^ 6) := by
      rw [map_pow, map_one]
      exact one_lt_pow₀ hgt (by norm_num)
    have h_dual_pair_2 : O.valuation x_pow_6_minus_1 = O.valuation RatFunc.X ^ 6 := by
      rw [x_pow_6_minus_1, Valuation.map_sub_eq_of_lt_left _ reduction_coordinate_height_dichotomy, map_pow]
    simp [coeff, map_mul, map_div₀, map_pow, hw, h_dual_pair_2]
    refine pow_le_one₀ zero_le ?_
    rw [div_mul_eq_mul_div, ← pow_mul, ← pow_add, div_le_one₀ (pow_pos (zero_lt_one.trans hgt) _)]
    exact pow_le_pow_right₀ hgt.le (by omega)

theorem coeff_weight_property : test_equation.delta_solution_property 2 lift_to_extended_index coeff := by
  have hind : AlgebraicIndependent ℚ lift_to_extended_index :=
    algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := ℚ))
  obtain ⟨D, hD⟩ := formal_smoothness_dual_derivations.derivation_basis_with_identity_matrix lift_to_extended_index hind
  refine ⟨one_pos, ⟨fun h => ?_, lift_to_extended_index, hind, fun i => ?_⟩, fun i O hO => integral_lift_vanishing i O hO⟩
  · have := congrArg (kahler_diff_algebraic_independence.neg_eval_linear_map 2 D) h
    simp [omega_tprod, kahler_diff_algebraic_independence.derivation_wedge_tprod_eval, kahler_diff_algebraic_independence.det_lifted_derivations_eval, hD, coeff, x_pow_6_minus_1_ne_zero] at this
  · fin_cases i
    simp [omega_tprod, coeff, lift_to_extended_index, smul_smul, div_eq_mul_inv]

end bounded_height_framework.valuation_bound_main_theorem.valuation_subring_approximation_3
