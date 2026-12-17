import Mathlib
import Proofs.normalized_log_height
import Proofs.weierstrass_curve_points
import Proofs.adic_height_inequality
import Proofs.isogeny_rational_function_weierstrass
import Proofs.elliptic_curve_frame
import Proofs.elliptic_curve_torsion_height
import Proofs.elliptic_curve_torsion_frame
import Proofs.height_field_extension
import Proofs.valuation_height_bound
import Proofs.elliptic_curve_field_property
import Proofs.namespace_membership
import Proofs.frame_invariants_nonzero
import Proofs.valuation_degree_torsion
import Proofs.weierstrass_p_valuation
import Proofs.subgroup_height_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.F.height_bound_via_valuations

open NumberField IsDedekindDomain

noncomputable section

section section_hypothesis

variable {E : Type} [Field E] [NumberField E]

open Classical in
def add_val_from_height_one (w : HeightOneSpectrum (𝓞 E)) : AddValuation E (WithTop ℤ) :=
  AddValuation.of
    (fun x => if x = 0 then ⊤ else (((-(WithZero.log (w.valuation E x))) : ℤ) : WithTop ℤ))
    (by simp) (by simp)
    (by
      intro x y
      by_cases hxy : x + y = 0
      · simp [hxy]
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp only [hx, hy, hxy, if_false]
      have hvx : w.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      have hvy : w.valuation E y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
      have v_sum_ne_zero : w.valuation E (x + y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hxy
      have hle := (w.valuation E).map_add x y
      rw [← WithTop.coe_min, WithTop.coe_le_coe]
      rcases le_total (w.valuation E x) (w.valuation E y) with h | h
      · rw [max_eq_right h] at hle
        have := (WithZero.log_le_log v_sum_ne_zero hvy).mpr hle
        have := min_le_right (-(WithZero.log (w.valuation E x))) (-(WithZero.log (w.valuation E y)))
        omega
      · rw [max_eq_left h] at hle
        have := (WithZero.log_le_log v_sum_ne_zero hvx).mpr hle
        have := min_le_left (-(WithZero.log (w.valuation E x))) (-(WithZero.log (w.valuation E y)))
        omega)
    (by
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      have hvx : w.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      have hvy : w.valuation E y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
      simp only [hx, hy, mul_eq_zero, or_self, if_false, map_mul, WithZero.log_mul hvx hvy]
      rw [← WithTop.coe_add]
      congr 1
      ring)

theorem add_val_eval_nonzero (w : HeightOneSpectrum (𝓞 E)) {x : E} (hx : x ≠ 0) :
    add_val_from_height_one w x = (((-(WithZero.log (w.valuation E x))) : ℤ) : WithTop ℤ) := by
  simp [add_val_from_height_one, AddValuation.of_apply, hx]

variable {F : Type} [Field F] [NumberField F] [Algebra F E]

theorem exists_lies_over_height_one (v : HeightOneSpectrum (𝓞 F)) :
    ∃ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver v.asIdeal := by
  obtain ⟨Q, hQ, hlo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) v.asIdeal
  have kernel_nonzero : Q ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [hlo.over, h]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
  exact ⟨⟨Q, hQ.isPrime, kernel_nonzero⟩, hlo⟩

theorem ramification_index_valuation_formula (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] {x : F} (hx : x ≠ 0) :
    add_val_from_height_one w (algebraMap F E x) =
      ((((v.asIdeal.ramificationIdx' w.asIdeal : ℕ) : ℤ) * (-(WithZero.log (v.valuation F x))) : ℤ) :
        WithTop ℤ) := by
  rw [add_val_eval_nonzero w ((map_ne_zero _).mpr hx), ← HeightOneSpectrum.valuation_liesOver E v w,
    WithZero.log_pow]
  congr 1
  simp

theorem ramification_index_positive_height_bound_via_valuations (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] : 0 < v.asIdeal.ramificationIdx' w.asIdeal :=
  Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot)

end section_hypothesis

end

end elliptic_torsion_conjecture.F.height_bound_via_valuations

namespace elliptic_torsion_conjecture.F.height_bound_via_valuations

open elliptic_torsion_conjecture elliptic_torsion_conjecture.F NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem absolute_value_formula {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (hx : x ≠ 0) : Core.adic_abv_on_spectrum v x =
      (Ideal.absNorm v.asIdeal : ℝ) ^ ((WithZero.log (v.valuation F x) : ℤ) : ℝ) := by
  have boolean_component_weight : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  show (NumberField.HeightOneSpectrum.adicAbv F v) x = _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ boolean_component_weight]
  have : (WithZero.unzero boolean_component_weight).toAdd = WithZero.log (v.valuation F x) := by
    revert boolean_component_weight
    generalize v.valuation F x = y
    intro hy
    obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    rfl
  rw [this, Real.rpow_intCast]
  push_cast
  rfl

theorem torsion_point_height_bound_height_bound_via_valuations (denom_clearing : elliptic_torsion_conjecture.C.functor_preserves_fn) (h_weierstrass_rat : elliptic_torsion_conjecture.C.weierstrass_p_rationality_over_subfield) (h_valuation_wp : elliptic_torsion_conjecture.C.valuation_of_weierstrass_p) (height_bound_hyp : V.height_bound_for_nonmember_subgroup) (h_cvx_f_in_m0 : elliptic_torsion_conjecture.F.ring_hom_preserves_point_invariants_elliptic_curve_torsion_height_bounds_3)
    {F L h_product_finite_3 : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [DecidableEq L] [Field h_product_finite_3] [CharZero h_product_finite_3] [DecidableEq h_product_finite_3] (φ : L →+* h_product_finite_3) (ψ : F →+* h_product_finite_3)
    (hψ : ∀ x, φ (algebraMap F L x) = ψ x)
    (addition_formula_slope : F) (h0 : addition_formula_slope ≠ 0) (h1 : addition_formula_slope ≠ 1) (lL : L) (h_lift_mem_span : algebraMap F L addition_formula_slope = lL)
    (N : ℕ) (hN : 0 < N)
    (main_structural_property : (augmented_label lL).toAffine.Point) (h_tl_upper_bound : addOrderOf main_structural_property = N)
    (m : (augmented_label lL).toAffine.Point →+ (augmented_label (φ lL)).toAffine.Point)
    (hm : Function.Injective m)
    (hms : ∀ (x y : L) (h : (augmented_label lL).toAffine.Nonsingular x y),
        ∃ h' : (augmented_label (φ lL)).toAffine.Nonsingular (φ x) (φ y),
          m (.some x y h) = .some (φ x) (φ y) h')
    (h_clearable_product : ∀ n, n ∣ N → ∀ i, ∃ c : F, ψ c =
      (is_clearable_by_scaling (φ lL) (AddSubgroup.zmultiples ((N / n) • m main_structural_property))).coeff i)
    (v : HeightOneSpectrum (𝓞 F)) (global_presentation_existence_conjecture_trivial : v.valuation F (2 * (N : F)) = 1)
    (v_eval_ratio_eq : v.valuation F addition_formula_slope < 1) :
    ∃ α, α ∣ N ∧ ∃ γ : F, γ ≠ 0 ∧
      ψ γ = V.indicator_nnreal_module_map_teichmuller (φ lL) (AddSubgroup.zmultiples ((N / α) • m main_structural_property)) ∧
      Core.adic_abv_on_spectrum v γ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
      weighted_sum_sieve_parameters_and_approximation γ ≤ 2 * weighted_sum_sieve_parameters_and_approximation addition_formula_slope + 20 * Real.log (2 * N) := by
  have alg_map_injective : Function.Injective (algebraMap F L) := (algebraMap F L).injective
  have h_last_bound_4 : lL ≠ 0 := by rw [← h_lift_mem_span]; exact (_root_.map_ne_zero _).mpr h0
  have l_ne_one : lL ≠ 1 := fun h => h1 (alg_map_injective (by rw [h_lift_mem_span, h, map_one]))
  set prop_canonical_bound := AddSubgroup.zmultiples main_structural_property with orbit_separation
  have h_card_eq_n : Nat.card prop_canonical_bound = N := by rw [orbit_separation, Nat.card_zmultiples, h_tl_upper_bound]
  have : Finite prop_canonical_bound := Nat.finite_of_card_ne_zero (by omega)
  have base_change_eq_2 : prime_exponent_existence lL prop_canonical_bound = N := h_card_eq_n
  have orbit_map_eq : prop_canonical_bound.map m = AddSubgroup.zmultiples (m main_structural_property) := by
    rw [orbit_separation, AddMonoidHom.map_zmultiples]
  have h_add_order_eq : addOrderOf (m main_structural_property) = N := by rw [addOrderOf_injective m hm main_structural_property, h_tl_upper_bound]
  set K0 : Subfield L := (algebraMap F L).fieldRange with hK0
  have mem_k0_of_psi : ∀ c : L, (∃ f : F, ψ f = φ c) → c ∈ K0 := by
    rintro c ⟨f, hf⟩
    refine ⟨f, φ.injective ?_⟩
    rw [hψ, hf]
  have h_coeff_in_k0_2 : ∀ i, (is_clearable_by_scaling lL prop_canonical_bound).coeff i ∈ K0 := by
    intro i
    apply mem_k0_of_psi
    obtain ⟨c, hc⟩ := h_clearable_product N dvd_rfl i
    refine ⟨c, ?_⟩
    rw [hc, Nat.div_self hN, one_smul, ← orbit_map_eq, (h_cvx_f_in_m0 L h_product_finite_3 φ lL m hms prop_canonical_bound).2.2.1,
      Polynomial.coeff_map]
  obtain ⟨w, hw⟩ := exists_lies_over_height_one (E := L) v
  set e := v.asIdeal.ramificationIdx' w.asIdeal with he
  have h_exp_pos : 0 < e := ramification_index_positive_height_bound_via_valuations v w
  have h_valuation_ne_zero : v.valuation F addition_formula_slope ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have log_valuation_neg : WithZero.log (v.valuation F addition_formula_slope) < 0 := by
    have := (WithZero.log_lt_log h_valuation_ne_zero one_ne_zero).mpr v_eval_ratio_eq
    simpa using this
  set o : ℕ := (-(WithZero.log (v.valuation F addition_formula_slope))).toNat with ho
  have h_o_bounded_by_exp : ((o : ℕ) : ℤ) = -(WithZero.log (v.valuation F addition_formula_slope)) := by
    rw [ho, Int.toNat_of_nonneg (by omega)]
  have h_o_pos : 0 < o := by omega
  have hwl : add_val_from_height_one w lL = ((((e * o : ℕ)) : ℤ) : WithTop ℤ) := by
    rw [← h_lift_mem_span, ramification_index_valuation_formula v w h0]
    congr 1
    push_cast
    rw [h_o_bounded_by_exp]
  have h_divisibility_4 : add_val_from_height_one w (2 * (prime_exponent_existence lL prop_canonical_bound : L)) = 0 := by
    have h2 : (2 * (prime_exponent_existence lL prop_canonical_bound : L)) = algebraMap F L (2 * (N : F)) := by
      rw [base_change_eq_2, map_mul, map_natCast, map_ofNat]
    have left_factor_ne_zero : (2 * (N : F)) ≠ 0 := by
      have : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      exact mul_ne_zero two_ne_zero this
    rw [h2, ramification_index_valuation_formula v w left_factor_ne_zero, global_presentation_existence_conjecture_trivial]
    simp
  have eval_homogeneous_division_equivalence : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, add_val_from_height_one w x = (((e : ℤ) * k : ℤ) : WithTop ℤ) := by
    rintro x ⟨f, rfl⟩ hx
    have hf : f ≠ 0 := fun h => hx (by rw [h, map_zero])
    exact ⟨_, ramification_index_valuation_formula v w hf⟩
  obtain ⟨C0, h_c0, he0, hineq⟩ := denom_clearing L (add_val_from_height_one w) lL h_last_bound_4 l_ne_one prop_canonical_bound K0 e (e * o) h_divisibility_4 hwl
    (Nat.mul_pos h_exp_pos h_o_pos) ⟨addition_formula_slope, h_lift_mem_span⟩ h_coeff_in_k0_2 eval_homogeneous_division_equivalence
  have h_c0_le_c : C0 ≤ prop_canonical_bound := fun T hT => ((h_c0 T).mp hT).1
  have : Finite C0 := Finite.of_injective _ (AddSubgroup.inclusion_injective h_c0_le_c)
  set α := Nat.card C0 with hα
  have h_card_pos_3 : 0 < α := Nat.card_pos
  have alpha_le_n : α ∣ N := h_card_eq_n ▸ AddSubgroup.card_dvd_of_le h_c0_le_c
  have h_factorial_bound : N ≤ 4 * o * α ^ 2 := by
    rw [base_change_eq_2] at hineq
    have : N * e ≤ (4 * o * α ^ 2) * e := by
      calc N * e ≤ 4 * (e * o) * α ^ 2 := hineq
        _ = (4 * o * α ^ 2) * e := by ring
    exact Nat.le_of_mul_le_mul_right this h_exp_pos
  have h_c0_map_m : C0.map m = AddSubgroup.zmultiples ((N / α) • m main_structural_property) := by
    have hle : C0.map m ≤ AddSubgroup.zmultiples (m main_structural_property) := orbit_map_eq ▸ AddSubgroup.map_mono h_c0_le_c
    have := subgroup_of_cyclic_is_generated (m main_structural_property) N h_add_order_eq hN (C0.map m) hle
    rwa [AddSubgroup.card_map_of_injective hm] at this
  have h_main_ineq := h_cvx_f_in_m0 L h_product_finite_3 φ lL m hms C0
  have coeff_in_k0 : ∀ i, (is_clearable_by_scaling lL C0).coeff i ∈ K0 := by
    intro i
    apply mem_k0_of_psi
    obtain ⟨c, hc⟩ := h_clearable_product α alpha_le_n i
    refine ⟨c, ?_⟩
    rw [hc, ← h_c0_map_m, h_main_ineq.2.2.1, Polynomial.coeff_map]
  obtain ⟨γ, hγ⟩ := h_weierstrass_rat L lL h_last_bound_4 l_ne_one C0 he0 K0 ⟨addition_formula_slope, h_lift_mem_span⟩ coeff_in_k0
  have h_valuation_bound_9 := h_valuation_wp L (add_val_from_height_one w) lL h_last_bound_4 l_ne_one C0 (by
    intro T hT
    rcases ((h_c0 T).mp hT.1).2 with h | h
    · exact absurd h hT.2
    · exact h)
  rw [hwl] at h_valuation_bound_9
  have h_diag_bound_2 : γ ≠ 0 := by
    intro h
    rw [← hγ, h, map_zero, AddValuation.map_zero] at h_valuation_bound_9
    exact WithTop.top_ne_coe (by rw [h_valuation_bound_9]; rfl)
  rw [← hγ, ramification_index_valuation_formula v w h_diag_bound_2] at h_valuation_bound_9
  have h_base_change_eq_2 : prime_exponent_existence lL C0 = α := rfl
  rw [h_base_change_eq_2, ← WithTop.coe_nsmul, WithTop.coe_inj] at h_valuation_bound_9
  have complex_sign_to_zmod2 : -(WithZero.log (v.valuation F γ)) = (α * o : ℕ) := by
    have h3 : (e : ℤ) * (-(WithZero.log (v.valuation F γ))) = (e : ℤ) * ((α * o : ℕ) : ℤ) := by
      rw [h_valuation_bound_9]; push_cast; ring
    exact mul_left_cancel₀ (by exact_mod_cast h_exp_pos.ne') h3
  refine ⟨α, alpha_le_n, γ, h_diag_bound_2, ?_, ?_, ?_⟩
  · rw [← hψ, hγ, ← h_main_ineq.2.2.2, h_c0_map_m]
  · rw [absolute_value_formula v h_diag_bound_2]
    have norm_times_unit : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
      have : Ideal.absNorm v.asIdeal ≠ 0 :=
        Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    apply Real.rpow_le_rpow_of_exponent_le norm_times_unit
    have nonvanishing_log_representation : ((WithZero.log (v.valuation F γ) : ℤ) : ℝ) = -((α * o : ℕ) : ℝ) := by
      have : WithZero.log (v.valuation F γ) = -((α * o : ℕ) : ℤ) := by omega
      rw [this]; push_cast; ring
    rw [nonvanishing_log_representation, neg_le_neg_iff]
    have hsq : Real.sqrt N ≤ 2 * ((α * o : ℕ) : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (N : ℝ) ≤ 4 * o * α ^ 2 := by exact_mod_cast h_factorial_bound
      have h_eq_image : (1 : ℝ) ≤ o := by exact_mod_cast h_o_pos
      push_cast
      nlinarith
    linarith
  · have hh := height_bound_hyp L lL h_last_bound_4 l_ne_one C0 he0
    have hlh : weighted_sum_sieve_parameters_and_approximation lL = weighted_sum_sieve_parameters_and_approximation addition_formula_slope := by rw [← h_lift_mem_span]; exact elliptic_torsion_conjecture.G.invariant_under_embedding_height_bounds_and_derivations F L _ addition_formula_slope
    rw [← hγ, elliptic_torsion_conjecture.G.invariant_under_embedding_height_bounds_and_derivations F L (algebraMap F L), hlh] at hh
    refine le_trans hh ?_
    have hα1 : (1 : ℝ) ≤ α := by exact_mod_cast h_card_pos_3
    have h_alpha_le_n : (α : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN alpha_le_n
    have : Real.log (2 * (prime_exponent_existence lL C0 : ℝ)) ≤ Real.log (2 * N) := by
      rw [h_base_change_eq_2]; exact Real.log_le_log (by positivity) (by linarith)
    linarith

end

end elliptic_torsion_conjecture.F.height_bound_via_valuations

namespace elliptic_torsion_conjecture.F.height_bound_via_valuations

open elliptic_torsion_conjecture elliptic_torsion_conjecture.F NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem frame_lambda_ne_zero_height_bound_via_valuations {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} (fr : Frame W) :
    fr.lam ≠ 0 := by
  have h_pow_le_pow_30 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  exact div_ne_zero h_pow_le_pow_30 (frame_e_one_minus_e_zero_nonzero fr)

theorem frame_lambda_ne_one_height_bound_via_valuations {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} (fr : Frame W) :
    fr.lam ≠ 1 := by
  intro h
  have h1 := frame_e_one_minus_e_zero_nonzero fr
  have h2 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  unfold Frame.lam at h
  rw [div_eq_one_iff_eq h1] at h
  exact h2 (by linear_combination h)

theorem absval_one_implies_val_one {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (h : Core.adic_abv_on_spectrum v x = 1) : v.valuation F x = 1 := by
  have hs := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
  apply hs.injective
  rw [map_one]
  have h' : (NumberField.HeightOneSpectrum.adicAbv F v) x = 1 := h
  rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'
  exact_mod_cast h'

theorem absval_lt_one_implies_val_lt_one {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (h : Core.adic_abv_on_spectrum v x < 1) : v.valuation F x < 1 := by
  have hs := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
  rw [← hs.lt_iff_lt, map_one]
  have h' : (NumberField.HeightOneSpectrum.adicAbv F v) x < 1 := h
  rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'
  exact_mod_cast h'

theorem height_one_spectrum_bound_height_bound_via_valuations (spectral_diophantine_witness : elliptic_torsion_conjecture.F.frame_field_contains_order_n_points_elliptic_curve_torsion_height_bounds_3) (ring_hom_injective : elliptic_torsion_conjecture.C.field_ring_hom_injective_nonsingular_lift) (torsion_valuation_bound : elliptic_torsion_conjecture.C.frame_nonsingular_additive_bijective_torsion_valuation_bounds_2) (frame_coefficients_hyp : frame_coefficients_in_module)
    (denom_clearing : elliptic_torsion_conjecture.C.functor_preserves_fn) (h_weierstrass_rat : elliptic_torsion_conjecture.C.weierstrass_p_rationality_over_subfield) (h_valuation_wp : elliptic_torsion_conjecture.C.valuation_of_weierstrass_p) (height_bound_hyp : V.height_bound_for_nonmember_subgroup) (h_cvx_f_in_m0 : elliptic_torsion_conjecture.F.ring_hom_preserves_point_invariants_elliptic_curve_torsion_height_bounds_3)
    (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (T : triplet_structure W) (hS : torsion_valuation_setup W N T) (fr : Frame W) (fr' : Frame W)
    (base_change_fiber : fr' ∈ ({fr, fr.frame_swap_01, fr.frame_swap_12} : Set (Frame W)))
    (v : HeightOneSpectrum (𝓞 (peirce_condition W))) (h_divisibility_4 : Core.adic_abv_on_spectrum v (2 * (N : peirce_condition W)) = 1)
    (is_homogeneous_2 : Core.adic_abv_on_spectrum v fr'.frame_lambda_in_torsion_field < 1) :
    ∃ α : ℕ, α ∣ N ∧ ∃ hγ : V.indicator_nnreal_module_map_teichmuller fr'.lam (fr'.differential_matrix_data N T α) ∈ peirce_condition W,
      V.indicator_nnreal_module_map_teichmuller fr'.lam (fr'.differential_matrix_data N T α) ≠ 0 ∧
      Core.adic_abv_on_spectrum v (⟨V.indicator_nnreal_module_map_teichmuller fr'.lam (fr'.differential_matrix_data N T α), hγ⟩ : peirce_condition W) ≤
          (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
        weighted_sum_sieve_parameters_and_approximation (V.indicator_nnreal_module_map_teichmuller fr'.lam (fr'.differential_matrix_data N T α)) ≤ 2 * weighted_sum_sieve_parameters_and_approximation fr'.lam + 20 * Real.log (2 * N) := by
  obtain ⟨hNF, _, hsub, hfr⟩ := spectral_diophantine_witness K W N T hS fr
  obtain ⟨hl, main_structural_property, h_tower_bound, hx, hy⟩ := hfr fr' base_change_fiber
  let _ : NumberField (morphism_data_spectral_diophantine_framework fr T) := hNF
  let ι : peirce_condition W →+* morphism_data_spectral_diophantine_framework fr T :=
    (algebraMap (peirce_condition W) (AlgebraicClosure K)).codRestrict (morphism_data_spectral_diophantine_framework fr T) (fun x => hsub x x.2)
  let _ : Algebra (peirce_condition W) (morphism_data_spectral_diophantine_framework fr T) := ι.toAlgebra
  let φ : morphism_data_spectral_diophantine_framework fr T →+* AlgebraicClosure K := algebraMap (morphism_data_spectral_diophantine_framework fr T) (AlgebraicClosure K)
  let ψ : peirce_condition W →+* AlgebraicClosure K := algebraMap (peirce_condition W) (AlgebraicClosure K)
  have hψ : ∀ x, φ (algebraMap (peirce_condition W) (morphism_data_spectral_diophantine_framework fr T) x) = ψ x := fun x => by
    rw [RingHom.algebraMap_toAlgebra]; exact IntermediateField.algebraMap_apply (morphism_data_spectral_diophantine_framework fr T) (ι x)
  have hN : 0 < N := hS.1
  have bound_add_diophantine_approximation_bounds_7 : ∀ P Q : triplet_structure W, fr'.scaled_y0 (P + Q) = fr'.scaled_y0 P + fr'.scaled_y0 Q := (torsion_valuation_bound K W fr').2.1
  let h_val_ring_hom : triplet_structure W →+ (augmented_label fr'.lam).toAffine.Point := AddMonoidHom.mk' fr'.scaled_y0 bound_add_diophantine_approximation_bounds_7
  have h_embed_injective : Function.Injective fr'.scaled_y0 := (torsion_valuation_bound K W fr').2.2.1
  have h_add_order : addOrderOf (fr'.scaled_y0 T) = N := by
    have := addOrderOf_injective h_val_ring_hom h_embed_injective T
    rw [← hS.2.1]; exact this
  obtain ⟨m, hm, hms⟩ := ring_hom_injective (morphism_data_spectral_diophantine_framework fr T) (AlgebraicClosure K) φ ⟨fr'.lam, hl⟩
  have h_applied_12 : m main_structural_property = fr'.scaled_y0 T := by
    have h_add_order_eq : addOrderOf (m main_structural_property) = N := by rw [addOrderOf_injective m hm main_structural_property, h_tower_bound]
    revert hx hy h_add_order_eq
    rcases main_structural_property with _ | ⟨x, y, hxy⟩
    · intro _ _ h_add_order_eq
      change addOrderOf (m 0) = N at h_add_order_eq
      change m 0 = fr'.scaled_y0 T
      rw [map_zero] at h_add_order_eq ⊢
      have hN1 : N = 1 := by rw [← h_add_order_eq, addOrderOf_zero]
      rw [hN1] at h_add_order
      exact (AddMonoid.addOrderOf_eq_one_iff.mp h_add_order).symm
    · intro hx hy _
      obtain ⟨h', hm'⟩ := hms x y hxy
      rw [hm']
      revert hx hy h_add_order
      rcases fr'.scaled_y0 T with _ | ⟨x', y', hxy'⟩
      · intro h_add_order _ _
        exfalso
        change addOrderOf (0 : (augmented_label fr'.lam).toAffine.Point) = N at h_add_order
        rw [addOrderOf_zero] at h_add_order
        rw [← h_add_order] at h_tower_bound
        exact Point.some_ne_zero hxy (AddMonoid.addOrderOf_eq_one_iff.mp h_tower_bound)
      · intro _ hx hy
        have hx' : φ x = x' := hx
        have hy' : φ y = y' := hy
        subst hx' hy'
        rfl
  have hc_le_n : ∀ n, fr'.differential_matrix_data N T n = AddSubgroup.zmultiples ((N / n) • m main_structural_property) := by
    intro n
    rw [h_applied_12]
    show AddSubgroup.zmultiples (fr'.scaled_y0 ((N / n) • T)) = _
    rw [show fr'.scaled_y0 ((N / n) • T) = h_val_ring_hom ((N / n) • T) from rfl, map_nsmul]
    rfl
  have h_clearable_product : ∀ n, n ∣ N → ∀ i, ∃ c : peirce_condition W, ψ c =
      (is_clearable_by_scaling (φ ⟨fr'.lam, hl⟩) (AddSubgroup.zmultiples ((N / n) • m main_structural_property))).coeff i := by
    intro n hn i
    have := frame_coefficients_hyp K W N T hS fr' n hn i
    rw [hc_le_n n] at this
    exact ⟨⟨_, this⟩, rfl⟩
  have h_lift_mem_span : algebraMap (peirce_condition W) (morphism_data_spectral_diophantine_framework fr T) fr'.frame_lambda_in_torsion_field = ⟨fr'.lam, hl⟩ := Subtype.ext rfl
  have h0 : fr'.frame_lambda_in_torsion_field ≠ 0 := fun h => frame_lambda_ne_zero_height_bound_via_valuations fr' (congrArg Subtype.val h)
  have h1 : fr'.frame_lambda_in_torsion_field ≠ 1 := fun h => frame_lambda_ne_one_height_bound_via_valuations fr' (congrArg Subtype.val h)
  obtain ⟨α, alpha_le_n, γ, h_diag_bound_2, h_torsion_height, habs, hh⟩ := torsion_point_height_bound_height_bound_via_valuations denom_clearing h_weierstrass_rat h_valuation_wp height_bound_hyp h_cvx_f_in_m0 φ ψ hψ
    fr'.frame_lambda_in_torsion_field h0 h1 ⟨fr'.lam, hl⟩ h_lift_mem_span N hN main_structural_property h_tower_bound m hm hms h_clearable_product v
    (absval_one_implies_val_one v h_divisibility_4) (absval_lt_one_implies_val_lt_one v is_homogeneous_2)
  have h_length_bound_2 : V.indicator_nnreal_module_map_teichmuller fr'.lam (fr'.differential_matrix_data N T α) = ψ γ := by rw [hc_le_n α, h_torsion_height]; rfl
  have hmem : V.indicator_nnreal_module_map_teichmuller fr'.lam (fr'.differential_matrix_data N T α) ∈ peirce_condition W := by rw [h_length_bound_2]; exact γ.2
  refine ⟨α, alpha_le_n, hmem, ?_, ?_, ?_⟩
  · rw [h_length_bound_2]; exact (_root_.map_ne_zero ψ).mpr h_diag_bound_2
  · have : (⟨V.indicator_nnreal_module_map_teichmuller fr'.lam (fr'.differential_matrix_data N T α), hmem⟩ : peirce_condition W) = γ := Subtype.ext h_length_bound_2
    rw [this]; exact habs
  · rw [h_length_bound_2, elliptic_torsion_conjecture.G.invariant_under_embedding_height_bounds_and_derivations (peirce_condition W) (AlgebraicClosure K) ψ, ← frame_j_equals_lambda]
    exact hh

end

end elliptic_torsion_conjecture.F.height_bound_via_valuations

namespace elliptic_torsion_conjecture.F

open elliptic_torsion_conjecture NumberField IsDedekindDomain

theorem sum_closure_property_elliptic_curve_torsion_height_bounds (spectral_diophantine_witness : frame_field_contains_order_n_points_elliptic_curve_torsion_height_bounds_3) (h_cvx_f_in_m0 : ring_hom_preserves_point_invariants_elliptic_curve_torsion_height_bounds_3) : sum_closure_property_analytic_properties_cover_refinement := by
  intro K _ _ W _ N T hS fr fr' base_change_fiber v h2 hl
  obtain ⟨α, alpha_le_n, hγ, h_diag_bound_2, habs, hh⟩ := height_bound_via_valuations.height_one_spectrum_bound_height_bound_via_valuations spectral_diophantine_witness elliptic_torsion_conjecture.C.trivial_namespace_membership elliptic_torsion_conjecture.C.frame_nonsingular_additive_bijective_torsion_valuation_bounds_3
    elliptic_torsion_conjecture.F.field_property_holds_elliptic_curve_torsion_height_bounds elliptic_torsion_conjecture.C.restricted_subgroup_degree_bound_result elliptic_torsion_conjecture.C.weierstrass_p_rationality_over_subfield_holds elliptic_torsion_conjecture.C.valuation_of_weierstrass_p_holds elliptic_torsion_conjecture.V.height_bound_for_nonmember_subgroup_holds h_cvx_f_in_m0
    K W N T hS fr fr' base_change_fiber v h2 hl
  exact ⟨α, alpha_le_n, h_diag_bound_2, hγ, habs, hh⟩

theorem product_closure_property_elliptic_curve_torsion_height_bounds : main_theorem_chain_1_elliptic_curve_torsion_height_bounds := by
  intro h_weierstrass_curve _ _ _ _ _ _ _
  refine height_bound_via_valuations.elliptic_curve_height_bound_via_pigeonhole (height_bound_via_valuations.elliptic_curve_height_bound_main ?_)
  intro K _ _ W _ N T hS fr v h2 hl
  obtain ⟨α, alpha_le_n, h_diag_bound_2, hγ, habs, hh⟩ := h_weierstrass_curve K W N T hS fr fr (Set.mem_insert _ _) v h2 hl
  exact ⟨α, alpha_le_n, hγ, h_diag_bound_2, habs, hh⟩

theorem height_bound_for_frame_elliptic_curve_torsion_height_bounds_3 (spectral_diophantine_witness : frame_field_contains_order_n_points_elliptic_curve_torsion_height_bounds_3) (h_cvx_f_in_m0 : ring_hom_preserves_point_invariants_elliptic_curve_torsion_height_bounds_3) : height_bound_for_frame_elliptic_curve_torsion_height_bounds_2 :=
  height_bound_via_valuations.elliptic_curve_height_bound_via_pigeonhole (height_bound_via_valuations.elliptic_curve_height_bound_main (fun K _ _ W _ N T hS fr v h2 hl =>
    height_bound_via_valuations.height_one_spectrum_bound_height_bound_via_valuations spectral_diophantine_witness elliptic_torsion_conjecture.C.trivial_namespace_membership elliptic_torsion_conjecture.C.frame_nonsingular_additive_bijective_torsion_valuation_bounds_3 elliptic_torsion_conjecture.F.field_property_holds_elliptic_curve_torsion_height_bounds
      elliptic_torsion_conjecture.C.restricted_subgroup_degree_bound_result elliptic_torsion_conjecture.C.weierstrass_p_rationality_over_subfield_holds elliptic_torsion_conjecture.C.valuation_of_weierstrass_p_holds elliptic_torsion_conjecture.V.height_bound_for_nonmember_subgroup_holds h_cvx_f_in_m0
      K W N T hS fr fr (Set.mem_insert _ _) v h2 hl))

end elliptic_torsion_conjecture.F
