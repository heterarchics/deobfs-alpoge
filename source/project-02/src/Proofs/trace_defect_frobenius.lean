module
public import Proofs.trace_pth_power_frobenius
public import Proofs.valuation_approximation_bound
public import Proofs.valuation_approximation_8
public import Proofs.derivation_separable_extension
public import Proofs.trace_valuation_bound
public import Proofs.witte_vector_valuation_bounds

@[expose] public section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace char_p_frobenius_coefficients

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendence_cone_data k F]

theorem valuation_bound_step_down_char_p_frobenius_coefficients (p : ℕ) [Fact p.Prime] [CharP F p] {w : F} (hw : transcendental_separable_field_extension_valuation k w)
    (Q : place_type_measure_minkowski_constructions k F) {h : F} {M : ℕ} (hM : 2 ≤ M)
    (hh : Q.1 (h * dual_derivation k Q.u w) ≤ WithZero.exp (M : ℤ)) :
    Q.1 (artin_schreier_root_char_p_frobenius_coefficients p w h * dual_derivation k Q.u w) ≤ WithZero.exp ((M : ℤ) - 1) := by
  have hd : dual_derivation k Q.u w ≠ 0 := (tangent_vector_iff_differential_nonzero (underlying_element_is_tangent_vector Q)).1 hw
  have hp := (Fact.out : p.Prime).two_le
  by_cases h0 : h = 0
  · have : artin_schreier_root_char_p_frobenius_coefficients p w h = 0 := by
      have e := as_map_additive p hw 0 0
      rw [add_zero] at e
      rw [h0]
      linear_combination -e
    rw [this, zero_mul, map_zero]
    exact zero_le
  by_cases hc : artin_schreier_root_char_p_frobenius_coefficients p w h = 0
  · rw [hc, zero_mul, map_zero]
    exact zero_le
  have key := valuation_division_bound_char_p_frobenius_coefficients p hw Q h0 hc
  rw [valuation_via_derivation] at key
  rw [Q.v_factors_through_W (mul_ne_zero h0 hd), Q.height_one_valuation_mul h0 hd] at hh
  rw [Q.v_factors_through_W (mul_ne_zero hc hd), Q.height_one_valuation_mul hc hd, WithZero.exp_le_exp]
  rw [WithZero.exp_le_exp] at hh
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e1 : (-(M : ℤ)) / p ≤ (Q.to_fin_conversion h + Q.to_fin_conversion (dual_derivation k Q.u w)) / p := Int.ediv_le_ediv hp0 (by omega)
  have e2 : -((M : ℤ) - 1) ≤ (-(M : ℤ)) / p := by
    rw [Int.le_ediv_iff_mul_le hp0]
    have : (2 : ℤ) ≤ M := by exact_mod_cast hM
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp
    nlinarith
  omega

section sup_norm_equivalence

variable {x : F} [transcendence_cone_data k k⟮x⟯] {w : k⟮x⟯} (hwK : transcendental_separable_field_extension_valuation k w) (h_aeval_eq_map : transcendental_separable_field_extension_valuation k (w : F))
  (b : place_type_measure_minkowski_constructions k k⟮x⟯)

def trace_defect_linear_map : F →ₗ[k] k where
  toFun h := ∑ Q ∈ ((field_extension_with_base_equiv.valuation_eventually_max (IntermediateField.val k⟮x⟯)).fiber_set_finite b).toFinset,
      reduce_element k (w : F) Q h - reduce_element k w b (Algebra.trace k⟮x⟯ F h)
  map_add' h h' := by
    simp only [additive_char_p_frobenius_coefficients_3 h_aeval_eq_map, Finset.sum_add_distrib, map_add, additive_char_p_frobenius_coefficients_3 hwK]
    ring
  map_smul' a h := by
    rw [← algebraMap_smul k⟮x⟯ a h, map_smul, smul_eq_mul, smul_linear_char_p_frobenius_coefficients hwK, algebraMap_smul,
      Algebra.smul_def]
    simp only [smul_linear_char_p_frobenius_coefficients h_aeval_eq_map, ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
    ring

theorem trace_defect_linear_map_unfold (h : F) : trace_defect_linear_map hwK h_aeval_eq_map b h =
    ∑ Q ∈ ((field_extension_with_base_equiv.valuation_eventually_max (IntermediateField.val k⟮x⟯)).fiber_set_finite b).toFinset,
      reduce_element k (w : F) Q h - reduce_element k w b (Algebra.trace k⟮x⟯ F h) := rfl

theorem trace_defect_vanishes_at_unit_bound (hb : b.to_fin_conversion w = 1) {h : F}
    (hh : ∀ Q : place_type_measure_minkowski_constructions k F, (field_extension_with_base_equiv.valuation_eventually_max (IntermediateField.val k⟮x⟯)).residue_map_abbrev Q = b →
      Q.1 (h * dual_derivation k Q.u (w : F)) ≤ 1) : trace_defect_linear_map hwK h_aeval_eq_map b h = 0 := by
  rw [trace_defect_linear_map_unfold]
  rw [Finset.sum_eq_zero fun Q hQ => vanishing_char_p_frobenius_coefficients h_aeval_eq_map Q
    (hh Q ((field_extension_with_base_equiv.fiber_set_finite _ b).mem_toFinset.1 hQ)), zero_sub, neg_eq_zero]
  refine vanishing_char_p_frobenius_coefficients hwK b ?_
  rw [map_mul]
  exact mul_le_one' (trace_valuation_bound_char_p_frobenius_coefficients w hwK h_aeval_eq_map b hb h hh)
    (residue_valuation_le_one b ((b.valuation_le_one_implies_int_val_nonneg w).1 (by omega)))

theorem trace_defect_vanishes_on_valued_elements (G : F) : trace_defect_linear_map hwK h_aeval_eq_map b (dual_derivation k (w : F) G) = 0 := by
  rw [trace_defect_linear_map_unfold]
  rw [Finset.sum_eq_zero fun Q _ => valuation_of_element_is_zero h_aeval_eq_map Q G, trace_commutes_with_derivative w hwK h_aeval_eq_map,
    valuation_of_element_is_zero hwK, sub_zero]

theorem trace_defect_vanishes_on_quotients {f : F} (hf : f ≠ 0) :
    trace_defect_linear_map hwK h_aeval_eq_map b (dual_derivation k (w : F) f / f) = 0 := by
  rw [trace_defect_linear_map_unfold]
  have hN : Algebra.norm k⟮x⟯ f ≠ 0 := norm_ne_zero_x (field_extension_with_base_equiv.valuation_eventually_max (IntermediateField.val k⟮x⟯)) hf
  have frame_derivative_formula : b.to_fin_conversion (Algebra.norm k⟮x⟯ f) = _ := norm_as_sum_over_fibers (field_extension_with_base_equiv.valuation_eventually_max (IntermediateField.val k⟮x⟯)) b f
  rw [Finset.sum_congr rfl fun Q _ => valuation_of_scaled_element_char_p_frobenius_coefficients h_aeval_eq_map Q hf, trace_derivative_log_norm w hwK h_aeval_eq_map hf,
    valuation_of_scaled_element_char_p_frobenius_coefficients hwK b hN, sub_eq_zero, frame_derivative_formula]
  push_cast
  rfl

theorem trace_defect_frobenius_identity (p : ℕ) [Fact p.Prime] [CharP F p] (hx : transcendental_separable_field_extension_valuation k x) (h : F) :
    trace_defect_linear_map hwK h_aeval_eq_map b h = trace_defect_linear_map hwK h_aeval_eq_map b (artin_schreier_root_char_p_frobenius_coefficients p (w : F) h) ^ p := by
  have : CharP k⟮x⟯ p := (algebraMap k⟮x⟯ F).charP (algebraMap k⟮x⟯ F).injective p
  have : CharP k p := (algebraMap k F).charP (algebraMap k F).injective p
  rw [trace_defect_linear_map_unfold, trace_defect_linear_map_unfold]
  rw [sub_pow_char, sum_pow_char, trace_commutes_with_artin_schreier_root p hx w hwK h_aeval_eq_map,
    residue_teichmuller_pth_power_general p hwK]
  simp only [residue_teichmuller_pth_power_general p h_aeval_eq_map]

theorem trace_defect_vanishes_by_induction (hx : transcendental_separable_field_extension_valuation k x) (hb : b.to_fin_conversion w = 1) :
    ∀ (M : ℕ) (h : F), (∀ Q : place_type_measure_minkowski_constructions k F, (field_extension_with_base_equiv.valuation_eventually_max (IntermediateField.val k⟮x⟯)).residue_map_abbrev Q = b →
      Q.1 (h * dual_derivation k Q.u (w : F)) ≤ WithZero.exp (M : ℤ)) → trace_defect_linear_map hwK h_aeval_eq_map b h = 0
  | 0, h, hh => trace_defect_vanishes_at_unit_bound hwK h_aeval_eq_map b hb fun Q hQ => by
      simpa using hh Q hQ
  | 1, h, hh => by
      have hS := fun Q => ((field_extension_with_base_equiv.valuation_eventually_max (IntermediateField.val k⟮x⟯)).fiber_set_finite b).mem_toFinset (a := Q)
      obtain ⟨f, a, hf, hreg⟩ := exists_approximation_by_finite_set h_aeval_eq_map
        ((field_extension_with_base_equiv.valuation_eventually_max (IntermediateField.val k⟮x⟯)).fiber_set_finite b).toFinset (h := h) fun Q hQ => by
          simpa using hh Q ((hS Q).1 hQ)
      have := trace_defect_vanishes_at_unit_bound hwK h_aeval_eq_map b hb fun Q hQ => hreg Q ((hS Q).2 hQ)
      rw [map_sub, map_sum, sub_eq_zero] at this
      rw [this]
      refine Finset.sum_eq_zero fun Q hQ => ?_
      rw [← Algebra.smul_def, map_smul, trace_defect_vanishes_on_quotients hwK h_aeval_eq_map b (hf Q hQ), smul_zero]
  | M + 2, h, hh => by
      have hS := fun Q => ((field_extension_with_base_equiv.valuation_eventually_max (IntermediateField.val k⟮x⟯)).fiber_set_finite b).mem_toFinset (a := Q)
      have e : ((M + 2 : ℕ) : ℤ) - 1 = ((M + 1 : ℕ) : ℤ) := by push_cast; ring
      by_cases hk : ((M + 2 - 1 : ℕ) : k) ≠ 0
      · obtain ⟨G, hG⟩ := simultaneous_valuation_approximation_char_p_frobenius_coefficients h_aeval_eq_map
          ((field_extension_with_base_equiv.valuation_eventually_max (IntermediateField.val k⟮x⟯)).fiber_set_finite b).toFinset (M := M + 2) (by omega)
          hk fun Q hQ => hh Q ((hS Q).1 hQ)
        have := trace_defect_vanishes_by_induction hx hb (M + 1) (h - dual_derivation k (w : F) G)
          fun Q hQ => e ▸ hG Q ((hS Q).2 hQ)
        rwa [map_sub, trace_defect_vanishes_on_valued_elements, sub_zero] at this
      · push Not at hk
        have hp0 : ringChar k ≠ 0 := fun e0 => by
          have := (CharP.cast_eq_zero_iff k (ringChar k) (M + 2 - 1)).1 hk
          rw [e0, zero_dvd_iff] at this
          omega
        have hpp : (ringChar k).Prime := (CharP.char_is_prime_or_zero k _).resolve_right hp0
        have : Fact (ringChar k).Prime := ⟨hpp⟩
        have : CharP F (ringChar k) := charP_of_injective_algebraMap (algebraMap k F).injective _
        rw [trace_defect_frobenius_identity hwK h_aeval_eq_map b (ringChar k) hx h,
          trace_defect_vanishes_by_induction hx hb (M + 1) _ fun Q hQ =>
            e ▸ valuation_bound_step_down_char_p_frobenius_coefficients (ringChar k) h_aeval_eq_map Q (M := M + 2) (by omega) (hh Q hQ),
          zero_pow hpp.ne_zero]

end sup_norm_equivalence

theorem trace_as_sum_over_valuations {x : F} (hx : transcendental_separable_field_extension_valuation k x)
    [transcendence_cone_data k k⟮x⟯] (w : k⟮x⟯) (hwK : transcendental_separable_field_extension_valuation k w) (h_aeval_eq_map : transcendental_separable_field_extension_valuation k (w : F)) (b : place_type_measure_minkowski_constructions k k⟮x⟯)
    (hb : b.to_fin_conversion w = 1) (h : F) :
    ∑ᶠ (Q : place_type_measure_minkowski_constructions k F) (_ : (field_extension_with_base_equiv.valuation_eventually_max (IntermediateField.val k⟮x⟯)).residue_map_abbrev Q = b),
      reduce_element k (w : F) Q h = reduce_element k w b (Algebra.trace k⟮x⟯ F h) := by
  rw [finsum_over_fiber_eq_finset_sum (field_extension_with_base_equiv.valuation_eventually_max (IntermediateField.val k⟮x⟯)) b fun Q => reduce_element k (w : F) Q h]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ Q ∈ ((field_extension_with_base_equiv.valuation_eventually_max (IntermediateField.val k⟮x⟯)).fiber_set_finite b).toFinset,
      Q.1 (h * dual_derivation k Q.u (w : F)) ≤ WithZero.exp (M : ℤ) := by
    refine ⟨((field_extension_with_base_equiv.valuation_eventually_max (IntermediateField.val k⟮x⟯)).fiber_set_finite b).toFinset.sup
      fun Q => (-Q.to_fin_conversion (h * dual_derivation k Q.u (w : F))).toNat, fun Q hQ => ?_⟩
    by_cases h0 : h * dual_derivation k Q.u (w : F) = 0
    · rw [h0, map_zero]
      exact zero_le
    rw [Q.v_factors_through_W h0, WithZero.exp_le_exp]
    have h1 := Finset.le_sup (f := fun Q : place_type_measure_minkowski_constructions k F => (-Q.to_fin_conversion (h * dual_derivation k Q.u (w : F))).toNat) hQ
    have h2 := Int.self_le_toNat (-Q.to_fin_conversion (h * dual_derivation k Q.u (w : F)))
    omega
  have := trace_defect_vanishes_by_induction hwK h_aeval_eq_map b hx hb M h fun Q hQ =>
    hM Q (((field_extension_with_base_equiv.valuation_eventually_max (IntermediateField.val k⟮x⟯)).fiber_set_finite b).mem_toFinset.2 hQ)
  rwa [trace_defect_linear_map_unfold, sub_eq_zero] at this

end char_p_frobenius_coefficients
