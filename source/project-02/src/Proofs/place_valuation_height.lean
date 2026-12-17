import Proofs.flat_one_index_poly
import Proofs.algebraic_norm_height
import Proofs.minkowski_bound_hypotheses

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace bounded_height_framework.Flat.One
open NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain

namespace flat_one_log_place_bounds

variable {F : Type} [Field F] [NumberField F]

private theorem place_bounded_by_house (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]; exact norm_embedding_le_house x _

private theorem house_le_uniform_bound_flat_one_log_place_bounds {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h (InfinitePlace.mk φ)

private theorem integral_element_exponential_bound {x : 𝓞 F} {c : ℝ} (h : log_house x ≤ c) (v : InfinitePlace F) :
    v (x : F) ≤ Real.exp c := by
  unfold log_house at h
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)] at h
  exact (place_bounded_by_house v _).trans ((le_max_right _ _).trans h)

omit [NumberField F] in
private theorem nonzero_integral_element_positive {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

private theorem log_height_bound_from_places {x : 𝓞 F} (hx : x ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ c) : log_house x ≤ c := by
  unfold log_house
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc)
    (house_le_uniform_bound_flat_one_log_place_bounds fun v => (Real.log_le_iff_le_exp (nonzero_integral_element_positive hx v)).1 (h v))

private theorem log_exp_ratio_bounds {z s : ℝ} (hz : 0 < z) (h : Real.exp s / 3 ≤ z ∧ z ≤ Real.exp s) :
    s - Real.log 3 ≤ Real.log z ∧ Real.log z ≤ s := by
  constructor
  · rw [Real.le_log_iff_exp_le hz, Real.exp_sub, Real.exp_log (by norm_num)]; exact h.1
  · rw [Real.log_le_iff_le_exp hz]; exact h.2

omit [NumberField F] in
private theorem log_multiplicative_at_place (v : InfinitePlace F) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (v ((x * y : 𝓞 F) : F)) = Real.log (v (x : F)) + Real.log (v (y : F)) := by
  have e : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := by norm_cast
  rw [e, map_mul, Real.log_mul (nonzero_integral_element_positive hx v).ne' (nonzero_integral_element_positive hy v).ne']

omit [NumberField F] in
private theorem log_power_at_place (v : InfinitePlace F) (x : 𝓞 F) (n : ℕ) :
    Real.log (v ((x ^ n : 𝓞 F) : F)) = n * Real.log (v (x : F)) := by
  have e : ((x ^ n : 𝓞 F) : F) = (x : F) ^ n := by norm_cast
  rw [e, map_pow, Real.log_pow]

private theorem sum_log_places_nonneg {l : 𝓞 F} (hl : l ≠ 0) :
    0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) := by
  have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) =
      Real.log (∏ v : InfinitePlace F, v (l : F) ^ v.mult) := by
    rw [Real.log_prod (fun v _ => pow_ne_zero _ (nonzero_integral_element_positive hl v).ne')]
    exact Finset.sum_congr rfl fun v _ => (Real.log_pow _ _).symm
  have hn : (1 : ℤ) ≤ |Algebra.norm ℤ l| := Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hl)
  have hn' : (1 : ℝ) ≤ |((Algebra.norm ℚ (l : F) : ℚ) : ℝ)| := by
    rw [← Algebra.coe_norm_int]; exact_mod_cast hn
  rw [e, InfinitePlace.prod_eq_abs_norm]
  exact Real.log_nonneg (by push_cast; exact hn')

private theorem exists_element_with_prescribed_place_bounds (hB : bounded_approximation_property_algebraic_number_theory_minkowski) {c : 𝓞 F} (hc : c ≠ 0) (T : InfinitePlace F → ℝ)
    (hT : ∀ v, 0 < T v)
    (hsum : finrank ℚ F * (Real.log (3 * approximation_constant F) + cone_height c) ≤ ∑ v, (v.mult : ℝ) * Real.log (T v)) :
    ∃ u : 𝓞 F, c ∣ u ∧ u ≠ 0 ∧ ∀ v : InfinitePlace F, T v / 3 ≤ v (u : F) ∧ v (u : F) ≤ T v := by
  have hμ : 0 < approximation_constant F := by linarith [(bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_hypotheses_hold F).2.1]
  have h3μ : (0 : ℝ) < 3 * approximation_constant F := by positivity
  set N : InfinitePlace F → ℝ := fun v => T v / (3 * approximation_constant F) with card_def_2
  have hN : ∀ v, 0 < N v := fun v => div_pos (hT v) h3μ
  have h_nonzero_conductor : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : Ideal.span {c} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hnorm : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) = Real.exp (finrank ℚ F * cone_height c) := by
    have hpos : (0 : ℝ) < |((Algebra.norm ℤ c : ℤ) : ℝ)| :=
      abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hc)
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs,
      ← bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.height_log_norm_formula.log_abs_int_norm_eq_finrank_times_height c hc, Real.exp_log hpos]
  have H_product_rule : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    have h1 : ∏ w, N w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (N w)) := by
      rw [Real.exp_sum]; refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (hN w)]
    have h2 : ∑ w, (w.mult : ℝ) * Real.log (N w) =
        ∑ w, (w.mult : ℝ) * Real.log (T w) - finrank ℚ F * Real.log (3 * approximation_constant F) := by
      simp only [card_def_2, Real.log_div (hT _).ne' h3μ.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_nonzero_conductor]
    rw [hnorm, h1, h2]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨u, hu, hw⟩ := hB F ((Ideal.span {c} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) hN
    (by rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]; exact H_product_rule)
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hb : ∀ v : InfinitePlace F, T v / 3 ≤ v (y : F) ∧ v (y : F) ≤ T v := by
    intro v
    have frame_derivative_formula := hw v
    have e1 : approximation_constant F * N v = T v / 3 := by simp only [card_def_2]; field_simp
    have e2 : 3 * approximation_constant F * N v = T v := by simp only [card_def_2]; field_simp
    exact ⟨e1 ▸ frame_derivative_formula.1, e2 ▸ frame_derivative_formula.2⟩
  refine ⟨y, Ideal.mem_span_singleton.1 hy, ?_, hb⟩
  rintro rfl
  have v0 := (hb (Classical.arbitrary (InfinitePlace F))).1
  simp at v0
  linarith [hT (Classical.arbitrary (InfinitePlace F))]

private theorem log_three_le_four_thirds : Real.log 3 ≤ 4 / 3 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  have h2 := Real.log_two_lt_d9
  have e : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith

end flat_one_log_place_bounds

open flat_one_log_place_bounds in
theorem flat_prop_chain_main_result : flat_prop_chain_to_flat_main_constructions_3 := by
  intro hB F _ _ x Δ θ a b r j hr hθ hb
  obtain ⟨⟨-, h_last_bound⟩, ⟨-, -, hΔ, h_delta⟩, ⟨-, hll⟩, -⟩ := hb
  have hl : line_chart j a b ≠ 0 := h_last_bound j
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hμ : 2 ≤ approximation_constant F := (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_hypotheses_hold F).2.1
  have log_nonneg_5 : 0 ≤ Real.log (3 * approximation_constant F) := Real.log_nonneg (by linarith)
  have log_house_nonneg : 0 ≤ log_house Δ := Real.log_nonneg (le_max_left _ _)
  have h_siegel_exists : 0 ≤ θ := by linarith
  have hL : ∀ v : InfinitePlace F, Real.log (v ((line_chart j a b : 𝓞 F) : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (nonzero_integral_element_positive hl v)).2 (integral_element_exponential_bound (hll j) v)
  have log_sum_eq := sum_log_places_nonneg hl
  have h_nonzero_conductor : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_scale_2 := bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.height_function_properties_holds_diophantine_approximation_minkowski_2 F Δ Δ hΔ hΔ
  have h_witness_74 : Real.log 3 ≤ 4 / 3 := log_three_le_four_thirds
  have log_three_nonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set s : InfinitePlace F → ℝ := fun v => (((r : ℝ) - 1) * θ + Real.log (v ((line_chart j a b : 𝓞 F) : F))) / r
    with hs
  have hrs : ∀ v : InfinitePlace F, (r : ℝ) * s v = ((r : ℝ) - 1) * θ + Real.log (v ((line_chart j a b : 𝓞 F) : F)) := fun v => by
    simp only [hs]; field_simp
  have h_bound_cond_2 : ∀ v : InfinitePlace F, s v ≤ θ := fun v => by
    have := hrs v; have := hL v; nlinarith
  obtain ⟨Y, h_prescribed_place, log_height_nonneg_4, h_kappa_prop⟩ := exists_element_with_prescribed_place_bounds hB hΔ (fun v => Real.exp (s v)) (fun v => Real.exp_pos _) (by
    simp only [Real.log_exp]
    have e : ∀ v : InfinitePlace F, (v.mult : ℝ) * s v =
        ((v.mult : ℝ) * (((r : ℝ) - 1) * θ) + (v.mult : ℝ) * Real.log (v ((line_chart j a b : 𝓞 F) : F))) / r :=
      fun v => by simp only [hs]; ring
    rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, h_nonzero_conductor,
      le_div_iff₀ (by linarith)]
    have hX : Real.log (3 * approximation_constant F) + cone_height Δ ≤ θ / 32 := by linarith [h_scale_2.2.1]
    have h1 : (Real.log (3 * approximation_constant F) + cone_height Δ) * r ≤ ((r : ℝ) - 1) * θ := by
      nlinarith [mul_nonneg (sub_nonneg.2 hX) (by linarith : (0 : ℝ) ≤ r),
        mul_nonneg h_siegel_exists (by linarith : (0 : ℝ) ≤ 31 * r / 32 - 1)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hd.le])
  have h_log_bounds : ∀ v : InfinitePlace F, s v - Real.log 3 ≤ Real.log (v (Y : F)) ∧ Real.log (v (Y : F)) ≤ s v :=
    fun v => log_exp_ratio_bounds (nonzero_integral_element_positive log_height_nonneg_4 v) (h_kappa_prop v)
  have h_log_bound_42 : log_house Y ≤ θ := log_height_bound_from_places log_height_nonneg_4 h_siegel_exists fun v => (h_log_bounds v).2.trans (h_bound_cond_2 v)
  have hc0 : Δ * Y ^ r ≠ 0 := mul_ne_zero hΔ (pow_ne_zero _ log_height_nonneg_4)
  have h_card_bijection := bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.height_function_properties_holds_diophantine_approximation_minkowski_2 F Δ (Y ^ r) hΔ (pow_ne_zero _ log_height_nonneg_4)
  have h_height_dioph := bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.height_function_properties_holds_diophantine_approximation_minkowski_2 F Y Y log_height_nonneg_4 log_height_nonneg_4
  obtain ⟨n, derivation_valuation_transfer_from_hypotheses, quadratic_form_real_part_nonnegativity, hnb⟩ := exists_element_with_prescribed_place_bounds hB hc0
    (fun _ => Real.exp (((r : ℝ) + 1) * θ - r * Real.log 3)) (fun _ => Real.exp_pos _) (by
      simp only [Real.log_exp, ← Finset.sum_mul, h_nonzero_conductor]
      rw [h_card_bijection.2.2.1, h_height_dioph.2.2.2.1 r]
      have h2 : (r : ℝ) * Real.log 3 ≤ r * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h3 : (r : ℝ) * cone_height Y ≤ r * θ := mul_le_mul_of_nonneg_left (h_height_dioph.2.1.trans h_log_bound_42) (by linarith)
      have opaque_X_property_from_group_data : Real.log (3 * approximation_constant F) + (cone_height Δ + r * cone_height Y) ≤
          ((r : ℝ) + 1) * θ - r * Real.log 3 := by linarith [h_scale_2.2.1]
      exact mul_le_mul_of_nonneg_left opaque_X_property_from_group_data hd.le)
  have log_height_bound_11 : ∀ v : InfinitePlace F, ((r : ℝ) + 1) * θ - r * Real.log 3 - Real.log 3 ≤ Real.log (v (n : F)) ∧
      Real.log (v (n : F)) ≤ ((r : ℝ) + 1) * θ - r * Real.log 3 :=
    fun v => log_exp_ratio_bounds (nonzero_integral_element_positive quadratic_form_real_part_nonnegativity v) (hnb v)
  obtain ⟨ε, rfl⟩ := derivation_valuation_transfer_from_hypotheses
  have hε0 : ε ≠ 0 := right_ne_zero_of_mul quadratic_form_real_part_nonnegativity
  set E : 𝓞 F := Δ * ε * line_chart j a b with hE
  have h_e_eq_zero : E ≠ 0 := mul_ne_zero (mul_ne_zero hΔ hε0) hl
  have hrel : Δ * Y ^ r * ε * line_chart j a b = Y ^ r * E := by rw [hE]; ring
  have h_cd_result : ∀ v : InfinitePlace F, Real.log (v (E : F)) ≤ 2 * θ := by
    intro v
    have h := congrArg (fun z : 𝓞 F => Real.log (v (z : F))) hrel
    rw [log_multiplicative_at_place v quadratic_form_real_part_nonnegativity hl, log_multiplicative_at_place v (pow_ne_zero _ log_height_nonneg_4) h_e_eq_zero, log_power_at_place] at h
    have h4 := mul_le_mul_of_nonneg_left (h_log_bounds v).1 (by linarith : (0 : ℝ) ≤ r)
    have := hrs v
    have := (log_height_bound_11 v).2
    linarith
  have hw : combinatorial_data_structure.masked_perturbed_ratio_flat_main_constructions ((j, none) : combinatorial_data_structure r) = ![1, 2, r + 1] := rfl
  have he : combinatorial_data_structure.e ((j, none) : combinatorial_data_structure r) = r := rfl
  refine ⟨![Y, E, Δ * Y ^ r * ε], ⟨fun i => ?_, ?_⟩, fun v => ⟨?_, ?_⟩⟩
  · rw [hw]
    fin_cases i
    · exact ⟨log_height_nonneg_4, h_prescribed_place, by simpa using h_log_bound_42⟩
    · exact ⟨h_e_eq_zero, (show Δ ∣ E from ⟨ε * line_chart j a b, by rw [hE]; ring⟩), by simpa using log_height_bound_from_places h_e_eq_zero (by linarith) h_cd_result⟩
    · refine ⟨quadratic_form_real_part_nonnegativity, (show Δ ∣ Δ * Y ^ r * ε from ⟨Y ^ r * ε, by ring⟩), ?_⟩
      have := log_height_bound_from_places quadratic_form_real_part_nonnegativity (by nlinarith : 0 ≤ ((r : ℝ) + 1) * θ) fun v =>
        (log_height_bound_11 v).2.trans (by nlinarith)
      simpa using this
  · show Δ * Y ^ r * ε * line_chart j a b = Y ^ (combinatorial_data_structure.e ((j, none) : combinatorial_data_structure r)) * E
    rw [he, hrel]
  · show (r : ℝ) * Real.log (v (Y : F)) ≤ _
    have := mul_le_mul_of_nonneg_left (h_log_bounds v).2 (by linarith : (0 : ℝ) ≤ r)
    linarith [hrs v]
  · show _ ≤ Real.log (v ((Δ * Y ^ r * ε : 𝓞 F) : F))
    have := (log_height_bound_11 v).1
    nlinarith [mul_le_mul_of_nonneg_left h_witness_74 (by linarith : (0 : ℝ) ≤ r + 1)]

end bounded_height_framework.Flat.One
