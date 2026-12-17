import Proofs.flat_one_index_poly
import Proofs.diophantine_ideal_norm
import Proofs.minkowski_bound_hypotheses
import Proofs.algebraic_norm_height
import Proofs.height_log_valuation_sum
import Proofs.height_log_norm_identity

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace bounded_height_framework.Flat.One
open NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain

namespace infinite_place_bounds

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

private theorem height_bound_from_places_flat_main_constructions {x : 𝓞 F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp c) : log_house x ≤ c := by
  unfold log_house
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc) (house_le_uniform_bound_flat_one_log_place_bounds h)

omit [NumberField F] in
private theorem nonzero_integral_element_positive {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

omit [NumberField F] in
private theorem infinite_place_nonneg_infinite_place_nonneg_group (v : InfinitePlace F) (x : F) : 0 ≤ v x :=
  (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq v x)

omit [NumberField F] in
private theorem infinite_place_sub_triangle_ineq (v : InfinitePlace F) (x y : F) : v (x - y) ≤ v x + v y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    map_sub]
  exact norm_sub_le _ _

omit [NumberField F] in
private theorem infinite_place_val_mul_two (v : InfinitePlace F) (x : F) : v (2 * x) = 2 * v x := by
  rw [map_mul]
  congr 1
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
  norm_num

private theorem exp_five_ge_twelve : (12 : ℝ) ≤ Real.exp 5 := by
  have h := Real.add_one_le_exp (5 / 2 : ℝ)
  have e : Real.exp 5 = Real.exp (5 / 2) * Real.exp (5 / 2) := by rw [← Real.exp_add]; norm_num
  nlinarith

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

end infinite_place_bounds

open infinite_place_bounds in
theorem bounded_approximation_to_existence : flat_prop_bounded_approx_implies_main_existence := by
  intro hB F _ _ x Δ ν hx0 hx1 hΔ hν h_extra_17
  have hP : bounded_height_framework.height_bound_framework.auxiliary_height_bound_with_finite_set := bounded_height_framework.height_bound_framework.trivial_identity_placeholder_2 bounded_height_framework.F.height_log_norm_identity_main
  have hC := bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.minkowski_hypotheses_hold
  have hμ : 2 ≤ approximation_constant F := (hC F).2.1
  have h3μ : (0 : ℝ) < 3 * approximation_constant F := by linarith
  have h_nonzero_conductor : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h2 : (2 : 𝓞 F) ≠ 0 := fun h0 => two_ne_zero (α := F) (by exact_mod_cast congrArg (fun z : 𝓞 F => (z : F)) h0)
  have norm_inv_two_complex_le_one : ((2 : 𝓞 F) : F) = 2 := by norm_cast
  obtain ⟨p, q, zero_character_bounded_denominator, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero zero_character_bounded_denominator
  have hxe : x = (p : F) / q := hx.symm
  subst hxe
  have hQ : (q : F) ≠ 0 := by exact_mod_cast hq
  have hp : p ≠ 0 := by rintro rfl; apply hx0; simp
  obtain ⟨p₁, q₁, hq₁, hpq, hM, -⟩ := bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.diophantine_approximation_main_result_diophantine_approximation_minkowski hB hP hC F p q hq
  have h_cross_mul : (p₁ : F) * q = q₁ * p := by exact_mod_cast hpq
  have hQ₁ : (q₁ : F) ≠ 0 := by exact_mod_cast hq₁
  have hp₁ : p₁ ≠ 0 := by
    rintro rfl
    apply hp
    have : q₁ * p = 0 := by rw [← hpq]; ring
    exact (mul_eq_zero.1 this).resolve_left hq₁
  have hxF : (p : F) / q = (p₁ : F) / q₁ := by
    rw [div_eq_div_iff hQ hQ₁]; linear_combination -h_cross_mul
  have h_q1_ne_p1 : q₁ - p₁ ≠ 0 := by
    intro h0
    apply hx1
    have e : (p₁ : F) = q₁ := by rw [sub_eq_zero] at h0; exact_mod_cast h0.symm
    rw [hxF, e, div_self hQ₁]
  set h := diophantine_approximation_height_bounds.ht ((p : F) / q) with hh
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := by rw [hh]; unfold diophantine_approximation_height_bounds.ht; positivity
  have log_nonneg_5 : 0 ≤ Real.log (3 * approximation_constant F) := Real.log_nonneg (by linarith)
  have log_house_nonneg : 0 ≤ log_house Δ := Real.log_nonneg (le_max_left _ _)
  have h_nonneg_7 : 0 ≤ ν := by linarith
  set θ := h + ν with hθ
  have h_siegel_exists : 0 ≤ θ := by linarith
  obtain ⟨M, matrix_def_proof⟩ : ∃ M : InfinitePlace F → ℝ, M = fun w => max (w (p₁ : F)) (w (q₁ : F)) := ⟨_, rfl⟩
  have scaled_torsion_identity : ∀ w, M w = max (w (p₁ : F)) (w (q₁ : F)) := fun w => by rw [matrix_def_proof]
  have omega1_relation : ∀ w, 0 < M w := fun w => by rw [scaled_torsion_identity]; exact lt_max_of_lt_right (nonzero_integral_element_positive hq₁ w)
  have hP₁ : ∀ w, w (p₁ : F) ≤ M w := fun w => by rw [scaled_torsion_identity]; exact le_max_left _ _
  have h_upper_bound_5 : ∀ w, w (q₁ : F) ≤ M w := fun w => by rw [scaled_torsion_identity]; exact le_max_right _ _
  have hM3 : ∀ w, M w ≤ 3 * approximation_constant F * Real.exp h := fun w => by rw [scaled_torsion_identity]; exact (hM w).2
  have h_finrank_bound_4 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w) ≤
      finrank ℚ F * (Real.log (3 * approximation_constant F) + h) := by
    rw [← h_nonzero_conductor, Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have e : Real.log (3 * approximation_constant F) + h = Real.log (3 * approximation_constant F * Real.exp h) := by
      rw [Real.log_mul h3μ.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [e]
    exact Real.log_le_log (omega1_relation w) (hM3 w)
  have h_scale_2 := bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.height_function_properties_holds_diophantine_approximation_minkowski_2 F Δ Δ hΔ hΔ
  have h4 : Real.log 4 ≤ 2 * Real.log (3 * approximation_constant F) := by
    have := Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ (3 * approximation_constant F) ^ 2 by nlinarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  obtain ⟨u, h_is_integral_15, hu0, select_local_pick_structure⟩ := exists_element_with_prescribed_place_bounds hB hΔ (fun w => Real.exp θ / (4 * M w))
      (fun w => div_pos (Real.exp_pos _) (by linarith [omega1_relation w])) (by
    have e : ∀ w : InfinitePlace F, (w.mult : ℝ) * Real.log (Real.exp θ / (4 * M w)) =
        (w.mult : ℝ) * (θ - Real.log 4) - (w.mult : ℝ) * Real.log (M w) := fun w => by
      rw [Real.log_div (Real.exp_pos _).ne' (by linarith [omega1_relation w]), Real.log_exp,
        Real.log_mul (by norm_num) (omega1_relation w).ne']; ring
    rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_sub_distrib, ← Finset.sum_mul, h_nonzero_conductor]
    have opaque_X_property_from_group_data : (Real.log (3 * approximation_constant F) + cone_height Δ) + (Real.log (3 * approximation_constant F) + h) ≤
        θ - Real.log 4 := by linarith [h_scale_2.2.1]
    nlinarith [mul_le_mul_of_nonneg_left opaque_X_property_from_group_data hd.le])
  have h_j_bound_5 : ∀ (w : InfinitePlace F) (z : 𝓞 F), w (z : F) ≤ 4 * M w →
      w ((u * z : 𝓞 F) : F) ≤ Real.exp θ := by
    intro w z hz
    have e : ((u * z : 𝓞 F) : F) = (u : F) * z := by norm_cast
    rw [e, map_mul]
    calc w (u : F) * w (z : F) ≤ (Real.exp θ / (4 * M w)) * (4 * M w) :=
          mul_le_mul (select_local_pick_structure w).2 hz (infinite_place_nonneg_infinite_place_nonneg_group w _) (by have := omega1_relation w; positivity)
      _ = Real.exp θ := div_mul_cancel₀ _ (mul_pos four_pos (omega1_relation w)).ne'
  have hbq : ∀ w : InfinitePlace F, w ((q₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by linarith [h_upper_bound_5 w, omega1_relation w]
  have val_bound_four_m : ∀ w : InfinitePlace F, w ((2 * p₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * p₁ : 𝓞 F) : F) = 2 * (p₁ : F) := by rw [← norm_inv_two_complex_le_one]; norm_cast
    rw [e, infinite_place_val_mul_two]; linarith [hP₁ w, omega1_relation w]
  have h_val_bound_9 : ∀ w : InfinitePlace F, w ((2 * q₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * q₁ : 𝓞 F) : F) = 2 * (q₁ : F) := by rw [← norm_inv_two_complex_le_one]; norm_cast
    rw [e, infinite_place_val_mul_two]; linarith [h_upper_bound_5 w, omega1_relation w]
  have h_place_bound_12 : ∀ w : InfinitePlace F, w ((2 * (q₁ - p₁) : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * (q₁ - p₁) : 𝓞 F) : F) = 2 * ((q₁ : F) - p₁) := by rw [← norm_inv_two_complex_le_one]; norm_cast
    rw [e, infinite_place_val_mul_two]; linarith [h_upper_bound_5 w, hP₁ w, infinite_place_sub_triangle_ineq w (q₁ : F) (p₁ : F)]
  have hba : ∀ w : InfinitePlace F, w ((q₁ - 2 * p₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((q₁ - 2 * p₁ : 𝓞 F) : F) = (q₁ : F) - 2 * p₁ := by rw [← norm_inv_two_complex_le_one]; norm_cast
    rw [e]
    have := infinite_place_sub_triangle_ineq w (q₁ : F) (2 * p₁)
    rw [infinite_place_val_mul_two] at this
    linarith [h_upper_bound_5 w, hP₁ w, omega1_relation w]
  have has_deriv_at_smul_single : ∀ j : Fin 3, line_chart j (u * (q₁ - 2 * p₁)) (u * q₁) =
      ![u * q₁, u * (2 * p₁), u * (2 * (q₁ - p₁))] j := by
    intro j; fin_cases j <;> simp [line_chart, punctured_nhdb_image_power] <;> ring
  refine ⟨u * (q₁ - 2 * p₁), u * q₁, ⟨⟨?_, ?_⟩, ⟨dvd_mul_of_dvd_left h_is_integral_15 _, dvd_mul_of_dvd_left h_is_integral_15 _, hΔ, ?_⟩,
    ⟨height_bound_from_places_flat_main_constructions h_siegel_exists fun w => h_j_bound_5 w _ (hba w), ?_⟩, ?_⟩, ?_⟩
  · have e1 : ((u * q₁ - u * (q₁ - 2 * p₁) : 𝓞 F) : F) = 2 * ((u : F) * p₁) := by rw [← norm_inv_two_complex_le_one]; norm_cast; ring
    have e2 : ((u * q₁ : 𝓞 F) : F) = (u : F) * q₁ := by norm_cast
    rw [hxF, e1, e2]; field_simp
  · intro j; rw [has_deriv_at_smul_single j]; fin_cases j
    exacts [mul_ne_zero hu0 hq₁, mul_ne_zero hu0 (mul_ne_zero h2 hp₁), mul_ne_zero hu0 (mul_ne_zero h2 h_q1_ne_p1)]
  · linarith
  · intro j; rw [has_deriv_at_smul_single j]; fin_cases j
    exacts [height_bound_from_places_flat_main_constructions h_siegel_exists fun w => h_j_bound_5 w _ (hbq w), height_bound_from_places_flat_main_constructions h_siegel_exists fun w => h_j_bound_5 w _ (val_bound_four_m w),
      height_bound_from_places_flat_main_constructions h_siegel_exists fun w => h_j_bound_5 w _ (h_place_bound_12 w)]
  · intro w
    have idempotent_commutes_with_a : ((u * (q₁ - 2 * p₁) : 𝓞 F) : F) = (u : F) * ((q₁ : F) - 2 * p₁) := by rw [← norm_inv_two_complex_le_one]; norm_cast
    have matrix_dim : ((u * q₁ : 𝓞 F) : F) = (u : F) * q₁ := by norm_cast
    rw [idempotent_commutes_with_a, matrix_dim, map_mul, map_mul, ← mul_max_of_nonneg _ _ (infinite_place_nonneg_infinite_place_nonneg_group w _)]
    have h_eval_eq_zero : M w ≤ max (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F)) := by
      rw [scaled_torsion_identity]
      refine max_le ?_ (le_max_right _ _)
      have h1 := infinite_place_sub_triangle_ineq w (q₁ : F) ((q₁ : F) - 2 * p₁)
      rw [sub_sub_cancel, infinite_place_val_mul_two] at h1
      linarith [le_max_left (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F)),
        le_max_right (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F))]
    have m_admissibility := (omega1_relation w).ne'
    have ideal_restriction_norm_bound : Real.exp θ / 12 ≤ w (u : F) * M w := by
      calc Real.exp θ / 12 = Real.exp θ / (4 * M w) / 3 * M w := by field_simp; ring
        _ ≤ w (u : F) * M w := mul_le_mul_of_nonneg_right (select_local_pick_structure w).1 (omega1_relation w).le
    calc Real.exp (θ - 5) = Real.exp θ / Real.exp 5 := Real.exp_sub _ _
      _ ≤ Real.exp θ / 12 := div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) exp_five_ge_twelve
      _ ≤ w (u : F) * M w := ideal_restriction_norm_bound
      _ ≤ _ := mul_le_mul_of_nonneg_left h_eval_eq_zero (infinite_place_nonneg_infinite_place_nonneg_group w _)
  · have h_log_height_nonneg_4 : u * (2 * q₁) ≠ 0 := mul_ne_zero hu0 (mul_ne_zero h2 hq₁)
    have h_j_le_integral : Ideal.span {u * (2 * p₁), u * (2 * q₁)} ≤ Ideal.span {u * (q₁ - 2 * p₁), u * q₁} := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_pair.2 ⟨-1, 1, by ring⟩, Ideal.mem_span_pair.2 ⟨0, 2, by ring⟩⟩
    have h_pos_2 : 0 < Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) := by
      exact_mod_cast bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.ideal_span_norm_properties.absnorm_principal_ideal_pos h_log_height_nonneg_4
    have h_factorial_bound_2 : (Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) : ℝ) ≤
        Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) := by
      exact_mod_cast Nat.le_of_dvd h_pos_2 (Ideal.absNorm_dvd_absNorm_of_le h_j_le_integral)
    have hpos : (0 : ℝ) < Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) :=
      bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.ideal_span_norm_properties.absnorm_principal_ideal_pos (mul_ne_zero hu0 hq₁)
    have key := hP F (u * (2 * p₁)) (u * (2 * q₁)) h_log_height_nonneg_4
    have log_height_rational_bound : ((u * (2 * p₁) : 𝓞 F) : F) / ((u * (2 * q₁) : 𝓞 F) : F) = (p : F) / q := by
      have e1 : ((u * (2 * p₁) : 𝓞 F) : F) = (u : F) * (2 * p₁) := by rw [← norm_inv_two_complex_le_one]; norm_cast
      have e2 : ((u * (2 * q₁) : 𝓞 F) : F) = (u : F) * (2 * q₁) := by rw [← norm_inv_two_complex_le_one]; norm_cast
      rw [div_eq_div_iff (by exact_mod_cast h_log_height_nonneg_4) hQ, e1, e2]; linear_combination (2 * (u : F)) * h_cross_mul
    rw [log_height_rational_bound, ← hh] at key
    have hmax : ∀ w : InfinitePlace F,
        Real.log (max (w ((u * (2 * p₁) : 𝓞 F) : F)) (w ((u * (2 * q₁) : 𝓞 F) : F))) ≤ θ := by
      intro w
      rw [Real.log_le_iff_le_exp (lt_max_of_lt_right (nonzero_integral_element_positive h_log_height_nonneg_4 w))]
      exact max_le (h_j_bound_5 w _ (val_bound_four_m w)) (h_j_bound_5 w _ (h_val_bound_9 w))
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) *
        Real.log (max (w ((u * (2 * p₁) : 𝓞 F) : F)) (w ((u * (2 * q₁) : 𝓞 F) : F))) ≤ finrank ℚ F * θ := by
      rw [← h_nonzero_conductor, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hmax w) (Nat.cast_nonneg _)
    have h_log_bound_29 : finrank ℚ F * θ = finrank ℚ F * h + finrank ℚ F * ν := by rw [hθ]; ring
    calc Real.log (Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) : ℝ)
        ≤ Real.log (Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) : ℝ) := Real.log_le_log hpos h_factorial_bound_2
      _ ≤ finrank ℚ F * (ν + 1) := by nlinarith

end bounded_height_framework.Flat.One
