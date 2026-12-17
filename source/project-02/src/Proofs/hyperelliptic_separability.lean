import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace main_result_73

lemma finite_place_integer_bound_valuation_bounds_and_contradictions {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℤ) :
    w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := fun x : F => w x) (by simp) (by simp) (by simp)
    (fun x y => w.add_le x y)

lemma product_le_one_eq_one_integrality_adjoin_valuation {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (N s : ℤ)
    (h : w ((N * s : ℤ) : F) = 1) : w (N : F) = 1 ∧ w (s : F) = 1 := by
  have h1 := finite_place_integer_bound_valuation_bounds_and_contradictions w N
  have h2 := finite_place_integer_bound_valuation_bounds_and_contradictions w s
  have h0 : 0 ≤ w (N : F) := apply_nonneg w _
  have k_nonneg : 0 ≤ w (s : F) := apply_nonneg w _
  rw [Int.cast_mul, map_mul] at h
  constructor <;> nlinarith

lemma prime_ideal_avoidance {g : ℕ} {G : ℤ[X]} {N : ℤ} (hG : cover_condition g G N) (κ : Type) [Field κ] (ρ : ℤ →+* κ)
    (h : ρ N ≠ 0) : (G.map ρ).Separable := by
  obtain rfl : ρ = Int.castRingHom κ := RingHom.ext_int _ _
  exact (hG κ (by simpa using h)).2.1

lemma separable_reflect_mod_p (rev : reflect_preserves_solution_pair_mordell_heights_and_laurent_derivatives_2) {g : ℕ} {G : ℤ[X]} {N : ℤ} (hG : cover_condition g G N) (κ : Type)
    [Field κ] (ρ : ℤ →+* κ) (h : ρ N ≠ 0) : ((reflect (2 * g + 2) G).map ρ).Separable := by
  obtain rfl : ρ = Int.castRingHom κ := RingHom.ext_int _ _
  rw [← reflect_map]
  exact (rev κ κ g _ (hG κ (by simpa using h))).1

lemma divisibility_mul_right {G : ℤ[X]} {R : ℤ} (h : kernel_vanishing_condition R G) (S : ℤ) : kernel_vanishing_condition (R * S) G := by
  unfold kernel_vanishing_condition
  rw [C_mul]
  exact Ideal.mul_mem_right _ _ h

lemma derivation_linear_combination_membership {L : Type} [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L)
    (x y η a b u v : L) (ha : a ∈ O) (hb : b ∈ O) (hu : u ∈ O) (frame_derivative_formula : v ∈ O)
    (hu' : u ∈ Subfield.closure {x, y}) (hv' : v ∈ Subfield.closure {x, y})
    (h : η = a * D u + b * D v) : has_bounded_lift O D x y η := by
  have key : ∀ w ∈ O, O.valuation (D w) ≤ O.valuation (D w / w) := by
    intro w hw
    by_cases h0 : w = 0
    · subst h0; simp
    · have e : D w = D w / w * w := by field_simp
      calc O.valuation (D w) = O.valuation (D w / w) * O.valuation w := by
            conv_lhs => rw [e]
            exact map_mul _ _ _
        _ ≤ O.valuation (D w / w) :=
            mul_le_of_le_one_right' ((O.valuation_le_one_iff w).mpr hw)
  have hA : O.valuation (a * D u) ≤ O.valuation (D u) := by
    rw [map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff a).mpr ha)
  have hB : O.valuation (b * D v) ≤ O.valuation (D v) := by
    rw [map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff b).mpr hb)
  have hη : O.valuation η ≤ max (O.valuation (D u)) (O.valuation (D v)) := by
    rw [h]
    exact (Valuation.map_add _ _ _).trans (max_le_max hA hB)
  rcases le_total (O.valuation (D u)) (O.valuation (D v)) with huv | huv
  · exact ⟨v, hv', hη.trans ((max_eq_right huv).le.trans (key v frame_derivative_formula))⟩
  · exact ⟨u, hu', hη.trans ((max_eq_left huv).le.trans (key u hu))⟩

lemma log_deriv_pairing (res : derivation_integral_point_decomposition) {g : ℕ} {G : ℤ[X]} {R : ℕ} (total_coeff_degree : G.natDegree ≤ 2 * g + 2)
    (hK : kernel_vanishing_condition (R : ℤ) G) (hK' : kernel_vanishing_condition (R : ℤ) (reflect (2 * g + 2) G)) (p : ℤ[X])
    (hp : p.natDegree + 1 ≤ g) (L : Type) [Field L] (D : Derivation ℤ L L)
    (O : ValuationSubring L) (x y : L) (hy : y ≠ 0) (hxy : y ^ 2 = aeval x G) :
    has_bounded_lift O D x y ((R : L) * aeval x p / y * D x) := by
  obtain ⟨a, ha, b, hb, u, hu, v, frame_derivative_formula, hu', hv', h⟩ := res ℤ L L D O g G p R x y
    (fun c => by simp) total_coeff_degree hp hK hK' hy hxy
  refine derivation_linear_combination_membership D O x y _ a b u v ha hb hu frame_derivative_formula hu' hv' ?_
  simpa [smul_eq_mul] using h

end main_result_73

theorem main_result_73 : conjunction_of_hypotheses_chain_d := by
  intro rev max_distance res fin power_series_ideal_generation_graded_ideal_power_series_valuatio low e r G N α β B hN hG hF
  have h_val_integrality : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN
  have total_coeff_degree : G.natDegree ≤ 2 * (e + 1) + 2 := by
    have := (hG ℚ h_val_integrality).2.2.1
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _)] at this
    omega
  obtain ⟨e1, h1⟩ := max_distance ℤ G N (fun κ _ ρ h => main_result_73.prime_ideal_avoidance hG κ ρ h)
  obtain ⟨e2, h2⟩ := max_distance ℤ (reflect (2 * (e + 1) + 2) G) N
    (fun κ _ ρ h => main_result_73.separable_reflect_mod_p rev hG κ ρ h)
  set E := 2 * (e1 + e2) with hE
  set R : ℕ := (N ^ E).natAbs with r_def
  have eval_eq_one : ((R : ℕ) : ℤ) = N ^ E :=
    Int.natAbs_of_nonneg (Even.pow_nonneg ⟨e1 + e2, by omega⟩ N)
  have r_nonneg : R ≠ 0 := by rw [r_def]; exact Int.natAbs_ne_zero.mpr (pow_ne_zero _ hN)
  have hK : kernel_vanishing_condition (R : ℤ) G := by
    rw [eval_eq_one, ← pow_mul_pow_sub N (show e1 ≤ E by omega)]
    exact main_result_73.divisibility_mul_right h1 _
  have hK' : kernel_vanishing_condition (R : ℤ) (reflect (2 * (e + 1) + 2) G) := by
    rw [eval_eq_one, ← pow_mul_pow_sub N (show e2 ≤ E by omega)]
    exact main_result_73.divisibility_mul_right h2 _
  have galois_equivariance := hG ℂ (Int.cast_ne_zero.mpr hN)
  obtain ⟨c, ⟨hc1, norm_inv_two_complex_le_one⟩, hc0⟩ := (((fin (e + 1) _ 1 galois_equivariance (by simp)).and
    (fin (e + 1) _ (X ^ e) galois_equivariance (by simp))).and (Filter.eventually_ge_atTop 1)).exists
  set n : ℤ := N * (small (e + 1) : ℤ) with n_def
  have hn : n ≠ 0 := mul_ne_zero hN (by simp [small, Nat.factorial_ne_zero])
  refine ⟨r * Real.log R + r * Real.log c + |α| * (r * Real.log |(n : ℝ)|) + B, ?_⟩
  intro F _ _ a b hr hb hab
  classical
  let residue_field_eval : InfinitePlace F → F[X] := fun v =>
    if 1 ≤ v a then C (c : F)⁻¹ * X ^ e else C (c : F)⁻¹
  have hcF : (c : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcR : ((c : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hp : ∀ v, (residue_field_eval v).natDegree ≤ e ∧ (residue_field_eval v).eval a ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v →
      4 * top_val ((residue_field_eval v).map σ) (G.map (Int.castRingHom ℂ)) ≤ 1 := by
    intro v
    by_cases frame_derivative_formula : 1 ≤ v a
    · have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at frame_derivative_formula; linarith
      simp only [residue_field_eval, frame_derivative_formula, ↓reduceIte]
      refine ⟨natDegree_C_mul_X_pow_le _ _, by simp [hcF, ha0], fun σ _ => ?_⟩
      simpa [Polynomial.map_mul, map_inv₀] using norm_inv_two_complex_le_one
    · simp only [residue_field_eval, frame_derivative_formula, ↓reduceIte]
      refine ⟨by simp, by simp [hcF], fun σ _ => ?_⟩
      simpa [map_inv₀] using hc1
  obtain ⟨A, hA, cone_satisfaction, hle⟩ := low F e R G N a b residue_field_eval hN r_nonneg hG hb hab hp
    (fun L _ _ D O x y hy hxy =>
      ⟨by simpa using main_result_73.log_deriv_pairing res total_coeff_degree hK hK' (X ^ e) (by simp) L D O x y hy hxy,
        fun _ => by
          simpa using main_result_73.log_deriv_pairing res total_coeff_degree hK hK' 1 (by simp) L D O x y hy hxy⟩)
  obtain ⟨S, hS, hS0, hS1⟩ := power_series_ideal_generation_graded_ideal_power_series_valuatio F n hn
  have h_height_bound_23 : ∀ w ∉ S, height_bounds_product_formula (e + 1) A w.1 := by
    intro w hw
    have := main_result_73.product_le_one_eq_one_integrality_adjoin_valuation w N (small (e + 1)) (hS w hw)
    exact cone_satisfaction w this.1 (by exact_mod_cast this.2)
  have log_bound_2 := hle _ (hF F F hr A S hA h_height_bound_23 1 one_pos)
  have log_height_bound : ∀ v : InfinitePlace F,
      Real.log (v ((residue_field_eval v).eval a)) - e * log⁺ (v a) = -Real.log c := by
    intro v
    by_cases frame_derivative_formula : 1 ≤ v a
    · have hva : v a ≠ 0 := by positivity
      simp only [residue_field_eval, frame_derivative_formula, ↓reduceIte, eval_mul, eval_C, eval_pow, eval_X, map_mul, map_inv₀, map_pow,
        InfinitePlace.map_natCast]
      rw [Real.log_mul hcR (pow_ne_zero _ hva), Real.log_inv, Real.log_pow,
        Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact frame_derivative_formula)]
      ring
    · simp only [residue_field_eval, frame_derivative_formula, ↓reduceIte, eval_C, map_inv₀, InfinitePlace.map_natCast, Real.log_inv]
      rw [(Real.posLog_eq_zero_iff _).mpr
        (by rw [abs_of_nonneg (apply_nonneg v a)]; linarith [not_le.mp frame_derivative_formula])]
      ring
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((residue_field_eval v).eval a)) -
      e * log⁺ (v a)) = -(finrank ℚ F * Real.log c) := by
    calc _ = ∑ v : InfinitePlace F, (v.mult : ℝ) * (-Real.log c) :=
          Finset.sum_congr rfl fun v _ => by rw [log_height_bound v]
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]; ring
  rw [hsum, Module.finrank_self] at log_bound_2
  have hd : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have l_eq_x : 0 ≤ Real.log R := Real.log_natCast_nonneg _
  have hlc : 0 ≤ Real.log c := Real.log_natCast_nonneg _
  have hln : 0 ≤ Real.log |(n : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs hn)
  have mem_lp_composition : α * sum_log_abs_norm_places (S : Set (FinitePlace F)) ≤ |α| * (r * Real.log |(n : ℝ)|) :=
    calc α * sum_log_abs_norm_places (S : Set (FinitePlace F))
        ≤ |α| * sum_log_abs_norm_places (S : Set (FinitePlace F)) :=
          mul_le_mul_of_nonneg_right (le_abs_self α) hS0
      _ ≤ |α| * (finrank ℚ F * Real.log |(n : ℝ)|) :=
          mul_le_mul_of_nonneg_left hS1 (abs_nonneg α)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hln) (abs_nonneg α)
  have h1 : (finrank ℚ F : ℝ) * Real.log R ≤ r * Real.log R := mul_le_mul_of_nonneg_right hd l_eq_x
  have h2 : (finrank ℚ F : ℝ) * Real.log c ≤ r * Real.log c := mul_le_mul_of_nonneg_right hd hlc
  push_cast at log_bound_2
  linarith

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
