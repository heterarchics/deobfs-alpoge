import Proofs.flat_one_index_poly
import Proofs.valuation_norm_decomposition
import Proofs.height_log_norm_identity

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat.One
open NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain
open bounded_height_framework.Flat.paired_orthogonality.flat_height_summation (height_one_nonneg valuation_ultrametric_inequality valuation_neg_symmetry log_abs_norm_sum_formula log_norm_sum_formula_flat_valuation_identities log_norm_infinite_place_decomposition
  place_bounded_by_house infinite_place_add_triangle_ineq infinite_place_sub_triangle_ineq)

namespace flat_height_summation
variable {F : Type} [Field F] [NumberField F]

def argmax_three_nat (o : Fin 3 → ℕ) : Fin 3 :=
  if o 1 ≤ o 0 then (if o 2 ≤ o 0 then 0 else 2) else (if o 2 ≤ o 1 then 1 else 2)

def argmax_three_real (V : Fin 3 → ℝ) : Fin 3 :=
  if V 0 ≤ V 1 then (if V 0 ≤ V 2 then 0 else 2) else (if V 1 ≤ V 2 then 1 else 2)

theorem argmax_three_nat_correct (o : Fin 3 → ℕ) : o (argmax_three_nat o) = max (o 0) (max (o 1) (o 2)) := by
  unfold argmax_three_nat
  split_ifs <;> omega

theorem zero_eq_second {R : Type} [CommRing R] (a b : R) : line_chart 0 a b = b := by simp [line_chart, punctured_nhdb_image_power]

theorem one_eq_sub {R : Type} [CommRing R] (a b : R) : line_chart 1 a b = b - a := by simp [line_chart, punctured_nhdb_image_power]

theorem two_eq_add {R : Type} [CommRing R] (a b : R) : line_chart 2 a b = b + a := by simp [line_chart, punctured_nhdb_image_power]

theorem height_one_valuation_mul (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    to_fin_conversion v (x * y) = to_fin_conversion v x + to_fin_conversion v y := by
  unfold to_fin_conversion
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  rw [Ideal.span_singleton_mul_span_singleton]
  exact FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top)
    (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy)

theorem two_coe_eq_two : ((2 : 𝓞 F) : F) = 2 := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_ofNat]

theorem infinite_place_two_eq_two (w : InfinitePlace F) : w (2 : F) = 2 := by
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
  norm_num

theorem log_inequality_bound_flat_one_argmax_and_valuation_helpers {P A B θ : ℝ} (hP : 0 < P) (hA : 0 < A) (hB : 0 < B) (h1 : P ≤ 2 * Real.exp θ)
    (h2 : P * P ≤ 8 * (A * B)) : 3 * Real.log P ≤ Real.log A + Real.log B + θ + 4 := by
  have e1 : Real.log (2 * Real.exp θ) = Real.log 2 + θ := by
    rw [Real.log_mul two_ne_zero (Real.exp_pos θ).ne', Real.log_exp]
  have e2 : Real.log (8 * (A * B)) = 3 * Real.log 2 + (Real.log A + Real.log B) := by
    rw [Real.log_mul (by norm_num) (mul_pos hA hB).ne', Real.log_mul hA.ne' hB.ne',
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have eval_one_neg_three_sum_twelve : Real.log (P * P) = 2 * Real.log P := by rw [Real.log_mul hP.ne' hP.ne']; ring
  have l1 := Real.log_le_log hP h1
  have q_times_H1_times_exp_le_H1_pi := Real.log_le_log (mul_pos hP hP) h2
  have h := Real.log_two_lt_d9
  rw [e1] at l1
  rw [e2, eval_one_neg_three_sum_twelve] at q_times_H1_times_exp_le_H1_pi
  linarith

theorem p_squared_le_eight_ab {P A B : ℝ} (hP : 0 ≤ P) (hA : P ≤ 3 * A) (hB : P ≤ 2 * B) : P * P ≤ 8 * (A * B) := by
  have h_poly_coeff_nonneg : 0 ≤ A := by linarith
  have hB0 : 0 ≤ B := by linarith
  have h := mul_le_mul hA hB hP (by linarith)
  have e : 3 * A * (2 * B) = 6 * (A * B) := by ring
  nlinarith [mul_nonneg h_poly_coeff_nonneg hB0]

theorem log_sum_bounds_three_variables (V : Fin 3 → ℝ) (θ : ℝ) (hV : ∀ i, 0 < V i) (h0 : 2 * V 0 ≤ V 1 + V 2)
    (h1 : V 1 ≤ 2 * V 0 + V 2) (h2 : V 2 ≤ 2 * V 0 + V 1) (hθ : ∀ i, V i ≤ Real.exp θ) :
    3 * Real.log (max (V 1) (2 * V 0)) ≤
      Real.log (V 0) + Real.log (V 1) + Real.log (V 2) + (θ - Real.log (V (argmax_three_real V))) + 4 ∧
    Real.log (V 0) + Real.log (V 1) + Real.log (V 2) + (θ - Real.log (V (argmax_three_real V))) ≤ 3 * θ := by
  have hl : ∀ i, Real.log (V i) ≤ θ := fun i => (Real.log_le_iff_le_exp (hV i)).2 (hθ i)
  have hP : 0 < max (V 1) (2 * V 0) := lt_max_of_lt_left (hV 1)
  have e0 := hθ 0
  have e1 := hθ 1
  have hE := Real.exp_pos θ
  have hPe : max (V 1) (2 * V 0) ≤ 2 * Real.exp θ := max_le (by linarith) (by linarith)
  have relative_measure_of_cell_submodule := hl 0
  have l1 := hl 1
  have q_times_H1_times_exp_le_H1_pi := hl 2
  have p0 := hV 0
  have p1 := hV 1
  have p2 := hV 2
  unfold argmax_three_real
  split_ifs with c1 c2 matrix_divisibility_implies_subspace_preservation <;> (try push_neg at *) <;>
    first
    | (have k := log_inequality_bound_flat_one_argmax_and_valuation_helpers hP p2 p1 hPe (p_squared_le_eight_ab hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)
    | (have k := log_inequality_bound_flat_one_argmax_and_valuation_helpers hP p0 p1 hPe (p_squared_le_eight_ab hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)
    | (have k := log_inequality_bound_flat_one_argmax_and_valuation_helpers hP p2 p0 hPe (p_squared_le_eight_ab hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)

end flat_height_summation

open flat_height_summation in
theorem flat_height_summation_holds : flat_height_summation := by
  classical
  intro F _ _ x Δ θ a b hB
  obtain ⟨hx2, hl⟩ := hB.eq
  have hb : b ≠ 0 := by simpa [zero_eq_second] using hl 0
  have hp : b - a ≠ 0 := by simpa [one_eq_sub] using hl 1
  have hc : b + a ≠ 0 := by simpa [two_eq_add] using hl 2
  have h2 : (2 : 𝓞 F) ≠ 0 := two_ne_zero
  have hq : (2 * b : 𝓞 F) ≠ 0 := mul_ne_zero h2 hb
  have lie_basis_def : ((2 * b : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hq
  have hx : x = ((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) := by
    rw [eq_div_iff lie_basis_def, ← hx2]
    push_cast [two_coe_eq_two]
    ring
  subst hx
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hmn : ∀ w : InfinitePlace F, (0 : ℝ) ≤ w.mult := fun w => Nat.cast_nonneg _
  have hz : 2 * b * (b - a) * (b + a) ≠ 0 := mul_ne_zero (mul_ne_zero hq hp) hc
  have hI : Ideal.span {2 * b * (b - a) * (b + a)} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨T, all_transform_zero_implies_in_T⟩ : ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      ∀ v, v ∈ T ↔ 2 * b * (b - a) * (b + a) ∈ v.asIdeal :=
    ⟨(Ideal.finite_factors hI).toFinset, fun v => by
      rw [Set.Finite.mem_toFinset]; exact Ideal.dvd_span_singleton⟩
  have two_in_t : ∀ v : HeightOneSpectrum (𝓞 F), (2 : 𝓞 F) ∈ v.asIdeal → v ∈ T := fun v h =>
    (all_transform_zero_implies_in_T v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h)))
  have ideal_mem_t : ∀ v : HeightOneSpectrum (𝓞 F), 2 * b ∈ v.asIdeal → v ∈ T := fun v h =>
    (all_transform_zero_implies_in_T v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  have spectrum_member : ∀ v : HeightOneSpectrum (𝓞 F), b ∈ v.asIdeal → v ∈ T := fun v h =>
    ideal_mem_t v (Ideal.mul_mem_left _ _ h)
  have ideal_membership : ∀ v : HeightOneSpectrum (𝓞 F), b - a ∈ v.asIdeal → v ∈ T := fun v h =>
    (all_transform_zero_implies_in_T v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
  have h_mem_t : ∀ v : HeightOneSpectrum (𝓞 F), b + a ∈ v.asIdeal → v ∈ T := fun v h =>
    (all_transform_zero_implies_in_T v).2 (Ideal.mul_mem_left _ _ h)
  have core_existence_statement : ∀ z : 𝓞 F, z ≠ 0 → (∀ v : HeightOneSpectrum (𝓞 F), z ∈ v.asIdeal → v ∈ T) →
      ∑ v ∈ T, (to_fin_conversion v z : ℝ) * top_val v = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) :=
    fun z hz hypothesis_z => (log_norm_sum_formula_flat_valuation_identities hz T hypothesis_z).trans (log_norm_infinite_place_decomposition hz)
  have h_rat_func := core_existence_statement b hb spectrum_member
  have h_rational_function := core_existence_statement (b - a) hp ideal_membership
  have rational_alg := core_existence_statement (b + a) hc h_mem_t
  have h_sum_eq_19 : ∑ v ∈ T, (to_fin_conversion v (2 : 𝓞 F) : ℝ) * top_val v = d * Real.log 2 := by
    rw [core_existence_statement 2 h2 two_in_t, ← hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [two_coe_eq_two, infinite_place_two_eq_two]
  have hwq : ∀ w : InfinitePlace F, w ((2 * b : 𝓞 F) : F) = 2 * w ((b : 𝓞 F) : F) := fun w => by
    rw [show ((2 * b : 𝓞 F) : F) = 2 * ((b : 𝓞 F) : F) by push_cast [two_coe_eq_two]; ring, map_mul, infinite_place_two_eq_two]
  have hpos : ∀ (w : InfinitePlace F) (z : 𝓞 F), z ≠ 0 → 0 < w (z : F) := fun w z hz =>
    w.pos_iff.mpr (by exact_mod_cast hz)
  have HH : d * diophantine_approximation_height_bounds.ht (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) +
      Real.log (Ideal.absNorm (Ideal.span {b - a, 2 * b})) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w ((b - a : 𝓞 F) : F)) (2 * w ((b : 𝓞 F) : F))) := by
    have h_log_norm_identity := bounded_height_framework.F.height_log_norm_identity_main F (b - a) (2 * b) hq
    unfold bounded_height_framework.F.cone_height at h_log_norm_identity
    rw [log_norm_infinite_place_decomposition hq] at h_log_norm_identity
    rw [h_log_norm_identity, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e : max 1 (w (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F))) =
        max (w ((b - a : 𝓞 F) : F)) (w ((2 * b : 𝓞 F) : F)) / w ((2 * b : 𝓞 F) : F) := by
      rw [map_div₀, ← max_div_div_right (hpos w _ hq).le, div_self (hpos w _ hq).ne', max_comm]
    rw [← mul_add, e, Real.log_div (lt_max_of_lt_right (hpos w _ hq)).ne' (hpos w _ hq).ne', hwq]
    ring
  have h_deformation : Ideal.span {b - a, 2 * b} ≠ ⊥ := by
    intro h
    have hm : 2 * b ∈ Ideal.span {b - a, 2 * b} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hm
    exact hq hm
  have matrix_step_filtration_foundations := log_abs_norm_sum_formula h_deformation T
    (fun v frame_derivative_formula => ideal_mem_t v ((Ideal.dvd_iff_le.mp frame_derivative_formula) (Ideal.subset_span (by simp))))
  have h_nonzero_conductor : ∀ v : HeightOneSpectrum (𝓞 F),
      multiplicity v.asIdeal (Ideal.span {b - a, 2 * b}) = min (to_fin_conversion v (b - a)) (to_fin_conversion v (2 * b)) := by
    intro v
    have h1 : Ideal.span {b - a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    have h3 : Ideal.span {2 * b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    rw [Ideal.span_insert, HeightOneSpectrum.multiplicity_sup v h1 h3]
    rfl
  simp only [h_nonzero_conductor] at matrix_step_filtration_foundations
  have hvx : ∀ v : HeightOneSpectrum (𝓞 F),
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) = v.intValuation (b - a) / v.intValuation (2 * b) ∧
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) =
        v.intValuation (b + a) / v.intValuation (2 * b) := by
    intro v
    have e : ((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1 = ((-(b + a) : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) := by
      rw [div_sub_one lie_basis_def]
      congr 1
      push_cast [two_coe_eq_two]
      ring
    rw [e, map_div₀, map_div₀]
    refine ⟨?_, ?_⟩ <;>
      simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, Valuation.map_neg]
  have h_meet_step : ∀ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) ≠ 1) → v ∈ T := by
    intro v frame_derivative_formula
    by_contra h_intro_100
    have h := mt (all_transform_zero_implies_in_T v).2 h_intro_100
    have h3 : b + a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
    have h1 : b - a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
    have h0 : 2 * b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
    rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h0 h1 h3
    obtain ⟨e1, e2⟩ := hvx v
    rw [e1, e2, h0, h1, h3, div_one] at frame_derivative_formula
    simp at frame_derivative_formula
  have hunit : ∀ v : HeightOneSpectrum (𝓞 F),
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) = 1 →
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) = 1 →
      to_fin_conversion v (b - a) = to_fin_conversion v (2 * b) ∧ to_fin_conversion v (b + a) = to_fin_conversion v (2 * b) := by
    intro v h1 h3
    obtain ⟨e1, e2⟩ := hvx v
    have hqv : v.intValuation (2 * b) ≠ 0 := v.intValuation_ne_zero _ hq
    rw [e1, div_eq_one_iff_eq hqv, v.intValuation_eq_exp_neg_multiplicity hp,
      v.intValuation_eq_exp_neg_multiplicity hq, WithZero.exp_inj] at h1
    rw [e2, div_eq_one_iff_eq hqv, v.intValuation_eq_exp_neg_multiplicity hc,
      v.intValuation_eq_exp_neg_multiplicity hq, WithZero.exp_inj] at h3
    unfold to_fin_conversion
    omega
  have add_order_eq_n : ∀ v : HeightOneSpectrum (𝓞 F),
      to_fin_conversion v (line_chart (argmax_three_nat fun i => to_fin_conversion v (line_chart i a b)) a b) = max (to_fin_conversion v b) (max (to_fin_conversion v (b - a)) (to_fin_conversion v (b + a))) ∧
      to_fin_conversion v (2 * b) = to_fin_conversion v 2 + to_fin_conversion v b ∧
      min (to_fin_conversion v (b - a)) (to_fin_conversion v (b + a)) ≤ to_fin_conversion v (2 * b) ∧
      min (to_fin_conversion v (2 * b)) (to_fin_conversion v (b - a)) ≤ to_fin_conversion v (b + a) ∧
      min (to_fin_conversion v (2 * b)) (to_fin_conversion v (b + a)) ≤ to_fin_conversion v (b - a) := by
    intro v
    refine ⟨?_, height_one_valuation_mul v h2 hb, ?_, ?_, ?_⟩
    · have h := argmax_three_nat_correct (fun i => to_fin_conversion v (line_chart i a b))
      simp only [zero_eq_second, one_eq_sub, two_eq_add] at h
      exact h
    · have h := valuation_ultrametric_inequality v hp hc (by rw [show b - a + (b + a) = 2 * b by ring]; exact hq)
      rwa [show b - a + (b + a) = 2 * b by ring] at h
    · have h := valuation_ultrametric_inequality v hq (neg_ne_zero.mpr hp) (by rw [show 2 * b + -(b - a) = b + a by ring]; exact hc)
      rwa [valuation_neg_symmetry, show 2 * b + -(b - a) = b + a by ring] at h
    · have h := valuation_ultrametric_inequality v hq (neg_ne_zero.mpr hc) (by rw [show 2 * b + -(b + a) = b - a by ring]; exact hp)
      rwa [valuation_neg_symmetry, show 2 * b + -(b + a) = b - a by ring] at h
  set S := T.filter (fun v => v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
    v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) ≠ 1) with h_s_def_3
  refine ⟨S, fun v => argmax_three_nat fun i => to_fin_conversion v (line_chart i a b),
    fun w => argmax_three_real fun i => w ((line_chart i a b : 𝓞 F) : F), ?_⟩
  dsimp only
  have hprime : ∀ v ∈ T,
      (to_fin_conversion v b : ℝ) * top_val v + (to_fin_conversion v (b - a) : ℝ) * top_val v + (to_fin_conversion v (b + a) : ℝ) * top_val v ≤
        (if v ∈ S then (to_fin_conversion v (line_chart (argmax_three_nat fun i => to_fin_conversion v (line_chart i a b)) a b) : ℝ) * top_val v else 0) +
        3 * (((min (to_fin_conversion v (b - a)) (to_fin_conversion v (2 * b)) : ℕ) : ℝ) * top_val v) + (to_fin_conversion v (2 : 𝓞 F) : ℝ) * top_val v ∧
      (if v ∈ S then (to_fin_conversion v (line_chart (argmax_three_nat fun i => to_fin_conversion v (line_chart i a b)) a b) : ℝ) * top_val v else 0) ≤
        (to_fin_conversion v b : ℝ) * top_val v + (to_fin_conversion v (b - a) : ℝ) * top_val v + (to_fin_conversion v (b + a) : ℝ) * top_val v := by
    intro v frame_derivative_formula
    obtain ⟨hM, hu, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := add_order_eq_n v
    have hm := height_one_nonneg v
    by_cases h_mem_set_6 : v ∈ S
    · rw [if_pos h_mem_set_6]
      have n1 : to_fin_conversion v b + to_fin_conversion v (b - a) + to_fin_conversion v (b + a) ≤
          to_fin_conversion v (line_chart (argmax_three_nat fun i => to_fin_conversion v (line_chart i a b)) a b) +
            3 * min (to_fin_conversion v (b - a)) (to_fin_conversion v (2 * b)) + to_fin_conversion v (2 : 𝓞 F) := by
        rw [hM]; omega
      have shift_two_2 : to_fin_conversion v (line_chart (argmax_three_nat fun i => to_fin_conversion v (line_chart i a b)) a b) ≤
          to_fin_conversion v b + to_fin_conversion v (b - a) + to_fin_conversion v (b + a) := by
        rw [hM]; omega
      have r1 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n1) hm
      have r2 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 shift_two_2) hm
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at r1 r2
      constructor <;> linarith
    · rw [if_neg h_mem_set_6]
      rw [h_s_def_3, Finset.mem_filter, not_and, not_or, not_not, not_not] at h_mem_set_6
      obtain ⟨e1, e2⟩ := h_mem_set_6 frame_derivative_formula
      obtain ⟨f1, f2⟩ := hunit v e1 e2
      have n1 : to_fin_conversion v b + to_fin_conversion v (b - a) + to_fin_conversion v (b + a) ≤
          3 * min (to_fin_conversion v (b - a)) (to_fin_conversion v (2 * b)) + to_fin_conversion v (2 : 𝓞 F) := by
        omega
      have r1 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n1) hm
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at r1
      have q_bracket_bound : (0 : ℝ) ≤ (to_fin_conversion v b : ℝ) * top_val v := mul_nonneg (Nat.cast_nonneg _) hm
      have pm_identity : (0 : ℝ) ≤ (to_fin_conversion v (b - a) : ℝ) * top_val v := mul_nonneg (Nat.cast_nonneg _) hm
      have ev_negation_identity : (0 : ℝ) ≤ (to_fin_conversion v (b + a) : ℝ) * top_val v := mul_nonneg (Nat.cast_nonneg _) hm
      constructor <;> linarith
  have h_finite_support_7 : ∑ v ∈ T, (if v ∈ S then (to_fin_conversion v (line_chart (argmax_three_nat fun i => to_fin_conversion v (line_chart i a b)) a b) : ℝ) * top_val v
      else 0) = ∑ v ∈ S, (to_fin_conversion v (line_chart (argmax_three_nat fun i => to_fin_conversion v (line_chart i a b)) a b) : ℝ) * top_val v := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp (h_s_def_3 ▸ h)).1, h⟩⟩
  have K1 := Finset.sum_le_sum fun v frame_derivative_formula => (hprime v frame_derivative_formula).1
  have K2 := Finset.sum_le_sum fun v frame_derivative_formula => (hprime v frame_derivative_formula).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at K1 K2
  rw [h_finite_support_7] at K1 K2
  have pos_log_bound : ∀ w : InfinitePlace F,
      3 * ((w.mult : ℝ) * Real.log (max (w ((b - a : 𝓞 F) : F)) (2 * w ((b : 𝓞 F) : F)))) ≤
        (w.mult : ℝ) * Real.log (w ((b : 𝓞 F) : F)) + (w.mult : ℝ) * Real.log (w ((b - a : 𝓞 F) : F)) +
        (w.mult : ℝ) * Real.log (w ((b + a : 𝓞 F) : F)) +
        (w.mult : ℝ) * (θ - Real.log (w ((line_chart (argmax_three_real fun i => w ((line_chart i a b : 𝓞 F) : F)) a b : 𝓞 F) : F))) +
        4 * (w.mult : ℝ) ∧
      (w.mult : ℝ) * Real.log (w ((b : 𝓞 F) : F)) + (w.mult : ℝ) * Real.log (w ((b - a : 𝓞 F) : F)) +
        (w.mult : ℝ) * Real.log (w ((b + a : 𝓞 F) : F)) +
        (w.mult : ℝ) * (θ - Real.log (w ((line_chart (argmax_three_real fun i => w ((line_chart i a b : 𝓞 F) : F)) a b : 𝓞 F) : F))) ≤
        3 * θ * (w.mult : ℝ) := by
    intro w
    have t0 : w ((2 * b : 𝓞 F) : F) ≤ w ((b - a : 𝓞 F) : F) + w ((b + a : 𝓞 F) : F) := by
      rw [show ((2 * b : 𝓞 F) : F) = ((b - a : 𝓞 F) : F) + ((b + a : 𝓞 F) : F) by push_cast [two_coe_eq_two]; ring]
      exact infinite_place_add_triangle_ineq w _ _
    have t1 : w ((b - a : 𝓞 F) : F) ≤ w ((2 * b : 𝓞 F) : F) + w ((b + a : 𝓞 F) : F) := by
      rw [show ((b - a : 𝓞 F) : F) = ((2 * b : 𝓞 F) : F) - ((b + a : 𝓞 F) : F) by push_cast [two_coe_eq_two]; ring]
      exact infinite_place_sub_triangle_ineq w _ _
    have t2 : w ((b + a : 𝓞 F) : F) ≤ w ((2 * b : 𝓞 F) : F) + w ((b - a : 𝓞 F) : F) := by
      rw [show ((b + a : 𝓞 F) : F) = ((2 * b : 𝓞 F) : F) - ((b - a : 𝓞 F) : F) by push_cast [two_coe_eq_two]; ring]
      exact infinite_place_sub_triangle_ineq w _ _
    rw [hwq] at t0 t1 t2
    have hV : ∀ i, 0 < (fun i => w ((line_chart i a b : 𝓞 F) : F)) i := fun i => hpos w _ (hl i)
    have hθ : ∀ i, (fun i => w ((line_chart i a b : 𝓞 F) : F)) i ≤ Real.exp θ := fun i =>
      ((place_bounded_by_house w _).trans (le_max_right 1 _)).trans
        ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).1 (hB.le.2 i))
    have s0 : 2 * (fun i => w ((line_chart i a b : 𝓞 F) : F)) 0 ≤
        (fun i => w ((line_chart i a b : 𝓞 F) : F)) 1 + (fun i => w ((line_chart i a b : 𝓞 F) : F)) 2 := by
      simp only [zero_eq_second, one_eq_sub, two_eq_add]; exact t0
    have s1 : (fun i => w ((line_chart i a b : 𝓞 F) : F)) 1 ≤
        2 * (fun i => w ((line_chart i a b : 𝓞 F) : F)) 0 + (fun i => w ((line_chart i a b : 𝓞 F) : F)) 2 := by
      simp only [zero_eq_second, one_eq_sub, two_eq_add]; exact t1
    have s2 : (fun i => w ((line_chart i a b : 𝓞 F) : F)) 2 ≤
        2 * (fun i => w ((line_chart i a b : 𝓞 F) : F)) 0 + (fun i => w ((line_chart i a b : 𝓞 F) : F)) 1 := by
      simp only [zero_eq_second, one_eq_sub, two_eq_add]; exact t2
    obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := log_sum_bounds_three_variables (fun i => w ((line_chart i a b : 𝓞 F) : F)) θ hV s0 s1 s2 hθ
    simp only [zero_eq_second, one_eq_sub, two_eq_add] at ceiling_quotient_formula degree_formula_local_embedding_approximation
    have m1 := mul_le_mul_of_nonneg_left ceiling_quotient_formula (hmn w)
    have double_poly_map := mul_le_mul_of_nonneg_left degree_formula_local_embedding_approximation (hmn w)
    constructor <;> linarith
  have L1 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => (pos_log_bound w).1
  have L2 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => (pos_log_bound w).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at L1 L2
  rw [hsum] at L1 L2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Real.log_two_lt_d9
    have finrank_pos_3 : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
    have h' : d * Real.log 2 ≤ d * 1 := mul_le_mul_of_nonneg_left (by linarith) finrank_pos_3.le
    linarith
  · linarith
  · have hfin : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) - 1) ≠ 1}.Finite :=
      T.finite_toSet.subset fun v frame_derivative_formula => h_meet_step v frame_derivative_formula
    have h_normalized_height : d * diophantine_approximation_height_bounds.normalized_varying_places_height (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) =
        ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
          v.valuation F ((((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
      have moller_character_formula : d ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
      unfold diophantine_approximation_height_bounds.normalized_varying_places_height
      rw [← hd, mul_comm, div_mul_cancel₀ _ moller_character_formula]
      rfl
    rw [h_normalized_height, finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun v frame_derivative_formula => ?_) (fun v _ _ => height_one_nonneg v)
    rw [Set.Finite.mem_toFinset]
    exact (Finset.mem_filter.mp (h_s_def_3 ▸ frame_derivative_formula)).2
  · have hΔ : Δ ≠ 0 := hB.mem.2.2.1
    have h_span_ne_bot_2 : Ideal.span {Δ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨U, memU⟩ : ∃ U : Finset (HeightOneSpectrum (𝓞 F)), ∀ v, v ∈ U ↔ Δ ∈ v.asIdeal :=
      ⟨(Ideal.finite_factors h_span_ne_bot_2).toFinset, fun v => by
        rw [Set.Finite.mem_toFinset]; exact Ideal.dvd_span_singleton⟩
    calc ∑ v ∈ S, (to_fin_conversion v Δ : ℝ) * top_val v ≤ ∑ v ∈ S ∪ U, (to_fin_conversion v Δ : ℝ) * top_val v :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun v _ _ => mul_nonneg (Nat.cast_nonneg _) (height_one_nonneg v))
      _ = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (Δ : F)) :=
          (log_norm_sum_formula_flat_valuation_identities hΔ _ (fun v h => Finset.mem_union_right _ ((memU v).2 h))).trans (log_norm_infinite_place_decomposition hΔ)
      _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * log_house Δ :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (Real.log_le_log (hpos w Δ hΔ) ((place_bounded_by_house w _).trans (le_max_right 1 _))) (hmn w)
      _ = d * log_house Δ := by rw [← Finset.sum_mul, hsum]

end bounded_height_framework.Flat.One
