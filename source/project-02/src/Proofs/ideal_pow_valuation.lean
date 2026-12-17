import Proofs.flat_one_index_poly
import Proofs.house_height_bounds_2
import Proofs.algebraic_norm_height
import Proofs.minkowski_discriminant_bound

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat.One
open NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain

namespace valuation_height_bounds_6

variable {F : Type} [Field F] [NumberField F]

theorem mem_ideal_pow_iff_le_val (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) (k : ℕ) :
    z ∈ v.asIdeal ^ k ↔ k ≤ to_fin_conversion v z := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.dvd_span_singleton, to_fin_conversion]
  exact (FiniteMultiplicity.of_prime_left (HeightOneSpectrum.prime v) hs).pow_dvd_iff_le_multiplicity

theorem height_one_valuation_mul (v : HeightOneSpectrum (𝓞 F)) {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0) :
    to_fin_conversion v (x * z) = to_fin_conversion v x + to_fin_conversion v z := by
  have hxz : x * z ≠ 0 := mul_ne_zero hx hz
  apply le_antisymm
  · by_contra h
    push_neg at h
    have h1 : x * z ∈ v.asIdeal ^ (to_fin_conversion v x + to_fin_conversion v z + 1) := (mem_ideal_pow_iff_le_val v hxz _).2 h
    have hx1 : x ∉ v.asIdeal ^ (to_fin_conversion v x + 1) := fun hm => by
      have := (mem_ideal_pow_iff_le_val v hx _).1 hm; omega
    have coordinate_satisfies_H : z ∉ v.asIdeal ^ (to_fin_conversion v z + 1) := fun hm => by
      have := (mem_ideal_pow_iff_le_val v hz _).1 hm; omega
    have hp := HeightOneSpectrum.prime v
    rw [← Ideal.dvd_span_singleton, ← Ideal.span_singleton_mul_span_singleton] at h1
    have hxs : ¬ v.asIdeal ^ (to_fin_conversion v x + 1) ∣ Ideal.span {x} := fun hd => hx1 (Ideal.dvd_span_singleton.1 hd)
    have hzs : ¬ v.asIdeal ^ (to_fin_conversion v z + 1) ∣ Ideal.span {z} := fun hd => coordinate_satisfies_H (Ideal.dvd_span_singleton.1 hd)
    have hxd : v.asIdeal ^ to_fin_conversion v x ∣ Ideal.span {x} := Ideal.dvd_span_singleton.2 ((mem_ideal_pow_iff_le_val v hx _).2 le_rfl)
    have h_extra_76 : v.asIdeal ^ to_fin_conversion v z ∣ Ideal.span {z} := Ideal.dvd_span_singleton.2 ((mem_ideal_pow_iff_le_val v hz _).2 le_rfl)
    obtain ⟨A, hA⟩ := hxd
    obtain ⟨B, hB⟩ := h_extra_76
    rw [hA, hB, show to_fin_conversion v x + to_fin_conversion v z + 1 = to_fin_conversion v x + to_fin_conversion v z + 1 from rfl] at h1
    have hA' : ¬ v.asIdeal ∣ A := fun hd => hxs (by rw [hA, pow_succ]; exact mul_dvd_mul_left _ hd)
    have hB' : ¬ v.asIdeal ∣ B := fun hd => hzs (by rw [hB, pow_succ]; exact mul_dvd_mul_left _ hd)
    have h2 : v.asIdeal ^ (to_fin_conversion v x + to_fin_conversion v z) * v.asIdeal ∣ v.asIdeal ^ (to_fin_conversion v x + to_fin_conversion v z) * (A * B) := by
      rw [← pow_succ]; convert h1 using 1; ring
    have kernel_nonzero : v.asIdeal ^ (to_fin_conversion v x + to_fin_conversion v z) ≠ 0 := pow_ne_zero _ (by rw [Ne, Ideal.zero_eq_bot]; exact v.ne_bot)
    have h3 := (mul_dvd_mul_iff_left kernel_nonzero).1 h2
    rcases hp.dvd_or_dvd h3 with h4 | h4
    · exact hA' h4
    · exact hB' h4
  · rw [← mem_ideal_pow_iff_le_val v hxz, pow_add]
    exact Ideal.mul_mem_mul ((mem_ideal_pow_iff_le_val v hx _).2 le_rfl) ((mem_ideal_pow_iff_le_val v hz _).2 le_rfl)

theorem valuation_nat_pow_scales (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (k : ℕ) : to_fin_conversion v (x ^ k) = k * to_fin_conversion v x := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    apply Nat.eq_zero_of_le_zero
    by_contra h
    have := (mem_ideal_pow_iff_le_val v one_ne_zero 1).2 (by omega)
    rw [pow_one] at this
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
  | succ k ih => rw [pow_succ, height_one_valuation_mul v (pow_ne_zero _ hx) hx, ih]; ring

theorem exists_ideal_pow_exact (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) :
    ∃ c : 𝓞 F, c ∈ v.asIdeal ^ k ∧ c ∉ v.asIdeal ^ (k + 1) :=
  SetLike.exists_of_lt (Ideal.pow_right_strictAnti v.asIdeal v.ne_bot v.isPrime.ne_top (Nat.lt_succ_self k))

theorem val_eq_of_approx (v : HeightOneSpectrum (𝓞 F)) {z c : 𝓞 F} {k : ℕ} (hz : z ≠ 0) (hc : c ∈ v.asIdeal ^ k)
    (hc' : c ∉ v.asIdeal ^ (k + 1)) (h : z - c ∈ v.asIdeal ^ (k + 1)) : to_fin_conversion v z = k := by
  have hle : v.asIdeal ^ (k + 1) ≤ v.asIdeal ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
  have h1 : z ∈ v.asIdeal ^ k := by
    have := Ideal.add_mem _ (hle h) hc
    rwa [sub_add_cancel] at this
  have h2 : z ∉ v.asIdeal ^ (k + 1) := fun hm => hc' (by
    have := Ideal.sub_mem _ hm h
    rwa [sub_sub_cancel] at this)
  have a1 := (mem_ideal_pow_iff_le_val v hz _).1 h1
  have a2 : ¬ k + 1 ≤ to_fin_conversion v z := fun hh => h2 ((mem_ideal_pow_iff_le_val v hz _).2 hh)
  omega

theorem ideal_pow_val_divides_span (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) :
    v.asIdeal ^ to_fin_conversion v z ∣ Ideal.span {z} :=
  Ideal.dvd_span_singleton.2 ((mem_ideal_pow_iff_le_val v hz _).2 le_rfl)

theorem distinct_val_ideal_powers_coprime {v w : HeightOneSpectrum (𝓞 F)} (h : v ≠ w) (a b : ℕ) :
    IsCoprime (v.asIdeal ^ a) (w.asIdeal ^ b) := by
  apply IsCoprime.pow
  rw [Ideal.isCoprime_iff_sup_eq]
  exact Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun e => h (HeightOneSpectrum.ext e)

theorem prod_ideal_pow_divides (S : Finset (HeightOneSpectrum (𝓞 F))) (k : HeightOneSpectrum (𝓞 F) → ℕ) (J : Ideal (𝓞 F))
    (h : ∀ v ∈ S, v.asIdeal ^ k v ∣ J) : ∏ v ∈ S, v.asIdeal ^ k v ∣ J :=
  Finset.prod_dvd_of_coprime (fun v _ w _ hvw => distinct_val_ideal_powers_coprime hvw _ _) h

theorem div_of_val_le {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0) (h : ∀ v, to_fin_conversion v x ≤ to_fin_conversion v z) : x ∣ z := by
  rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  have hs : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hfac := Ideal.finprod_heightOneSpectrum_pow_multiplicity hs
  by_cases hfin : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) =>
      v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {x})).Finite
  · rw [finprod_eq_prod _ hfin] at hfac
    rw [← hfac]
    exact prod_ideal_pow_divides _ (fun v => to_fin_conversion v x) _ fun v _ => Ideal.dvd_span_singleton.2 ((mem_ideal_pow_iff_le_val v hz _).2 (h v))
  · rw [finprod_of_infinite_mulSupport hfin] at hfac
    rw [← hfac]
    exact one_dvd _

theorem infinite_place_nonneg_infinite_place_nonneg_group (w : InfinitePlace F) (x : F) : 0 ≤ w x := w.1.nonneg x

theorem sum_valuations_le_log_absnorm (S : Finset (HeightOneSpectrum (𝓞 F))) {z : 𝓞 F} (hz : z ≠ 0) :
    ∑ v ∈ S, (to_fin_conversion v z : ℝ) * top_val v ≤ Real.log (Ideal.absNorm (Ideal.span {z})) := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_forall_k_j := prod_ideal_pow_divides S (fun v => to_fin_conversion v z) _ fun v _ => ideal_pow_val_divides_span v hz
  have hpos : 0 < Ideal.absNorm (Ideal.span {z}) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hN := Nat.le_of_dvd hpos (map_dvd Ideal.absNorm h_forall_k_j)
  rw [map_prod] at hN
  simp only [map_pow] at hN
  have frame_derivative_formula : ∀ v : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v => by
    exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  calc ∑ v ∈ S, (to_fin_conversion v z : ℝ) * top_val v = Real.log (∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ to_fin_conversion v z) := by
        rw [Real.log_prod (fun v _ => (pow_pos (frame_derivative_formula v) _).ne')]
        exact Finset.sum_congr rfl fun v _ => by rw [Real.log_pow, top_val]
    _ ≤ _ := Real.log_le_log (Finset.prod_pos fun v _ => pow_pos (frame_derivative_formula v) _) (by exact_mod_cast hN)

theorem log_absnorm_le_height {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {z})) ≤ finrank ℚ F * log_house z := by
  obtain ⟨-, h1, -, -, h2⟩ := quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.height_function_properties_holds_diophantine_approximation_minkowski_2 F z z hz hz
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, h2]
  exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

theorem valuation_of_one_is_zero_valuation_height_bounds_9 : log_house (1 : 𝓞 F) = 0 := by simp [log_house, NumberField.house]

theorem valuation_power_subadditive (x : 𝓞 F) (k : ℕ) : log_house (x ^ k) ≤ k * log_house x := by
  induction k with
  | zero => simp [valuation_of_one_is_zero_valuation_height_bounds_9]
  | succ k ih =>
    rw [pow_succ]
    have := (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.height_submultiplicative_main F (x ^ k) x).1
    push_cast
    linarith

theorem place_bounded_by_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x w.embedding

theorem house_bound_by_placewise_bound (x : F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  unfold house
  rw [pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [NumberField.canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem height_bound_from_places_flat_main_constructions {z : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ w : InfinitePlace F, w (z : F) ≤ B) :
    log_house z ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le hB (house_bound_by_placewise_bound _ B (by linarith) h))

theorem posLog_place_le_height (w : InfinitePlace F) (z : 𝓞 F) : Real.posLog (w (z : F)) ≤ log_house z := by
  rw [Real.posLog_eq_log_max_one (infinite_place_nonneg_infinite_place_nonneg_group w _)]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (place_bounded_by_house w _))

theorem pos_log_pow_le_mul (x : ℝ) (k : ℕ) : Real.posLog (x ^ k) ≤ k * Real.posLog x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have := Real.posLog_mul (x := x ^ k) (y := x)
    push_cast
    linarith

theorem log_norm_infinite_place_decomposition {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
  have h := InfinitePlace.prod_eq_abs_norm (z : F)
  have hq : ((Algebra.norm ℤ z : ℤ) : ℚ) = Algebra.norm ℚ (z : F) := Algebra.coe_norm_int z
  have hpos : ∀ w : InfinitePlace F, 0 < w (z : F) := fun w => w.pos_iff.mpr (by exact_mod_cast hz)
  have e : |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (z : F) ^ w.mult := by
    rw [h, ← hq]
    push_cast
    rfl
  rw [e, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem sum_mult_pos_log_le_finrank (z : 𝓞 F) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (z : F)) ≤ finrank ℚ F * log_house z := by
  calc _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * log_house z :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (posLog_place_le_height w z) (Nat.cast_nonneg _)
    _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast InfinitePlace.sum_mult_eq

theorem sum_mult_inv_pos_log_le_finrank {z : 𝓞 F} (hz : z ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (z : F))⁻¹ ≤ finrank ℚ F * log_house z := by
  have h1 : ∀ w : InfinitePlace F, Real.posLog (w (z : F))⁻¹ = Real.posLog (w (z : F)) - Real.log (w (z : F)) :=
    fun w => by have := Real.posLog_sub_posLog_inv (x := w (z : F)); linarith
  simp only [h1, mul_sub, Finset.sum_sub_distrib]
  have h2 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
    rw [← log_norm_infinite_place_decomposition hz]
    obtain ⟨h0, -, -, -, h3⟩ := quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.height_function_properties_holds_diophantine_approximation_minkowski_2 F z z hz hz
    rw [h3]
    exact mul_nonneg (Nat.cast_nonneg _) h0
  linarith [sum_mult_pos_log_le_finrank z]

end valuation_height_bounds_6

open valuation_height_bounds_6 in
theorem flat_prop_chain_implication : valuation_height_bounds_6 := by
  intro hP F _ _ x Δ θ a b r f S y hb hf hS
  have he1 : 1 ≤ f.e := by
    obtain ⟨j, _ | i⟩ := f
    · simp at hf
    · exact Nat.le_add_left 1 _
  have hw : f.masked_perturbed_ratio_flat_main_constructions = ![4, 8 * f.e + 9, 12 * f.e + 8] := by
    obtain ⟨j, _ | i⟩ := f
    · simp at hf
    · rfl
  set l : 𝓞 F := line_chart f.1 a b with hl
  have h_last_bound : l ≠ 0 := hb.eq.2 f.1
  obtain ⟨-, -, h_ne_zero_right, hθ⟩ := hb.mem
  have h_approx_prop_2 : log_house l ≤ θ := hb.le.2 f.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set L := Real.log (3 * approximation_constant F) with hessian_def
  have hμ : 1 ≤ 3 * approximation_constant F := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have h2 : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp (house_degree_nonneg F)
    unfold approximation_constant
    nlinarith
  have hL : 0 ≤ L := Real.log_nonneg hμ
  have hP0 : 0 ≤ log_house Δ := height_nonneg_number_field_approximation_and_witt_vectors_2 Δ
  have h_siegel_exists : 0 ≤ θ := by linarith
  have top_val_eq : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ top_val v := fun v => Real.log_natCast_nonneg _
  have valuation_sum_bound : ∑ v ∈ S, (y v : ℝ) * top_val v ≤ finrank ℚ F * θ := by
    calc ∑ v ∈ S, (y v : ℝ) * top_val v ≤ ∑ v ∈ S, (to_fin_conversion v l : ℝ) * top_val v := by
          refine Finset.sum_le_sum fun v frame_derivative_formula => mul_le_mul_of_nonneg_right ?_ (top_val_eq v)
          have h1 := (hS v frame_derivative_formula).2.2
          have h2 : y v ≤ f.e * y v := Nat.le_mul_of_pos_left _ he1
          exact_mod_cast h2.trans h1
      _ ≤ Real.log (Ideal.absNorm (Ideal.span {l})) := sum_valuations_le_log_absnorm S h_last_bound
      _ ≤ finrank ℚ F * log_house l := log_absnorm_le_height h_last_bound
      _ ≤ finrank ℚ F * θ := mul_le_mul_of_nonneg_left h_approx_prop_2 hd.le
  choose c hc using fun (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) => exists_ideal_pow_exact v k
  have h_span_ne_bot_3 : Ideal.span {Δ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨Y, log_height_nonneg_4, norm_imag_bound, h_36, h_aeval_eq_y⟩ := hP F S (fun v => c v (y v)) (fun v => y v + 1) (Ideal.span {Δ}) 0
      (2 * θ + log_house Δ) h_span_ne_bot_3 (by
        have h1 : ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * top_val v ≤ 2 * ∑ v ∈ S, (y v : ℝ) * top_val v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v frame_derivative_formula => ?_
          have : (1 : ℝ) ≤ y v := by exact_mod_cast (hS v frame_derivative_formula).1
          push_cast
          nlinarith [top_val_eq v]
        have h2 := log_absnorm_le_height h_ne_zero_right
        simp only [map_zero, Real.posLog_zero, mul_zero, Finset.sum_const_zero, add_zero]
        nlinarith)
  have h_base_change_eq : ∀ v ∈ S, to_fin_conversion v Y = y v := fun v frame_derivative_formula =>
    val_eq_of_approx v log_height_nonneg_4 (hc v (y v)).1 (hc v (y v)).2 (norm_imag_bound v frame_derivative_formula)
  have h_card_sum_bound_2 : log_house Y ≤ L + (2 * θ + log_house Δ) := by
    have hB : 1 ≤ 3 * approximation_constant F * Real.exp (2 * θ + log_house Δ) := by
      have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * θ + log_house Δ)
      nlinarith
    have := height_bound_from_places_flat_main_constructions hB fun w => by
      have h := h_aeval_eq_y w
      simp only [map_zero, max_eq_left (zero_le_one' ℝ), mul_one] at h
      exact h
    rwa [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at this
  have h_prescribed_place : Δ ∣ Y := div_of_val_le h_ne_zero_right log_height_nonneg_4 fun v => by
    by_cases frame_derivative_formula : v ∈ S
    · rw [h_base_change_eq v frame_derivative_formula]; exact (hS v frame_derivative_formula).2.1
    · exact (mem_ideal_pow_iff_le_val v log_height_nonneg_4 _).1 (h_36 v frame_derivative_formula _ (ideal_pow_val_divides_span v h_ne_zero_right))
  have y_pow_ne_zero : Y ^ f.e ≠ 0 := pow_ne_zero _ log_height_nonneg_4
  have h_delta_y_ne_zero : Δ * Y ^ f.e ≠ 0 := mul_ne_zero h_ne_zero_right y_pow_ne_zero
  have shift_invariance_2 : (Y : F) ≠ 0 := by exact_mod_cast log_height_nonneg_4
  set η : F := (l : F) / (Y : F) ^ f.e with hη
  set ν : ℝ := 3 * θ + log_house Δ + 2 * f.e * log_house Y with hν
  have span_ne_bot : Ideal.span {Δ * Y ^ f.e} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have sum_log_bound_3 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w η) ≤
      finrank ℚ F * log_house l + f.e * (finrank ℚ F * log_house Y) := by
    have h1 : ∀ w : InfinitePlace F,
        Real.posLog (w η) ≤ Real.posLog (w (l : F)) + f.e * Real.posLog (w (Y : F))⁻¹ := fun w => by
      rw [hη, map_div₀, map_pow, div_eq_mul_inv, ← inv_pow]
      have := pos_log_pow_le_mul (w (Y : F))⁻¹ f.e
      have := Real.posLog_mul (x := w (l : F)) (y := (w (Y : F))⁻¹ ^ f.e)
      linarith
    have hi : (0 : ℝ) ≤ f.e := Nat.cast_nonneg _
    calc _ ≤ ∑ w : InfinitePlace F, ((w.mult : ℝ) * Real.posLog (w (l : F)) +
          f.e * ((w.mult : ℝ) * Real.posLog (w (Y : F))⁻¹)) := Finset.sum_le_sum fun w _ => by
            have := mul_le_mul_of_nonneg_left (h1 w) (Nat.cast_nonneg (α := ℝ) w.mult)
            linarith
      _ = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (l : F)) +
          f.e * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (Y : F))⁻¹ := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by
            have := sum_mult_pos_log_le_finrank l
            have := mul_le_mul_of_nonneg_left (sum_mult_inv_pos_log_le_finrank log_height_nonneg_4) hi
            linarith
  obtain ⟨n, quadratic_form_real_part_nonnegativity, hnS, h_place_bound_10, norm_sq_le_bound⟩ := hP F S (fun v => c v (to_fin_conversion v Δ)) (fun v => to_fin_conversion v Δ + 1)
      (Ideal.span {Δ * Y ^ f.e}) η ν span_ne_bot (by
        have h1 : ∑ v ∈ S, ((to_fin_conversion v Δ + 1 : ℕ) : ℝ) * top_val v ≤ 2 * ∑ v ∈ S, (y v : ℝ) * top_val v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v frame_derivative_formula => ?_
          have h1 : (1 : ℝ) ≤ y v := by exact_mod_cast (hS v frame_derivative_formula).1
          have h2 : (to_fin_conversion v Δ : ℝ) ≤ y v := by exact_mod_cast (hS v frame_derivative_formula).2.1
          push_cast
          nlinarith [top_val_eq v]
        have h2 := log_absnorm_le_height h_delta_y_ne_zero
        have h3 : log_house (Δ * Y ^ f.e) ≤ log_house Δ + f.e * log_house Y := by
          have := (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.height_submultiplicative_main F Δ (Y ^ f.e)).1
          have := valuation_power_subadditive Y f.e
          linarith
        have h4 := mul_le_mul_of_nonneg_left h3 hd.le
        have h5 := mul_le_mul_of_nonneg_left h_approx_prop_2 hd.le
        rw [hν]
        nlinarith)
  have h_base_change_eq_5 : ∀ v ∈ S, to_fin_conversion v n = to_fin_conversion v Δ := fun v frame_derivative_formula =>
    val_eq_of_approx v quadratic_form_real_part_nonnegativity (hc v (to_fin_conversion v Δ)).1 (hc v (to_fin_conversion v Δ)).2 (hnS v frame_derivative_formula)
  have h_submodule_ineq : ∀ v ∉ S, to_fin_conversion v Δ + f.e * to_fin_conversion v Y ≤ to_fin_conversion v n := fun v frame_derivative_formula => by
    have := (mem_ideal_pow_iff_le_val v quadratic_form_real_part_nonnegativity _).1 (h_place_bound_10 v frame_derivative_formula _ (ideal_pow_val_divides_span v h_delta_y_ne_zero))
    rwa [height_one_valuation_mul v h_ne_zero_right y_pow_ne_zero, valuation_nat_pow_scales v log_height_nonneg_4] at this
  have gauss_valuation_on_polynomials : Y ^ f.e ∣ n * l := div_of_val_le y_pow_ne_zero (mul_ne_zero quadratic_form_real_part_nonnegativity h_last_bound) fun v => by
    rw [valuation_nat_pow_scales v log_height_nonneg_4, height_one_valuation_mul v quadratic_form_real_part_nonnegativity h_last_bound]
    by_cases frame_derivative_formula : v ∈ S
    · rw [h_base_change_eq v frame_derivative_formula]
      have := (hS v frame_derivative_formula).2.2
      generalize f.e * y v = P at *
      omega
    · have := h_submodule_ineq v frame_derivative_formula
      generalize f.e * to_fin_conversion v Y = P at *
      omega
  obtain ⟨E, hE⟩ := gauss_valuation_on_polynomials
  have h_e_eq_zero : E ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hE
    exact mul_ne_zero quadratic_form_real_part_nonnegativity h_last_bound hE
  have h_ideal_sheaf_order_3 : ∀ v, to_fin_conversion v n + to_fin_conversion v l = f.e * to_fin_conversion v Y + to_fin_conversion v E := fun v => by
    have := congrArg (to_fin_conversion v) hE
    rwa [height_one_valuation_mul v quadratic_form_real_part_nonnegativity h_last_bound, height_one_valuation_mul v y_pow_ne_zero h_e_eq_zero, valuation_nat_pow_scales v log_height_nonneg_4] at this
  have total_degree_bound_4 : Δ ∣ E := div_of_val_le h_ne_zero_right h_e_eq_zero fun v => by
    have h1 := h_ideal_sheaf_order_3 v
    by_cases frame_derivative_formula : v ∈ S
    · rw [h_base_change_eq_5 v frame_derivative_formula, h_base_change_eq v frame_derivative_formula] at h1
      have := (hS v frame_derivative_formula).2.2
      generalize f.e * y v = P at *
      omega
    · have := h_submodule_ineq v frame_derivative_formula
      generalize f.e * to_fin_conversion v Y = P at *
      omega
  have h_bound_sq : Δ ∣ n := div_of_val_le h_ne_zero_right quadratic_form_real_part_nonnegativity fun v => by
    by_cases frame_derivative_formula : v ∈ S
    · rw [h_base_change_eq_5 v frame_derivative_formula]
    · have := h_submodule_ineq v frame_derivative_formula
      omega
  have hB : 1 ≤ 3 * approximation_constant F * Real.exp ν := by
    have : 0 ≤ ν := by
      rw [hν]
      have := height_nonneg_number_field_approximation_and_witt_vectors_2 Y
      positivity
    have := Real.one_le_exp this
    nlinarith
  have log_b_nonneg : Real.log (3 * approximation_constant F * Real.exp ν) = L + ν := by
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have hnle : log_house n ≤ L + ν := by
    rw [← log_b_nonneg]
    exact height_bound_from_places_flat_main_constructions hB fun w =>
      le_trans (le_mul_of_one_le_right (infinite_place_nonneg_infinite_place_nonneg_group w _) (le_max_left _ _)) (norm_sq_le_bound w)
  have hEF : (E : F) = (n : F) * η := by
    have h : ((n * l : 𝓞 F) : F) = ((Y ^ f.e * E : 𝓞 F) : F) := by rw [hE]
    push_cast at h
    rw [hη, mul_div_assoc', eq_div_iff (pow_ne_zero _ shift_invariance_2), h]
    ring
  have h_e_bounded : log_house E ≤ L + ν := by
    rw [← log_b_nonneg]
    refine height_bound_from_places_flat_main_constructions hB fun w => le_trans ?_ (norm_sq_le_bound w)
    rw [hEF, map_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (infinite_place_nonneg_infinite_place_nonneg_group w _)
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ f.e := Nat.cast_nonneg _
  have H_product_rule : (f.e : ℝ) * log_house Y ≤ f.e * (L + 2 * θ + log_house Δ) := mul_le_mul_of_nonneg_left (by linarith) kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have f_e_times_bound : (f.e : ℝ) * (L + log_house Δ) ≤ f.e * (θ / 32) := mul_le_mul_of_nonneg_left (by linarith) kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have h_e_theta_nonneg : 0 ≤ (f.e : ℝ) * θ := mul_nonneg kernel_preservation_bounded_height_polynomials_and_eigenform_exi h_siegel_exists
  have hν' : L + ν ≤ (8 * f.e + 9) * θ := by rw [hν]; nlinarith
  refine ⟨![Y, E, n], ?_, fun v frame_derivative_formula => ⟨h_base_change_eq v frame_derivative_formula, h_base_change_eq_5 v frame_derivative_formula⟩⟩
  unfold flat_auxiliary_condition
  refine ⟨fun k => ?_, ?_⟩
  · rw [hw]
    fin_cases k
    · show Y ≠ 0 ∧ Δ ∣ Y ∧ log_house Y ≤ ((4 : ℕ) : ℝ) * θ
      refine ⟨log_height_nonneg_4, h_prescribed_place, ?_⟩
      push_cast
      linarith
    · show E ≠ 0 ∧ Δ ∣ E ∧ log_house E ≤ ((8 * f.e + 9 : ℕ) : ℝ) * θ
      refine ⟨h_e_eq_zero, total_degree_bound_4, ?_⟩
      push_cast
      linarith
    · show n ≠ 0 ∧ Δ ∣ n ∧ log_house n ≤ ((12 * f.e + 8 : ℕ) : ℝ) * θ
      refine ⟨quadratic_form_real_part_nonnegativity, h_bound_sq, ?_⟩
      push_cast
      nlinarith
  · show n * line_chart f.1 a b = Y ^ f.e * E
    exact hE

end bounded_height_framework.Flat.One
