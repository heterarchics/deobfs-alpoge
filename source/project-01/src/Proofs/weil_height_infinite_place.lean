import Proofs.minkowski_diophantine_approx

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.complex_structure_matrix.matrix_step_function_data_structure
open NumberField Module bounded_height_framework_2.number_field_data bounded_height_framework_2.algebraic_number_theory_minkowski
open scoped nonZeroDivisors

section valuation_transfer_main
variable {F : Type} [Field F] [NumberField F]

private theorem infinitePlace_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private theorem log_infinite_place_bounded_by_weil_height {x : 𝓞 F} (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ log_house x := by
  have hpos : 0 < w (x : F) := InfinitePlace.pos_iff.2 (by exact_mod_cast hx)
  exact Real.log_le_log hpos ((infinitePlace_le_house w _).trans (le_max_right _ _))

private theorem weil_height_le_uniform_bound {x : 𝓞 F} (hx : x ≠ 0) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, Real.log (w (x : F)) ≤ L) : log_house x ≤ L := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have hpos : 0 < InfinitePlace.mk φ (x : F) := InfinitePlace.pos_iff.2 hx'
    have h2 := (Real.log_le_iff_le_exp hpos).1 (h (InfinitePlace.mk φ))
    simpa using h2
  unfold log_house
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (by positivity) (max_le (Real.one_le_exp hL) h1)
    _ = L := Real.log_exp L

private theorem norm_product_infinite_places (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  rw [h1]
  push_cast
  rfl

private theorem sum_mult_log_eq_log_norm {x : 𝓞 F} (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [norm_product_infinite_places, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

end valuation_transfer_main

theorem power_approximation_under_minkowski_hypotheses (hB : bounded_approximation_property_algebraic_number_theory_minkowski) (hC : minkowski_hypotheses) (hL : height_log_norm_formula) : power_approximation_existence := by
  classical
  intro F _ _ r hr y hy
  obtain ⟨-, d_pow_ineq, -, -, -⟩ := hC F
  obtain ⟨h_poly_coeff_nonneg, h_single_le_sum, -, -, h_last_component_48⟩ := hL F y y hy hy
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hμ0 : 0 < approximation_constant F := by linarith
  have hℓ : minkowski_log_constant F = Real.log 3 + Real.log (approximation_constant F) := by
    unfold minkowski_log_constant
    rw [Real.log_mul (by norm_num) hμ0.ne']
  have h_log_disc_identity : 0 ≤ Real.log (approximation_constant F) := Real.log_nonneg (by linarith)
  have h_constants_bound : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have nonneg_l : 0 ≤ minkowski_log_constant F := by linarith
  set A := mean_log_abs_norm y with hA
  set g : InfinitePlace F → ℝ := fun w => (Real.log (w (y : F)) - A) / r with hg
  have place_log_norm_eq : ∀ w, (r : ℝ) * g w = Real.log (w (y : F)) - A := fun w => by
    simp only [hg]
    field_simp
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * g w = 0 := by
    have e : ∀ w : InfinitePlace F,
        (w.mult : ℝ) * g w = ((w.mult : ℝ) * Real.log (w (y : F)) - (w.mult : ℝ) * A) / r := by
      intro w
      simp only [hg]
      ring
    have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [Finset.sum_congr rfl fun w _ => e w, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_mult_log_eq_log_norm hy, h_last_component_48, hm, sub_self, zero_div]
  have H_product_rule : ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult = 1 := by
    rw [← Real.exp_zero, ← hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Real.exp_nat_mul]
  obtain ⟨b, hb1, hb⟩ := hB F 1 (fun w => Real.exp (g w)) one_ne_zero (fun w => Real.exp_pos _)
    (by rw [H_product_rule, FractionalIdeal.absNorm_one]; simp)
  obtain ⟨β, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hb1
  change ∀ w : InfinitePlace F, approximation_constant F * Real.exp (g w) ≤ w (β : F) ∧
    w (β : F) ≤ 3 * approximation_constant F * Real.exp (g w) at hb
  have kronecker_delta_index : InfinitePlace F := Classical.arbitrary _
  have weight_diff_eq_g : ∀ w : InfinitePlace F, 0 < w (β : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hb w).1
  have hβ' : (β : F) ≠ 0 := fun h => by simpa [h] using weight_diff_eq_g kronecker_delta_index
  have h_beta_w_in_lattice : ∀ w : InfinitePlace F, Real.log (approximation_constant F) + g w ≤ Real.log (w (β : F)) ∧
      Real.log (w (β : F)) ≤ minkowski_log_constant F + g w := by
    intro w
    constructor
    · rw [← Real.log_exp (g w), ← Real.log_mul hμ0.ne' (Real.exp_pos _).ne']
      exact Real.log_le_log (by positivity) (hb w).1
    · rw [← Real.log_exp (g w), minkowski_log_constant, ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
      exact Real.log_le_log (weight_diff_eq_g w) (hb w).2
  have hnorm : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (3 * approximation_constant F) ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton]
    have e : ((|Algebra.norm ℚ (β : F)| : ℚ) : ℝ) = ∏ w : InfinitePlace F, w (β : F) ^ w.mult := by
      rw [InfinitePlace.prod_eq_abs_norm]
    rw [e]
    calc ∏ w : InfinitePlace F, w (β : F) ^ w.mult
        ≤ ∏ w : InfinitePlace F, (3 * approximation_constant F * Real.exp (g w)) ^ w.mult :=
by
          gcongr with w
          exact (hb w).2
      _ = ∏ w : InfinitePlace F, (3 * approximation_constant F) ^ w.mult := by
          rw [← mul_one (∏ w : InfinitePlace F, (3 * approximation_constant F) ^ w.mult), ← H_product_rule,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun w _ => ?_
          rw [mul_pow]
  have hI : FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F) ≠ 0 := by
    rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact hβ'
  obtain ⟨s, hs1, hs⟩ := hB F _ (fun _ => 3 * approximation_constant F) hI (fun _ => by positivity) hnorm
  obtain ⟨ζ, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hs1
  have h_obtain_result : ζ • (β : F) = ((ζ * β : 𝓞 F) : F) := by
    rw [Algebra.smul_def]
    push_cast
    rfl
  rw [h_obtain_result] at hs
  have hws : ∀ w : InfinitePlace F, 0 < w ((ζ * β : 𝓞 F) : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hs w).1
  have hs0 : ζ * β ≠ 0 := fun h => by simpa [h] using hws kronecker_delta_index
  have zeta_nonneg : ζ ≠ 0 := left_ne_zero_of_mul hs0
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast zeta_nonneg
  have h_log_card_bound_3 : ∀ w : InfinitePlace F, Real.log (w ((ζ * β : 𝓞 F) : F)) ≤ 2 * minkowski_log_constant F := by
    intro w
    have h := Real.log_le_log (hws w) (hs w).2
    rw [Real.log_mul (by positivity) (by positivity)] at h
    have hc : minkowski_log_constant F = Real.log (3 * approximation_constant F) := rfl
    linarith
  refine ⟨β, ζ, ζ * β, rfl, hs0, weil_height_le_uniform_bound hs0 (by linarith) h_log_card_bound_3, ?_, ?_⟩
  ·
    have beta_ne_zero : β ≠ 0 := by exact_mod_cast hβ'
    have l_pos : 0 ≤ minkowski_log_constant F + (log_house y - A) / r := add_nonneg nonneg_l (div_nonneg (by linarith) hr'.le)
    have h := weil_height_le_uniform_bound beta_ne_zero l_pos fun w => by
      have h1 : g w ≤ (log_house y - A) / r := by
        simp only [hg]
        exact div_le_div_of_nonneg_right (by linarith [log_infinite_place_bounded_by_weil_height hy w]) hr'.le
      linarith [(h_beta_w_in_lattice w).2]
    have h2 := mul_le_mul_of_nonneg_left h hr'.le
    rw [mul_add, mul_div_cancel₀ _ hr'.ne'] at h2
    linarith
  ·
    have y_zeta_r_ne_zero : y * ζ ^ r ≠ 0 := mul_ne_zero hy (pow_ne_zero _ zeta_nonneg)
    refine weil_height_le_uniform_bound y_zeta_r_ne_zero (by positivity) fun w => ?_
    have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    have zeta_pos_x : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : Real.log (w ((y * ζ ^ r : 𝓞 F) : F)) = Real.log (w (y : F)) + r * Real.log (w (ζ : F)) := by
      push_cast
      rw [map_mul, map_pow, Real.log_mul hwy.ne' (pow_pos zeta_pos_x r).ne', Real.log_pow]
    have e2 : Real.log (w ((ζ * β : 𝓞 F) : F)) = Real.log (w (ζ : F)) + Real.log (w (β : F)) := by
      push_cast
      rw [map_mul, Real.log_mul zeta_pos_x.ne' (weight_diff_eq_g w).ne']
    have h_log_bound : Real.log (w (ζ : F)) ≤ 2 * minkowski_log_constant F - Real.log (approximation_constant F) - g w := by
      linarith [h_log_card_bound_3 w, (h_beta_w_in_lattice w).1]
    have h3 := mul_le_mul_of_nonneg_left h_log_bound hr'.le
    rw [mul_sub, mul_sub, place_log_norm_eq w] at h3
    rw [e1]
    nlinarith [mul_nonneg hr'.le h_log_disc_identity]

end bounded_height_framework_2.algebraic_number_theory_minkowski.complex_structure_matrix.matrix_step_function_data_structure
