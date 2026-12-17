import Proofs.minkowski_height_bounds
import Proofs.infinite_place_height
import Proofs.house_place_height_bounds
import Proofs.shear_polynomial_evaluation
import Proofs.infinite_place_poly
import Proofs.house_bezout_bounds
import Proofs.height_log_norm_identity
import Proofs.ideal_factor_multiplicity

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure
open NumberField Module bounded_height_framework.algebraic_number_theory_minkowski
open scoped nonZeroDivisors

namespace ideal_span_norm_properties

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem span_two_elements_nonzero {a b : 𝓞 F} (hb : b ≠ 0) : Ideal.span {a, b} ≠ ⊥ := by
  rw [Ne, Ideal.span_eq_bot]
  push Not
  exact ⟨b, by simp, hb⟩

theorem ideal_span_abs_norm_positive {a b : 𝓞 F} (hb : b ≠ 0) :
    (0 : ℝ) < Ideal.absNorm (Ideal.span {a, b}) := by
  have h := span_two_elements_nonzero (a := a) hb
  rw [Ne, ← Ideal.absNorm_eq_zero_iff] at h
  exact_mod_cast Nat.pos_of_ne_zero h

theorem span_two_elements_fractional_nonzero {a b : 𝓞 F} (hb : b ≠ 0) :
    (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
  FractionalIdeal.coeIdeal_ne_zero.2 (span_two_elements_nonzero hb)

theorem abs_norm_inverse_eq_abs_norm_span_inv (a b : 𝓞 F) :
    ((FractionalIdeal.absNorm ((Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) : ℚ) : ℝ) =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm]
  push_cast
  rfl

theorem product_formula_ideal_norm (hP : bounded_height_framework.height_bound_framework.height_sum_formula_height_bound_framework_4) {a b : 𝓞 F} (hb : b ≠ 0) :
    ∏ w : InfinitePlace F, Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b) - Real.log
        (max (w (a : F)) (w (b : F)))) ^ w.mult =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  have key := hP F a b hb
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      (diophantine_approximation_height_bounds.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) =
      -Real.log (Ideal.absNorm (Ideal.span {a, b}) : ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
    linarith
  calc ∏ w : InfinitePlace F, Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b) - Real.log
        (max (w (a : F)) (w (b : F)))) ^ w.mult
      = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) *
          (diophantine_approximation_height_bounds.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
        Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
    _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) *
          (diophantine_approximation_height_bounds.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
              (Real.exp_sum _ _).symm
    _ = _ := by rw [hsum, Real.exp_neg, Real.exp_log (ideal_span_abs_norm_positive hb)]

theorem inverse_span_gives_integral_multiples {a b : 𝓞 F} (hb : b ≠ 0) {u : F}
    (hu : u ∈ (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) :
    (∃ a₁ : 𝓞 F, (a₁ : F) = u * a) ∧ ∃ b₁ : 𝓞 F, (b₁ : F) = u * b := by
  rw [FractionalIdeal.mem_inv_iff (span_two_elements_fractional_nonzero hb)] at hu
  have ha := hu (a : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨a, Ideal.subset_span (by simp), rfl⟩)
  have hb' := hu (b : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨b, Ideal.subset_span (by simp), rfl⟩)
  obtain ⟨a₁, ha₁⟩ := (FractionalIdeal.mem_one_iff _).1 ha
  obtain ⟨b₁, hb₁⟩ := (FractionalIdeal.mem_one_iff _).1 hb'
  exact ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩

end ideal_span_norm_properties

open ideal_span_norm_properties in
theorem theorem_main_result_1 (hB : number_field_ideal_element_bound) (hP : bounded_height_framework.height_bound_framework.height_sum_formula_height_bound_framework_4) (hC : basic_bounds_conjunction) :
    ideal_span_norm_properties := by
  intro F _ _ a b hb
  have hμ : 0 < approximation_constant F := by linarith [(hC F).2.1]
  have hM : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (b : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 (by exact_mod_cast hb))
  obtain ⟨u, hu, hw⟩ := hB F _ (fun w =>
      Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))))
    (inv_ne_zero (span_two_elements_fractional_nonzero hb)) (fun w => Real.exp_pos _)
    (by rw [abs_norm_inverse_eq_abs_norm_span_inv, product_formula_ideal_norm hP hb])
  obtain ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩ := inverse_span_gives_integral_multiples hb hu
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    exact absurd this (not_le.2 (mul_pos hμ (Real.exp_pos _)))
  have b_one_ne_zero : b₁ ≠ 0 := by
    intro h0
    have : (b₁ : F) = 0 := by rw [h0]; rfl
    rw [hb₁] at this
    exact mul_ne_zero hu0 (by exact_mod_cast hb) this
  have hmax : ∀ w : InfinitePlace F, max (w (a₁ : F)) (w (b₁ : F)) =
      w u * max (w (a : F)) (w (b : F)) := by
    intro w
    rw [ha₁, hb₁, map_mul, map_mul, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have homogeneous_scaling_identity : ∀ w : InfinitePlace F, Real.exp
      (diophantine_approximation_height_bounds.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) *
      max (w (a : F)) (w (b : F)) = Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b)) := by
    intro w
    rw [Real.exp_sub, Real.exp_log (hM w), div_mul_cancel₀ _ (hM w).ne']
  have hbounds : ∀ w : InfinitePlace F,
      approximation_constant F * Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * approximation_constant F * Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b)) := by
    intro w
    rw [hmax w, ← homogeneous_scaling_identity w, ← mul_assoc, ← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (hM w).le,
        mul_le_mul_of_nonneg_right (hw w).2 (hM w).le⟩
  have log_height_division_bound : (a₁ : F) / b₁ = (a : F) / b := by
    rw [ha₁, hb₁, mul_div_mul_left _ _ hu0]
  refine ⟨a₁, b₁, b_one_ne_zero, ?_, hbounds, ?_⟩
  · exact_mod_cast (show (a₁ : F) * b = b₁ * a by rw [ha₁, hb₁]; ring)
  · have key := hP F a₁ b₁ b_one_ne_zero
    rw [log_height_division_bound] at key
    have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        minkowski_log_constant F + diophantine_approximation_height_bounds.ht ((a : F) / b) := by
      intro w
      have hpos : 0 < approximation_constant F * Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b)) :=
          mul_pos hμ (Real.exp_pos _)
      calc Real.log (max (w (a₁ : F)) (w (b₁ : F)))
          ≤ Real.log (3 * approximation_constant F * Real.exp (diophantine_approximation_height_bounds.ht ((a : F) / b))) :=
            Real.log_le_log (lt_of_lt_of_le hpos (hbounds w).1) (hbounds w).2
        _ = minkowski_log_constant F + diophantine_approximation_height_bounds.ht ((a : F) / b) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, minkowski_log_constant]
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        finrank ℚ F * (minkowski_log_constant F + diophantine_approximation_height_bounds.ht ((a : F) / b)) := by
      rw [← hm, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (Nat.cast_nonneg _)
    nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure
open NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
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

private theorem sum_log_places_norm {x : 𝓞 F} (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) =
        Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [norm_product_infinite_places, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

end valuation_transfer_main

theorem theorem_main_result_2 (hB : number_field_ideal_element_bound) (hC : basic_bounds_conjunction) (hL : height_log_norm_formula) :
    unit_decomposition_existence := by
  classical
  intro F _ _ r hr y hy
  obtain ⟨-, d_pow_ineq, -, -, -⟩ := hC F
  obtain ⟨h_poly_coeff_nonneg, h_single_le_sum, -, -, h_last_component_9⟩ := hL F y y hy hy
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hμ0 : 0 < approximation_constant F := by linarith
  have hℓ : minkowski_log_constant F = Real.log 3 + Real.log (approximation_constant F) := by
    unfold minkowski_log_constant
    rw [Real.log_mul (by norm_num) hμ0.ne']
  have h_log_disc_identity : 0 ≤ Real.log (approximation_constant F) := Real.log_nonneg (by linarith)
  have h_constants_bound : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have nonneg_l : 0 ≤ minkowski_log_constant F := by linarith
  set A := normalized_norm y with hA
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
    rw [Finset.sum_congr rfl fun w _ => e w, ← Finset.sum_div, Finset.sum_sub_distrib,
        ← Finset.sum_mul,
      sum_log_places_norm hy, h_last_component_9, hm, sub_self, zero_div]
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
  have h_log_card_bound : ∀ w : InfinitePlace F, Real.log (w ((ζ * β : 𝓞 F) : F)) ≤ 2 * minkowski_log_constant F := by
    intro w
    have h := Real.log_le_log (hws w) (hs w).2
    rw [Real.log_mul (by positivity) (by positivity)] at h
    have hc : minkowski_log_constant F = Real.log (3 * approximation_constant F) := rfl
    linarith
  refine ⟨β, ζ, ζ * β, rfl, hs0, weil_height_le_uniform_bound hs0 (by linarith) h_log_card_bound, ?_, ?_⟩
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
    have e1 : Real.log (w ((y * ζ ^ r : 𝓞 F) : F)) =
        Real.log (w (y : F)) + r * Real.log (w (ζ : F)) := by
      push_cast
      rw [map_mul, map_pow, Real.log_mul hwy.ne' (pow_pos zeta_pos_x r).ne', Real.log_pow]
    have e2 : Real.log (w ((ζ * β : 𝓞 F) : F)) = Real.log (w (ζ : F)) + Real.log (w (β : F)) := by
      push_cast
      rw [map_mul, Real.log_mul zeta_pos_x.ne' (weight_diff_eq_g w).ne']
    have h_log_bound : Real.log (w (ζ : F)) ≤ 2 * minkowski_log_constant F - Real.log (approximation_constant F) - g w := by
      linarith [h_log_card_bound w, (h_beta_w_in_lattice w).1]
    have h3 := mul_le_mul_of_nonneg_left h_log_bound hr'.le
    rw [mul_sub, mul_sub, place_log_norm_eq w] at h3
    rw [e1]
    nlinarith [mul_nonneg hr'.le h_log_disc_identity]

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure
open NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski

private lemma poly_bound_by_fifth_power {q r : ℕ} (hr : 2 ≤ r) :
    (q : ℝ) ^ 2 + 6 * q + 2 * (r : ℝ) ^ 4 + 4 * r + 14 ≤ 27 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set s : ℝ := (q : ℝ) + r with hs
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : s ≤ s ^ 5 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 5 by norm_num)
  have h2 : s ^ 2 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h4 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h0 : 1 ≤ s ^ 5 := one_le_pow₀ hs1
  have norm_inv_two_rat_le_one : (q : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hq (by linarith) 2
  have h_r_le_r_pow4 : (r : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  linarith

private lemma real_inequality_bound_diophantine_approximation_minkowski {q r : ℕ} (hr : 2 ≤ r) {H ℓ L Λ : ℝ} (hH : 0 ≤ H) (hΛ : 1 ≤ Λ)
    (hℓ : ℓ ≤ 2 * Λ) (hL : L ≤ Λ * (2 + Real.log (q + 1))) :
    H + Real.log (q + 1) + ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ + q * L + L ≤
      100 * ((q : ℝ) + r) ^ 5 * (H + Λ) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have nonvanishing_log_representation : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ ≤
      ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * (2 * Λ) :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h2 : ((q : ℝ) + 1) * L ≤ ((q : ℝ) + 1) * (Λ * (2 + q)) :=
    mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
        (by linarith)
  have h3 : (q : ℝ) ≤ q * Λ := le_mul_of_one_le_right hq hΛ
  have h4 := mul_le_mul_of_nonneg_left (poly_bound_by_fifth_power (q := q) hr) (show 0 ≤ Λ by linarith)
  have hp : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h5 : H ≤ ((q : ℝ) + r) ^ 5 * H := le_mul_of_one_le_left hH hp
  have reduction_coordinate_height_dichotomy : 0 ≤ ((q : ℝ) + r) ^ 5 * Λ := by positivity
  nlinarith

theorem theorem_main_result_3 (hC : basic_bounds_conjunction) (hL : height_log_norm_formula) : solution_implies_bound := by
  intro F _ _ q r K G H h N j z s₀ n₀ M hr hH h_o_le_h R
  obtain ⟨hD, hμ, ell_le_lambda, hΛ, h_l_exists⟩ := hC F
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hℓ : 0 ≤ minkowski_log_constant F := Real.log_nonneg (by linarith)
  have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have l_pos : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have h_reg_cond : Real.log ((finrank ℚ F : ℝ) + q + 1) ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have log_height_bound_2 : Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) ≤
      height_bound_expression_diophantine_approximation_minkowski F * (2 + Real.log ((q : ℝ) + 1)) := by
    have moller_column_decomposition : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_natCast_nonneg (finrank ℚ F)]
    have log_rank_bound : 1 + Real.log (finrank ℚ F) ≤ height_bound_expression_diophantine_approximation_minkowski F := by
      unfold height_bound_expression_diophantine_approximation_minkowski
      linarith
    exact (h_l_exists q).trans (mul_le_mul_of_nonneg_right log_rank_bound (by linarith))
  have hE := real_inequality_bound_diophantine_approximation_minkowski hr hH hΛ ell_le_lambda log_height_bound_2
  have ho : height_bound_algebraic_number_theory_minkowski_2 q r F H = 100 * ((q : ℝ) + r) ^ 5 * (H + height_bound_expression_diophantine_approximation_minkowski F) := rfl
  rw [← ho] at hE
  have h_nonneg_product_12 : 0 ≤ (q : ℝ) * minkowski_log_constant F := mul_nonneg hq hℓ
  have h_nonneg_minkowski : 0 ≤ (r : ℝ) * minkowski_log_constant F := mul_nonneg (by linarith) hℓ
  have h_nonneg_product_8 : 0 ≤ (r : ℝ) ^ 4 * minkowski_log_constant F := mul_nonneg (by positivity) hℓ
  have h_q_ne_zero : 0 ≤ (q : ℝ) * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := mul_nonneg hq l_pos
  have h_o_nonneg : 0 ≤ height_bound_algebraic_number_theory_minkowski_2 q r F H := by linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := h_o_nonneg.trans h_o_le_h
  have h_choose_q : 0 ≤ (q : ℝ) * h := mul_nonneg hq height_bound_with_discriminant_height_and_lattice_definitions
  have h_valuation_nonneg : 0 ≤ (q : ℝ) * height_bound_algebraic_number_theory_minkowski_2 q r F H := mul_nonneg hq h_o_nonneg
  have h_product_nonneg_2 : 0 ≤ (K : ℝ) * h := mul_nonneg hK height_bound_with_discriminant_height_and_lattice_definitions
  have remainder_containment : 0 ≤ (K : ℝ) * height_bound_algebraic_number_theory_minkowski_2 q r F H := mul_nonneg hK h_o_nonneg
  obtain ⟨h_poly_coeff_nonneg, h_at_a_eq_y, -⟩ := hL F (eval_mv_poly_at_z j G z) (eval_mv_poly_at_z j G z) R.nonzero_iff_nonvanishing R.nonzero_iff_nonvanishing
  have hY := R.value
  obtain ⟨hs₀, hn₀, hM⟩ := R.const
  obtain ⟨ha, hb, hna⟩ := R.point
  obtain ⟨hβ, hy⟩ := R.unit
  obtain ⟨h4, h5, reduction_coordinate_height_dichotomy, z_sub_x_ne_zero, h_sub_ne_zero, hu⟩ := R.sizes
  have hφ := R.house_bound
  have beta_is_root : log_house (z (.inl 2)) ≤ r * log_house (z (.inl 2)) :=
    le_mul_of_one_le_left (nonneg_height_bound_monomial_system_2 _) (by linarith)
  have h_factor_nonzero : log_house (z (.inl 0)) ≤ h + height_bound_algebraic_number_theory_minkowski_2 q r F H := by linarith
  have h_pow_le_7 : (K : ℝ) * log_house (z (.inl 0)) ≤ K * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) :=
      mul_le_mul_of_nonneg_left h_factor_nonzero hK
  have h_le_add_eq : h - height_bound_algebraic_number_theory_minkowski_2 q r F H ≤ normalized_norm (z (.inl 0)) := by linarith
  have is_min_on_point : (K : ℝ) * (h - height_bound_algebraic_number_theory_minkowski_2 q r F H) ≤ K * normalized_norm (z (.inl 0)) :=
      mul_le_mul_of_nonneg_left h_le_add_eq hK
  have log_bound_2 : (r : ℝ) * log_house s₀ ≤ r * (2 * minkowski_log_constant F) := mul_le_mul_of_nonneg_left hs₀ (by linarith)
  have index_three : log_house (z (.inl 0)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  have exponential_size_bound : log_house (z (.inl 1)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  have product_le_exponential : log_house (z (.inl 2)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  have card_le_two_pow_threshold : log_house (z (.inl 3)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  have p_adic_quotient_comp : log_house (z (.inl 7)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  have complex_expression_le_bound : log_house (z (.inl 4)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  have bound_le_two_pow_threshold : log_house (z (.inl 5)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  have poly_struct_invariance : log_house (z (.inl 6)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  have h_bound_le_threshold : log_house (z (.inl 8)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  have implies_nine_le : log_house (z (.inl 9)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  refine ⟨R.rel, R.lead, R.ne, ⟨by linarith, by linarith, by linarith,
      fun i => by linarith [R.coeff i]⟩,
    ⟨h_poly_coeff_nonneg, by linarith⟩, ⟨h_factor_nonzero, by linarith, h_le_add_eq⟩, ⟨by linarith, by linarith⟩, by
      linarith [R.power_param], ?_⟩
  rintro (i | i)
  · fin_cases i
    exacts [index_three, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold, poly_struct_invariance, p_adic_quotient_comp, h_bound_le_threshold, implies_nine_le]
  · linarith [hu i]

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure
open bounded_height_framework.algebraic_number_theory_minkowski

theorem theorem_main_result_4 (h_sup_le_sup : number_field_ideal_element_bound) (hSR : division_approximation_property_algebraic_number_theory_minkowski) : existence_of_subspace_data :=
  main_theorem_from_hypotheses_diophantine_approximation_minkowski (log_bound_from_basic_bounds basic_bounds_proved)
    (main_composite_theorem_solution_existence basic_bounds_proved height_function_properties_holds_diophantine_approximation_minkowski_3
      (main_result_diophantine_approximation_minkowski_3 (theorem_main_result_1 h_sup_le_sup (bounded_height_framework.height_bound_framework.trivial_identity_placeholder bounded_height_framework.F.height_log_norm_identity_main) basic_bounds_proved)
          basic_bounds_proved
        bounded_height_framework.height_bound_framework.restatement_of_small_valuation_bound bounded_height_framework.height_bound_framework.shear_is_ring_homomorphism bounded_height_framework.height_bound_framework.last_row_coefficient
        bounded_height_framework.height_bound_framework.main_theorem_3 bounded_height_framework.height_bound_framework.namespace_height_bound_framework_4
            bounded_height_framework.height_bound_framework.main_lemma_assembly
        (bounded_height_framework.height_bound_framework.polynomial_substitution_implies_evaluation_height_invariance bounded_height_framework.height_bound_framework.shear_is_ring_homomorphism))
      (theorem_main_result_2 h_sup_le_sup basic_bounds_proved height_function_properties_holds_diophantine_approximation_minkowski_3)
          (main_theorem_implication_diophantine_approximation_minkowski h_sup_le_sup bounded_height_framework.F.ideal_factorization_bound_statement basic_bounds_proved height_function_properties_holds_diophantine_approximation_minkowski_3)
      (auxiliary_linear_combination_from_approximation_and_bounds hSR basic_bounds_proved) (main_result_diophantine_approximation_minkowski_2 h_sup_le_sup hSR basic_bounds_proved))
    (theorem_main_result_3 basic_bounds_proved height_function_properties_holds_diophantine_approximation_minkowski_3)

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure

end
