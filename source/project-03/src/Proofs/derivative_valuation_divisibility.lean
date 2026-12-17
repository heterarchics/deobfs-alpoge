import Proofs.elliptic_curve_height_bound

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace valuation_subring_elliptic_kahler

variable {F : Type} [Field F]

def good_function_structure_probabilistic_independence_bounds (O : ValuationSubring F) (u c : F) : Prop := u ≠ 0 ∧ c ≠ 0 ∧ u * c⁻¹ ∈ O

theorem fail {O : ValuationSubring F} {u c : F} (hu : u ≠ 0) (h : ¬ good_function_structure_probabilistic_independence_bounds O u c) :
    ∃ p : O, p ∈ IsLocalRing.maximalIdeal O ∧ c = u * p := by
  by_cases hc : c = 0
  · exact ⟨0, Ideal.zero_mem _, by simp [hc]⟩
  have hn : u * c⁻¹ ∉ O := fun h' => h ⟨hu, hc, h'⟩
  have hm : (u * c⁻¹)⁻¹ ∈ O.nonunits := O.inv_mem_nonunits_iff.mpr (Or.inr hn)
  obtain ⟨ha, hmax⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp hm
  refine ⟨_, hmax, ?_⟩
  show c = u * (u * c⁻¹)⁻¹
  field_simp

theorem nat_cast_of_nat_in_valuation_subring (O : ValuationSubring F) (n : ℕ) [n.AtLeastTwo] :
    ((no_index (OfNat.ofNat n : O)) : F) = OfNat.ofNat n :=
  rfl

theorem one_not_in_maximal_ideal_valuation_subring_elliptic_kahler {O : ValuationSubring F} : (1 : O) ∉ IsLocalRing.maximalIdeal O :=
  fun h => (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp h)) isUnit_one

theorem morphism_extension_along_linear_map (O : ValuationSubring F) (t : ℕ) (x y : F)
    (hc : y ^ 2 + x * y = x ^ 3 + 4 * t * x ^ 2 + t * x) (hη : 2 * y + x ≠ 0) :
    good_function_structure_probabilistic_independence_bounds O x (2 * y + x) ∨ good_function_structure_probabilistic_independence_bounds O y (3 * x ^ 2 + 8 * t * x + t - y) ∨
      good_function_structure_probabilistic_independence_bounds O (2 * y + x) (2 * (3 * x ^ 2 + 8 * t * x + t - y) + (2 * y + x)) ∨
      good_function_structure_probabilistic_independence_bounds O (3 * x ^ 2 + 8 * t * x + t - y)
        ((6 * x + 8 * t) * (2 * y + x) - (3 * x ^ 2 + 8 * t * x + t - y)) := by
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨n1, shift_two_3, degree_triple, square_cubic_bound⟩ := hno
  have one_not_in_prime : (1 : O) ∉ IsLocalRing.maximalIdeal O := one_not_in_maximal_ideal_valuation_subring_elliptic_kahler
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hη
    have h2 : y ^ 2 = 0 := by linear_combination hc
    have : y = 0 := pow_eq_zero_iff two_ne_zero |>.mp h2
    simp [this]
  obtain ⟨p1, hp1, e1⟩ := fail hx0 n1
  by_cases h_x_ne_zero : x ∈ O
  · have h_key_input : y ∈ O := by
      by_contra h_key_input
      have hr : y⁻¹ ∈ O.nonunits := O.inv_mem_nonunits_iff.mpr (Or.inr h_key_input)
      obtain ⟨h_inv_two_real_le_one, hrm⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp hr
      have hy0 : y ≠ 0 := by rintro rfl; exact h_key_input O.zero_mem
      have hyr : y * y⁻¹ = 1 := mul_inv_cancel₀ hy0
      have e : (1 : O) = ⟨y⁻¹, h_inv_two_real_le_one⟩ * (-⟨x, h_x_ne_zero⟩ + (⟨x, h_x_ne_zero⟩ ^ 3 + 4 * t * ⟨x, h_x_ne_zero⟩ ^ 2
          + t * ⟨x, h_x_ne_zero⟩) * ⟨y⁻¹, h_inv_two_real_le_one⟩) := by
        apply Subtype.ext
        push_cast [nat_cast_of_nat_in_valuation_subring]
        linear_combination (y⁻¹ ^ 2) * hc - (y * y⁻¹ + 1 + x * y⁻¹) * hyr
      exact one_not_in_prime (by rw [e]; exact Ideal.mul_mem_right _ _ hrm)
    have hy0 : y ≠ 0 := by
      rintro rfl
      have h1 : (p1 : F) = 1 := by
        have : x * 1 = x * p1 := by linear_combination e1
        exact (mul_left_cancel₀ hx0 this).symm
      exact one_not_in_prime (by rw [show (1 : O) = p1 from Subtype.ext (by simp [h1])]; exact hp1)
    obtain ⟨p2, hp2, e2⟩ := fail hy0 shift_two_3
    have xi_ne_zero : 3 * x ^ 2 + 8 * t * x + t - y ≠ 0 := by
      intro h0
      exact degree_triple ⟨hη, by rw [h0]; simpa using hη, by rw [h0]; simp [hη]⟩
    obtain ⟨two_pow_le_ack_three, hp3, eval_rename_sum_inr_eq_aeval_map⟩ := fail hη degree_triple
    obtain ⟨pow_four_le_two_pow, nonneg_eight_m0, bounded_rational_projection_from_linear_map⟩ := fail xi_ne_zero square_cubic_bound
    have hD : (12 * x + 16 * t + 1 : F) = two_pow_le_ack_three - pow_four_le_two_pow + two_pow_le_ack_three * pow_four_le_two_pow := by
      have h0 : (2 * y + x) * (12 * x + 16 * t + 1 - two_pow_le_ack_three + pow_four_le_two_pow - two_pow_le_ack_three * pow_four_le_two_pow) = 0 := by
        linear_combination (1 + (pow_four_le_two_pow : F)) * eval_rename_sum_inr_eq_aeval_map + 2 * bounded_rational_projection_from_linear_map
      have := (mul_eq_zero.mp h0).resolve_left hη
      linear_combination this
    set m := IsLocalRing.maximalIdeal O with hm
    have h_sum_le_height : (12 * (⟨x, h_x_ne_zero⟩ : O) + 16 * t + 1) ∈ m := by
      have : (12 * (⟨x, h_x_ne_zero⟩ : O) + 16 * t + 1) = two_pow_le_ack_three - pow_four_le_two_pow + two_pow_le_ack_three * pow_four_le_two_pow :=
        Subtype.ext (by push_cast [nat_cast_of_nat_in_valuation_subring]; exact hD)
      rw [this]
      exact m.add_mem (m.sub_mem hp3 nonneg_eight_m0) (m.mul_mem_left _ nonneg_eight_m0)
    have hgm : (6 * (⟨x, h_x_ne_zero⟩ : O) ^ 2 + 16 * t * ⟨x, h_x_ne_zero⟩ + ⟨x, h_x_ne_zero⟩ + 2 * t) ∈ m := by
      have : (6 * (⟨x, h_x_ne_zero⟩ : O) ^ 2 + 16 * t * ⟨x, h_x_ne_zero⟩ + ⟨x, h_x_ne_zero⟩ + 2 * t)
          = 2 * ((⟨y, h_key_input⟩ : O) * p2) + ⟨x, h_x_ne_zero⟩ * p1 :=
        Subtype.ext (by push_cast [nat_cast_of_nat_in_valuation_subring]; linear_combination 2 * e2 + e1)
      rw [this]
      exact m.add_mem (m.mul_mem_left _ (m.mul_mem_left _ hp2)) (m.mul_mem_left _ hp1)
    have H_product_rule : (⟨x, h_x_ne_zero⟩ : O) * (4 * ⟨x, h_x_ne_zero⟩ + 1) * (⟨x, h_x_ne_zero⟩ + 4 * t) ∈ m := by
      have : (⟨x, h_x_ne_zero⟩ : O) * (4 * ⟨x, h_x_ne_zero⟩ + 1) * (⟨x, h_x_ne_zero⟩ + 4 * t)
          = ((⟨x, h_x_ne_zero⟩ : O) * p1) * ((⟨x, h_x_ne_zero⟩ : O) * p1) :=
        Subtype.ext (by
          push_cast [nat_cast_of_nat_in_valuation_subring]
          linear_combination -4 * hc + (2 * y + x + x * p1) * e1)
      rw [this]
      exact m.mul_mem_right _ (m.mul_mem_left _ hp1)
    have hpr : m.IsPrime := (IsLocalRing.maximalIdeal.isMaximal O).isPrime
    generalize (⟨x, h_x_ne_zero⟩ : O) = X at h_sum_le_height hgm H_product_rule
    generalize ((t : ℕ) : O) = T at h_sum_le_height hgm H_product_rule
    rcases hpr.mem_or_mem H_product_rule with h | h
    · rcases hpr.mem_or_mem h with h | h
      · apply one_not_in_prime
        rw [show (1 : O) = (12 * X + 16 * T + 1) - 8 * (6 * X ^ 2 + 16 * T * X + X + 2 * T)
            + X * (48 * X + 128 * T - 4) by ring]
        exact m.add_mem (m.sub_mem h_sum_le_height (m.mul_mem_left _ hgm)) (m.mul_mem_right _ h)
      · apply one_not_in_prime
        rw [show (1 : O) = (4 * X + 1) + 2 * X * (16 * (6 * X ^ 2 + 16 * T * X + X + 2 * T)
            - (4 * X + 1) * (6 * (4 * X + 1) + 64 * T - 8) + 2 * (12 * X + 16 * T + 1)
            - 6 * (4 * X + 1)) by ring]
        exact m.add_mem h (m.mul_mem_left _ (m.sub_mem (m.add_mem (m.sub_mem
          (m.mul_mem_left _ hgm) (m.mul_mem_right _ h)) (m.mul_mem_left _ h_sum_le_height))
          (m.mul_mem_left _ h)))
    · apply one_not_in_prime
      rw [show (1 : O) = ((12 * X + 16 * T + 1) - 12 * (X + 4 * T))
          * ((12 * X + 16 * T + 1) - 12 * (X + 4 * T))
          - 32 * ((6 * X ^ 2 + 16 * T * X + X + 2 * T)
            - (X + 4 * T) * (6 * (X + 4 * T) - 32 * T + 1)) by ring]
      exact m.sub_mem (m.mul_mem_right _ (m.sub_mem h_sum_le_height (m.mul_mem_left _ h)))
        (m.mul_mem_left _ (m.sub_mem hgm (m.mul_mem_right _ h)))
  · have hs : x⁻¹ ∈ O.nonunits := O.inv_mem_nonunits_iff.mpr (Or.inr h_x_ne_zero)
    obtain ⟨h_remainder_10, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp hs
    have hxs : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    have hy0 : y ≠ 0 := by
      rintro rfl
      have hc0 : (0 : F) = x ^ 3 + 4 * t * x ^ 2 + t * x := by linear_combination hc
      have e : (1 : O) = ⟨x⁻¹, h_remainder_10⟩ * (-4 * t - t * ⟨x⁻¹, h_remainder_10⟩) := by
        apply Subtype.ext
        push_cast [nat_cast_of_nat_in_valuation_subring]
        linear_combination (-(x⁻¹) ^ 3) * hc0 + (-4 * x⁻¹ ^ 2 * t * x - x⁻¹ ^ 2 * t
          - x⁻¹ ^ 2 * x ^ 2 - 4 * x⁻¹ * t - x⁻¹ * x - 1) * hxs
      exact one_not_in_prime (by rw [e]; exact Ideal.mul_mem_right _ _ aeval_homogeneous_scaling_span_integrality_transcendence)
    obtain ⟨q, hq, e2⟩ := fail hy0 shift_two_3
    have h1 : x ^ 2 * ((p1 : F) ^ 2 - 1) = 4 * x ^ 3 + 16 * t * x ^ 2 + 4 * t * x := by
      linear_combination (-(2 * y + x + x * p1)) * e1 + 4 * hc
    have h2 : 4 * x = (p1 : F) ^ 2 - 1 - 16 * t - 4 * t * x⁻¹ := by
      linear_combination (-(x⁻¹) ^ 2) * h1 + ((p1 : F) ^ 2 * x⁻¹ * x + p1 ^ 2
        - 16 * x⁻¹ * t * x - 4 * x⁻¹ * t - 4 * x⁻¹ * x ^ 2 - x⁻¹ * x - 16 * t - 4 * x - 1) * hxs
    have h3 : 6 * x + 16 * t + 2 * t * x⁻¹ = ((p1 : F) - 1) * (1 + q) := by
      linear_combination 2 * x⁻¹ * e2 + x⁻¹ * (1 + (q : F)) * e1
        + ((p1 : F) * q + p1 - q - 16 * t - 6 * x - 1) * hxs
    have h4 : (1 : F) = x⁻¹ * (-8 * t - 4 * t * ((p1 : F) ^ 2 - 1 - 16 * t - 4 * t * x⁻¹))
        + p1 * (3 * p1 - 2 - 2 * q) + q * 2 := by
      linear_combination (3 - 4 * t * x⁻¹) * h2 - 2 * h3 + 16 * t * hxs
    have e : (1 : O) = ⟨x⁻¹, h_remainder_10⟩ * (-8 * t - 4 * t * (p1 ^ 2 - 1 - 16 * t - 4 * t * ⟨x⁻¹, h_remainder_10⟩))
        + p1 * (3 * p1 - 2 - 2 * q) + q * 2 := by
      apply Subtype.ext
      push_cast [nat_cast_of_nat_in_valuation_subring]
      linear_combination h4
    set m := IsLocalRing.maximalIdeal O
    exact one_not_in_prime (by
      rw [e]
      exact m.add_mem (m.add_mem (m.mul_mem_right _ aeval_homogeneous_scaling_span_integrality_transcendence) (m.mul_mem_right _ hp1))
        (m.mul_mem_right _ hq))

theorem kaehler_differential_ratio_on_elliptic_curve (K : Type) [Field K] [Algebra K F] (t : ℕ) (x y : F)
    (hc : y ^ 2 + x * y = x ^ 3 + 4 * t * x ^ 2 + t * x) :
    (2 * y + x) • D K F y = (3 * x ^ 2 + 8 * t * x + t - y) • D K F x := by
  have h := congrArg (D K F) hc
  have h4 : D K F (4 : F) = 0 := by simpa using (D K F).map_natCast 4
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_natCast, h4,
    smul_zero, add_zero] at h
  linear_combination (norm := module) h

theorem kaehler_differential_simplified_form (K : Type) [Field K] [Algebra K F] (O : ValuationSubring F) (u c : F)
    (ω : KaehlerDifferential K F) (hg : good_function_structure_probabilistic_independence_bounds O u c) (hd : D K F u = c • ω) :
    ∃ a ∈ O, ∃ v : Fˣ, ω = a • (v : F)⁻¹ • D K F v := by
  obtain ⟨hu, hc, hO⟩ := hg
  refine ⟨u * c⁻¹, hO, Units.mk0 u hu, ?_⟩
  rw [Units.val_mk0, hd, smul_smul, smul_smul]
  rw [show u * c⁻¹ * u⁻¹ * c = 1 by field_simp, one_smul]

end valuation_subring_elliptic_kahler

theorem valuation_subring_elliptic_kahler : derivative_valuation_divisibility := by
  intro K F _ _ _ O t x y hc
  unfold elliptic_curve_relation at hc
  by_cases hη : 2 * y + x = 0
  · exact ⟨0, O.zero_mem, 1, by simp [hη]⟩
  have h2 : D K F (2 : F) = 0 := by simpa using (D K F).map_natCast 2
  have h3 : D K F (3 : F) = 0 := by simpa using (D K F).map_natCast 3
  have z_sub_x_ne_zero : D K F (8 : F) = 0 := by simpa using (D K F).map_natCast 8
  set ω := (2 * y + x)⁻¹ • D K F x with hω
  have hdx : D K F x = (2 * y + x) • ω := by
    rw [hω, smul_smul, mul_inv_cancel₀ hη, one_smul]
  have hdy : D K F y = (3 * x ^ 2 + 8 * t * x + t - y) • ω := by
    have hr := bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.valuation_subring_elliptic_kahler.kaehler_differential_ratio_on_elliptic_curve K t x y hc
    calc D K F y = (2 * y + x)⁻¹ • ((2 * y + x) • D K F y) := by
          rw [smul_smul, inv_mul_cancel₀ hη, one_smul]
      _ = (3 * x ^ 2 + 8 * t * x + t - y) • ω := by
          rw [hr, hω, smul_smul, smul_smul, mul_comm]
  have h_cond_4 : D K F (2 * y + x) = (2 * (3 * x ^ 2 + 8 * t * x + t - y) + (2 * y + x)) • ω := by
    simp only [map_add, Derivation.leibniz, h2, smul_zero, add_zero]
    rw [hdy, hdx]
    module
  have h_log_bound_30 : D K F (3 * x ^ 2 + 8 * t * x + t - y)
      = ((6 * x + 8 * t) * (2 * y + x) - (3 * x ^ 2 + 8 * t * x + t - y)) • ω := by
    simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
      Derivation.map_natCast, h3, z_sub_x_ne_zero, smul_zero, add_zero]
    rw [hdy, hdx]
    module
  rcases bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.valuation_subring_elliptic_kahler.morphism_extension_along_linear_map O t x y hc hη with h | h | h | h
  · exact bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.valuation_subring_elliptic_kahler.kaehler_differential_simplified_form K O _ _ ω h hdx
  · exact bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.valuation_subring_elliptic_kahler.kaehler_differential_simplified_form K O _ _ ω h hdy
  · exact bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.valuation_subring_elliptic_kahler.kaehler_differential_simplified_form K O _ _ ω h h_cond_4
  · exact bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems.valuation_subring_elliptic_kahler.kaehler_differential_simplified_form K O _ _ ω h h_log_bound_30

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
