module
public import Proofs.integral_lift_descent_bounds
public import Proofs.log_height_bounds
public import Proofs.number_field_adjoin_bound
public import Proofs.embedding_generating_set
public import Proofs.nonvanishing_combination_count
public import Proofs.primitive_element_criterion
public import Proofs.integral_discriminant_bound
public import Proofs.height_sum_bounds
public import Proofs.bounded_polynomial_height

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Height Real bounded_height_framework.V.algebraic_independence_bounding

namespace discriminant_log_height_bounds

private theorem log_height_eq_finrank_times_height {F : Type} [Field F] [NumberField F] (x : F) :
    logHeight₁ x = finrank ℚ F * diophantine_approximation_height_bounds.ht x := by
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold diophantine_approximation_height_bounds.ht
  field_simp

private theorem frame_growth_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

private theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) {m n : ℕ} (h : m ≤ n) :
    G^[m] b ≤ G^[n] b := by
  have reduce_polynomial_identity_to_S : ∀ k, G^[k] b ≤ G^[k + 1] b := by
    intro k
    induction k with
    | zero => exact (Nat.le_add_right b 2).trans (frame_growth_lower_bound hG b)
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' G (k + 1)]
      exact hG.1 ih
  exact monotone_nat_of_le_succ reduce_polynomial_identity_to_S h

private theorem double_iterate_lower_bound_discriminant_log_height_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {d : ℕ} (hd : 1 ≤ d) :
    7 * d ^ 7 ≤ G (G d) := by
  set y := G d with hy
  have hdy : d + 2 ≤ y := frame_growth_lower_bound hG d
  have h_exp_lower_bound : 3 ^ 3 ≤ y :=
    (Nat.pow_le_pow_left (by omega) 3).trans
      ((Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ d + 2)).trans (hG.2 d))
  have z_sub_x_ne_zero : (y + 2) ^ 8 ≤ G y :=
    (Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ y + 2)).trans (hG.2 y)
  have h7 : 7 * d ^ 7 ≤ (y + 2) * (y + 2) ^ 7 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 7)
  calc 7 * d ^ 7 ≤ (y + 2) * (y + 2) ^ 7 := h7
    _ = (y + 2) ^ 8 := by ring
    _ ≤ G y := z_sub_x_ne_zero

private theorem triple_iterate_exponential_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b : ℕ} (hb : 1 ≤ b) :
    3 ^ (10 * b ^ 4) ≤ G^[3] b := by
  have is_match_at : G^[3] b = G (G (G b)) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [is_match_at]
  set y := G b with hy
  set w := G y with hw
  have hby : b + 2 ≤ y := frame_growth_lower_bound hG b
  have h_exp_lower_bound : 3 ^ 3 ≤ y :=
    (Nat.pow_le_pow_left (by omega) 3).trans
      ((Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ b + 2)).trans (hG.2 b))
  have y_plus_two_pow : (y + 2) ^ 5 ≤ w :=
    (Nat.pow_le_pow_right (by omega) (by omega : 5 ≤ y + 2)).trans (hG.2 y)
  have h_bound_11 : 10 * b ^ 4 ≤ w := by
    have h4 : 10 * b ^ 4 ≤ (y + 2) * (y + 2) ^ 4 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 4)
    calc 10 * b ^ 4 ≤ (y + 2) * (y + 2) ^ 4 := h4
      _ = (y + 2) ^ 5 := by ring
      _ ≤ w := y_plus_two_pow
  have h_vanishing_lift : 1 ≤ b ^ 4 := Nat.one_le_pow _ _ hb
  have h_decomp_5 : 3 ≤ w + 2 := by omega
  calc 3 ^ (10 * b ^ 4) ≤ 3 ^ (w + 2) :=
        Nat.pow_le_pow_right (by norm_num) (h_bound_11.trans (Nat.le_add_right w 2))
    _ ≤ (w + 2) ^ (w + 2) := Nat.pow_le_pow_left h_decomp_5 _
    _ ≤ G w := hG.2 w

private theorem discriminant_log_bound_discriminant_log_height_bounds (F : Type) [Field F] [NumberField F] (S : Set F) (J : ℝ)
    (left_kernel_of_one_minus_eps : 1 ≤ J) (hS : ∀ t ∈ S, logHeight₁ t ≤ J) (hgen : IntermediateField.adjoin ℚ S = ⊤) :
    Real.log |(discr F : ℝ)| ≤
      (2 * ((finrank ℚ F : ℝ) - 1) * ((finrank ℚ F : ℝ) + 1) *
        ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) +
          (finrank ℚ F : ℝ) ^ 2 * Real.log 2) * J := by
  obtain ⟨T, hTS, hTcard, h_span_witness⟩ := bounded_height_framework.height_conjectures_and_cross_ratio.finite_basis_extraction_alias F S hgen
  obtain ⟨c, hc, theta_property⟩ := bounded_height_framework.height_conjectures_and_cross_ratio.main_theorem_28
    bounded_height_framework.height_conjectures_and_cross_ratio.nonvanishing_linear_combination_count_statement bounded_height_framework.height_conjectures_and_cross_ratio.primitive_element_criterion_height_conjectures_and_cross_ratio_3 F T h_span_witness
  obtain ⟨n, hn, hnle, h_is_integral_9⟩ := exists_nat_le_mulHeight₁ (∑ t ∈ T, (c t : F) * t)
  have hθ := bounded_height_framework.height_conjectures_and_cross_ratio.log_height_nat_bounds.log_height_linear_combination_bound_log_height_nat_bounds F T c J left_kernel_of_one_minus_eps
    (fun t ht => hS t (hTS ht)) hc hTcard
  have hα := bounded_height_framework.height_conjectures_and_cross_ratio.log_height_nat_bounds.log_height_nat_mul_element_bound F _ n hn hnle
  have h1 := bounded_height_framework.height_conjectures_and_cross_ratio.discriminant_lower_bound_holds F _ h_is_integral_9
    (bounded_height_framework.height_conjectures_and_cross_ratio.log_height_nat_bounds.adjoin_preserved_by_nat_mul F _ n hn theta_property)
  have h2 := bounded_height_framework.height_conjectures_and_cross_ratio.bundle_height_module F ((n : F) * ∑ t ∈ T, (c t : F) * t)
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have nonvanishing_log_representation := (Real.log_le_log hdisc h1).trans h2
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := zero_le_one.trans left_kernel_of_one_minus_eps
  have hpos := zero_le_logHeight₁ (∑ t ∈ T, (c t : F) * t)
  have hA : 2 * ((finrank ℚ F : ℝ) - 1) * logHeight₁ ((n : F) * ∑ t ∈ T, (c t : F) * t) ≤
      2 * ((finrank ℚ F : ℝ) - 1) * ((finrank ℚ F : ℝ) + 1) *
        ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J := by
    have h3 : 0 ≤ 2 * ((finrank ℚ F : ℝ) - 1) := by linarith
    calc _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          logHeight₁ (∑ t ∈ T, (c t : F) * t)) := mul_le_mul_of_nonneg_left hα h3
      _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          (((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J)) := by gcongr
      _ = _ := by ring
  have hB : (finrank ℚ F : ℝ) ^ 2 * Real.log 2 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.log 2 * J :=
    le_mul_of_one_le_right (by positivity) left_kernel_of_one_minus_eps
  nlinarith

private theorem polynomial_inequality_d7 (d : ℝ) (hd : 1 ≤ d) :
    (2 * (d - 1) * (d + 1) * (d ^ 2 + d ^ 4 + d) + d ^ 2 * Real.log 2) * d ≤ 7 * d ^ 7 := by
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_sq_le_pow4 : d ^ 2 ≤ d ^ 4 := pow_le_pow_right₀ hd (by norm_num)
  have one_minus_s_sq : d ≤ d ^ 4 := by simpa using pow_le_pow_right₀ hd (by norm_num : 1 ≤ 4)
  have ha : (d - 1) * (d + 1) ≤ d ^ 2 := by nlinarith
  have ha0 : 0 ≤ (d - 1) * (d + 1) := by nlinarith
  have hb : d ^ 2 + d ^ 4 + d ≤ 3 * d ^ 4 := by linarith
  have corollary_Q : 0 ≤ d ^ 2 + d ^ 4 + d := by positivity
  have hab := mul_le_mul ha hb corollary_Q (by positivity)
  have h_fact_dvd : d ^ 3 ≤ d ^ 7 := pow_le_pow_right₀ hd (by norm_num)
  have moller_character_formula : 0 ≤ d := by linarith
  have hl : d ^ 2 * Real.log 2 * d ≤ d ^ 3 := by
    have : d ^ 2 * Real.log 2 * d = d ^ 3 * Real.log 2 := by ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) nonvanishing_log_representation
  calc (2 * (d - 1) * (d + 1) * (d ^ 2 + d ^ 4 + d) + d ^ 2 * Real.log 2) * d
      = 2 * d * ((d - 1) * (d + 1) * (d ^ 2 + d ^ 4 + d)) + d ^ 2 * Real.log 2 * d := by ring
    _ ≤ 2 * d * (d ^ 2 * (3 * d ^ 4)) + d ^ 3 := by gcongr
    _ ≤ 2 * d * (d ^ 2 * (3 * d ^ 4)) + d ^ 7 := by linarith
    _ = 7 * d ^ 7 := by ring

private theorem discriminant_log_bound_via_G {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (F : Type) [Field F] [NumberField F]
    (T : Set F) (H : ℝ) (hT : IntermediateField.adjoin ℚ T = ⊤) (hH : 0 ≤ H)
    (hx : ∀ x ∈ T, diophantine_approximation_height_bounds.ht x ≤ H) :
    Real.log |(discr F : ℝ)| ≤ (G (G (finrank ℚ F)) : ℝ) * (1 + H) := by
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have left_kernel_of_one_minus_eps : 1 ≤ (finrank ℚ F : ℝ) * (1 + H) := by nlinarith
  have hS : ∀ t ∈ T, logHeight₁ t ≤ (finrank ℚ F : ℝ) * (1 + H) := fun t ht => by
    rw [log_height_eq_finrank_times_height]
    have := hx t ht
    nlinarith
  have h1 := discriminant_log_bound_discriminant_log_height_bounds F T _ left_kernel_of_one_minus_eps hS hT
  have h2 := polynomial_inequality_d7 (finrank ℚ F : ℝ) moller_column_decomposition
  have h3 : (7 : ℝ) * (finrank ℚ F : ℝ) ^ 7 ≤ (G (G (finrank ℚ F)) : ℝ) := by
    exact_mod_cast double_iterate_lower_bound_discriminant_log_height_bounds hG Module.finrank_pos
  have one_le_h : 0 ≤ 1 + H := by linarith
  calc Real.log |(discr F : ℝ)| ≤ _ := h1
    _ = ((2 * ((finrank ℚ F : ℝ) - 1) * ((finrank ℚ F : ℝ) + 1) *
        ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) +
          (finrank ℚ F : ℝ) ^ 2 * Real.log 2) * finrank ℚ F) * (1 + H) := by ring
    _ ≤ (G (G (finrank ℚ F)) : ℝ) * (1 + H) :=
      mul_le_mul_of_nonneg_right (h2.trans h3) one_le_h


private theorem bounded_height_set_encard_bound (F : Type) [Field F] [NumberField F] (H : ℕ) :
    {x : F | diophantine_approximation_height_bounds.ht x ≤ H}.encard ≤
      (⌊Real.exp ((finrank ℚ F : ℝ) * H)⌋₊ *
        (2 * (⌈max (Real.exp ((finrank ℚ F : ℝ) * H) * Real.exp ((finrank ℚ F : ℝ) * H)) 1 ^
          finrank ℚ F * ((finrank ℚ F).choose (finrank ℚ F / 2) : ℝ)⌉).toNat + 1) ^
            (finrank ℚ F + 1) * finrank ℚ F : ℕ) := by
  classical
  set B : ℝ := (finrank ℚ F : ℝ) * H with hB
  set M : ℤ := ⌈max (Real.exp B * Real.exp B) 1 ^ finrank ℚ F *
    ((finrank ℚ F).choose (finrank ℚ F / 2) : ℝ)⌉ with hM
  set S : Finset F := (Finset.Icc 1 ⌊Real.exp B⌋₊ ×ˢ
    bounded_height_framework.V.main_estimates_and_descent.bounded_integer_polynomials_bounded_polynomial_height (finrank ℚ F) M).biUnion
      fun q => (q.2.map (algebraMap ℤ F)).roots.toFinset.image fun w => w / (q.1 : F)
  have hsub : {x : F | diophantine_approximation_height_bounds.ht x ≤ H} ⊆ S := fun z hz => by
    have hz' : logHeight₁ z ≤ B := by
      rw [log_height_eq_finrank_times_height, hB]
      have h_trace_eq_2 : diophantine_approximation_height_bounds.ht z ≤ H := hz
      exact mul_le_mul_of_nonneg_left h_trace_eq_2 (Nat.cast_nonneg _)
    obtain ⟨n, hn, p, hp, h_z_pow_eq⟩ := bounded_height_framework.V.main_estimates_and_descent.algebraic_integer_root_representation hz'
    exact Finset.mem_biUnion.2 ⟨(n, p), Finset.mem_product.2 ⟨hn, hp⟩, h_z_pow_eq⟩
  have hcard : S.card ≤ ⌊Real.exp B⌋₊ * (2 * M.toNat + 1) ^ (finrank ℚ F + 1) * finrank ℚ F := by
    refine Finset.card_biUnion_le.trans ?_
    have hq : ∀ q ∈ Finset.Icc 1 ⌊Real.exp B⌋₊ ×ˢ bounded_height_framework.V.main_estimates_and_descent.bounded_integer_polynomials_bounded_polynomial_height (finrank ℚ F) M,
        ((q.2.map (algebraMap ℤ F)).roots.toFinset.image fun w => w / (q.1 : F)).card ≤
          finrank ℚ F := fun q hq => by
      refine Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ?_)
      exact (Polynomial.card_roots' _).trans ((Polynomial.natDegree_map_le).trans
        (bounded_height_framework.V.main_estimates_and_descent.bounded_integer_polynomials_degree_le (Finset.mem_product.1 hq).2))
    refine (Finset.sum_le_sum hq).trans ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (bounded_height_framework.V.main_estimates_and_descent.bounded_integer_polynomials_card_bound_bounded_polynomial_height _ _))
  calc {x : F | diophantine_approximation_height_bounds.ht x ≤ H}.encard ≤ (S : Set F).encard := Set.encard_le_encard hsub
    _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
    _ ≤ _ := by exact_mod_cast hcard

private theorem exp_le_three_pow_discriminant_log_height_bounds (n : ℕ) : Real.exp n ≤ (3 : ℝ) ^ n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le n

private theorem count_scaled (d H : ℕ) (hd : 1 ≤ d) :
    ⌊Real.exp ((d : ℝ) * H)⌋₊ *
        (2 * (⌈max (Real.exp ((d : ℝ) * H) * Real.exp ((d : ℝ) * H)) 1 ^ d *
          (d.choose (d / 2) : ℝ)⌉).toNat + 1) ^ (d + 1) * d ≤ 3 ^ (10 * (d + H) ^ 4) := by
  have he : Real.exp ((d : ℝ) * H) ≤ ((3 ^ (d * H) : ℕ) : ℝ) := by
    have := exp_le_three_pow_discriminant_log_height_bounds (d * H)
    push_cast at this ⊢
    exact this
  have h_floor_le : ⌊Real.exp ((d : ℝ) * H)⌋₊ ≤ 3 ^ (d * H) := by
    have := Nat.floor_le_floor (R := ℝ) he
    rwa [Nat.floor_natCast] at this
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ Real.exp ((d : ℝ) * H) * Real.exp ((d : ℝ) * H) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (Real.one_le_exp (by positivity))
  have finrank_eq_2 : max (Real.exp ((d : ℝ) * H) * Real.exp ((d : ℝ) * H)) 1 ^ d *
      (d.choose (d / 2) : ℝ) ≤ (((3 ^ (d * H) * 3 ^ (d * H)) ^ d * 2 ^ d : ℕ) : ℝ) := by
    rw [max_eq_left house_one_le_one_house_function_and_theta_polynomials]
    have hc : (d.choose (d / 2) : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_le_two_pow d (d / 2)
    have hp : (Real.exp ((d : ℝ) * H) * Real.exp ((d : ℝ) * H)) ^ d ≤
        (((3 ^ (d * H) * 3 ^ (d * H)) ^ d : ℕ) : ℝ) := by
      push_cast
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul (by exact_mod_cast he) (by exact_mod_cast he) (by positivity) (by positivity)) d
    push_cast at hc hp ⊢
    exact mul_le_mul hp hc (by positivity) (by positivity)
  have hM : (⌈max (Real.exp ((d : ℝ) * H) * Real.exp ((d : ℝ) * H)) 1 ^ d *
      (d.choose (d / 2) : ℝ)⌉).toNat ≤ 3 ^ (2 * d * H * d + d) := by
    have h1 : (⌈max (Real.exp ((d : ℝ) * H) * Real.exp ((d : ℝ) * H)) 1 ^ d *
        (d.choose (d / 2) : ℝ)⌉).toNat ≤ (3 ^ (d * H) * 3 ^ (d * H)) ^ d * 2 ^ d := by
      rw [Int.toNat_le]
      exact Int.ceil_le.2 (by exact_mod_cast finrank_eq_2)
    have h2 : (3 ^ (d * H) * 3 ^ (d * H)) ^ d * 2 ^ d ≤ 3 ^ (2 * d * H * d + d) := by
      rw [← pow_add, ← pow_mul, pow_add]
      refine Nat.mul_le_mul (le_of_eq ?_) (Nat.pow_le_pow_left (by norm_num) d)
      ring_nf
    exact h1.trans h2
  set m := (⌈max (Real.exp ((d : ℝ) * H) * Real.exp ((d : ℝ) * H)) 1 ^ d *
      (d.choose (d / 2) : ℝ)⌉).toNat
  have hm : 2 * m + 1 ≤ 3 ^ (2 * d * H * d + d + 1) := by
    have : 1 ≤ 3 ^ (2 * d * H * d + d) := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega
  have h_poly_expr : d ≤ 3 ^ d := (Nat.lt_pow_self (by norm_num)).le
  have exp_nilpotent_intertiner : d * H + (2 * d * H * d + d + 1) * (d + 1) + d ≤ 10 * (d + H) ^ 4 := by
    have hb : 1 ≤ d + H := by omega
    have hdb : d ≤ d + H := Nat.le_add_right d H
    have h_second_component_10 : H ≤ d + H := Nat.le_add_left H d
    have ceiling_quotient_formula : d * H ≤ (d + H) ^ 4 := by
      calc d * H ≤ (d + H) * (d + H) := Nat.mul_le_mul hdb h_second_component_10
        _ = (d + H) ^ 2 := by ring
        _ ≤ (d + H) ^ 4 := Nat.pow_le_pow_right hb (by norm_num)
    have degree_formula_local_embedding_approximation : d * H * d * d ≤ (d + H) ^ 4 := by
      calc d * H * d * d ≤ (d + H) * (d + H) * (d + H) * (d + H) := by gcongr
        _ = (d + H) ^ 4 := by ring
    have unit_shift_lemma : d * H * d ≤ (d + H) ^ 4 := by
      calc d * H * d ≤ (d + H) * (d + H) * (d + H) := by gcongr
        _ = (d + H) ^ 3 := by ring
        _ ≤ (d + H) ^ 4 := Nat.pow_le_pow_right hb (by norm_num)
    have pair_four_eq_neg : d * d ≤ (d + H) ^ 4 := by
      calc d * d ≤ (d + H) * (d + H) := by gcongr
        _ = (d + H) ^ 2 := by ring
        _ ≤ (d + H) ^ 4 := Nat.pow_le_pow_right hb (by norm_num)
    have pair_five_eq_inv : d ≤ (d + H) ^ 4 := hdb.trans (Nat.le_self_pow (by norm_num) _)
    have bounded_isotropic_set_cardinality : 1 ≤ (d + H) ^ 4 := Nat.one_le_pow _ _ hb
    nlinarith
  calc _ ≤ 3 ^ (d * H) * (3 ^ (2 * d * H * d + d + 1)) ^ (d + 1) * 3 ^ d := by
        gcongr
    _ = 3 ^ (d * H + (2 * d * H * d + d + 1) * (d + 1) + d) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 3 ^ (10 * (d + H) ^ 4) := Nat.pow_le_pow_right (by norm_num) exp_nilpotent_intertiner

end discriminant_log_height_bounds

open discriminant_log_height_bounds in
theorem lift_implies_discriminant_height_bound_heights_valuations_kahler_2 : discriminant_log_height_bounds := by
  intro G G' hL F _ _
  obtain ⟨hG, hG'⟩ := hL
  refine ⟨fun T H hT hH hx => ?_, fun H => ?_⟩
  · have h1 := discriminant_log_bound_via_G hG F T H hT hH hx
    have h2 : (G (G (finrank ℚ F)) : ℝ) ≤ G' (finrank ℚ F) := by
      exact_mod_cast (iterate_monotone_teichmuller_lift_construction_3 hG (finrank ℚ F) (by norm_num : 2 ≤ 99)).trans (hG' _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by linarith))
  · have hb : 1 ≤ finrank ℚ F + H := le_add_right Module.finrank_pos
    refine (bounded_height_set_encard_bound F H).trans ?_
    have h1 := count_scaled (finrank ℚ F) H Module.finrank_pos
    have h2 := (triple_iterate_exponential_bound hG hb).trans
      ((iterate_monotone_teichmuller_lift_construction_3 hG (finrank ℚ F + H) (by norm_num : 3 ≤ 99)).trans (hG' _))
    exact_mod_cast h1.trans h2

end valuation_height_bounds_4.heights_valuations_kahler
