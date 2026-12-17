module

public import Proofs.lattice_prime_log_bound
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.Combinatorics.Pigeonhole
public import Proofs.prime_ideal_factorization
public import Proofs.ceiling_floor_bound
public import Proofs.log_growth_prime_bound

@[expose] public section

namespace additive_combinatorics_sieve

open Filter NumberField frame_prop_condition


variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

def prime_ideal_approximation_property_additive_combinatorics_sieve (m₀ : ℕ) (C ζ : ℝ) (Y : ℕ) (S : Finset ℕ) (𝔞 : Ideal (𝓞 L)) (H : 𝓞 L)
    (𝔓 : ℕ → Ideal (𝓞 L)) : Prop :=
  𝔞.IsPrime ∧ Ideal.absNorm 𝔞 = Y ∧ Y ∈ totally_split_primes_set L ∧
    (∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x) ∧
    (∀ φ : L →+* ℂ, (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ C * ‖φ (H : L)‖ ∧
      ‖φ (H : L)‖ ≤ C * (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L)) ∧
    ∀ P ∈ S, P ∈ totally_split_primes_set L ∧ Y < P ∧ (P : ℝ) ≤ Y * (1 + ζ) ∧
      𝔓 P ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ H ∉ 𝔓 P ∧
      ∃ w : 𝓞 L, house (w : L) ≤ ζ * (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ∧
        H + (m₀ : 𝓞 L) * w ∈ 𝔓 P ∧ H + (m₀ : 𝓞 L) * w ∉ 𝔓 P ^ 2

theorem asymptotic_ideal_existence {A : ℝ} (hA : 0 < A) :
    ∃ (B C : ℝ) (m₀ : ℕ), 0 < C ∧ 0 < m₀ ∧ ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * Module.finrank ℚ L))) ≤ ζ → ζ ≤ 1 → ∃ (Y : ℕ) (S : Finset ℕ) (𝔞 : Ideal (𝓞 L)) (H : 𝓞 L)
        (𝔓 : ℕ → Ideal (𝓞 L)), x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ m₀ < Y ∧
          prime_ideal_approximation_property_additive_combinatorics_sieve L m₀ C ζ Y S 𝔞 H 𝔓 ∧
          ζ ^ (Module.finrank ℚ L + 1) * Y / C ≤ ∑ P ∈ S, Real.log P := by
  classical
  set d := Module.finrank ℚ L with d_finrank
  have hd : 0 < d := Module.finrank_pos
  obtain ⟨cg, analytic_group_data, hcg, strong_kernel_prop, hgen⟩ := galois_element_existence L
  set m₀ : ℕ := Nat.factorial ⌈analytic_group_data⌉₊ with hm₀
  have hm : 0 < m₀ := Nat.factorial_pos _
  have hm' : (0 : ℝ) < m₀ := by exact_mod_cast hm
  choose! h_choice_2 h_gen_prop h_witness_21 h_ratio_well_def using hgen
  have kernel_nonzero_2 : Ideal.span {(m₀ : 𝓞 L)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hm.ne'
  haveI : Finite (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) := Ideal.finiteQuotientOfFreeOfNeBot _ kernel_nonzero_2
  letI : Fintype (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) := Fintype.ofFinite _
  set q : ℕ := Fintype.card (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) with hq
  have zero_character_bounded_denominator : 0 < q := Fintype.card_pos
  set K : ℝ := q * (3 * (8 * analytic_group_data / m₀ + 3) ^ d) with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨B, c, hc, h_ball_bound_2⟩ := exists_prime_sum_log_bound L hA
  set C : ℝ := max (max (4 * K / c) (1 / cg)) analytic_group_data with hC
  have nonarch_absval_prop : 4 * K / c ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have inv_cg_le_c : 1 / cg ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have intro_hypothesis_4 : analytic_group_data ≤ C := le_max_right _ _
  have valuation_compat_3 : 0 < C := lt_of_lt_of_le strong_kernel_prop intro_hypothesis_4
  refine ⟨B + 1, C, m₀, valuation_compat_3, hm, ?_⟩
  filter_upwards [h_ball_bound_2, log_growth_bound_prime_ideal_approximation hA (by positivity : (0 : ℝ) < c / (2 * K)) hd,
    eventually_ge_atTop 2, (tendsto_rpow_atTop hA).eventually_gt_atTop (m₀ : ℝ)]
    with x hx nonvanishing_log_representation hx2 hxm
  intro ζ hζ hζ1
  obtain ⟨Y₀, h_y0_exists, h_y_zero, hsum⟩ := hx
  have hx0 : 0 < x := by linarith
  have zeta_nonneg : 0 < ζ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hζ
  have h_y_pos : 0 < Y₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_y0_exists
  set s : ℝ := m₀ * ζ * Y₀ ^ ((1 : ℝ) / d) / 2 with hs
  have hs0 : 0 < s := by positivity
  set N : ℕ := ⌈analytic_group_data * (2 * Y₀) ^ ((1 : ℝ) / d) / s⌉₊ with hN
  set T : Finset ℕ := (Finset.Icc ⌈Y₀⌉₊ ⌊2 * Y₀⌋₊).filter (· ∈ totally_split_primes_set L) with hT
  have hTm : ∀ P ∈ T, P ∈ totally_split_primes_set L ∧ Y₀ ≤ P ∧ (P : ℝ) ≤ 2 * Y₀ := by
    intro P hP
    rw [hT, Finset.mem_filter, Finset.mem_Icc] at hP
    exact ⟨hP.2, Nat.ceil_le.mp hP.1.1, (Nat.le_floor_iff (by positivity)).mp hP.1.2⟩
  set key : ℕ → (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) × (InfinitePlace L → ℤ × ℤ) × ℕ := fun P =>
    (Ideal.Quotient.mk _ (h_witness_21 P), lattice_rounding_map s ((h_witness_21 P : 𝓞 L) : L), ⌊(P : ℝ) / (ζ * Y₀)⌋₊) with v_le_bound_expr
  set keys := (Finset.univ : Finset (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)})) ×ˢ
    (bounded_lattice_finset (K := L) N ×ˢ Finset.range (⌊2 / ζ⌋₊ + 1)) with h_box_3
  have hmaps : ∀ P ∈ T, key P ∈ keys := by
    intro P hP
    obtain ⟨hPs, -, hP2⟩ := hTm P hP
    have integer_primitive := h_ratio_well_def P hPs
    have hh : house ((h_witness_21 P : 𝓞 L) : L) ≤ analytic_group_data * (2 * Y₀) ^ ((1 : ℝ) / d) := by
      rw [additive_combinatorics_sieve.house_bound_iff_embedding_bound (by positivity)]
      intro σ
      refine (integer_primitive.2.2.2.2.2 σ).2.trans ?_
      gcongr
    have height_product_bound_height_invariance_and_dependence := bounded_house_in_lattice_finset (R := analytic_group_data * (2 * Y₀) ^ ((1 : ℝ) / d)) hs0 hh
    rw [h_box_3, v_le_bound_expr]
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨height_product_bound_height_invariance_and_dependence, ?_⟩
    rw [Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    rw [div_le_div_iff₀ (by positivity) zeta_nonneg]
    nlinarith
  have hcard : (keys.card : ℝ) ≤ K / ζ ^ (d + 1) := by
    have h1 : keys.card = q * ((2 * N + 1) ^ d * (⌊2 / ζ⌋₊ + 1)) := by
      rw [h_box_3, Finset.card_product, Finset.card_product, Finset.card_univ, lattice_finset_cardinality,
        Finset.card_range]
    rw [h1, Nat.cast_mul, hK, mul_div_assoc]
    gcongr
    exact ceiling_floor_bound hd hm strong_kernel_prop.le zeta_nonneg hζ1 h_y_pos
  set b : ℝ := c * Y₀ * ζ ^ (d + 1) / K with hb
  have corollary_Q : 0 < b := by rw [hb]; positivity
  have type_nonempty : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum
    linarith [mul_pos hc h_y_pos]
  have exists_rho_for_all_f : keys.card • b ≤ ∑ P ∈ T, Real.log P := by
    rw [nsmul_eq_mul]
    calc (keys.card : ℝ) * b ≤ K / ζ ^ (d + 1) * b := by gcongr
      _ = c * Y₀ := by
        rw [hb]
        field_simp
      _ ≤ _ := hsum
  obtain ⟨y, -, hy⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmaps
    ⟨_, hmaps _ type_nonempty.choose_spec⟩ exists_rho_for_all_f
  set F := T.filter (fun P => key P = y) with hF
  have h_nonvanishing_12 : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hy
    linarith
  set Y := F.min' h_nonvanishing_12 with h_y_def_4
  have shift_invariance_3 : Y ∈ F := F.min'_mem h_nonvanishing_12
  have h_covering : Y ∈ T := (Finset.mem_filter.mp shift_invariance_3).1
  have h_commutator_mem : key Y = y := (Finset.mem_filter.mp shift_invariance_3).2
  obtain ⟨h_im_symm, h_mid_2, h_bound_plus_kappa⟩ := hTm Y h_covering
  obtain ⟨h_obtain_first, h_sep, h_31, -, h_obtain_component_3, sigma_y_prime_eq⟩ := h_ratio_well_def Y h_im_symm
  have y_le_p : Y.Prime := h_im_symm.1
  have h_le_y : x ^ A ≤ Y := h_y0_exists.trans h_mid_2
  have map_witt_vector_eq : m₀ < Y := by exact_mod_cast hxm.trans_le h_le_y
  refine ⟨Y, F.erase Y, h_choice_2 Y, h_witness_21 Y, h_choice_2, h_le_y, ?_, map_witt_vector_eq,
    ⟨h_obtain_first.1, h_sep, h_im_symm, span_gen_divides_times_ideal_elem h_31 h_obtain_component_3, ?_, ?_⟩, ?_⟩
  · have hxB := Real.rpow_nonneg hx0.le B
    calc (Y : ℝ) ≤ 2 * Y₀ := h_bound_plus_kappa
      _ ≤ x * x ^ B := by nlinarith
      _ = x ^ (B + 1) := by rw [Real.rpow_add_one hx0.ne', mul_comm]
  · intro φ
    obtain ⟨h1, h2⟩ := sigma_y_prime_eq φ
    constructor
    · calc (Y : ℝ) ^ ((1 : ℝ) / d) = 1 / cg * (cg * (Y : ℝ) ^ ((1 : ℝ) / d)) := by
            rw [← mul_assoc, one_div_mul_cancel hcg.ne', one_mul]
        _ ≤ C * ‖φ (h_witness_21 Y : L)‖ := mul_le_mul inv_cg_le_c h1 (by positivity) valuation_compat_3.le
    · exact h2.trans (mul_le_mul_of_nonneg_right intro_hypothesis_4 (by positivity))
  · intro P hP
    rw [Finset.mem_erase] at hP
    obtain ⟨h_diag, h_intro_var_26⟩ := hP
    have wronskian_vanishing_membership : P ∈ T := (Finset.mem_filter.mp h_intro_var_26).1
    have build_W_prime_M_F_from_E : key P = y := (Finset.mem_filter.mp h_intro_var_26).2
    obtain ⟨hPs, hp_mid, hP2⟩ := hTm P wronskian_vanishing_membership
    obtain ⟨h_exists_9, h_remaining_assumption, side_bound, -, h_exists_13, -⟩ := h_ratio_well_def P hPs
    have hPp : P.Prime := hPs.1
    have evals_vanish : Y < P := lt_of_le_of_ne (F.min'_le P h_intro_var_26) (Ne.symm h_diag)
    have mul_le_mul_right_3 : m₀ < P := map_witt_vector_eq.trans evals_vanish
    have degree_le_x := build_W_prime_M_F_from_E.trans h_commutator_mem.symm
    simp only [v_le_bound_expr, Prod.mk.injEq] at degree_le_x
    obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one, hq3⟩ := degree_le_x
    refine ⟨hPs, evals_vanish, ?_, h_exists_9,
      prime_ideal_not_in_span hPp y_le_p hm mul_le_mul_right_3 h_diag h_exists_9 h_remaining_assumption h_obtain_first.1 h_sep h_31 h_obtain_component_3, ?_⟩
    · have h_pos_product_7 : 0 < ζ * Y₀ := by positivity
      have e1 : (P : ℝ) / (ζ * Y₀)     < ⌊(P : ℝ) / (ζ * Y₀)⌋₊ + 1 := Nat.lt_floor_add_one _
      have e2 : (⌊(Y : ℝ) / (ζ * Y₀)⌋₊ : ℝ) ≤ (Y : ℝ) / (ζ * Y₀) := Nat.floor_le (by positivity)
      rw [hq3] at e1
      have eval_rename_sum_inr_eq_aeval_map : (P : ℝ) / (ζ * Y₀) < (Y : ℝ) / (ζ * Y₀) + 1 := by linarith
      rw [div_lt_iff₀ h_pos_product_7, add_mul, div_mul_cancel₀ _ h_pos_product_7.ne', one_mul] at eval_rename_sum_inr_eq_aeval_map
      nlinarith
    · have hh : house (((h_witness_21 P - h_witness_21 Y : 𝓞 L)) : L) ≤ m₀ * (ζ * Y₀ ^ ((1 : ℝ) / d)) := by
        have h3 := same_lattice_point_bounds_house hs0 norm_inv_two_rat_le_one
        push_cast
        calc _ ≤ 2 * s := h3
          _ = _ := by rw [hs]; ring
      obtain ⟨w, hw, linear_map_diff⟩ := approximate_element_mod_m0 hm integral_valued_implies_bounded_denominator hh
      refine ⟨w, linear_map_diff.trans ?_, ?_, ?_⟩
      · gcongr
      · rw [← hw]
        exact generator_in_prime_factor side_bound
      · rw [← hw]
        exact generator_not_in_prime_square hPp hm mul_le_mul_right_3 h_exists_9 side_bound h_exists_13
  · have hsplit : ∑ P ∈ F.erase Y, Real.log P + Real.log Y = ∑ P ∈ F, Real.log P :=
      Finset.sum_erase_add _ _ shift_invariance_3
    have h_extra_bound_2 : Real.log Y ≤ Real.log (2 * Y₀) :=
      Real.log_le_log (by exact_mod_cast y_le_p.pos) h_bound_plus_kappa
    have hl := nonvanishing_log_representation Y₀ ζ h_y0_exists hζ
    have hmid : c / (2 * K) * Y₀ * ζ ^ (d + 1) = b / 2 := by
      rw [hb]
      field_simp
    have hlhs : ζ ^ (d + 1) * Y / C ≤ b / 2 := by
      rw [div_le_iff₀ valuation_compat_3]
      calc ζ ^ (d + 1) * Y ≤ ζ ^ (d + 1) * (2 * Y₀) := by gcongr
        _ = b / 2 * (4 * K / c) := by
          rw [hb]
          field_simp
          ring
        _ ≤ b / 2 * C := mul_le_mul_of_nonneg_left nonarch_absval_prop (by linarith)
    linarith

end additive_combinatorics_sieve
