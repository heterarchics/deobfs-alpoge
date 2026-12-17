module
public import Proofs.teichmuller_matrix_separation
public import Proofs.eisenstein_power_series_2
public import Proofs.modular_forms_sl2z

@[expose] public section

namespace valuation_height_bounds_3.iterate_bound_arithmetic

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private lemma zmod_frobenius_expansion {p : ℕ} [NeZero p] (x : ZMod p) :
    std_add_char_zmod p ^ x.val = ZMod.stdAddChar x := by
  conv_rhs => rw [← ZMod.natCast_zmod_val x, ← nsmul_one]
  rw [AddChar.map_nsmul_eq_pow]
  rfl

private lemma std_add_char_in_ring {p : ℕ} [Fact (1 < p)] (x : ZMod p) :
    (ZMod.stdAddChar x : ℂ) ∈ teichmuller_ring p := by
  rw [← zmod_frobenius_expansion]
  refine Subring.pow_mem _ ?_ _
  unfold teichmuller_ring std_add_char_zmod
  exact Subring.subset_closure (Set.mem_singleton _)

private lemma std_add_char_pow_p_eq_one {p : ℕ} [NeZero p] (x : ZMod p) :
    (ZMod.stdAddChar x : ℂ) ^ p = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

private lemma std_add_char_mul_neg_eq_one {p : ℕ} [NeZero p] (x : ZMod p) :
    (ZMod.stdAddChar x : ℂ) * ZMod.stdAddChar (-x) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private lemma geometric_series_weighted_identity (u : ℂ) (n : ℕ) :
    (1 - u) * ∑ j ∈ Finset.range (n + 1), (j : ℂ) * u ^ j =
      ∑ j ∈ Finset.range (n + 1), u ^ j - 1 - n * u ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun j => (j : ℂ) * u ^ j), mul_add, ih,
      Finset.sum_range_succ (fun j => u ^ j) (n + 1)]
    push_cast
    ring

private lemma char_diff_divisible_by_p {p : ℕ} [Fact (1 < p)] {x x' : ZMod p} (h : x ≠ x') :
    ∃ y ∈ teichmuller_ring p, ((ZMod.stdAddChar x : ℂ) - ZMod.stdAddChar x') * y = p := by
  have hp := (prime_gt_one_props_instance p)
  set u : ℂ := ZMod.stdAddChar (x' - x) with hu
  have hu1 : u ≠ 1 := by
    intro h1
    rw [hu, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p)),
      ZMod.injective_stdAddChar.eq_iff] at h1
    exact h (sub_eq_zero.1 h1).symm
  have bound_monotone_exponent : u ^ p = 1 := std_add_char_pow_p_eq_one _
  have h_geom_sum : ∑ j ∈ Finset.range p, u ^ j = 0 := by
    have := geom_sum_mul u p
    rw [bound_monotone_exponent, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hu1)
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have key := geometric_series_weighted_identity u (p - 1)
  rw [hp1, h_geom_sum, bound_monotone_exponent, Nat.cast_sub hp.one_le] at key
  refine ⟨ZMod.stdAddChar (-x) * -∑ j ∈ Finset.range p, (j : ℂ) * u ^ j, ?_, ?_⟩
  · refine Subring.mul_mem _ (std_add_char_in_ring _)
      (Subring.neg_mem _ (Subring.sum_mem _ fun j _ => ?_))
    exact Subring.mul_mem _ (natCast_mem _ j) (Subring.pow_mem _ (std_add_char_in_ring _) _)
  · have hx' : (ZMod.stdAddChar x' : ℂ) = ZMod.stdAddChar x * u := by
      rw [hu, ← AddChar.map_add_eq_mul, add_sub_cancel]
    rw [hx']
    calc _ = ((ZMod.stdAddChar x : ℂ) * ZMod.stdAddChar (-x)) *
          -((1 - u) * ∑ j ∈ Finset.range p, (j : ℂ) * u ^ j) := by ring
      _ = p := by rw [std_add_char_mul_neg_eq_one, key]; push_cast; ring

private lemma power_series_coeff_zero_formula (p a : ℕ) (w : ℂ) :
    PowerSeries.coeff 0 (Eisenstein_like_power_series p a w) =
      1 / 12 + (if a = 0 then w / (1 - w) ^ 2 else 0) := by
  simp [Eisenstein_like_power_series]

private lemma power_series_coeff_N_formula {p a N : ℕ} (w : ℂ) (hN : 0 < N) (norm_eq_a : N ≤ a)
    (h_intro_26 : N + a ≤ p) :
    PowerSeries.coeff N (Eisenstein_like_power_series p a w) =
      (if N = a then w else 0) + (if N + a = p then w⁻¹ else 0) := by
  rw [Eisenstein_like_power_series, PowerSeries.coeff_mk, ite_eq_right hN.ne', zero_add]
  congr 1
  · by_cases h : N = a
    · subst h
      simp [hN, Nat.div_self hN]
    · rw [ite_eq_right h, ite_eq_right]
      rintro ⟨-, hd, -⟩
      exact h (le_antisymm norm_eq_a (Nat.le_of_dvd hN hd))
  · have log_height_bound_2 : ∀ n ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Icc 1 N,
        (k : ℂ) * ((if p * n * k + k * a = N then w ^ k else 0) +
          (if p * n * k = N + k * a then w⁻¹ ^ k else 0) - (if p * n * k = N then 2 else 0)) =
        if n = 1 ∧ k = 1 ∧ N + a = p then w⁻¹ else 0 := by
      intro n hn k hk
      rw [Finset.mem_Icc] at hn hk
      have hpn : p ≤ p * n * k :=
        calc p = p * 1 * 1 := by ring
          _ ≤ p * n * k := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn.1) hk.1
      rw [ite_eq_right (show ¬(p * n * k + k * a = N) by omega),
        ite_eq_right (show ¬(p * n * k = N) by omega), zero_add, sub_zero]
      by_cases h : n = 1 ∧ k = 1 ∧ N + a = p
      · obtain ⟨rfl, rfl, h3⟩ := h
        rw [ite_eq_left (by omega), ite_eq_left ⟨rfl, rfl, h3⟩]
        simp
      · rw [ite_eq_right h, ite_eq_right, mul_zero]
        intro he
        apply h
        have hap : a < p := by omega
        have hn1 : n = 1 := by
          by_contra kernel_nonzero
          have h2 : 2 ≤ n := by omega
          have e1 : p * n * k = n * (k * p) := by ring
          have e2 : 2 * (k * p) ≤ n * (k * p) := Nat.mul_le_mul_right _ h2
          have eval_rename_sum_inr_eq_aeval_map : k * a + k ≤ k * p :=
            calc k * a + k = k * (a + 1) := by ring
              _ ≤ k * p := Nat.mul_le_mul_left _ hap
          have bounded_rational_projection_from_linear_map : p ≤ k * p := Nat.le_mul_of_pos_left p (by omega)
          omega
        subst hn1
        have from_membership : k = 1 := by
          by_contra kernel_nonzero
          have h2 : 2 ≤ k := by omega
          have e1 : p * 1 * k = k * p := by ring
          have e2 := Nat.mul_le_mul_right (p - a) h2
          rw [Nat.mul_sub, Nat.mul_sub] at e2
          have eval_rename_sum_inr_eq_aeval_map : k * a ≤ k * p := Nat.mul_le_mul_left _ hap.le
          omega
        subst from_membership
        exact ⟨rfl, rfl, by omega⟩
    rw [Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => log_height_bound_2 n hn k hk]
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨le_rfl, hN⟩
    rw [Finset.sum_eq_single_of_mem 1 h1 fun n _ hn =>
        Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hn h.1,
      Finset.sum_eq_single_of_mem 1 h1 fun k _ hk => ite_eq_right fun h => hk h.2.1]
    simp

private lemma power_series_coeff_small_N {p a N : ℕ} (w : ℂ) (ha : a ≠ 0) (norm_eq_a : N < a)
    (h_intro_26 : N + a < p) :
    PowerSeries.coeff N (Eisenstein_like_power_series p a w) = if N = 0 then 1 / 12 else 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [power_series_coeff_zero_formula, ite_eq_right ha, add_zero, ite_eq_left rfl]
  · rw [power_series_coeff_N_formula w hN norm_eq_a.le h_intro_26.le, ite_eq_right norm_eq_a.ne, ite_eq_right h_intro_26.ne,
      add_zero, ite_eq_right hN.ne']

private lemma power_series_coeff_min_a_p_minus_a {p a : ℕ} (w : ℂ) (ha : a ≠ 0) (hap : a < p)
    (h2 : 2 * a ≠ p) :
    PowerSeries.coeff (min a (p - a)) (Eisenstein_like_power_series p a w) = if a < p - a then w else w⁻¹ := by
  rw [power_series_coeff_N_formula w (by omega) (min_le_left _ _) (by omega)]
  by_cases h : a < p - a
  · rw [ite_eq_left h, min_eq_left h.le, ite_eq_left rfl, ite_eq_right (by omega), add_zero]
  · rw [ite_eq_right h, min_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      zero_add]

private lemma eq_valuation_height_bounds_5 {p : ℕ} [NeZero p] (v : Fin 2 → ZMod p) :
    power_series_from_ZMod_vec p v = Eisenstein_like_power_series p (v 1).val (ZMod.stdAddChar (-(v 0))) := by
  rw [power_series_from_ZMod_vec, zmod_frobenius_expansion, AddChar.map_neg_eq_inv]

private lemma std_add_char_neg_inverse {p : ℕ} [NeZero p] (x : ZMod p) :
    (ZMod.stdAddChar (-x) : ℂ)⁻¹ = ZMod.stdAddChar x := by
  rw [← AddChar.map_neg_eq_inv, neg_neg]

private lemma one_minus_char_nonzero {p : ℕ} [NeZero p] {x : ZMod p} (hx : x ≠ 0) :
    (1 : ℂ) - ZMod.stdAddChar x ≠ 0 := by
  rw [sub_ne_zero, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p)), Ne,
    ZMod.injective_stdAddChar.eq_iff]
  exact fun h => hx h.symm

private lemma fin2_ext {p : ℕ} {v w : Fin 2 → ZMod p} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w :=
  funext_iff.2 (Fin.forall_fin_two.2 ⟨h0, h1⟩)

theorem power_series_coeff_divisibility (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ (r m : ℕ) (y : ℂ), y ∈ teichmuller_ring p ∧ r ≤ p ∧
      (∀ N < r, PowerSeries.coeff N (power_series_from_ZMod_vec p a - power_series_from_ZMod_vec p b) = 0) ∧
      PowerSeries.coeff r (power_series_from_ZMod_vec p a - power_series_from_ZMod_vec p b) * y = (p : ℂ) ^ m := by
  have hA := ZMod.val_lt (a 1)
  have hB := ZMod.val_lt (b 1)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ v : Fin 2 → ZMod p, v ≠ 0 → (v 1).val = 0 → v 0 ≠ 0 := fun v boolean_component_weight h1 h0 =>
    boolean_component_weight (fin2_ext h0 ((ZMod.val_eq_zero _).1 h1))
  have hmem : ∀ x : ZMod p, (1 : ℂ) - ZMod.stdAddChar x ∈ teichmuller_ring p := fun x =>
    Subring.sub_mem _ (Subring.one_mem _) (std_add_char_in_ring x)
  rw [eq_valuation_height_bounds_5 a, eq_valuation_height_bounds_5 b]
  by_cases h_poly_coeff_nonneg : (a 1).val = 0
  · have imaginary_part_inequality := one_minus_char_nonzero (neg_ne_zero.2 (house_zero_eq_zero_house_function_and_theta_polynomials a ha h_poly_coeff_nonneg))
    by_cases hB0 : (b 1).val = 0
    ·
      have hb1 := one_minus_char_nonzero (neg_ne_zero.2 (house_zero_eq_zero_house_function_and_theta_polynomials b hb hB0))
      have h_submodule_base_ge_one : a 1 = 0 := (ZMod.val_eq_zero _).1 h_poly_coeff_nonneg
      have h_eq_3 : b 1 = 0 := (ZMod.val_eq_zero _).1 hB0
      obtain ⟨parameter_y_at_least_one, hy1, he1⟩ := char_diff_divisible_by_p (p := p) (x := -(a 0)) (x' := -(b 0))
        fun h => hab (fin2_ext (neg_inj.1 h) (h_submodule_base_ge_one.trans h_eq_3.symm))
      obtain ⟨y2, hy2, e2_intertwining⟩ := char_diff_divisible_by_p (p := p) (x := 0) (x' := -(a 0) + -(b 0))
        fun h => hab' (fin2_ext (by rw [Pi.neg_apply]; linear_combination h)
          (by rw [Pi.neg_apply, h_submodule_base_ge_one, h_eq_3, neg_zero]))
      rw [AddChar.map_zero_eq_one, AddChar.map_add_eq_mul] at e2_intertwining
      refine ⟨0, 2, (1 - ZMod.stdAddChar (-(a 0))) ^ 2 * (1 - ZMod.stdAddChar (-(b 0))) ^ 2 *
        parameter_y_at_least_one * y2, ?_, Nat.zero_le _, fun N hN => absurd hN (Nat.not_lt_zero _), ?_⟩
      · exact Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (Subring.pow_mem _
          (hmem _) _) (Subring.pow_mem _ (hmem _) _)) hy1) hy2
      · rw [map_sub, power_series_coeff_zero_formula, power_series_coeff_zero_formula, ite_eq_left h_poly_coeff_nonneg,
          ite_eq_left hB0]
        calc _ = ((ZMod.stdAddChar (-(a 0)) - ZMod.stdAddChar (-(b 0))) * parameter_y_at_least_one) *
              ((1 - ZMod.stdAddChar (-(a 0)) * ZMod.stdAddChar (-(b 0))) * y2) := by
              field_simp
              ring
          _ = (p : ℂ) ^ 2 := by rw [he1, e2_intertwining]; ring
    ·
      refine ⟨0, 0, ZMod.stdAddChar (a 0) * (1 - ZMod.stdAddChar (-(a 0))) ^ 2,
        Subring.mul_mem _ (std_add_char_in_ring _) (Subring.pow_mem _ (hmem _) _), Nat.zero_le _,
        fun N hN => absurd hN (Nat.not_lt_zero _), ?_⟩
      rw [map_sub, power_series_coeff_zero_formula, power_series_coeff_zero_formula, ite_eq_left h_poly_coeff_nonneg,
        ite_eq_right hB0]
      calc _ = (ZMod.stdAddChar (-(a 0)) : ℂ) * ZMod.stdAddChar (a 0) := by
            field_simp
            ring
        _ = (p : ℂ) ^ 0 := by rw [mul_comm, std_add_char_mul_neg_eq_one, pow_zero]
  by_cases hB0 : (b 1).val = 0
  ·
    have hb1 := one_minus_char_nonzero (neg_ne_zero.2 (house_zero_eq_zero_house_function_and_theta_polynomials b hb hB0))
    refine ⟨0, 0, -(ZMod.stdAddChar (b 0) * (1 - ZMod.stdAddChar (-(b 0))) ^ 2),
      Subring.neg_mem _ (Subring.mul_mem _ (std_add_char_in_ring _) (Subring.pow_mem _ (hmem _) _)),
      Nat.zero_le _, fun N hN => absurd hN (Nat.not_lt_zero _), ?_⟩
    rw [map_sub, power_series_coeff_zero_formula, power_series_coeff_zero_formula, ite_eq_right h_poly_coeff_nonneg,
      ite_eq_left hB0]
    calc _ = (ZMod.stdAddChar (-(b 0)) : ℂ) * ZMod.stdAddChar (b 0) := by
          field_simp
          ring
      _ = (p : ℂ) ^ 0 := by rw [mul_comm, std_add_char_mul_neg_eq_one, pow_zero]
  have ideal_restriction_norm_bound : ∀ N < min (min (a 1).val (p - (a 1).val)) (min (b 1).val (p - (b 1).val)),
      PowerSeries.coeff N (Eisenstein_like_power_series p (a 1).val (ZMod.stdAddChar (-(a 0))) -
        Eisenstein_like_power_series p (b 1).val (ZMod.stdAddChar (-(b 0)))) = 0 := by
    intro N hN
    rw [map_sub, power_series_coeff_small_N _ h_poly_coeff_nonneg (by omega) (by omega),
      power_series_coeff_small_N _ hB0 (by omega) (by omega), sub_self]
  rcases lt_trichotomy (min (a 1).val (p - (a 1).val)) (min (b 1).val (p - (b 1).val)) with
    hlt | heq | hgt
  ·
    have h_pow_pos_2 : 2 * (a 1).val ≠ p := by omega
    refine ⟨_, 0, if (a 1).val < p - (a 1).val then ZMod.stdAddChar (a 0)
      else ZMod.stdAddChar (-(a 0)), ?_, by omega, ideal_restriction_norm_bound, ?_⟩
    · split_ifs <;> exact std_add_char_in_ring _
    · rw [min_eq_left hlt.le, map_sub, power_series_coeff_min_a_p_minus_a _ h_poly_coeff_nonneg hA h_pow_pos_2,
        power_series_coeff_small_N _ hB0 (by omega) (by omega),
        ite_eq_right (show ¬(min (a 1).val (p - (a 1).val) = 0) by omega), sub_zero,
        std_add_char_neg_inverse, pow_zero]
      split_ifs
      · rw [mul_comm, std_add_char_mul_neg_eq_one]
      · exact std_add_char_mul_neg_eq_one _
  · by_cases h_abs_bound_2 : 2 * (a 1).val = p
    ·
      have hd_one_one : a 1 = b 1 := ZMod.val_injective p (by omega)
      have h_b_one_add_zero : (b 1) + b 1 = 0 := by
        have : ((2 * (b 1).val : ℕ) : ZMod p) = 0 := by
          rw [show 2 * (b 1).val = p by omega, ZMod.natCast_self]
        push_cast [ZMod.natCast_zmod_val] at this
        rw [← two_mul]; exact this
      have hneg : (-b) 1 = b 1 := by rw [Pi.neg_apply]; exact neg_eq_of_add_eq_zero_right h_b_one_add_zero
      obtain ⟨parameter_y_at_least_one, hy1, he1⟩ := char_diff_divisible_by_p (p := p) (x := -(a 0)) (x' := -(b 0))
        fun h => hab (fin2_ext (neg_inj.1 h) hd_one_one)
      obtain ⟨y2, hy2, e2_intertwining⟩ := char_diff_divisible_by_p (p := p) (x := 0) (x' := a 0 + b 0)
        fun h => hab' (fin2_ext (by rw [Pi.neg_apply]; linear_combination -h)
          (by rw [hneg]; exact hd_one_one))
      rw [AddChar.map_zero_eq_one, AddChar.map_add_eq_mul, ← std_add_char_neg_inverse (a 0),
        ← std_add_char_neg_inverse (b 0)] at e2_intertwining
      have hw : (ZMod.stdAddChar (-(a 0)) : ℂ) * (ZMod.stdAddChar (-(a 0)))⁻¹ = 1 := by
        rw [std_add_char_neg_inverse, mul_comm, std_add_char_mul_neg_eq_one]
      have hw' : (ZMod.stdAddChar (-(b 0)) : ℂ) * (ZMod.stdAddChar (-(b 0)))⁻¹ = 1 := by
        rw [std_add_char_neg_inverse, mul_comm, std_add_char_mul_neg_eq_one]
      refine ⟨_, 2, parameter_y_at_least_one * y2, Subring.mul_mem _ hy1 hy2, by omega, ideal_restriction_norm_bound, ?_⟩
      rw [show min (min (a 1).val (p - (a 1).val)) (min (b 1).val (p - (b 1).val)) = (a 1).val
          by omega, map_sub, power_series_coeff_N_formula _ (by omega) le_rfl (by omega),
        power_series_coeff_N_formula (a := (b 1).val) _ (by omega) (by omega) (by omega),
        ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      calc _ = ((ZMod.stdAddChar (-(a 0)) - ZMod.stdAddChar (-(b 0))) * parameter_y_at_least_one) *
            ((1 - (ZMod.stdAddChar (-(a 0)) : ℂ)⁻¹ * (ZMod.stdAddChar (-(b 0)))⁻¹) * y2) := by
            linear_combination (parameter_y_at_least_one * y2) * ((ZMod.stdAddChar (-(b 0)) : ℂ)⁻¹ * hw -
              (ZMod.stdAddChar (-(a 0)) : ℂ)⁻¹ * hw')
        _ = (p : ℂ) ^ 2 := by rw [he1, e2_intertwining]; ring
    ·
      have h_pow_pos_2 : 2 * (a 1).val ≠ p := h_abs_bound_2
      have h2B : 2 * (b 1).val ≠ p := by omega
      obtain ⟨x, x', hxx, hx, hx'⟩ : ∃ x x' : ZMod p, x ≠ x' ∧
          (if (a 1).val < p - (a 1).val then (ZMod.stdAddChar (-(a 0)) : ℂ)
            else (ZMod.stdAddChar (-(a 0)))⁻¹) = ZMod.stdAddChar x ∧
          (if (b 1).val < p - (b 1).val then (ZMod.stdAddChar (-(b 0)) : ℂ)
            else (ZMod.stdAddChar (-(b 0)))⁻¹) = ZMod.stdAddChar x' := by
        have h_c_prime : (a 1).val = (b 1).val → a 1 = b 1 := fun h => ZMod.val_injective p h
        have h_le_two_s_minus_t : (a 1).val + (b 1).val = p → a 1 = -(b 1) := fun h => by
          have : (((a 1).val + (b 1).val : ℕ) : ZMod p) = 0 := by rw [h, ZMod.natCast_self]
          push_cast [ZMod.natCast_zmod_val] at this
          exact eq_neg_of_add_eq_zero_left this
        simp only [std_add_char_neg_inverse]
        by_cases hAs : (a 1).val < p - (a 1).val <;> by_cases hBs : (b 1).val < p - (b 1).val
        · exact ⟨-(a 0), -(b 0), fun h => hab (fin2_ext (neg_inj.1 h) (h_c_prime (by omega))),
            by simp [hAs], by simp [hBs]⟩
        · have h1 : a 1 = (-b) 1 := by rw [Pi.neg_apply]; exact h_le_two_s_minus_t (by omega)
          exact ⟨-(a 0), b 0, fun h => hab' (fin2_ext (by rw [Pi.neg_apply, ← h, neg_neg]) h1),
            by simp [hAs], by simp [hBs]⟩
        · have h1 : a 1 = (-b) 1 := by rw [Pi.neg_apply]; exact h_le_two_s_minus_t (by omega)
          exact ⟨a 0, -(b 0), fun h => hab' (fin2_ext (by rw [Pi.neg_apply, h]) h1),
            by simp [hAs], by simp [hBs]⟩
        · exact ⟨a 0, b 0, fun h => hab (fin2_ext h (h_c_prime (by omega))), by simp [hAs],
            by simp [hBs]⟩
      obtain ⟨y, hy, he⟩ := char_diff_divisible_by_p hxx
      refine ⟨_, 1, y, hy, by omega, ideal_restriction_norm_bound, ?_⟩
      rw [min_eq_left heq.le, map_sub, power_series_coeff_min_a_p_minus_a _ h_poly_coeff_nonneg hA h_pow_pos_2, heq,
        power_series_coeff_min_a_p_minus_a _ hB0 hB h2B, hx, hx', he, pow_one]
  ·
    have h2B : 2 * (b 1).val ≠ p := by omega
    refine ⟨_, 0, -(if (b 1).val < p - (b 1).val then ZMod.stdAddChar (b 0)
      else ZMod.stdAddChar (-(b 0))), ?_, by omega, ideal_restriction_norm_bound, ?_⟩
    · split_ifs <;> exact Subring.neg_mem _ (std_add_char_in_ring _)
    · rw [min_eq_right hgt.le, map_sub, power_series_coeff_small_N _ h_poly_coeff_nonneg (by omega) (by omega),
        ite_eq_right (show ¬(min (b 1).val (p - (b 1).val) = 0) by omega),
        power_series_coeff_min_a_p_minus_a _ hB0 hB h2B, zero_sub,
        std_add_char_neg_inverse, pow_zero, neg_mul_neg]
      split_ifs
      · rw [mul_comm, std_add_char_mul_neg_eq_one]
      · exact std_add_char_mul_neg_eq_one _

end valuation_height_bounds_3.iterate_bound_arithmetic
