import Proofs.seminorm_closure_implications

noncomputable section

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.ex_growth_and_finite_set_bounds
open coefficient_bundle
open HahnSeries (single)

variable {residue_subfield : Type} [CommRing residue_subfield] {g : ℕ}

theorem lower_bound_exceed_function (n : ℕ) : 8 * n + 2 ≤ ex n := by
  unfold ex
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have h3 : (n + 2) ^ 3 ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (n + 2) ^ 3 = (n + 2) * (n + 2) * (n + 2) := by ring
    have h5 : 8 * n + 2 ≤ (n + 2) * (n + 2) * (n + 2) := by nlinarith
    omega

theorem ex_dominates_identity : id ≤ ex := fun n => by
  have := lower_bound_exceed_function n
  simp only [id]
  omega

theorem iterate_ex_monotone_ex_growth_and_finite_set_bounds {a b : ℕ} (h : a ≤ b) (n : ℕ) : ex^[a] n ≤ ex^[b] n :=
  Function.monotone_iterate_of_id_le ex_dominates_identity h n

theorem exponential_is_monotone : Monotone ex := fun a b h => by
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem small_le_ex_iterated_three (g : ℕ) : small g ≤ ex^[3] g := by
  have hX := lower_bound_exceed_function g
  have hm : (4 * g + 2) ^ 4 ≤ ex (ex g) := by
    unfold ex at *
    calc (4 * g + 2) ^ 4 ≤ ((g + 2) ^ (g + 2) + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((g + 2) ^ (g + 2) + 2) ^ ((g + 2) ^ (g + 2) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : small g ≤ ex ((4 * g + 2) ^ 4) := by
    unfold small ex
    calc ((4 * g + 2) ^ 4).factorial ≤ ((4 * g + 2) ^ 4) ^ ((4 * g + 2) ^ 4) := Nat.factorial_le_pow _
      _ ≤ ((4 * g + 2) ^ 4 + 2) ^ ((4 * g + 2) ^ 4) := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((4 * g + 2) ^ 4 + 2) ^ ((4 * g + 2) ^ 4 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc small g ≤ ex ((4 * g + 2) ^ 4) := h1
    _ ≤ ex (ex (ex g)) := exponential_is_monotone hm
    _ = ex^[3] g := rfl

theorem ring_seminorm_nat_bound {T : Type} [CommRing T] (ν : RingSeminorm T) (h1 : ν 1 ≤ 1) (n : ℕ) :
    ν (n : T) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc ν ((n : T) + 1) ≤ ν n + ν 1 := map_add_le_add ν _ _
      _ ≤ n + 1 := add_le_add ih h1

theorem count_notin_finset_eq_g {G : Finset ℕ} (hG : schwarz_condition g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

theorem nth_notin_finset_lt_2g {G : Finset ℕ} (hG : schwarz_condition g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [count_notin_finset_eq_g hG]; exact a.2)

theorem main_growth_seminorm_bound (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : seminorm_closure_properties) (bounded_integral_power_and_root : automorphism_norm_transfer) (C : step_function_structure_matrix_step_filtration_foundations residue_subfield g) (hg : 0 < g)
    (hC : C.good_hypotheses) (unit_type_decidable : residue_subfield) (ht : (small g : residue_subfield) * unit_type_decidable = 1) {N : ℕ} (co : Fin N → ℕ × ℤ)
    (hbound : ∀ (R' : Type) [CommRing R'] (ρ : residue_subfield →+* R') (ν : RingSeminorm R'), ν 1 ≤ 1 → ν (ρ unit_type_decidable) ≤ 2 →
      (∀ p, ν (ρ (C.pad_with_one co p)) ≤ 2) → ∀ j, bounded_by_m ν (ex^[20 * (g + j + 1)] g) ((C.map ρ).f j))
    {T : Type} [CommRing T] (κ : residue_subfield →+* T) (b : Fin (2 * g) → T) (ν : RingSeminorm T)
    (Φ : T⸨X⸩ ≃ₐ[T] T⸨X⸩) (h1 : ν 1 ≤ 1) (product_valuation_bound_relation_valuation_construction : ν (κ unit_type_decidable) ≤ 2) (hcb : ∀ p, ν (κ (C.pad_with_one co p)) ≤ 2)
    (h_place_height_2 : ∀ h, ν (b h) ≤ 2) (hΦ : graded_automorphism 1 Φ)
    (phi_x_none_eq : Φ ((C.map κ).snd_via_image b) = single (-(2 * g : ℕ) : ℤ) 1) (S : Finset ℕ) :
    (∀ j ≤ 4 * g + 1, bounded_by_m ν (ex^[20 * (5 * g + 2) + 8] g) (Φ ((C.map κ).f j))) ∧
      ν ((C.map κ).unnamed_integral_covering_and_lifting Φ S) ≤ 2 ^ ex^[20 * (5 * g + 2) + 10] g := by
  classical
  have L := homogeneous_poly_eval_bound_galois_valuation_analytic_structure T ν h1
  have mono : ∀ {s s' : ℕ} {y : T⸨X⸩}, bounded_by_m ν s y → s ≤ s' → bounded_by_m ν s' y := fun hy hss => (L.2.1 _ _ hy).1 _ hss
  set k₀ := 20 * (5 * g + 2) with hk₀
  set s₀ := ex^[k₀] g with hs₀
  have h_leq_s0 : g ≤ s₀ := by
    have := iterate_ex_monotone_ex_growth_and_finite_set_bounds (show 0 ≤ k₀ by omega) g
    simpa using this
  have smoothness_result : small g ≤ s₀ := (small_le_ex_iterated_three g).trans (iterate_ex_monotone_ex_growth_and_finite_set_bounds (by omega) g)
  have hf : ∀ j ≤ 4 * g + 1, bounded_by_m ν s₀ ((C.map κ).f j) := fun j hj =>
    mono (hbound T κ ν h1 product_valuation_bound_relation_valuation_construction hcb j) (iterate_ex_monotone_ex_growth_and_finite_set_bounds (by omega) g)
  have two_le : ∀ {s : ℕ}, 1 ≤ s → (2 : ℝ) ≤ 2 ^ s := fun hs => by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ _ := pow_le_pow_right₀ (by norm_num) hs
  have h_one_le_s0 : 1 ≤ s₀ := by omega
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ h : Fin (2 * g), bounded_by_m ν (2 * s₀) (b h • (C.map κ).f h) := fun h =>
    (L.2.1 _ _ (hf h (by omega))).2.2.2.1 _ ((h_place_height_2 h).trans (two_le h_one_le_s0))
  have hsum : bounded_by_m ν (2 * (2 * s₀)) (∑ h, b h • (C.map κ).f h) := by
    refine L.2.2.1 (Fin (2 * g)) Finset.univ _ (2 * s₀) ?_ fun h _ => aeval_homogeneous_scaling_span_integrality_transcendence h
    rw [Finset.card_univ, Fintype.card_fin]
    calc 2 * g ≤ 2 * s₀ := by omega
      _ ≤ 2 ^ (2 * s₀) := (Nat.lt_two_pow_self).le
  have bilinear_form_neg_left : bounded_by_m ν (2 * (2 * (2 * s₀))) ((C.map κ).snd_via_image b) := by
    have e : (C.map κ).snd_via_image b = ∑ i : Fin 2, ![(C.map κ).f (2 * g), ∑ h, b h • (C.map κ).f h] i := by
      simp [step_function_structure_matrix_step_filtration_foundations.snd_via_image, Fin.sum_univ_two]
    rw [e]
    refine L.2.2.1 (Fin 2) Finset.univ _ (2 * (2 * s₀)) ?_ fun i _ => ?_
    · rw [Finset.card_univ, Fintype.card_fin]
      calc 2 ≤ 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * (2 * s₀)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · fin_cases i
      · exact mono (hf _ (by omega)) (by omega)
      · exact hsum
  set s₁ := ex s₀ with hs₁
  have h_lower_bound_5 := lower_bound_exceed_function s₀
  have h_shift_le_out_3 : bounded_by_m ν s₁ ((C.map κ).snd_via_image b) := mono bilinear_form_neg_left (by omega)
  have hf₁ : ∀ j ≤ 4 * g + 1, bounded_by_m ν s₁ ((C.map κ).f j) := fun j hj => mono (hf j hj) (by omega)
  have hdvd : 2 * g ∣ small g := Nat.dvd_factorial (by omega)
    ((show 2 * g ≤ 4 * g + 2 by omega).trans (Nat.le_self_pow (by norm_num) _))
  set t : T := ((small g / (2 * g) : ℕ) : T) * κ unit_type_decidable with h_t_def_2
  have hat : ((2 * g : ℕ) : T) * t = 1 := by
    rw [h_t_def_2, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    have := congrArg κ ht
    simpa using this
  have h_nu_pos : ν t ≤ 2 ^ s₁ := by
    have e1 : ν t ≤ ((small g / (2 * g) : ℕ) : ℝ) * 2 :=
      (map_mul_le_mul ν _ _).trans (mul_le_mul (ring_seminorm_nat_bound ν h1 _) product_valuation_bound_relation_valuation_construction (by positivity) (by positivity))
    have e2 : ((small g / (2 * g) : ℕ) : ℝ) * 2 ≤ ((2 * s₀ : ℕ) : ℝ) := by
      have : small g / (2 * g) ≤ s₀ := (Nat.div_le_self _ _).trans smoothness_result
      have : ((small g / (2 * g) : ℕ) : ℝ) ≤ s₀ := by exact_mod_cast this
      push_cast
      linarith
    have eval_one_neg_three_sum_twelve : ((2 * s₀ : ℕ) : ℝ) ≤ 2 ^ s₁ := by
      have : 2 * s₀ < 2 ^ s₁ := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
      exact_mod_cast this.le
    exact e1.trans (e2.trans eval_one_neg_three_sum_twelve)
  have h_factor_four : ∀ j ≤ 4 * g + 1, bounded_by_m ν (ex^[k₀ + 8] g) (Φ ((C.map κ).f j)) := fun j hj => by
    have h := bounded_integral_power_and_root T ν (2 * g) s₁ t ((C.map κ).snd_via_image b) ((C.map κ).f j) Φ (by omega) (by omega) hat h1 h_nu_pos hΦ
      phi_x_none_eq h_shift_le_out_3 (hf₁ j hj)
    refine mono h ?_
    have e : ex^[6] s₁ = ex^[k₀ + 7] g := by
      rw [show k₀ + 7 = 6 + (k₀ + 1) by omega, Function.iterate_add_apply, Function.iterate_succ_apply' ex k₀ g]
    rw [e]
    exact iterate_ex_monotone_ex_growth_and_finite_set_bounds (by omega) g
  refine ⟨h_factor_four, ?_⟩
  set s₂ := ex^[k₀ + 8] g with hs₂
  have hcell : schwarz_condition g C.cardinality_delta_norm_bounds := ⟨hC.card, hC.range⟩
  have h_p_divides : ∀ a c : Fin g, ν ((Matrix.of fun a b : Fin g => (Φ ((C.map κ).f (Nat.nth (· ∉ (C.map κ).cardinality_delta_norm_bounds) a))).coeff
      (-(Nat.nth (· ∉ S) b : ℤ))) a c) ≤ 2 ^ ex s₂ := fun a c => by
    have hlt : Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a < 2 * g := nth_notin_finset_lt_2g hcell a
    simp only [Matrix.of_apply]
    exact (L.2.1 _ _ (h_factor_four _ (by change Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a ≤ 4 * g + 1; omega))).2.2.2.2.2 _ (by omega)
  have hg₂ : Fintype.card (Fin g) ≤ ex s₂ := by
    rw [Fintype.card_fin]
    have := lower_bound_exceed_function s₂
    have := iterate_ex_monotone_ex_growth_and_finite_set_bounds (show 0 ≤ k₀ + 8 by omega) g
    simp only [Function.iterate_zero, id] at this
    omega
  have det_bound_divisibility := (L.2.2.2.2 (Fin g) _ (ex s₂) hg₂ h_p_divides).1
  have e : ex (ex s₂) = ex^[k₀ + 10] g := by
    rw [show k₀ + 10 = k₀ + 8 + 1 + 1 by omega, Function.iterate_succ_apply' ex (k₀ + 8 + 1) g,
      Function.iterate_succ_apply' ex (k₀ + 8) g]
  rw [← e]
  exact det_bound_divisibility

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.ex_growth_and_finite_set_bounds
