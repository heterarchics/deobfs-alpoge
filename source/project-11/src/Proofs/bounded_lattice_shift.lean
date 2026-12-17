import Proofs.lattice_approximation_property
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

open Complex Finset
open scoped Real

namespace multivariate_polynomial_homogeneous

variable {ι : Type} [Fintype ι] {Λ : AddSubgroup (ι → ℤ)} {U B : ℕ}

open scoped Classical in
private noncomputable def bounded_lattice_points (Λ : AddSubgroup (ι → ℤ)) (U : ℕ) : Finset (ι → ℤ) :=
  (Fintype.piFinset fun _ : ι => Ico (0 : ℤ) U).filter (· ∈ Λ)

private theorem mem_bounded_lattice_points_iff {v : ι → ℤ} :
    v ∈ bounded_lattice_points Λ U ↔ (∀ i, 0 ≤ v i ∧ v i < U) ∧ v ∈ Λ := by
  classical
  simp [bounded_lattice_points, Fintype.mem_piFinset]

private def mod_shift (U : ℕ) (w v : ι → ℤ) : ι → ℤ := fun i => (v i + w i) % U

omit [Fintype ι] in
private theorem mod_shift_expansion (U : ℕ) (w v : ι → ℤ) :
    mod_shift U w v = v + w - (U : ℤ) • fun i => (v i + w i) / U := by
  funext i
  simp [mod_shift, Int.emod_def]

private theorem mod_shift_preserves_bounded_lattice (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) {w v : ι → ℤ}
    (hw : w ∈ Λ) (boolean_component_weight : v ∈ bounded_lattice_points Λ U) : mod_shift U w v ∈ bounded_lattice_points Λ U := by
  rw [mem_bounded_lattice_points_iff] at boolean_component_weight ⊢
  have hU' : (0 : ℤ) < U := by exact_mod_cast hU
  refine ⟨fun i => ⟨Int.emod_nonneg _ hU'.ne', Int.emod_lt_of_pos _ hU'⟩, ?_⟩
  rw [mod_shift_expansion]
  exact Λ.sub_mem (Λ.add_mem boolean_component_weight.2 hw) (hΛ _)

private theorem mod_shift_inverse {w w' v : ι → ℤ} (h : w + w' = 0) (boolean_component_weight : v ∈ bounded_lattice_points Λ U) :
    mod_shift U w' (mod_shift U w v) = v := by
  rw [mem_bounded_lattice_points_iff] at boolean_component_weight
  funext i
  have hi : w i + w' i = 0 := congrFun h i
  simp only [mod_shift]
  rw [Int.emod_add_emod, add_assoc, hi, add_zero, Int.emod_eq_of_lt (boolean_component_weight.1 i).1 (boolean_component_weight.1 i).2]

private noncomputable def root_of_unity_multivariate_polynomial_homogeneous (U : ℕ) (n : ℤ) : ℂ := exp (2 * π * I * n / U)

private theorem root_of_unity_mul (U : ℕ) (a b : ℤ) : root_of_unity_multivariate_polynomial_homogeneous U (a + b) = root_of_unity_multivariate_polynomial_homogeneous U a * root_of_unity_multivariate_polynomial_homogeneous U b := by
  simp only [root_of_unity_multivariate_polynomial_homogeneous, ← exp_add]
  congr 1
  push_cast
  ring

private theorem root_of_unity_periodic (hU : U ≠ 0) (a q : ℤ) : root_of_unity_multivariate_polynomial_homogeneous U (a - U * q) = root_of_unity_multivariate_polynomial_homogeneous U a := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  have h : 2 * π * I * ((a - U * q : ℤ) : ℂ) / U
      = 2 * π * I * a / U + ((-q : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
    ring
  rw [root_of_unity_multivariate_polynomial_homogeneous, h, exp_add, exp_int_mul_two_pi_mul_I, mul_one, root_of_unity_multivariate_polynomial_homogeneous]

private theorem divisibility_from_root_of_unity_eq_one (hU : U ≠ 0) {m : ℤ} (h : root_of_unity_multivariate_polynomial_homogeneous U m = 1) : (U : ℤ) ∣ m := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h
  rw [div_eq_iff hU'] at hn
  have h2 : (2 * π * I) * ((m : ℂ) - n * U) = 0 := by linear_combination hn
  have h3 : (m : ℂ) = n * U := by
    linear_combination (mul_eq_zero.mp h2).resolve_left two_pi_I_ne_zero
  exact ⟨n, by rw [mul_comm]; exact_mod_cast h3⟩

private theorem sum_over_lattice_vanishes_when_not_divisible (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (μ w : ι → ℤ) (hw : w ∈ Λ) (h_weight_lt : ¬ (U : ℤ) ∣ ∑ i, μ i * w i) :
    ∑ v ∈ bounded_lattice_points Λ U, root_of_unity_multivariate_polynomial_homogeneous U (∑ i, μ i * v i) = 0 := by
  set S := ∑ v ∈ bounded_lattice_points Λ U, root_of_unity_multivariate_polynomial_homogeneous U (∑ i, μ i * v i) with hS
  have h1 : ∑ v ∈ bounded_lattice_points Λ U, root_of_unity_multivariate_polynomial_homogeneous U (∑ i, μ i * mod_shift U w v i) = S :=
    sum_nbij' (mod_shift U w) (mod_shift U (-w)) (fun _ boolean_component_weight => mod_shift_preserves_bounded_lattice hU hΛ hw boolean_component_weight)
      (fun _ boolean_component_weight => mod_shift_preserves_bounded_lattice hU hΛ (neg_mem hw) boolean_component_weight)
      (fun _ boolean_component_weight => mod_shift_inverse (by simp) boolean_component_weight) (fun _ boolean_component_weight => mod_shift_inverse (by simp) boolean_component_weight)
      (fun _ _ => rfl)
  have hshift : S = root_of_unity_multivariate_polynomial_homogeneous U (∑ i, μ i * w i) * S := by
    conv_lhs => rw [← h1]
    rw [hS, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have e : ∑ i, μ i * mod_shift U w v i
        = (∑ i, μ i * v i + ∑ i, μ i * w i) - U * ∑ i, μ i * ((v i + w i) / U) := by
      rw [mod_shift_expansion, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, root_of_unity_periodic hU.ne', root_of_unity_mul, mul_comm]
  by_contra hS0
  exact h_weight_lt (divisibility_from_root_of_unity_eq_one hU.ne' ((mul_eq_right₀ hS0).mp hshift.symm))

private noncomputable def phase_factor_multivariate_polynomial_homogeneous (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) : ℂ :=
  exp (↑(2 * π * ((v i : ℝ) / U - c i)) * I)

private theorem product_phase_factor_decomposition (U : ℕ) (c : ι → ℝ) (v μ : ι → ℤ) :
    ∏ i, phase_factor_multivariate_polynomial_homogeneous U c v i ^ μ i
      = root_of_unity_multivariate_polynomial_homogeneous U (∑ i, μ i * v i) * exp (-(2 * π * I * ∑ i, (μ i : ℂ) * c i)) := by
  simp only [phase_factor_multivariate_polynomial_homogeneous, ← exp_int_mul, ← exp_sum, root_of_unity_multivariate_polynomial_homogeneous, ← exp_add]
  congr 1
  push_cast
  simp only [mul_sum, sum_div, ← sum_neg_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem sum_product_phase_expansion {α : Type} (hU : 0 < U)
    (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (h_matrix_identity_2 : bounded_independence_condition Λ U B) (c : ι → ℝ)
    (T : ι → Finset α) (a : ι → α → ℂ) (d : α → ℤ) (hd : ∀ i, ∀ p ∈ T i, |d p| ≤ B) :
    ∑ v ∈ bounded_lattice_points Λ U, ∏ i, ∑ p ∈ T i, a i p * phase_factor_multivariate_polynomial_homogeneous U c v i ^ d p
      = #(bounded_lattice_points Λ U) * ∏ i, ∑ p ∈ T i, if d p = 0 then a i p else 0 := by
  classical
  simp_rw [prod_univ_sum, prod_mul_distrib]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [← mul_sum, prod_ite_zero, mul_comm]
  have hx' : ∀ i, |d (x i)| ≤ B := fun i => hd i _ (Fintype.mem_piFinset.mp hx i)
  by_cases h : ∀ i ∈ univ, d (x i) = 0
  · simp [h]
  · obtain ⟨w, hw, hnd⟩ : ∃ w ∈ Λ, ¬ (U : ℤ) ∣ ∑ i, d (x i) * w i := by
      by_contra hcon
      push Not at hcon
      exact h fun i _ => congrFun (h_matrix_identity_2 _ hx' hcon) i
    simp only [h, ↓reduceIte, mul_zero, product_phase_factor_decomposition, ← sum_mul,
      sum_over_lattice_vanishes_when_not_divisible hU hΛ _ w hw hnd, zero_mul]

omit [Fintype ι] in
private theorem phase_factor_conjugate_is_inverse (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) :
    (starRingEnd ℂ) (phase_factor_multivariate_polynomial_homogeneous U c v i) = (phase_factor_multivariate_polynomial_homogeneous U c v i)⁻¹ := by
  rw [phase_factor_multivariate_polynomial_homogeneous, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, exp_neg]

private def pair_difference_multivariate_polynomial_homogeneous (p : ℕ × ℕ) : ℤ := p.1 - p.2

private theorem norm_sq_geometric_sum_expansion_multivariate_polynomial_homogeneous {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0) (B : ℕ) :
    (normSq (∑ k ∈ range B, w ^ k) : ℂ) = ∑ p ∈ range B ×ˢ range B, w ^ pair_difference_multivariate_polynomial_homogeneous p := by
  rw [← mul_conj, map_sum, sum_mul_sum, sum_product]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [map_pow, hw, pair_difference_multivariate_polynomial_homogeneous, zpow_sub₀ hw0, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

private def boundary_pairs_finset (B : ℕ) : Finset (ℕ × ℕ) := {(0, 0), (B, 0), (0, B)}

private def boundary_coefficient (p : ℕ × ℕ) : ℂ := if p = (0, 0) then 2 else -1

private theorem pair_difference_bounded_multivariate_polynomial_homogeneous {p : ℕ × ℕ} (hp : p ∈ range B ×ˢ range B ∨ p ∈ boundary_pairs_finset B) :
    |pair_difference_multivariate_polynomial_homogeneous p| ≤ B := by
  simp only [boundary_pairs_finset, mem_product, mem_range, mem_insert, mem_singleton] at hp
  rcases hp with hp | rfl | rfl | rfl <;> simp only [pair_difference_multivariate_polynomial_homogeneous] <;> rw [abs_le] <;> omega

private theorem norm_sq_times_one_minus_w_identity {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0)
    (hB : 0 < B) : ((normSq (∑ k ∈ range B, w ^ k) * normSq (1 - w) : ℝ) : ℂ)
      = ∑ p ∈ boundary_pairs_finset B, boundary_coefficient p * w ^ pair_difference_multivariate_polynomial_homogeneous p := by
  have h1 : (∑ k ∈ range B, w ^ k) * (1 - w) = 1 - w ^ B := by
    linear_combination -geom_sum_mul w B
  have h2 : w ^ B * w⁻¹ ^ B = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
  rw [← normSq_mul, h1, ← mul_conj, map_sub, map_one, map_pow, hw, boundary_pairs_finset,
    sum_insert (by simp [hB.ne]), sum_insert (by simp [hB.ne, hB.ne']), sum_singleton]
  simp only [boundary_coefficient, pair_difference_multivariate_polynomial_homogeneous, Nat.cast_zero, sub_zero, zero_sub, zpow_neg, zpow_natCast]
  simp [hB.ne']
  linear_combination h2

private theorem diagonal_count_in_product_range (B : ℕ) :
    (∑ p ∈ range B ×ˢ range B, if pair_difference_multivariate_polynomial_homogeneous p = 0 then (1 : ℂ) else 0) = B := by
  rw [sum_product, sum_congr rfl (g := fun _ => (1 : ℂ))] <;> simp_all [pair_difference_multivariate_polynomial_homogeneous, sub_eq_zero]

private theorem boundary_sum_diagonal_coefficients (hB : 0 < B) :
    (∑ p ∈ boundary_pairs_finset B, if pair_difference_multivariate_polynomial_homogeneous p = 0 then boundary_coefficient p else 0) = 2 := by
  rw [boundary_pairs_finset, sum_insert (by simp [hB.ne]), sum_insert (by simp [hB.ne, hB.ne']), sum_singleton]
  simp [boundary_coefficient, pair_difference_multivariate_polynomial_homogeneous, hB.ne']

private noncomputable def kernel (U B : ℕ) (c : ι → ℝ) (v : ι → ℤ) : ℝ :=
  ∏ i, normSq (∑ k ∈ range B, phase_factor_multivariate_polynomial_homogeneous U c v i ^ k)

private theorem kernel_lattice_sum_equals_cardinality_times_power (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (h_matrix_identity_2 : bounded_independence_condition Λ U B) (c : ι → ℝ) :
    ∑ v ∈ bounded_lattice_points Λ U, kernel U B c v = #(bounded_lattice_points Λ U) * (B : ℝ) ^ Fintype.card ι := by
  have h := sum_product_phase_expansion hU hΛ h_matrix_identity_2 c (fun _ => range B ×ˢ range B)
    (fun _ _ => (1 : ℂ)) pair_difference_multivariate_polynomial_homogeneous (fun _ _ hp => pair_difference_bounded_multivariate_polynomial_homogeneous (.inl hp))
  simp only [one_mul, diagonal_count_in_product_range, prod_const, card_univ] at h
  apply ofReal_injective
  push_cast [kernel]
  simp_rw [norm_sq_geometric_sum_expansion_multivariate_polynomial_homogeneous (phase_factor_conjugate_is_inverse U c _ _) (exp_ne_zero _)]
  exact h

private theorem kernel_normsq_sum_identity_proof (hU : 0 < U) (hB : 0 < B)
    (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (h_matrix_identity_2 : bounded_independence_condition Λ U B) (c : ι → ℝ) (j : ι) :
    B * ∑ v ∈ bounded_lattice_points Λ U, kernel U B c v * normSq (1 - phase_factor_multivariate_polynomial_homogeneous U c v j)
      = 2 * #(bounded_lattice_points Λ U) * (B : ℝ) ^ Fintype.card ι := by
  classical
  let T : ι → Finset (ℕ × ℕ) := fun i => if i = j then boundary_pairs_finset B else range B ×ˢ range B
  let a : ι → ℕ × ℕ → ℂ := fun i p => if i = j then boundary_coefficient p else 1
  have h := sum_product_phase_expansion hU hΛ h_matrix_identity_2 c T a pair_difference_multivariate_polynomial_homogeneous fun i p hp => by
    by_cases hij : i = j <;> simp only [T, hij, ↓reduceIte] at hp
    exacts [pair_difference_bounded_multivariate_polynomial_homogeneous (.inr hp), pair_difference_bounded_multivariate_polynomial_homogeneous (.inl hp)]
  have log_height_bound : ∀ v, ((kernel U B c v * normSq (1 - phase_factor_multivariate_polynomial_homogeneous U c v j) : ℝ) : ℂ)
      = ∏ i, ∑ p ∈ T i, a i p * phase_factor_multivariate_polynomial_homogeneous U c v i ^ pair_difference_multivariate_polynomial_homogeneous p := by
    intro v
    rw [kernel, ← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
      mul_right_comm]
    push_cast
    rw [← ofReal_mul, norm_sq_times_one_minus_w_identity (phase_factor_conjugate_is_inverse U c _ _) (exp_ne_zero _) hB]
    congr 1
    · simp [T, a]
    · refine prod_congr rfl fun i hi => ?_
      simp [T, a, ne_of_mem_erase hi, norm_sq_geometric_sum_expansion_multivariate_polynomial_homogeneous (phase_factor_conjugate_is_inverse U c _ _) (exp_ne_zero _)]
  have hconst : ∀ i, (∑ p ∈ T i, if pair_difference_multivariate_polynomial_homogeneous p = 0 then a i p else 0)
      = if i = j then 2 else (B : ℂ) := by
    intro i
    by_cases hij : i = j
    · simp [T, a, hij, boundary_sum_diagonal_coefficients hB]
    · simpa [T, a, hij] using diagonal_count_in_product_range B
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.mpr (Fintype.card_pos_iff.mpr ⟨j⟩)
  apply ofReal_injective
  rw [ofReal_mul, ofReal_sum]
  simp_rw [log_height_bound]
  rw [h, prod_congr rfl fun i _ => hconst i, ← mul_prod_erase univ _ (mem_univ j), ite_eq_left rfl,
    prod_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi), prod_const, card_erase_of_mem
    (mem_univ j), card_univ, hm, Nat.add_sub_cancel]
  push_cast
  ring

private theorem round_exp_inequality (t : ℝ) :
    4 * |t - round t| ≤ ‖1 - exp (↑(2 * π * t) * I)‖ := by
  have e : (↑(2 * π * t) * I : ℂ)
      = I * ↑(2 * π * (t - round t)) + (round t : ℤ) * (2 * π * I) := by
    push_cast
    ring
  have h2 : 2 * π * (t - round t) / 2 = π * (t - round t) := by ring
  have hπ : |π * (t - round t)| = π * |t - round t| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have s_in_open_unit_ball := Real.mul_abs_le_abs_sin (x := π * (t - round t))
    (by rw [hπ]; nlinarith [Real.pi_pos, abs_sub_round t])
  rw [hπ, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at s_in_open_unit_ball
  rw [e, exp_add, exp_int_mul_two_pi_mul_I, mul_one, norm_sub_rev, norm_exp_I_mul_ofReal_sub_one,
    h2, Real.norm_eq_abs, abs_mul, abs_two]
  linarith

private theorem weighted_average_bound_multivariate_polynomial_homogeneous {β : Type} (s : Finset β) (P f : β → ℝ) (t : ℝ)
    (hP : ∀ v ∈ s, 0 ≤ P v) (hpos : 0 < ∑ v ∈ s, P v)
    (h : ∑ v ∈ s, P v * f v ≤ t * ∑ v ∈ s, P v) : ∃ v ∈ s, f v ≤ t := by
  by_contra! hcon
  obtain ⟨v₀, hv₀, hP₀⟩ := exists_lt_of_sum_lt (s := s) (f := fun _ => (0 : ℝ))
    (g := P) (by simpa using hpos)
  have := sum_lt_sum (fun v boolean_component_weight => mul_le_mul_of_nonneg_left (hcon v boolean_component_weight).le (hP v boolean_component_weight))
    ⟨v₀, hv₀, mul_lt_mul_of_pos_left (hcon v₀ hv₀) hP₀⟩
  rw [← sum_mul, mul_comm] at this
  linarith

theorem lattice_approximation_property_proof : lattice_approximation_property_multivariate_polynomial_homogeneous := by
  intro ι _ Λ U B hU hB hΛ h_matrix_identity_2 c
  classical
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hN : 0 < #(bounded_lattice_points Λ U) := card_pos.mpr ⟨0, by simp [mem_bounded_lattice_points_iff, hU, zero_mem]⟩
  have hK := kernel_lattice_sum_equals_cardinality_times_power hU hΛ h_matrix_identity_2 c
  have hswap : ∑ v ∈ bounded_lattice_points Λ U, kernel U B c v * ∑ j, normSq (1 - phase_factor_multivariate_polynomial_homogeneous U c v j)
      = ∑ j, ∑ v ∈ bounded_lattice_points Λ U, kernel U B c v * normSq (1 - phase_factor_multivariate_polynomial_homogeneous U c v j) := by
    simp_rw [mul_sum]
    exact sum_comm
  obtain ⟨v, boolean_component_weight, hle⟩ := weighted_average_bound_multivariate_polynomial_homogeneous (bounded_lattice_points Λ U) (kernel U B c)
    (fun v => ∑ j, normSq (1 - phase_factor_multivariate_polynomial_homogeneous U c v j)) (2 * Fintype.card ι / B)
    (fun v _ => prod_nonneg fun i _ => normSq_nonneg _) (by rw [hK]; positivity) <| by
      rw [hK, div_mul_eq_mul_div, le_div_iff₀ hB', mul_comm, hswap, mul_sum]
      simp only [kernel_normsq_sum_identity_proof hU hB hΛ h_matrix_identity_2 c, sum_const, card_univ, nsmul_eq_mul]
      linarith
  rw [mem_bounded_lattice_points_iff] at boolean_component_weight
  refine ⟨v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i), Λ.sub_mem boolean_component_weight.2 (hΛ _), fun i => ?_⟩
  set s := (v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i)
  have pow_k_eq_16 : 16 * s ^ 2 ≤ 2 * Fintype.card ι / B := by
    have h4 := round_exp_inequality ((v i : ℝ) / U - c i)
    have hi := single_le_sum (fun j _ => normSq_nonneg (1 - phase_factor_multivariate_polynomial_homogeneous U c v j)) (mem_univ i)
    rw [phase_factor_multivariate_polynomial_homogeneous, normSq_eq_norm_sq] at hi
    nlinarith [abs_nonneg s, sq_abs s]
  have habs : |2 * s| ≤ √(Fintype.card ι / B) := by
    apply Real.abs_le_sqrt
    rw [le_div_iff₀ hB'] at pow_k_eq_16 ⊢
    nlinarith
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  calc |((v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i)) i : ℝ) - U * c i|
      = U * |s| := by
        rw [← abs_of_pos hU', ← abs_mul, abs_of_pos hU']
        congr 1
        simp only [s, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        ring
    _ ≤ U * (√(Fintype.card ι / B) / 2) := by
        rw [abs_mul, abs_two] at habs
        gcongr
        linarith

end multivariate_polynomial_homogeneous
