module

public import Proofs.sieve_mass_height_bound
public import Proofs.height_sublattice_bounds
public import Proofs.elliptic_height_prime_bounds
public import Proofs.telescoped_step_bound
public import Proofs.padic_log_valuation_bounds
public import Proofs.projection_orth_decomp
public import Proofs.lower_bound_thresholds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace entropy_structure
open matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (C : ℝ)
private theorem log_two_n_nonneg_height_and_prime_bounds (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)

theorem _root_.bounded_height_framework.E.gaussian_moment_pi_bound.property_d_holds_for_large_C {C : ℝ} (hC : 200 ≤ C) : d.main_inequality_property_height_and_prime_bounds C := by
  intro k E p ν 𝔓 hc hp hd hν
  have error_term_def := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.is_real_vector : ℝ)) (log_two_n_nonneg_height_and_prime_bounds E.is_real_vector))
  refine ⟨?_, fun v boolean_component_weight h => ?_⟩
  · have sum := euclidean_step_telescoping_bounds.sum_beta_bound d E ν hc hp hd hν (fun _ => 0) fun _ => euclidean_step_telescoping_bounds.per_step_bound_trivial d E hc hp
    rw [Finset.sum_const_zero] at sum
    simp only [weighted_prime_log_sum_height_and_prime_bounds]
    linarith
  · have sum := euclidean_step_telescoping_bounds.sum_beta_bound d E ν hc hp hd hν _ fun _ => euclidean_step_telescoping_bounds.continued_fraction_step_bound d E hp boolean_component_weight h
    rw [euclidean_step_telescoping_bounds.sum_difference_identity d (euclidean_step_telescoping_bounds.bound_at_infinity E hp)] at sum
    simp only [weighted_prime_log_sum_height_and_prime_bounds]
    linarith

section indexing_map_density_and_fiber_bounds
variable {k : ℕ} (E : bounded_matrix_family A k) {p : ℤ × ℤ}

private theorem E_matrix_entry_bound (v : Fin k) (i j : Fin 2) : |E.parameterized_level_map v i j| ≤ E.H := by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.parameterized_level_map v q.1 q.2).natAbs) (Finset.mem_univ (i, j))).trans
    (E.bound v)

private theorem H_at_least_one (v : Fin k) : 1 ≤ E.H := by
  by_contra h
  have zero : E.parameterized_level_map v = 0 := by
    ext i j
    exact abs_nonpos_iff.1 ((E_matrix_entry_bound E v i j).trans (by omega))
  simpa [zero] using E.one v

private theorem conductor_or_height_bound : E.is_real_vector = 0 ∨ (1 : ℝ) ≤ E.is_real_vector ∧ (1 : ℝ) ≤ E.H := by
  refine E.is_real_vector.eq_zero_or_pos.imp_right fun h => ?_
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨by exact_mod_cast h, by exact_mod_cast H_at_least_one E v⟩

private theorem abs_r_plus_Nx_bound {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have hH := (abs_nonneg a).trans ha
  have h₁ := mul_le_mul ha hb (abs_nonneg _) hH
  have h₂ := mul_le_mul hc he (abs_nonneg _) hH
  have h₃ := abs_add_le (a * b) (c * e)
  rw [abs_mul, abs_mul] at h₃
  linarith

private theorem log_u_bound (hc : IsCoprime p.1 p.2) (hp : E.bounded_prime_predicate (imag_det_def p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast euclidean_step_telescoping_bounds.coprime_pair_max_natAbs_ge_one_coprime_pair_iteration_bounds hc
  have hH : (0 : ℝ) < E.H := by exact_mod_cast H_at_least_one E v
  have le : |E.u v p| ≤ 2 * E.H * (max p.1.natAbs p.2.natAbs : ℕ) :=
    abs_r_plus_Nx_bound (E_matrix_entry_bound E v 0 0) (by rw [← Int.natCast_natAbs]; omega) (E_matrix_entry_bound E v 0 1)
      (by rw [← Int.natCast_natAbs]; omega)
  rw [ht, add_comm, ← Real.log_mul (by positivity) hN.ne']
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 (euclidean_step_telescoping_bounds.euclidean_value_nonzero E hp v)))
    (by simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_two] using (Int.cast_le (R := ℝ)).2 le)

private theorem pairwise_gcd_decomposition (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := fun v w h => by
  have ne : E.parameterized_level_map v 0 0 * E.parameterized_level_map w 0 1 - E.parameterized_level_map v 0 1 * E.parameterized_level_map w 0 0 ≠ 0 := fun e => E.reduced_matrix_construction h <| by
    simp only [E.cast, matrix_map_int_to_ring, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.1 e
  have le : |E.parameterized_level_map v 0 0 * E.parameterized_level_map w 0 1 - E.parameterized_level_map v 0 1 * E.parameterized_level_map w 0 0| ≤ (2 * E.H) ^ 2 := by
    have := abs_r_plus_Nx_bound (E_matrix_entry_bound E v 0 0) (E_matrix_entry_bound E w 0 1) (E_matrix_entry_bound E v 0 1)
      ((abs_neg _).trans_le (E_matrix_entry_bound E w 0 0))
    rw [mul_neg, ← sub_eq_add_neg] at this
    nlinarith
  refine ⟨_, ne, ?_, fun m => euclidean_step_telescoping_bounds.coprime_linear_combination_determinant hc⟩
  rw [← Nat.cast_two (R := ℝ), ← Real.log_pow]
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) (by exact_mod_cast le)

private theorem limit_matrix_convergence (hc : IsCoprime p.1 p.2) (hp : E.bounded_prime_predicate (imag_det_def p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ weighted_prime_log_sum_height_and_prime_bounds (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.local_log_bilinear_form ℓ (E.u v p) y z ≤
        A.power_param (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (p_adic_norm_formula z.is_rat_of * p_adic_norm_formula y.is_rat_of) := by
  classical
  obtain ⟨𝔓, 𝔔, hd, h⟩ := euclidean_step_telescoping_bounds.limit_matrix_convergence (euclidean_step_telescoping_bounds.euclidean_value_nonzero E hp)
    (mul_nonneg zero_le_two (log_two_n_nonneg_height_and_prime_bounds E.H)) (pairwise_gcd_decomposition E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨disjoint_spans_preserved, mem, sieve_constant⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (mem ℓ).2 (.inl hℓ), ?_, fun y z => ?_⟩
  · rw [← euclidean_step_telescoping_bounds.padic_log_sum_eq_log_abs all, Finset.sum_union disjoint_spans_preserved, weighted_prime_log_sum_height_and_prime_bounds]
    linarith
  · have low := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔔 v) => (neg_le_abs _).trans (euclidean_step_telescoping_bounds.pairing_log_bound_euclidean_step_telescoping_bounds ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at low
    rw [global_pairing_decomposes_over_primes (euclidean_step_telescoping_bounds.euclidean_value_nonzero E hp v) y z _ all, Finset.sum_union disjoint_spans_preserved]
    linarith [mul_le_mul_of_nonneg_right sieve_constant (mul_nonneg (norm_nonneg_normed_cone_structure_3 z.is_rat_of) (norm_nonneg_normed_cone_structure_3 y.is_rat_of))]

variable {d C} in
private theorem mass_height_inequality_conjecture.lower_bound_on_regulator_term (h : d.mass_height_inequality_conjecture C) (ν : geometric_data A) :
    -∑ v, d.corrected_integral_def ν (E.z v) - 4 * C * (E.is_real_vector ^ 2 * Real.log (2 * E.H) + E.is_real_vector ^ 2 * Real.log (2 * E.is_real_vector)) ≤
      d.degree_plus_weighted_log ν (E.atom_collection (2 * E.is_real_vector)) := by
  refine le_of_eq_of_le ?_ (h E ν _ le_rfl)
  rw [Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_two]
  rcases conductor_or_height_bound E with h₀ | ⟨hR, hH⟩
  · simp [h₀]
  · rw [Real.log_mul (x := 2 * E.H) (by positivity) (by positivity)]
    ring

private theorem weighted_variance_inequality (hp : E.bounded_prime_predicate (imag_det_def p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def p)).is_rat_of ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def p)) ^ 2 - E.is_real_vector ^ 2) +
      (E.is_real_vector + (E.box_sum_over_finite_set (imag_det_def p)).step_mean) * ∑ v, (E.R v - (E.z v).step_mean) * ln v := by
  have is_real_vector : (E.is_real_vector : ℝ) = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, hR]
  have inner : t * (E.is_real_vector - (E.box_sum_over_finite_set (imag_det_def p)).step_mean) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).step_mean) * ln v := by
    rw [euclidean_step_telescoping_bounds.equals_sum E hp, matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (euclidean_step_telescoping_bounds.absolute_value_leq_norm (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (euclidean_step_telescoping_bounds.absolute_value_leq_norm (euclidean_step_telescoping_bounds.bound_at_infinity E hp))
  have iterated_ultrafilter_prod := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp (show lift_sum_formula (A.M.Sub Unit) = 1 from A.mass)]
  rw [is_real_vector] at iterated_ultrafilter_prod range ⊢
  linarith
end indexing_map_density_and_fiber_bounds

theorem _root_.bounded_height_framework.E.gaussian_moment_pi_bound.d_property_at_large_C {C₁ C₂ C : ℝ} (indicator_nnreal_module_map_teichmuller : d.mass_height_inequality_conjecture C₁) (h₁ : 0 ≤ C₁) (star : d.main_inequality_property_height_and_prime_bounds C₂) (h₂ : 0 ≤ C₂) (hC : 8 * C₁ + C₂ ≤ C) : d.elliptic_height_bound C := by
  intro k E p hc hp
  have low := indicator_nnreal_module_map_teichmuller.lower_bound_on_regulator_term E (geometric_data.triv A)
  have main := (star E p (geometric_data.triv A) (fun _ => ∅) hc hp (fun _ _ _ => by simp) fun _ => by simp).1
  have height := mul_nonneg (Real.log_natCast_nonneg (max p.1.natAbs p.2.natAbs)) (sq_nonneg (p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def p))))
  simp only [weighted_prime_log_sum_height_and_prime_bounds, Finset.sum_empty, mul_zero, Finset.sum_const_zero, trivial_equals_D] at low main
  rw [← ht] at height
  rcases conductor_or_height_bound E with h₀ | ⟨hR, hH⟩
  · simp only [h₀, Nat.cast_zero] at low main ⊢
    linarith
  have h_log_inequality_3 : Real.log (2 * E.H) ≤ Real.log (2 * E.H * E.is_real_vector) := Real.log_le_log (by positivity) (by nlinarith)
  have h_log_bound_23 : Real.log (2 * E.is_real_vector) ≤ Real.log (2 * E.H * E.is_real_vector) := Real.log_le_log (by positivity) (by nlinarith)
  have sq := sq_nonneg (E.is_real_vector : ℝ)
  linarith [mul_le_mul_of_nonneg_left h_log_inequality_3 (mul_nonneg h₁ sq), mul_le_mul_of_nonneg_left h_log_bound_23 (mul_nonneg h₁ sq),
    mul_le_mul_of_nonneg_left h_log_bound_23 (mul_nonneg h₂ sq),
    mul_le_mul_of_nonneg_right hC (mul_nonneg sq ((log_two_n_nonneg_height_and_prime_bounds E.is_real_vector).trans h_log_bound_23))]



theorem _root_.bounded_height_framework.E.gaussian_moment_pi_bound.property_d_holds_for_specific_C {C : ℝ} (hC : 8 * 90 + 200 ≤ C) : d.elliptic_height_bound C :=
  bounded_height_framework.E.gaussian_moment_pi_bound.d_property_at_large_C d (indicator_nnreal_module_map_teichmuller := bounded_height_framework.E.gaussian_moment_pi_bound.E_lower_bound_90 d (le_refl (90 : ℝ))) (h₁ := by norm_num) (star := bounded_height_framework.E.gaussian_moment_pi_bound.property_d_holds_for_large_C d (le_refl (200 : ℝ))) (h₂ := by norm_num) hC

private theorem composite_log_bound_by {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) (k R H : ℕ) :
    4 * C₁ * ((k * R : ℕ) ^ 2 * Real.log (2 * H) + (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ))) +
      C₂ * (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ)) + 10 * (k ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ error_term_polynomial C k R H := by
  have uniform_ball : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rw [pow_succ _ 2, sq]
    exact_mod_cast Nat.mul_le_mul_right k (Nat.le_mul_self k)
  have X := mul_nonneg (sq_nonneg (R : ℝ)) (log_two_n_nonneg_height_and_prime_bounds H)
  have Y := mul_nonneg (sq_nonneg ((k * R : ℕ) : ℝ)) (log_two_n_nonneg_height_and_prime_bounds (k * R))
  have X' := mul_nonneg (pow_nonneg k.cast_nonneg 3) X
  rw [error_term_polynomial, mul_assoc 2 (k : ℝ)]
  rw [Nat.cast_mul] at Y ⊢
  linarith [mul_le_mul_of_nonneg_right hC X', mul_le_mul_of_nonneg_right hC Y, mul_nonneg h₂ X',
    mul_le_mul_of_nonneg_right uniform_ball (mul_nonneg h₁ X)]

theorem _root_.bounded_height_framework.E.gaussian_moment_pi_bound.property_d_for_large_C {C₁ C₂ C : ℝ} (indicator_nnreal_module_map_teichmuller : d.mass_height_inequality_conjecture C₁) (h₁ : 0 ≤ C₁) (star : d.main_inequality_property_height_and_prime_bounds C₂) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) : d.elliptic_height_decomposition C := by
  intro k E R p ν hR hc hp hν
  have is_real_vector : E.is_real_vector = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, hR]
  obtain ⟨𝔓, hd, share⟩ := limit_matrix_convergence E hc hp
  obtain ⟨fin, inf⟩ := star E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.2 fun ℓ hℓ h_mem_prime_factors => hν ℓ h_mem_prime_factors v ((share v).1 ℓ hℓ)
  have low := indicator_nnreal_module_map_teichmuller.lower_bound_on_regulator_term E ν
  have err := is_real_vector ▸ composite_log_bound_by h₁ h₂ hC k R E.H
  have h_log_inequality_3 := log_two_n_nonneg_height_and_prime_bounds E.H
  have dual_property_10 : ∀ v, p_adic_norm_formula (E.z v).is_rat_of * p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def p)).is_rat_of ≤ k * R ^ 2 := fun v => by
    have := mul_le_mul (euclidean_step_telescoping_bounds.le_R (E.int v)) (euclidean_step_telescoping_bounds.le_R (euclidean_step_telescoping_bounds.bound_at_infinity E hp)) (norm_nonneg_normed_cone_structure_3 _) (by positivity)
    rw [hR, is_real_vector, Nat.cast_mul] at this
    linarith
  have existence_of_good_assignment : ∑ v, ∑ ℓ ∈ 𝔓 v, A.local_log_bilinear_form ℓ (E.u v p) (E.box_sum_over_finite_set (imag_det_def p)) (E.z v) ≤
      ∑ v, A.power_param (E.u v p) (E.box_sum_over_finite_set (imag_det_def p)) (E.z v) + 2 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) := by
    refine (Finset.sum_le_sum fun v _ => ((share v).2.2 _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (dual_property_10 v) (by positivity)) _)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have mid : ∀ ln h_weights : Fin k → ℝ, (∀ v, 0 ≤ h_weights v) →
      (∀ v, ht p - h_weights v ≤ Real.log |(E.u v p : ℝ)| + ln v) →
      ht p * p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def p)).is_rat_of ^ 2 - 4 * k * R ^ 2 * ∑ v, h_weights v - 8 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) ≤
        ht p * (p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def p)) ^ 2 - E.is_real_vector ^ 2) + (E.is_real_vector + (E.box_sum_over_finite_set (imag_det_def p)).step_mean) *
          (∑ v, (E.R v - (E.z v).step_mean) * weighted_prime_log_sum_height_and_prime_bounds (𝔓 v) (E.u v p) + ∑ v, (E.R v - (E.z v).step_mean) * ln v) := by
    intro ln h_weights pos h
    have := weighted_variance_inequality E hp hR (ht p) (ln := fun v => weighted_prime_log_sum_height_and_prime_bounds (𝔓 v) (E.u v p) + ln v)
      (δ := fun v => h_weights v + k * (2 * Real.log (2 * E.H))) (fun v => add_nonneg (pos v) (by positivity))
      fun v => by linarith [(share v).2.1, h v]
    simp only [mul_add (E.R _ - _ : ℝ), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have h_weights : ∀ v, ht p - max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤ Real.log |(E.u v p : ℝ)| + 0 := fun v => by
    linarith [le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0]
  refine ⟨?_, fun v => ?_, fun v₀ boolean_component_weight h => ?_⟩
  · have := mid (fun _ => 0) _ (fun v => le_max_right _ 0) h_weights
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  · have power_param := (le_abs_self _).trans (global_pairing_log_bound (euclidean_step_telescoping_bounds.euclidean_value_nonzero E hp v) (E.box_sum_over_finite_set (imag_det_def p)) (E.z v))
    have err := composite_log_bound_by (C := C) le_rfl le_rfl (by linarith) k R E.H
    have uniform_ball : (k : ℝ) ≤ k ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero k
    have X := mul_nonneg (sq_nonneg (R : ℝ)) h_log_inequality_3
    linarith [mul_le_mul_of_nonneg_right (log_u_bound E hc hp v)
        (mul_nonneg (norm_nonneg_normed_cone_structure_3 (E.z v).is_rat_of) (norm_nonneg_normed_cone_structure_3 (E.box_sum_over_finite_set (imag_det_def p)).is_rat_of)),
      mul_le_mul_of_nonneg_left (dual_property_10 v) h_log_inequality_3, mul_le_mul_of_nonneg_right uniform_ball X,
      mul_nonneg (pow_nonneg k.cast_nonneg 3) X]
  ·
    have node : ht p = Real.log |(E.u v₀ p : ℝ)| + Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      have u : E.u v₀ p = p.1 := by simp [bounded_matrix_family.u, boolean_component_weight]
      have h₁ : (p.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (u ▸ euclidean_step_telescoping_bounds.euclidean_value_nonzero E hp v₀)
      have h₂ : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
      simp [u, euclidean_step_telescoping_bounds.ht_eq_log_abs_when_first_smaller h, Real.log_div h₂ h₁]
    have := mid (fun v => if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (fun v => if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) (fun v => by positivity) fun v => by
        by_cases e : v = v₀
        · simp [e, node]
        · simpa only [ne_eq, e, not_false_eq_true, ite_true, ite_false] using h_weights v
    have main := inf v₀ boolean_component_weight h
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_filter] at this
    rw [show d.cross_entropy_sum (E.box_sum_over_finite_set (imag_det_def p)) (E.z v₀) (k * R) R = d.cross_entropy_sum _ _ E.is_real_vector (E.R v₀) by rw [is_real_vector, hR]]
    linarith


theorem _root_.bounded_height_framework.E.gaussian_moment_pi_bound.energy_bound_lower_threshold {C : ℝ} (hC : 4 * 90 + 200 + 10 ≤ C) : d.elliptic_height_decomposition C :=
  bounded_height_framework.E.gaussian_moment_pi_bound.property_d_for_large_C d (indicator_nnreal_module_map_teichmuller := bounded_height_framework.E.gaussian_moment_pi_bound.E_lower_bound_90 d (le_refl (90 : ℝ))) (h₁ := by norm_num) (star := bounded_height_framework.E.gaussian_moment_pi_bound.property_d_holds_for_large_C d (le_refl (200 : ℝ))) (h₂ := by norm_num) hC

end entropy_structure
end entropy_decomposition_determinant
