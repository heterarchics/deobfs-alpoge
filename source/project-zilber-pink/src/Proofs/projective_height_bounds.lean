import Proofs.degree_height_telescoping
import Proofs.step_function_integral
import Proofs.lattice_sieve_nonzero
import Proofs.padic_log_valuation_bounds
import Proofs.entropy_step_convolution_2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace height_bounds_2
variable {A : masking_structure} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem height_shift_formula (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (u : ℕ) (v : Fin k) :
    degree_bound_main_theorems.linear_form_eval_degree_bound_main_theorems C.E v ((u : ℤ), 1) = u - N v := by
  simp [degree_bound_main_theorems.linear_form_eval_degree_bound_main_theorems, C.parameterized_level_map v, shear_update_and_product_bounds.negated_fin_embedding, sub_eq_add_neg]

theorem ball_bounds {y : A.M.F} {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) : p_adic_norm_formula y ≤ R :=
  (bounded_at_one_iff.2 hy).scaled_component_has.ball_bounds R.cast_nonneg A.lift_sum_formula.le

theorem le_R {y : A.M.F} {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) : p_adic_norm_formula y.is_rat_of ≤ R :=
  (step_function_structure_entropy_decomposition_determinant.le_R (L := A.M.Sub Unit) A.lift_sum_formula y).trans (ball_bounds hy)

theorem absolute_value_leq_norm {y : A.M.F} {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) : |y.step_mean| ≤ R :=
  (step_function_structure_entropy_decomposition_determinant.abs_value_bound_by_norm (L := A.M.Sub Unit) A.lift_sum_formula y).trans (ball_bounds hy)

theorem log_height_bilinear_bound (ℓ : Nat.Primes) (m : ℕ) (y x : A.M.F) :
    Real.log ℓ * (A.filter_add_step ℓ).b y ((A.filter_add_step ℓ).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • x)) ≤ m * Real.log ℓ * (p_adic_norm_formula x.is_rat_of * p_adic_norm_formula y.is_rat_of) := by
  have h := (A.filter_add_step ℓ).bilinear_form_bounded_by_norm_times_distance y ((A.filter_add_step ℓ).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • x))
  rw [theory_with_continuous_lub.dist_projection_to_origin_eq_norm, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, norm_smul_nnreal, NNReal.coe_natCast] at h
  calc Real.log ℓ * (A.filter_add_step ℓ).b y ((A.filter_add_step ℓ).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • x))
      ≤ Real.log ℓ * (p_adic_norm_formula y.is_rat_of * (m * p_adic_norm_formula x.is_rat_of)) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (Real.log_natCast_nonneg _)
    _ = m * Real.log ℓ * (p_adic_norm_formula x.is_rat_of * p_adic_norm_formula y.is_rat_of) := by ring

theorem weighted_variance_inequality {E : A.B.bounded_matrix_family k} {q : A.F × A.F} (hp : E.bounded_prime_predicate q) (hR : ∀ v, E.R v = R) (t : ℝ)
    {ln δ : Fin k → ℝ} (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * p_adic_norm_formula (E.box_sum_over_finite_set q).is_rat_of ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (p_adic_norm_formula (E.box_sum_over_finite_set q) ^ 2 - E.is_real_vector ^ 2) +
      (E.is_real_vector + (E.box_sum_over_finite_set q).step_mean) * ∑ v, (E.R v - (E.z v).step_mean) * ln v := by
  have is_real_vector : (E.is_real_vector : ℝ) = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, hR]
  have almost_every : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.box_sum_over_finite_set q) E.is_real_vector := E.step_id_on_valid hp ▸ E.bound_at_infinity hp.1
  have h_sieve_weight_2 : (E.box_sum_over_finite_set q).step_mean = ∑ v, (E.z v).step_mean := E.step_id_on_valid hp ▸ E.equals_sum hp.1
  have inner : t * (E.is_real_vector - (E.box_sum_over_finite_set q).step_mean) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).step_mean) * ln v := by
    rw [h_sieve_weight_2, matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (absolute_value_leq_norm (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (absolute_value_leq_norm almost_every)
  have iterated_ultrafilter_prod := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp (show lift_sum_formula (A.M.Sub Unit) = 1 from A.lift_sum_formula)]
  rw [is_real_vector] at iterated_ultrafilter_prod range ⊢
  linarith

theorem limit_matrix_convergence (hN : Function.Injective N) (hH : ∀ v, |N v| ≤ H) {u : ℤ} (hu : ∀ v, u - N v ≠ 0) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      Real.log |((u - N v : ℤ) : ℝ)| - k * Real.log (2 * H) ≤
        ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ := by
  classical
  have det : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      ∀ m, m ∣ u - N v → m ∣ u - N w → m ∣ D := fun v w hvw => by
    have ne : N w - N v ≠ 0 := sub_ne_zero.2 fun e => hvw (hN e.symm)
    have le : |N w - N v| ≤ 2 * H := by
      have := abs_le.1 (hH v)
      have := abs_le.1 (hH w)
      exact abs_le.2 ⟨by omega, by omega⟩
    refine ⟨N w - N v, ne, Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) ?_, fun m h h' => ?_⟩
    · rw [← Int.cast_abs]
      exact_mod_cast le
    · have := dvd_sub h h'
      rwa [show u - N v - (u - N w) = N w - N v by ring] at this
  obtain ⟨𝔓, 𝔔, hd, h⟩ :=
    euclidean_step_telescoping_bounds.limit_matrix_convergence hu (Real.log_natCast_nonneg (2 * H) |>.trans_eq (by push_cast; rfl)) det
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨disjoint_spans_preserved, mem, sieve_constant⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u - N v → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  rw [← euclidean_step_telescoping_bounds.padic_log_sum_eq_log_abs all, Finset.sum_union disjoint_spans_preserved]
  linarith

theorem log_inequality_basic {u : ℕ} {n : ℤ} (hu : 0 < u) (hH : 1 ≤ H) (hn : n < 0) (nat_le_mul_height_2 : |n| ≤ H) :
    Real.log |((u - n : ℤ) : ℝ)| ≤ Real.log u + Real.log (2 * H) := by
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have h_apply_11 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hn' : (-n : ℝ) ≤ H := by have := (abs_le.1 nat_le_mul_height_2).1; exact_mod_cast (by omega : -n ≤ (H : ℤ))
  have pos : (0 : ℝ) < ((u - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < u - n)
  rw [abs_of_pos pos, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log pos ?_
  push_cast
  nlinarith

theorem log_difference_lower_bound_height_bounds_5 {u : ℕ} {n : ℤ} (hu : 0 < u) (hn : n < 0) : Real.log u ≤ Real.log |((u - n : ℤ) : ℝ)| := by
  have pos : (0 : ℝ) < u := by exact_mod_cast hu
  refine Real.log_le_log pos ?_
  rw [← Int.cast_abs, abs_of_pos (by omega : (0 : ℤ) < u - n)]
  exact_mod_cast (by omega : (u : ℤ) ≤ u - n)

theorem ht_eq_sum {u : ℕ} (hu : 0 < u) : ht ((u : ℤ), 1) = Real.log u := by
  simp [ht, Nat.max_eq_left hu]

end height_bounds_2

open height_bounds_2 in
theorem existence_of_special_configuration_bilinear_form_box_bounds (h_bound_61 : degree_bound_main_theorems.bilinear_form_sum_decomposition) (h_witness_13 : degree_bound_main_theorems.log_two_hr_nonneg_lemma) : degree_log_bound_bilinear_form_box_bounds := by
  intro A k R H N z C u hu hneg
  set E := C.E
  set p : ℤ × ℤ := ((u : ℤ), 1)
  have hs : ∀ v, (u : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ≠ N v := fun v h => by
    have h' := congrArg (fun x : A.main_hypotheses_bundle_automorphic_transfer_framework_2 => (x : A.F)) h
    simp only [map_natCast, map_intCast] at h'
    have : (u : ℤ) = N v := by exact_mod_cast h'
    have := hneg v
    omega
  have existence_special_eigenvector : ((p.1 : A.F), (p.2 : A.F)) = (((u : A.main_hypotheses_bundle_automorphic_transfer_framework_2) : A.F), 1) := by simp [p]
  have hp : E.bounded_prime_predicate ((p.1 : A.F), (p.2 : A.F)) := existence_special_eigenvector ▸ degree_bound_main_assembly.sieve_nonzero_property.identity_lift_in_equivalence_class C hs
  have last_component_5 : C.box_sum_over_finite_set u = E.box_sum_over_finite_set ((p.1 : A.F), (p.2 : A.F)) := by rw [existence_special_eigenvector]; rfl
  have h_matrix_eq : (E.is_real_vector : ℝ) = k * R := by simp [E, matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, C.range]
  have almost_every : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.box_sum_over_finite_set ((p.1 : A.F), (p.2 : A.F))) E.is_real_vector := E.step_id_on_valid hp ▸ E.bound_at_infinity hp.1
  have hz : 0 ≤ ∑ v, A.D (z v) := Finset.sum_nonneg fun v _ => A.D_nonneg_witness_weighted_valuation (C.scaled_ker_projection v ▸ C.E.fin v)
  have hL : 0 ≤ Real.log (2 * (H : ℝ)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H)
  have hM : 0 ≤ Real.log (2 * (k : ℝ) * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  have h_sum_bound_4 : 0 ≤ error_term_polynomial 2000 k R H := by unfold error_term_polynomial; positivity
  have h_error_term_le : error_term_polynomial 2000 k R H ≤ (k + 1) * error_term_polynomial 2000 k R H := by
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) h_sum_bound_4]
  have hny := le_R almost_every
  have norm_nonneg_shifted := norm_nonneg_normed_cone_structure_3 (E.box_sum_over_finite_set ((p.1 : A.F), (p.2 : A.F))).is_rat_of
  rw [last_component_5]
  rcases Nat.eq_zero_or_pos E.is_real_vector with h0 | hR1
  · have hD := degree_bound_main_theorems.step_function_main_result A _ E.is_real_vector (last_component_5 ▸ degree_bound_main_assembly.sieve_nonzero_property.fin C hs) almost_every
    rw [h0] at hD hny
    simp only [CharP.cast_eq_zero, neg_zero, Finset.Ioc_self, Finset.sum_empty] at hD hny
    have : p_adic_norm_formula (E.box_sum_over_finite_set ((p.1 : A.F), (p.2 : A.F))).is_rat_of = 0 := le_antisymm hny norm_nonneg_shifted
    rw [hD, this]
    nlinarith
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · have : E.is_real_vector = 0 := by simp [E, matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, h]
      omega
    · exact h
  have hH : 1 ≤ H := by
    have := C.le ⟨0, hk⟩
    have := hneg ⟨0, hk⟩
    have : (1 : ℤ) ≤ H := by rw [abs_of_neg (by assumption)] at *; omega
    exact_mod_cast this
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR' : (1 : ℝ) ≤ k * R := by rw [← h_matrix_eq]; exact_mod_cast hR1
  have hnz : ∀ v, p_adic_norm_formula (E.z v).is_rat_of ≤ R := fun v => (le_R (E.int v)).trans_eq (by rw [C.range])
  obtain ⟨𝔓, hd, share⟩ := limit_matrix_convergence (u := (u : ℤ)) C.inj C.le fun v => by have := hneg v; omega
  have approx_norm : ∀ v, degree_bound_main_theorems.linear_form_eval_degree_bound_main_theorems E v p = u - N v := height_shift_formula C u
  have main := h_bound_61 A E p 𝔓 isCoprime_one_right hp hd
  have sec := h_witness_13 A E (2 * E.is_real_vector) (by omega) hR1
  simp only [approx_norm] at main
  rw [ht_eq_sum hu] at main
  set y := E.box_sum_over_finite_set ((p.1 : A.F), (p.2 : A.F)) with hy
  set t := Real.log u
  set L := Real.log (2 * (H : ℝ))
  have mid := weighted_variance_inequality hp C.range t (ln := fun v => ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ)
    (δ := fun _ => k * L) (fun _ => by positivity) fun v => by
      have := share v
      have := log_difference_lower_bound_height_bounds_5 hu (hneg v)
      linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at mid
  have existence_of_good_assignment : ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.filter_add_step ℓ).b y ((A.filter_add_step ℓ).nonunit_iff_valuation_lt_one ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
      t * (p_adic_norm_formula y.is_rat_of * ∑ v, p_adic_norm_formula (E.z v).is_rat_of) + L * (p_adic_norm_formula y.is_rat_of * ∑ v, p_adic_norm_formula (E.z v).is_rat_of) := by
    have one : ∀ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.filter_add_step ℓ).b y ((A.filter_add_step ℓ).nonunit_iff_valuation_lt_one ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
        (t + L) * (p_adic_norm_formula (E.z v).is_rat_of * p_adic_norm_formula y.is_rat_of) := fun v => by
      refine (Finset.sum_le_sum fun ℓ _ => log_height_bilinear_bound ℓ _ y (E.z v)).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg_normed_cone_structure_3 _) norm_nonneg_shifted)
      exact (euclidean_step_telescoping_bounds.sum_log_weighted_monotone _ _).trans (log_inequality_basic hu hH (hneg v) (C.le v))
    refine (Finset.sum_le_sum fun v _ => one v).trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hS : ∑ v, p_adic_norm_formula (E.z v).is_rat_of ≤ k * R := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun v => p_adic_norm_formula (E.z v).is_rat_of) R fun v _ => hnz v
    simpa using this
  have hS0 : 0 ≤ ∑ v, p_adic_norm_formula (E.z v).is_rat_of := Finset.sum_nonneg fun v _ => norm_nonneg_normed_cone_structure_3 _
  have prod : L * (p_adic_norm_formula y.is_rat_of * ∑ v, p_adic_norm_formula (E.z v).is_rat_of) ≤ L * ((k * R) * (k * R)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (hny.trans_eq h_matrix_eq) hS hS0 (by positivity)) hL
  have log_bound_11 : Real.log (2 * E.H * E.is_real_vector) ≤ L + Real.log (2 * (k : ℝ) * R) := by
    rw [C.H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3, h_matrix_eq, show (2 : ℝ) * H * (k * R) = (2 * H) * (k * R) by ring,
      Real.log_mul (by positivity) (by positivity)]
    have : Real.log ((k : ℝ) * R) ≤ Real.log (2 * (k : ℝ) * R) := Real.log_le_log (by positivity) (by linarith)
    linarith
  have h_log_bound_23 : Real.log (2 * (E.is_real_vector : ℝ)) = Real.log (2 * (k : ℝ) * R) := by rw [h_matrix_eq, mul_assoc]
  rw [h_log_bound_23, h_matrix_eq] at main
  rw [h_matrix_eq] at mid sec log_bound_11
  simp only [← hy] at mid
  have scaled_ker_projection : ∀ v, A.D (E.z v) = A.D (z v) := fun v => by rw [C.scaled_ker_projection]
  have h_norm_shift_eq : ∀ v, p_adic_norm_formula (E.z v).is_rat_of = p_adic_norm_formula (z v).is_rat_of := fun v => by rw [C.scaled_ker_projection]
  simp only [Finset.sum_neg_distrib, scaled_ker_projection] at sec
  simp only [h_norm_shift_eq] at existence_of_good_assignment prod hS0 ⊢
  have uniform_ball : (k : ℝ) ^ 2 * R ^ 2 * L ≤ k ^ 3 * R ^ 2 * L := by
    have : (k : ℝ) ^ 2 ≤ k ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg (R : ℝ)) hL)
    linarith
  have h_kr_sq_log_nonneg : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R) := by positivity
  have h_mul_le_right_4 := mul_le_mul_of_nonneg_right log_bound_11 (sq_nonneg ((k : ℝ) * R))
  have h_error_term_eq : error_term_polynomial 2000 k R H =
      2000 * (k ^ 3 * R ^ 2 * L) + 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R)) := by
    unfold error_term_polynomial; ring
  have ad_cubed_nilpotent : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  linarith
end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
