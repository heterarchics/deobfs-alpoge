module
public import Proofs.sl2_modular_approximation
public import Proofs.weighted_prime_exception
import Proofs.projective_distance_sieve
import Proofs.zeta_frobenius_convergence
import Proofs.rank_filtration_monotone
import Proofs.step_infimum_distance_metric
import Proofs.coprime_matrix_submodule
import Proofs.sieve_mass_height_bound
import Proofs.lift_matrix_approximation
import Proofs.projection_norm_lipschitz
import Proofs.projection_orth_decomp

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A}

open Classical in
theorem rational_approximation_distance_bound (hA : d.good_curve_structure 2000) (ω : prime_weight_structure) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1)
    {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (differentiability_of_matrix_determinant : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v w => parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, matrix_max_abs_entry (parameterized_level_map v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, parameterized_level_map v 0 0 * p.1 + parameterized_level_map v 0 1 * p.2 ≠ 0)
    (term_cwfroh : 1 ≤ Hn) (nonvanishing_log_representation : Real.log Hn ≤ S) (h_approx_bound_22 : ht p ≤ Real.log Hn) {y : Fin k → A.M.F} {R : ℝ} {B : Fin k → ℝ}
    (hy : ∀ v, IsRat d (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ w, IsRat d w (k * (R + 3) + 2 * k)
        (∑ v, B v + 4000 * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3)))) ∧
      ω.weight_exception_sum_bound δ fun P => ∀ nd : Fin k → OnePoint (algebraic_closure_zmod P), Function.Injective nd →
        (∀ v, matrix_linear_form_apply (parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0) → ∀ s : OnePoint (algebraic_closure_zmod P), s ∉ Set.range nd →
        (matrix_step_filtration_foundations.scaled_y0 s).1 * (p.2 : algebraic_closure_zmod P) = (matrix_step_filtration_foundations.scaled_y0 s).2 * (p.1 : algebraic_closure_zmod P) → ∀ z : OnePoint (algebraic_closure_zmod P) → (A.res P).M.F,
          dist (A.field_map P w) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (A.field_map P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).step_mean| := by
  classical
  have top_val_eq : lift_sum_formula (A.M.Sub Unit) = 1 := submodule_index_one A
  obtain ⟨u₀, u₁, huv⟩ := id hp
  have hp_w : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    by_contra hc
    push_neg at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set R' : ℕ := ⌈R⌉₊ + 2 with hR'
  have h_intro_var_66 : (k : ℝ) * R' ≤ k * (R + 3) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · have r_nonneg : 0 ≤ R := (hy ⟨0, hk⟩).range.power_six_bound top_val_eq
      have h1 : (R' : ℝ) ≤ R + 3 := by
        have := Nat.ceil_lt_add_one r_nonneg
        rw [hR']; push_cast; linarith
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
  have h_approx_bound_21 : ∀ v, ∃ w : A.M.F, A.finite_step_range_condition w ∧ step_function_periodic_bounded w 1 (R' : ℝ) ∧ d.D w ≤ B v ∧ dist w (y v) ≤ 2 ∧
      |w.step_mean| ≤ 2 := by
    intro v
    obtain ⟨w, h1, h2, h3, h4, h5⟩ := IsRat.quantize_step hA (hy v) (δ := 1) (R' := (R' : ℝ)) one_pos
      (by rw [hR']; push_cast; have := Nat.le_ceil R; linarith)
    exact ⟨w, h1, h2, h3, by linarith, by linarith⟩
  choose index_map_apply index_map_property h_index_map_prop h_witness_67 h_index_bound index_map_exists using h_approx_bound_21
  have hint : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (index_map_apply v) R' := by
    intro v
    obtain ⟨hs, hr⟩ := h_index_map_prop v
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R' : ℝ) + 1) (by linarith)
  have det_eq_one_3 : ∀ v, (matrix_map_int_to_ring ℚ (parameterized_level_map v)).det = 1 := by
    intro v
    have h1 := (Int.castRingHom ℚ).map_det (parameterized_level_map v)
    rw [RingHom.mapMatrix_apply, differentiability_of_matrix_determinant v] at h1
    simpa [matrix_map_int_to_ring] using h1.symm
  obtain ⟨E, he_apply, h_matrix_family, morphism_point, h_taylor_eq, h_eval_factorization⟩ : ∃ E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k, (∀ v, E.z v = index_map_apply v) ∧ E.parameterized_level_map = parameterized_level_map ∧
      E.H = Hn ∧ (∀ v, E.R v = R') ∧ ∀ v, E.g v = matrix_map_int_to_ring ℚ (parameterized_level_map v) :=
    ⟨{ g := fun v => matrix_map_int_to_ring ℚ (parameterized_level_map v)
       det := fun v => by rw [det_eq_one_3 v]; exact one_ne_zero
       reduced_matrix_construction := fun v w hvw h => hap hvw (by
         have h2 : ((parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 : ℤ) : ℚ) = 0 := by
           simp only [matrix_map_int_to_ring, Matrix.map_apply] at h
           push_cast
           rw [h]; ring
         exact_mod_cast h2)
       z := index_map_apply
       R := fun _ => R'
       int := hint
       parameterized_level_map := parameterized_level_map
       cast := fun _ => rfl
       one := differentiability_of_matrix_determinant
       fin := index_map_property
       H := Hn
       bound := hH }, fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have twisted_steps_in_complement : E.bounded_prime_predicate (imag_det_def p) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [imag_det_def, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases hp_w ℚ with h | h
      · exact h h0.1
      · exact h h0.2
    · intro h0
      apply hoff v
      have h2 : ((parameterized_level_map v 0 0 * p.1 + parameterized_level_map v 0 1 * p.2 : ℤ) : ℚ) = 0 := by
        push_cast
        simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, h_eval_factorization, matrix_map_int_to_ring, imag_det_def] using h0
      exact_mod_cast h2
  set F := E.box_sum_over_finite_set (imag_det_def p) with hF
  have h_fund_domain_finite : A.finite_step_range_condition F := matroid_structure_entropy_decomposition_determinant_3.field_element_property E.tomatrix_step_function_data_structure (fun v => by rw [show E.tomatrix_step_function_data_structure.z v = index_map_apply v from he_apply v]; exact index_map_property v) (imag_det_def p)
  have h_probabilistic_independence_bounds : step_function_threshold_probabilistic_independence_bounds F E.is_real_vector := Lift.integrality_transfer (euclidean_step_telescoping_bounds.bound_at_infinity E twisted_steps_in_complement)
  have step_mean_bound_2 : F.step_mean = ∑ v, (index_map_apply v).step_mean := by
    rw [hF, euclidean_step_telescoping_bounds.equals_sum E twisted_steps_in_complement]; simp only [he_apply]
  have h_matrix_eq : (E.is_real_vector : ℝ) = k * R' := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, h_taylor_eq]
  have step_mean_bound_3 : |F.step_mean| ≤ 2 * k := by
    rw [step_mean_bound_2]
    calc |∑ v, (index_map_apply v).step_mean| ≤ ∑ v, |(index_map_apply v).step_mean| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => index_map_exists v
      _ = 2 * k := by simp [mul_comm]
  have h_finite_dim_4 := hA.elliptic_height E p hp twisted_steps_in_complement
  have h_intro_var2 : ∑ v, d.D (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => by rw [he_apply v]; exact h_witness_67 v
  have h_rank_sum_ne_zero : (0 : ℝ) ≤ E.is_real_vector := Nat.cast_nonneg _
  have h_rank_sum : (E.is_real_vector : ℝ) ≤ S := by rw [h_matrix_eq]; linarith
  have hw := IsRat.is_rat_of hA h_fund_domain_finite h_probabilistic_independence_bounds
  have h_nonneg_product_38 : (0 : ℝ) ≤ k * (R + 3) ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact Or.inr hk
    · exact Or.inl (by have := (hy ⟨0, hk⟩).range.power_six_bound top_val_eq; positivity)
  have h_pos_9 : (0 : ℝ) < Hn := by exact_mod_cast term_cwfroh
  have h_one_le_hn : (1 : ℝ) ≤ Hn := by exact_mod_cast term_cwfroh
  have h_log_height_sum : d.D F ≤ ∑ v, B v + 4000 * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have h0 : (E.is_real_vector : ℝ) = 0 := by rw [h_matrix_eq]; simp
      simp only [h0] at h_finite_dim_4
      simp only [Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h_finite_dim_4 ⊢
      linarith
    · have r_nonneg : 0 ≤ R := (hy ⟨0, hk⟩).range.power_six_bound top_val_eq
      have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h_r_prime_ge_two : (2 : ℝ) ≤ R' := by rw [hR']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈R⌉₊]
      have h_rank_sum_ge_two : (2 : ℝ) ≤ E.is_real_vector := by rw [h_matrix_eq]; nlinarith only [from_membership, h_r_prime_ge_two]
      have rho_existence : (3 : ℝ) ≤ k * (R + 3) := by nlinarith only [from_membership, r_nonneg]
      have total_rank_sum_bound : (E.is_real_vector : ℝ) ≤ k * (R + 3) := by rw [h_matrix_eq]; exact h_intro_var_66
      have h_rho_ge_one : (1 : ℝ) ≤ 2 * Hn * (k * (R + 3)) := by
        calc (1 : ℝ) ≤ 2 * 1 * 3 := by norm_num
          _ ≤ 2 * Hn * (k * (R + 3)) := by gcongr
      have l_pos : 0 ≤ Real.log (2 * Hn * (k * (R + 3))) := Real.log_nonneg h_rho_ge_one
      have log_hn_bound : Real.log Hn ≤ Real.log (2 * Hn * (k * (R + 3))) :=
        Real.log_le_log h_pos_9 (by nlinarith only [h_one_le_hn, rho_existence])
      have log_rank_bound_2 : Real.log (2 * Hn * E.is_real_vector) ≤ Real.log (2 * Hn * (k * (R + 3))) :=
        Real.log_le_log (by positivity) (by gcongr)
      have hsq : (E.is_real_vector : ℝ) ^ 2 ≤ (k * (R + 3)) ^ 2 := pow_le_pow_left₀ h_rank_sum_ne_zero total_rank_sum_bound 2
      have analytic_approx_3 : (E.is_real_vector : ℝ) ^ 2 * ht p ≤ (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by
        have ht_nonneg : ht p ≤ Real.log (2 * Hn * (k * (R + 3))) := h_approx_bound_22.trans log_hn_bound
        calc (E.is_real_vector : ℝ) ^ 2 * ht p ≤ (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) :=
              mul_le_mul_of_nonneg_left ht_nonneg (sq_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right hsq l_pos
      have h1x : (1 : ℝ) ≤ 2 * Hn * E.is_real_vector := by
        calc (1 : ℝ) ≤ 2 * 1 * 2 := by norm_num
          _ ≤ 2 * Hn * E.is_real_vector := by gcongr
      have iterated_tower_bounds_3 : (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * Hn * E.is_real_vector) ≤
          (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) :=
        mul_le_mul hsq log_rank_bound_2 (Real.log_nonneg h1x) (sq_nonneg _)
      have h_ceil_bound_2 : 0 ≤ (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3))) := by positivity
      rw [morphism_point] at h_finite_dim_4
      linarith only [h_finite_dim_4, h_intro_var2, analytic_approx_3, iterated_tower_bounds_3, h_ceil_bound_2]
  refine ⟨F.is_rat_of, hw.mono (by rw [h_matrix_eq]; linarith) h_log_height_sum, ?_⟩
  obtain ⟨energy_minus_max_def, h_approx_sieve, good_reduction_bound, approximation_last_component⟩ := hA.goodReduction E
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.is_real_vector * (∑ v, d.D (E.z v) + 2000 * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector)) with hX
  have h_step_cond : X ≤ 2 * S * (S + 6000 * S ^ 3) := by
    have hS0 : 0 < S := by linarith
    have nonvanishing_log_representation : Real.log (2 * E.H * E.is_real_vector) ≤ 3 * S := by
      rcases eq_or_lt_of_le h_rank_sum_ne_zero with h0 | h0
      · rw [← h0]; simp; linarith
      · have h2 : Real.log (2 * E.H * E.is_real_vector) = Real.log 2 + Real.log E.H + Real.log E.is_real_vector := by
          have h_alg_indep_apply : (0 : ℝ) < E.H := by rw [morphism_point]; exact h_pos_9
          rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) h_alg_indep_apply.ne']
        have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have h4 : Real.log E.is_real_vector ≤ E.is_real_vector - 1 := Real.log_le_sub_one_of_pos h0
        have h5 : Real.log (E.H : ℝ) ≤ S := by rw [morphism_point]; exact nonvanishing_log_representation
        linarith
    have h_log_nonneg_29 : 0 ≤ Real.log (2 * E.H * E.is_real_vector) := by
      rcases eq_or_lt_of_le h_rank_sum_ne_zero with h0 | h0
      · rw [← h0]; simp
      · apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ E.is_real_vector := by
          have : 0 < E.is_real_vector := by exact_mod_cast h0
          exact_mod_cast this
        have h2 : (1 : ℝ) ≤ E.H := by rw [morphism_point]; exact h_one_le_hn
        nlinarith
    have opaque_X_property_from_group_data : ∑ v, d.D (E.z v) + 2000 * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector) ≤ S + 6000 * S ^ 3 := by
      have h1 : (E.is_real_vector : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ h_rank_sum_ne_zero h_rank_sum 2
      have h2 : (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.H * E.is_real_vector) ≤ S ^ 2 * (3 * S) :=
        mul_le_mul h1 nonvanishing_log_representation h_log_nonneg_29 (sq_nonneg _)
      have h3 : S ^ 2 * (3 * S) = 3 * S ^ 3 := by ring
      linarith only [h_intro_var2, hB, h2, h3]
    have h_analytic_closure : 0 ≤ S + 6000 * S ^ 3 := by positivity
    calc X = 2 * E.is_real_vector * (∑ v, d.D (E.z v) + 2000 * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector)) := rfl
      _ ≤ 2 * E.is_real_vector * (S + 6000 * S ^ 3) := mul_le_mul_of_nonneg_left opaque_X_property_from_group_data (by positivity)
      _ ≤ 2 * S * (S + 6000 * S ^ 3) := by gcongr
  let f : Nat.Primes → ℝ := fun P => 16 * E.is_real_vector * energy_minus_max_def P / δ ^ 2
  have rational_in_zmultiples_implies_zero : ∀ P, 0 ≤ f P := fun P => by have := h_approx_sieve P; positivity
  have h_f_property_2 : ∑ P ∈ ω.S, f P * Real.log P ≤ 16 * E.is_real_vector * X / δ ^ 2 := by
    calc ∑ P ∈ ω.S, f P * Real.log P = 16 * E.is_real_vector / δ ^ 2 * ∑ P ∈ ω.S, energy_minus_max_def P * Real.log P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f]
          ring
      _ ≤ 16 * E.is_real_vector / δ ^ 2 * X := mul_le_mul_of_nonneg_left (good_reduction_bound ω.S) (by positivity)
      _ = 16 * E.is_real_vector * X / δ ^ 2 := by ring
  refine prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.from_weighted_log_bound ω f rational_in_zmultiples_implies_zero (K := 1) one_pos h_f_property_2)
    (sieve_parameter_inequality hS hδ h_rank_sum_ne_zero h_rank_sum h_step_cond hΛ) ?_
  intro P _ hfP nd hinj hnd s hs group_action_jet_smoothness z
  have h_exists_4 : 4 * (E.is_real_vector : ℝ) * energy_minus_max_def P < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.is_real_vector : ℝ) * energy_minus_max_def P < δ ^ 2 := by
      have := hfP
      simp only [f] at this
      rwa [div_lt_one (by positivity)] at this
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have height_bound_bilinear : ∀ v, ((parameterized_level_map v 0 0 : ℤ) : algebraic_closure_zmod P) ≠ 0 ∨ ((parameterized_level_map v 0 1 : ℤ) : algebraic_closure_zmod P) ≠ 0 := by
    intro v
    by_contra hc
    push_neg at hc
    have h1 := congrArg (fun x : ℤ => (x : algebraic_closure_zmod P)) ((Matrix.det_fin_two (parameterized_level_map v)).symm.trans (differentiability_of_matrix_determinant v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := one_point_proportional_to_vector (hp_w (algebraic_closure_zmod P)) group_action_jet_smoothness
  have h_degree_shift_nonzero : ∀ v, matrix_linear_form_apply (parameterized_level_map v) ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)) ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, one_point_linear_form_injective (height_bound_bilinear v) (hnd v) ?_⟩
    rw [hcs]
    simp only [matrix_linear_form_apply, Prod.smul_mk, smul_eq_mul] at h0 ⊢
    linear_combination c * h0
  have h_pairwise_coprime : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 := by
    intro v w hvw hdvd
    apply hvw
    apply hinj
    have hm : ((parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 : ℤ) : algebraic_closure_zmod P) = 0 :=
      (CharP.intCast_eq_zero_iff (algebraic_closure_zmod P) P _).2 hdvd
    push_cast at hm
    apply one_point_linear_form_injective (height_bound_bilinear v) (hnd v)
    have hw := hnd w
    simp only [matrix_linear_form_apply] at hw
    rcases height_bound_bilinear w with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination ((parameterized_level_map v 0 0 : ℤ) : algebraic_closure_zmod P) * hw - (matrix_step_filtration_foundations.scaled_y0 (nd w)).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (matrix_step_filtration_foundations.scaled_y0 (nd w)).1 * hm + ((parameterized_level_map v 0 1 : ℤ) : algebraic_closure_zmod P) * hw
  obtain ⟨E', h_k_exists_3⟩ := E.exists_reduction_mod_prime_submodule_elimination_and_entropy_3 P (by rw [h_matrix_family]; exact h_pairwise_coprime)
  have twisted_all_steps_2 : E'.bounded_prime_predicate ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases hp_w (algebraic_closure_zmod P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have := h_degree_shift_nonzero v
      simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, h_k_exists_3.1 v, h_matrix_family, matrix_map_int_to_ring, matrix_linear_form_apply] using this
  have dist_lt_half_delta : dist (A.field_map P F) (E'.box_sum_over_finite_set ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P))) < δ / 2 := by
    have h := (approximation_last_component P E' h_k_exists_3).2 p twisted_all_steps_2
    have h0 := dist_nonneg (x := A.field_map P F) (y := E'.box_sum_over_finite_set ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)))
    nlinarith only [h, h0, h_exists_4, h_delta_nonneg_3]
  let z' : OnePoint (algebraic_closure_zmod P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.field_map P (index_map_apply h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.field_map P (index_map_apply v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    simp only [z', dif_pos h]
    rw [hinj h.choose_spec]
  have h_apply_11 : limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z' s = E'.box_sum_over_finite_set ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)) := by
    rw [zeta_equals_divisor_eval_general (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, distance_invariant_under_scaling E' _ hc0, distance_eq_canonical_on_valid E' twisted_all_steps_2]
    · have := hnd v
      simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, h_k_exists_3.1 v, h_matrix_family, matrix_map_int_to_ring, matrix_linear_form_apply] using this
    · rw [h_k_exists_3.2.1 v, hz' v, he_apply v]
  have sub_unit_val_eq_one : lift_sum_formula ((A.res P).M.Sub Unit) = 1 := matrix_reduction_relation.sub_unit_trivial (A.res P)
  have hGH : dist (A.field_map P F) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, (dist (A.field_map P (y v)) (z (nd v)) + 2) := by
    calc dist (A.field_map P F) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (A.field_map P F) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z' s) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [h_apply_11]; exact dist_lt_half_delta.le
          · exact sum_dist_le_sum_dist (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (A.field_map P (index_map_apply v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          simp only [hz']
      _ ≤ δ / 2 + ∑ v, (dist (A.field_map P (y v)) (z (nd v)) + 2) := by
          gcongr with v
          calc dist (A.field_map P (index_map_apply v)) (z (nd v))
              ≤ dist (A.field_map P (index_map_apply v)) (A.field_map P (y v)) + dist (A.field_map P (y v)) (z (nd v)) :=
                dist_triangle _ _ _
            _ ≤ 2 + dist (A.field_map P (y v)) (z (nd v)) := by
                gcongr
                exact (map_is_lipschitz_one_lattice_configuration_box_element P _ _).trans (h_index_bound v)
            _ = dist (A.field_map P (y v)) (z (nd v)) + 2 := by ring
  have h_step_mean_sum : (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s).step_mean = ∑ v, (z (nd v)).step_mean := by
    rw [sum_component (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z) (s := s),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  have h_val_ideal : dist (A.field_map P F).is_rat_of (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ≤
      dist (A.field_map P F) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) +
        |(limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s).step_mean| := by
    set G := A.field_map P F
    set H := limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s
    have h1 := step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps sub_unit_val_eq_one G.is_rat_of H
    rw [step_function_structure_entropy_decomposition_determinant.valuation_idempotent sub_unit_val_eq_one, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero sub_unit_val_eq_one] at h1
    have h2 := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist sub_unit_val_eq_one G H
    have h3 := dist_nonneg (x := G.is_rat_of) (y := H.is_rat_of)
    have h4 := dist_nonneg (x := G.is_rat_of) (y := H)
    have h5 := dist_nonneg (x := G) (y := H)
    have reduction_coordinate_height_dichotomy := abs_nonneg H.step_mean
    have h7 := sq_abs H.step_mean
    have hb2 : dist G.is_rat_of H.is_rat_of ^ 2 ≤ dist G H ^ 2 := by nlinarith only [h2, h3]
    have main_implication_one_holds_number_theoretic_transfer : dist G.is_rat_of H ^ 2 ≤ (dist G H + |H.step_mean|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, reduction_coordinate_height_dichotomy]
    nlinarith only [main_implication_one_holds_number_theoretic_transfer, h4, h5, reduction_coordinate_height_dichotomy]
  calc dist (A.field_map P F.is_rat_of) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s)
      = dist (A.field_map P F).is_rat_of (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) := by rw [Lift.lift_proj_commutes]
    _ ≤ dist (A.field_map P F) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) +
        |(limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s).step_mean| := h_val_ideal
    _ ≤ δ / 2 + ∑ v, (dist (A.field_map P (y v)) (z (nd v)) + 2) + |∑ v, (z (nd v)).step_mean| := by
        rw [h_step_mean_sum] at *
        linarith
    _ ≤ ∑ v, dist (A.field_map P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).step_mean| := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

end additive_combinatorics_sieve
