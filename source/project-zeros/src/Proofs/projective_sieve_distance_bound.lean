module

public import Proofs.sieve_equidistribution_estimate
import Proofs.distortion_coprime_bounds
import Proofs.truncation_scaling_distortion
import Proofs.rational_approximation_bound
import Proofs.sl2_approximation
import Proofs.projective_distance_sieve
import Proofs.matrix_null_vector_bounds
import Proofs.zeta_frobenius_convergence
import Proofs.step_projection_volume
import Proofs.frobenius_twist_construction
import Proofs.coprime_matrix_submodule
import Proofs.lift_construction_height_bound
import Proofs.projection_norm_lipschitz
import Proofs.admissible_density_projection
import Proofs.projection_orth_decomp
import Proofs.riemann_sum_norm_bounds
import Proofs.step_function_lattice_metric
import Proofs.step_function_convolution_2
import Proofs.joint_measure_shifts
import Proofs.sup_convolution_approximation
import Proofs.step_function_operations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution spectral_character_approximation.truncation_scaling_distortion_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

def projective_point_mod_p_approximation_bounds_3 (P : ℕ) (pt : ℤ × ℤ) : OnePoint (ZMod P) :=
  if ((pt.2 : ℤ) : ZMod P) = 0 then OnePoint.infty
  else OnePoint.some (((pt.1 : ℤ) : ZMod P) * (((pt.2 : ℤ) : ZMod P))⁻¹)

private theorem core_map_evaluation_commute (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    (w.core P).core_morphism_map (fibonacci_map_zmod_p (P : ℕ) C Z r) = limit_of_frobenius_twists (P : ℕ) (C.map (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)))
      (fun s => (w.core P).core_morphism_map (Z (Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)) s))) (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ) r) := by
  unfold fibonacci_map_zmod_p Core.core_morphism_map
  rw [commorphism_preserves_weighted_sum]

private theorem zmod_eq_iff_dvd (P : Nat.Primes) (x y : ℤ) : (x : algebraic_closure_zmod P) = (y : algebraic_closure_zmod P) ↔ ((P : ℕ) : ℤ) ∣ x - y := by
  rw [← sub_eq_zero, ← Int.cast_sub, CharP.intCast_eq_zero_iff (algebraic_closure_zmod P) (P : ℕ)]

private theorem distinct_points_injection_and_projection (P : Nat.Primes) {k : ℕ} {ν : Fin k → ℤ} {pt : ℤ × ℤ}
    (hd : ∀ v v', v ≠ v' → ¬ ((P : ℕ) : ℤ) ∣ ν v - ν v') (ho : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ pt.1 - ν v * pt.2) :
    (Function.Injective fun v => ((ν v : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) ∧
      (∀ v, matrix_linear_form_apply (matrix_from_fin3 (ν v)) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 ((ν v : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) = 0) ∧
      entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ) (projective_point_mod_p_approximation_bounds_3 (P : ℕ) pt) ∉ Set.range (fun v => ((ν v : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) ∧
      (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ) (projective_point_mod_p_approximation_bounds_3 (P : ℕ) pt))).1 * (pt.2 : algebraic_closure_zmod P) =
        (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ) (projective_point_mod_p_approximation_bounds_3 (P : ℕ) pt))).2 * (pt.1 : algebraic_closure_zmod P) ∧
      (∀ v, entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ) (option_int_type.mk_word (P : ℕ) (some (ν v))) = ((ν v : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) ∧
      Function.Injective fun v => option_int_type.mk_word (P : ℕ) (some (ν v)) := by
  have log_height_rational_bound : ∀ a : ℤ, entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ) (option_int_type.mk_word (P : ℕ) (some a)) = ((a : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) :=
    fun a => by simp [entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k, option_int_type.mk_word]
  have hinj : Function.Injective fun v => ((ν v : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) := by
    intro v v' h
    by_contra kernel_nonzero_2
    exact hd v v' kernel_nonzero_2 ((zmod_eq_iff_dvd P _ _).1 (OnePoint.coe_injective h))
  refine ⟨hinj, fun v => ?_, ?_, ?_, fun v => log_height_rational_bound (ν v), ?_⟩
  · simp [matrix_linear_form_apply, matrix_from_fin3, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3]
  · rintro ⟨v, boolean_component_weight⟩
    unfold projective_point_mod_p_approximation_bounds_3 at boolean_component_weight
    split_ifs at boolean_component_weight with h0
    · simp [entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k] at boolean_component_weight
    · have h2 : (pt.2 : algebraic_closure_zmod P) ≠ 0 := by
        intro h; apply h0
        apply (algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P)).injective
        simpa using h
      simp [entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k] at boolean_component_weight
      apply ho v
      rw [← zmod_eq_iff_dvd]
      push_cast
      rw [boolean_component_weight]
      field_simp
  · unfold projective_point_mod_p_approximation_bounds_3
    split_ifs with h0
    · have h2 : (pt.2 : algebraic_closure_zmod P) = 0 := by
        have := congrArg (algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P)) h0
        simpa using this
      simp [entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3, h2]
    · have h2 : (pt.2 : algebraic_closure_zmod P) ≠ 0 := by
        intro h; apply h0
        apply (algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P)).injective
        simpa using h
      simp [entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3]
      field_simp
  · intro v v' h
    apply hinj
    have := congrArg (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ) (K := algebraic_closure_zmod P)) h
    simp only [log_height_rational_bound] at this
    exact this

open Classical in
theorem main_distance_bound_approximation_bounds_3 {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (hk : 3 ≤ k) (h_length_bound_2 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ}
    (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt) (log_height_upper_bound_height_bounds_and_monotonicity : (∀ v, (|ν v| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (g_le_t : (t : ℝ) ≤ sc.G) (R : ℕ) (h_smul_collinear : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (z : Fin k → approximation_data_field_sieve_construction w Γ) {o : ℝ} (ho : ∀ v, approximable_by_ball (z v) (R / t) o)
    (hz : ∀ v, matrix_word_data.shift_invariance_bounds (z v) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T)) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    sc.ω.weight_exception_sum_bound (1 / sc.T) fun P =>
      (Function.Injective fun v => option_int_type.mk_word (P : ℕ) (some (ν v))) ∧
      ∀ (y : Fin k → (w.core P).W'.M.F) (Z : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F),
        (∀ v, Z (option_int_type.mk_word (P : ℕ) (some (ν v))) = t • y v) →
        dist (w.A.field_map P ((to_multilinear_map hν pt t R z).Y X))
          ((w.core P).core_morphism_map (((k : ℝ≥0) * t)⁻¹ •
            fibonacci_map_zmod_p (P : ℕ) (Finset.univ.image fun v => option_int_type.mk_word (P : ℕ) (some (ν v))) Z (projective_point_mod_p_approximation_bounds_3 (P : ℕ) pt))) ≤
          2 * (∑ v, dist (w.A.field_map P ((z v).Y X)) ((w.core P).core_morphism_map (y v))) / k + 10 * o + 20 / t + 10 / sc.T := by
  classical
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_t_pos_2 : (0 : ℝ) < sc.T := by linarith
  have subordinate_pair : sc.T ≤ sc.G := sc.t_upper_bound
  have h_t_pos : (0 : ℝ) < t := lt_of_lt_of_le h_t_pos_2 htT
  have height_of_finite_family_nonneg : 0 < t := by exact_mod_cast h_t_pos
  have k_at_least_three : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have transition_matrix_existence : (0 : ℝ) < k := by linarith
  set H : ℝ := sc.T ^ (1 / 1000 : ℝ) with h_height_def
  have one_le_h : 1 ≤ H := Real.one_le_rpow (by linarith) (by norm_num)
  have hHT : H ≤ sc.T := by
    calc H ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_o_nonneg : 0 ≤ o := by
    obtain ⟨u, -, hud⟩ := ho ⟨0, by omega⟩ X hX
    exact dist_nonneg.trans hud
  have h_approx_bound_23 : ∀ v, ∃ index_map_apply : w.A.M.F, w.A.finite_step_range_condition index_map_apply ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations index_map_apply (2 * R + 2) ∧ w.d.D index_map_apply ≤ t * sc.G ^ 20 ∧
      dist index_map_apply (t • (z v).Y X) ≤ 2 + 2 * (t * (1 / sc.T)) + 4 * (t * o) := by
    intro v
    obtain ⟨u, h_u_in_r, hud⟩ := ho v X hX
    exact exists_approximate_scaled_point w ((z v).mean X hX) height_of_finite_family_nonneg h_u_in_r hud (hz v X hX)
  choose index_map_apply index_map_property h_is_integral_adjoin h_witness_54 h_index_bound using h_approx_bound_23
  have hℓ : ∀ v, dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z v).Y X)) (t • (z v).Y X) ≤ 2 * (t * o) + 1 := by
    intro v
    obtain ⟨u, h_u_in_r, hud⟩ := ho v X hX
    exact scaled_element_close height_of_finite_family_nonneg h_u_in_r hud
  set parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => matrix_from_fin3 (ν v) with h_cond
  have det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1 := fun v => shear_matrix_det_one (ν v)
  have hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0 := shear_rows_pairwise_independent hν
  set D₂ := build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap index_map_apply (2 * R + 2) h_is_integral_adjoin with d_bound
  set F₂ := D₂.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)) with hF₂
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.2 existence_special_eigenvector.1
  have zero_character_bounded_denominator : ((pt.1 : ℚ), (pt.2 : ℚ)) ≠ 0 := coprime_int_pair_nonzero_mod_p 0 zero_ne_one hp
  set cc : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hcc
  have cc_eq_inv_kt : (cc : ℝ) = ((k : ℝ) * t)⁻¹ := by rw [hcc]; push_cast; ring
  have hY : (to_multilinear_map hν pt t R z).Y X = cc • ((construct_approximating_family hν t R z X).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).is_rat_of := rfl
  have last_component_7 := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances (construct_approximating_family hν t R z X) D₂ rfl _ zero_character_bounded_denominator
  have coeff_complex_height_bound : ∀ v, (construct_approximating_family hν t R z X).z v = matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z v).Y X) := fun v => rfl
  have h_extra_34 : ∀ v, D₂.z v = index_map_apply v := fun v => rfl
  simp only [coeff_complex_height_bound, h_extra_34] at last_component_7
  have almost_every : ∀ v, dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z v).Y X)) (index_map_apply v) ≤ 3 + 2 * (t * (1 / sc.T)) + 6 * (t * o) := by
    intro v
    have := dist_triangle (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z v).Y X)) (t • (z v).Y X) (index_map_apply v)
    linarith [hℓ v, h_index_bound v, dist_comm (index_map_apply v) (t • (z v).Y X)]
  have dist_lt_half_delta : dist ((to_multilinear_map hν pt t R z).Y X) (cc • F₂.is_rat_of) ≤
      (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) := by
    rw [hY, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
    gcongr
    calc _ ≤ _ := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (submodule_index_one w.A) _ _
      _ ≤ _ := last_component_7
      _ ≤ ∑ _v : Fin k, (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o)) := Finset.sum_le_sum fun v _ => almost_every v
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := by linarith
  set Hn : ℕ := ⌈H⌉₊ with term_odirzr
  have hn_ge_one : 1 ≤ Hn := Nat.one_le_iff_ne_zero.2 (by
    rw [term_odirzr]; exact (Nat.ceil_pos.2 (by linarith)).ne')
  have ceil_le_h_add_one : (Hn : ℝ) ≤ H + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hsup : ∀ v, matrix_max_abs_entry (parameterized_level_map v) ≤ Hn := by
    intro v
    have hν' : (ν v).natAbs ≤ Hn := by
      have h1 : ((ν v).natAbs : ℝ) ≤ H := by rw [Nat.cast_natAbs, Int.cast_abs]; exact log_height_upper_bound_height_bounds_and_monotonicity.1 v
      exact_mod_cast h1.trans (Nat.le_ceil H)
    unfold matrix_max_abs_entry
    apply Finset.sup_le
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j <;> simp [parameterized_level_map, matrix_from_fin3, hn_ge_one, hν']
  have hoff : ∀ v, parameterized_level_map v 0 0 * pt.1 + parameterized_level_map v 0 1 * pt.2 ≠ 0 := by
    intro v h
    apply existence_special_eigenvector.2 v
    simp [parameterized_level_map, matrix_from_fin3] at h
    linarith
  have hB : ∑ v, w.d.D (index_map_apply v) ≤ k * (t * sc.G ^ 20) := by
    calc _ ≤ ∑ _v : Fin k, t * sc.G ^ 20 := Finset.sum_le_sum fun v _ => h_witness_54 v
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_alg_map_mem : (k : ℝ) ≤ sc.G := h_length_bound_2.trans (hHT.trans subordinate_pair)
  have hQ : (k : ℝ) * ((2 * R + 2 : ℕ) : ℝ) ≤ 4 * sc.G ^ 5 := by
    have h4 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ wronskian_valuation_bounds_2
    have valuation_compat : ((2 * R + 2 : ℕ) : ℝ) ≤ 4 * sc.G ^ 4 := by push_cast; linarith
    calc (k : ℝ) * ((2 * R + 2 : ℕ) : ℝ) ≤ sc.G * (4 * sc.G ^ 4) := by gcongr
      _ = 4 * sc.G ^ 5 := by ring
  have h_bound_ge : (k : ℝ) * (t * sc.G ^ 20) ≤ sc.G ^ 22 := by
    calc (k : ℝ) * (t * sc.G ^ 20) ≤ sc.G * (sc.G * sc.G ^ 20) := by gcongr
      _ = sc.G ^ 22 := by ring
  have hL : Real.log (2 * Hn * ((k : ℝ) * ((2 * R + 2 : ℕ) : ℝ))) ≤ 16 * sc.G ^ 6 := by
    refine (Real.log_le_self (by positivity)).trans ?_
    have h1 : (Hn : ℝ) ≤ 2 * sc.G := by linarith
    calc 2 * (Hn : ℝ) * ((k : ℝ) * ((2 * R + 2 : ℕ) : ℝ)) ≤ 2 * (2 * sc.G) * (4 * sc.G ^ 5) := by gcongr
      _ = 16 * sc.G ^ 6 := by ring
  have h_log_cubed_eq_2 := linear_bound_in_inverse h_sc_lower_bound subordinate_pair hΛ (by positivity) hQ h_bound_ge hL
  have hM1 := matrix_distortion_bound w.f_prime_additive sc.ω (by positivity : (0 : ℝ) < 1 / (2 * sc.T)) parameterized_level_map det_bound_divisibility hap hn_ge_one hsup hp hoff index_map_apply
    h_is_integral_adjoin index_map_property hB h_log_cubed_eq_2
  have hM2 := coprime_modular_existence sc.ω hν existence_special_eigenvector one_le_h h_length_bound_2 log_height_upper_bound_height_bounds_and_monotonicity.1 log_height_upper_bound_height_bounds_and_monotonicity.2.1 log_height_upper_bound_height_bounds_and_monotonicity.2.2
  have hn := cubic_over_lambda_bound h_sc_lower_bound subordinate_pair hΛ (by linarith) hHT
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω hM2 hM1) (by
    have : 1 / (2 * sc.T) + 1 / (2 * sc.T) = 1 / sc.T := by field_simp; ring
    linarith) ?_
  intro P _ hPQ
  obtain ⟨⟨hd, h_w_le_m⟩, hfP⟩ := hPQ
  obtain ⟨h_injective_6, height_bound_bilinear, h_injection_result, group_action_jet_smoothness, h_val_fixes_rat, algebra_map_injective_3⟩ := distinct_points_injection_and_projection P hd h_w_le_m
  refine ⟨algebra_map_injective_3, fun y Z one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩
  set nd : Fin k → OnePoint (algebraic_closure_zmod P) := fun v => ((ν v : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) with hnd
  set s : OnePoint (algebraic_closure_zmod P) := entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ) (projective_point_mod_p_approximation_bounds_3 (P : ℕ) pt) with hs
  set h_inductive_2 : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F :=
    fun u => (w.core P).core_morphism_map (Z (Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)) u)) with h_trace_eq_3
  have h_nd_eq_core : ∀ v, h_inductive_2 (nd v) = t • (w.core P).core_morphism_map (y v) := by
    intro v
    simp only [h_trace_eq_3, hnd]
    rw [← h_val_fixes_rat v, Function.leftInverse_invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)).injective, one_point_weighted_sum_probabilistic_independence_bounds v, Core.nnonneg_smul]
  have hC : (Finset.univ.image fun v => option_int_type.mk_word (P : ℕ) (some (ν v))).map (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)) =
      Finset.univ.image nd := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  have htarget : (w.core P).core_morphism_map (cc • fibonacci_map_zmod_p (P : ℕ) (Finset.univ.image fun v => option_int_type.mk_word (P : ℕ) (some (ν v))) Z
      (projective_point_mod_p_approximation_bounds_3 (P : ℕ) pt)) = cc • limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) h_inductive_2 s := by
    rw [Core.nnonneg_smul, core_map_evaluation_commute, hC]
  rw [htarget]
  have sub_unit_val_eq_one : top_val ((w.A.res P).M.Sub Unit) = 1 := field_lifting_and_implicit_function.sub_unit_trivial (w.A.res P)
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  set H₀ := limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) h_inductive_2 s with h_mem_ideal
  set triangular_matrix : Fin k → ℝ := fun v => dist (w.A.field_map P ((z v).Y X)) ((w.core P).core_morphism_map (y v)) with h_forall_k_j
  have h_exists_6 := hfP nd h_injective_6 height_bound_bilinear s h_injection_result group_action_jet_smoothness h_inductive_2
  have step_mean_bound_4 : ∀ v, |((w.core P).core_morphism_map (y v)).step_mean| ≤ triangular_matrix v := by
    intro v
    have h := step_function_structure_entropy_decomposition_determinant.abs_val_le_dist sub_unit_val_eq_one (w.A.field_map P ((z v).Y X)) ((w.core P).core_morphism_map (y v))
    rw [(restriction_preserves_invariants P _).1, (z v).mean X hX, zero_sub, abs_neg] at h
    exact h
  have h_step_mean_sum : |H₀.step_mean| ≤ t * ∑ v, triangular_matrix v := by
    rw [h_mem_ideal, sum_component (p := (P : ℕ)) (N := Finset.univ.image nd) (z := h_inductive_2) (s := s),
      Finset.sum_image (fun a _ b _ h => h_injective_6 h)]
    simp only [h_nd_eq_core, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous]
    rw [← Finset.mul_sum, abs_mul, abs_of_nonneg h_t_pos.le]
    gcongr
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => step_mean_bound_4 v)
  have h_val_ideal : dist (w.A.field_map P F₂).is_rat_of H₀ ≤ dist (w.A.field_map P F₂) H₀ + |H₀.step_mean| := by
    set G₀ := w.A.field_map P F₂
    have h1 := step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps sub_unit_val_eq_one G₀.is_rat_of H₀
    rw [step_function_structure_entropy_decomposition_determinant.valuation_idempotent sub_unit_val_eq_one, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero sub_unit_val_eq_one] at h1
    have h2 := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist sub_unit_val_eq_one G₀ H₀
    have h3 := dist_nonneg (x := G₀.is_rat_of) (y := H₀.is_rat_of)
    have h4 := dist_nonneg (x := G₀.is_rat_of) (y := H₀)
    have h5 := dist_nonneg (x := G₀) (y := H₀)
    have reduction_coordinate_height_dichotomy := abs_nonneg H₀.step_mean
    have h7 := sq_abs H₀.step_mean
    have hb2 : dist G₀.is_rat_of H₀.is_rat_of ^ 2 ≤ dist G₀ H₀ ^ 2 := by nlinarith only [h2, h3]
    have main_implication_one_holds_number_theoretic_transfer : dist G₀.is_rat_of H₀ ^ 2 ≤ (dist G₀ H₀ + |H₀.step_mean|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, reduction_coordinate_height_dichotomy]
    nlinarith only [main_implication_one_holds_number_theoretic_transfer, h4, h5, reduction_coordinate_height_dichotomy]
  have dist_index_map_bound : ∀ v, dist (w.A.field_map P (index_map_apply v)) (h_inductive_2 (nd v)) ≤ (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * triangular_matrix v := by
    intro v
    rw [h_nd_eq_core v]
    have h1 : dist (w.A.field_map P (index_map_apply v)) (w.A.field_map P (t • (z v).Y X)) ≤ 2 + 2 * (t * (1 / sc.T)) + 4 * (t * o) :=
      (restriction_is_contraction P _ _).trans (h_index_bound v)
    have h2 : dist (w.A.field_map P (t • (z v).Y X)) (t • (w.core P).core_morphism_map (y v)) = t * triangular_matrix v := by
      rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
    linarith [dist_triangle (w.A.field_map P (index_map_apply v)) (w.A.field_map P (t • (z v).Y X)) (t • (w.core P).core_morphism_map (y v))]
  have hsum : ∑ v, dist (w.A.field_map P (index_map_apply v)) (h_inductive_2 (nd v)) ≤
      k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * ∑ v, triangular_matrix v := by
    calc _ ≤ ∑ v, ((2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * triangular_matrix v) := Finset.sum_le_sum fun v _ => dist_index_map_bound v
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.mul_sum]
  have h_dist_bound_32 : dist (w.A.field_map P (cc • F₂.is_rat_of)) (cc • H₀) ≤
      (cc : ℝ) * (1 / (2 * sc.T) / 2 + (k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * ∑ v, triangular_matrix v) +
        t * ∑ v, triangular_matrix v) := by
    rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, Lift.lift_proj_commutes, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
    gcongr
    linarith
  have dist_res_map_le : dist (w.A.field_map P ((to_multilinear_map hν pt t R z).Y X)) (w.A.field_map P (cc • F₂.is_rat_of)) ≤
      (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) := (restriction_is_contraction P _ _).trans dist_lt_half_delta
  have distance_triangle_ineq := dist_triangle (w.A.field_map P ((to_multilinear_map hν pt t R z).Y X)) (w.A.field_map P (cc • F₂.is_rat_of)) (cc • H₀)
  set ideal_power_estimates := ∑ v, triangular_matrix v with hSd
  have theorem_implies : (0 : ℝ) < k * t := by positivity
  have e1 : (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) = 3 / t + 2 / sc.T + 6 * o := by
    rw [cc_eq_inv_kt]; field_simp
  have e2 : (cc : ℝ) * (1 / (2 * sc.T) / 2 + (k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * ideal_power_estimates) + t * ideal_power_estimates) =
      1 / (4 * sc.T * (k * t)) + (2 / t + 2 / sc.T + 4 * o) + 2 * ideal_power_estimates / k := by
    rw [cc_eq_inv_kt]; field_simp; ring
  have eval_rename_sum_inr_eq_aeval_map : 1 / (4 * sc.T * (k * t)) ≤ 1 / t := by
    apply one_div_le_one_div_of_le h_t_pos
    have h1 : (1 : ℝ) ≤ 4 * sc.T * k := by nlinarith only [h_sc_lower_bound, k_at_least_three]
    calc (t : ℝ) = 1 * t := (one_mul _).symm
      _ ≤ (4 * sc.T * k) * t := by gcongr
      _ = 4 * sc.T * (k * t) := by ring
  have bounded_rational_projection_from_linear_map : 2 * ideal_power_estimates / k = 2 * (∑ v, dist (w.A.field_map P ((z v).Y X)) ((w.core P).core_morphism_map (y v))) / k := rfl
  have is_match_at : 0 ≤ 1 / (t : ℝ) := by positivity
  have h_mem_subring : 0 ≤ 1 / sc.T := by positivity
  have f1 : 20 / (t : ℝ) = 20 * (1 / t) := by ring
  have f2 : 10 / sc.T = 10 * (1 / sc.T) := by ring
  have swap_first_second_components : 3 / (t : ℝ) = 3 * (1 / t) := by ring
  have pair_four_eq_and : 2 / (t : ℝ) = 2 * (1 / t) := by ring
  have pair_five_eq_ex : 2 / sc.T = 2 * (1 / sc.T) := by ring
  linarith only [distance_triangle_ineq, dist_res_map_le, h_dist_bound_32, e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, is_match_at, h_mem_subring, f1, f2, swap_first_second_components, pair_four_eq_and, pair_five_eq_ex]

end spectral_character_approximation.sieve_equidistribution.approximation_bounds
