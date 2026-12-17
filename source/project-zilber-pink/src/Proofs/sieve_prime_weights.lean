module
public import Proofs.schmidt_decomposition_approximation
public import Proofs.bilinear_form_asymptotics
import Proofs.height_volume_scaling
import Proofs.projection_orth_decomp
import Proofs.lattice_step_functions
import Proofs.asymptotic_big_o_bounds
import Proofs.minkowski_depth_limits

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.measure_minkowski_constructions.exponential_dominance_and_sieve_inequality
theorem exists_homomorphism_lift {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} (hG : d.auxiliary_condition_height_and_prime_bounds C) {k : ℕ} (hk : 2 ≤ k)
    (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (off : E.bounded_prime_predicate (0, 1)) : ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
    (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
      ∑ v, d.D (E.z v) + C * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector)) ∧
    ∀ (ℓ : Nat.Primes) (z' : A.M.F) (ρ : ℕ), E.bounded_prime_predicate (imag_det_def (ℓ, 1)) → A.finite_step_range_condition z' → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z' ρ →
      normed_smul_metric_space.p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def (0, 1))).is_rat_of ^ 2 / k -
        dist z' ((k : ℝ≥0)⁻¹ • E.box_sum_over_finite_set (imag_det_def (0, 1))) * normed_smul_metric_space.p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def (0, 1))).is_rat_of -
        2 * ρ * τ₀ ℓ ≤
      (A.pl ℓ).b (E.box_sum_over_finite_set (imag_det_def (ℓ, 1))) ((A.pl ℓ).nonunit_iff_valuation_lt_one z') := by
  obtain ⟨τ₀, hτ, hsum, hb⟩ := hG E off; refine ⟨τ₀, hτ, hsum, fun ℓ z' ρ hoff hz hρ => ?_⟩
  have key := hb ℓ ℓ z' ρ (by exact_mod_cast ℓ.prop.ne_zero) (by simpa [imag_det_def] using hoff) hz hρ
  have hct := matrix_step_filtration_foundations.matrix_entry_bound_conjTranspose A.mass E.tomatrix_step_function_data_structure hk 1 (by simp) (by simpa [imag_det_def] using off) k
    (by rw [NNReal.coe_natCast]; linarith) (by exact_mod_cast (by omega : k ≠ 0)) z' ρ hρ
  have hd := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (L := A.M.Sub Unit) A.mass z' ((k : ℝ≥0)⁻¹ • E.box_sum_over_finite_set (imag_det_def (0, 1)))
  rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps] at hd
  simp only [padicValInt_self, imag_det_def, Int.cast_zero, Int.cast_one, Int.cast_natCast, Nat.cast_one,
    one_smul, one_mul, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    neg_zero, NNReal.coe_natCast] at key hct hd ⊢
  nlinarith [mul_le_mul_of_nonneg_right hd (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (E.box_sum_over_finite_set (0, 1)).is_rat_of)]

variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev}
  {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0} (F : S.schmidt_decomposition_data Z α γ w k N a)

theorem nonvanishing_linear_form_on_data {s : ℤ} (hs : ∀ v, s ≠ N v) (i : ℕ) : (F.E i).bounded_prime_predicate (imag_det_def (s, 1)) := by
  refine ⟨by simp [imag_det_def], fun v h => hs v ?_⟩
  simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, (F.E i).cast, F.parameterized_level_map, imag_det_def, matrix_map_int_to_ring] at h
  exact_mod_cast (by linarith : (s : ℚ) = N v)

theorem eventual_divisor_sum_bound : ∀ᶠ i in (R.U : Filter ℕ), ∑ v, S.d.D ((F.E i).z v) +
    S.c₀ * (F.E i).is_real_vector ^ 2 * Real.log (2 * (F.E i).H * (F.E i).is_real_vector) ≤ R.J i ^ 4 := by
  have left_kernel_of_one_minus_eps := (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (by norm_num : 2 < 3)).isBigO.comp_tendsto
    (ultrafilter_growth_data.tendsto_R_J_atTop (R := R))
  have rr := S_cubed_plus_one_le_T_pow_c (((asymptotic_bounds_and_scaling.ceil_plus_const_big_o_J_pow_one_tenth (fun _ => by positivity)
    ((asymptotic_bounds_and_scaling.lam_big_o_J_pow_one_tenth S).const_mul_left ((2 * a : ℝ≥0) : ℝ)) 0).const_mul_left k))
  refine big_O_power_implies_eventual_bound ((IsBigO.fun_sum fun v _ => (derivative_big_O_squared ?_).trans left_kernel_of_one_minus_eps).add
    (.of_bound (|S.c₀| * (2 * F.H)) ?_))
  · simpa only [F.z] using (F.rep.map_submodule_by_linear (F.g v)).1.1
  filter_upwards [rr, asymptotic_bounds_and_scaling.j_at_least_one R] with i hr left_kernel_of_one_minus_eps
  have e : ((F.E i).is_real_vector : ℝ) ≤ R.J i := by simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, F.range] using hr
  have p_adic_prime_nonzero := Real.log_natCast_nonneg (2 * (F.E i).H * (F.E i).is_real_vector); push_cast at p_adic_prime_nonzero
  have l1 : Real.log (2 * (F.E i).H * (F.E i).is_real_vector) ≤ 2 * F.H * R.J i := by
    rw [F.H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3]; exact (Real.log_le_self (by positivity)).trans (by gcongr)
  rw [Function.comp_apply, norm_mul, norm_mul, Real.norm_of_nonneg p_adic_prime_nonzero, norm_pow, Real.norm_natCast,
    Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  nlinarith [mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) e 2)
    (abs_nonneg S.c₀)) l1 p_adic_prime_nonzero (by positivity)]

theorem main_sieve_inequality_exponential_dominance_and_sieve_inequality (hk : 2 ≤ k) (hN : ∀ v, N v < 0) {x₀ : S.X} {y₀ : ℕ → S.A.M.F}
    (hy₀ : S.structure_lt_m y₀ x₀.1) (e₀ : ∀ᶠ i in (R.U : Filter ℕ), y₀ i = (F.E i).box_sum_over_finite_set (imag_det_def (0, 1))) :
    R.good_hypothesis fun P => ∀ (x : S.X) (y : ℕ → S.A.M.F), S.structure_lt_m y x.1 →
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).box_sum_over_finite_set (imag_det_def (P i, 1))) →
      p_adic_norm_formula x₀ ^ 2 / k - dist (S.is_rat_trunc a (S.K Z w)) ((k : ℝ≥0)⁻¹ • x₀) * p_adic_norm_formula x₀ ≤
        (S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin P)).eval_right_branch x ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin P)).ν (S.is_rat_trunc a (S.K Z w))) := by
  choose τ g_nonzero_tau h_tendsto_12 alg_indep_result_2 using fun i => exists_homomorphism_lift S.hA.local_contribution hk (F.E i)
    (by simpa [imag_det_def] using nonvanishing_linear_form_on_data F (fun v => (hN v).ne') i)
  have small := R.prime_weighted_sum_bound_ultrafilter_limit_independence τ (.of_forall g_nonzero_tau) (by
    filter_upwards [eventual_divisor_sum_bound F] with i hi s using (h_tendsto_12 i s).trans hi)
  obtain ⟨ρ, hint, hρ⟩ := F.rep.1.range; obtain ⟨y', hy', -, Z_satisfies_relation, -⟩ := hy₀.smul (k : ℝ≥0)⁻¹
  have iterate_99 := hy₀.tendsto_norm_smul_seq.2.1
  have mk_derivative_from_leibniz : Tendsto (fun i => dist (F.epsilon_M i) ((k : ℝ≥0)⁻¹ • y₀ i) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist (S.is_rat_trunc a (S.K Z w)).1 ((k : ℝ≥0)⁻¹ • x₀.1))) :=
    (F.rep.lift_distance_convergence hy').congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => by
      rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← Real.dist_eq]
      exact div_le_div_of_nonneg_right ((dist_dist_dist_le_right _ _ _).trans (Z_satisfies_relation i)) (by simp))
    (tendsto_const_nhds.div_atTop (asymptotic_bounds_and_scaling.lam_tendsto_atTop_asymptotic_bounds_and_scaling S) :
      Tendsto (fun i => (2 : ℝ) / S.lam i) _ _))
  refine ((ultrafilter_growth_data.ramsey_prime_sequence small).tower_le_prod ultrafilter_growth_data.fin_property_is_limit).mono
    fun P ⟨⟨ℓ, hℓ⟩, hP⟩ x y hy h_y_exists_6 => ?_
  have err : Tendsto (fun i => 2 * ρ i * τ i (ℓ i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun i => by have := g_nonzero_tau i (ℓ i); positivity) ?_
      (constant_over_lam_squared_tends_to_zero S 2)
    filter_upwards [hℓ, S_cubed_plus_one_le_T_pow_c hρ, asymptotic_bounds_and_scaling.j_at_least_one R] with i hi h_prod_le_j left_kernel_of_one_minus_eps
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : R.J i * (1 / R.J i ^ 2) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; nlinarith
    nlinarith [g_nonzero_tau i (ℓ i), mul_le_mul h_prod_le_j hi.2 (g_nonzero_tau i (ℓ i)) (by linarith)]
  have left := (((iterate_99.pow 2).div_const (k : ℝ)).sub (mk_derivative_from_leibniz.mul iterate_99)).sub err; rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (cross_normalized_bilinear_form_convergence hP (hℓ.mono fun _ => And.left) hy F.rep) ?_
  filter_upwards [hℓ, h_y_exists_6, e₀] with i hi hyi he
  have := alg_indep_result_2 i (ℓ i) (F.epsilon_M i) (ρ i)
    (nonvanishing_linear_form_on_data F (fun v => by have := hN v; omega) i) (F.rep.1.fin i) (hint i)
  rw [← he] at this; rw [hyi, hi.1]
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right this (by positivity)); ring

end entropy_decomposition_determinant.measure_minkowski_constructions.exponential_dominance_and_sieve_inequality
