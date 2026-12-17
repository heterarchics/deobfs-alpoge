module
public import Proofs.bounded_solution_family
public import Proofs.field_galois_height_bound
public import Proofs.distance_bound_basis
public import Proofs.field_discriminant_bound
public import Proofs.lattice_point_approx_bound
public import Proofs.field_sieve_invariants
public import Proofs.continuous_lub_embedding_2
public import Proofs.z_function_integrability

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace cone_foldr_summability
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]

def indicator_energy_bound {c c₁ : ℕ} (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C) (hcc : c₁ ≤ c) (hY : 0 ≤ sc.Y)
    (beta_in_t : 1 ≤ g.β * sc.T) (hT : 1 ≤ sc.T) : structured_data w sc g c₁ σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C :=
  { signed_divisors with
    h_galois_bound_2 := fun γ => ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ beta_in_t hcc) (pow_nonneg hY _))
      (signed_divisors.h_galois_bound_2 γ).1, (signed_divisors.h_galois_bound_2 γ).2⟩
    h_galois_bound_3 := ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hcc) (Nat.cast_nonneg _)) signed_divisors.h_galois_bound_3.1,
      signed_divisors.h_galois_bound_3.2⟩ }

def height_shift_x {c c₁ : ℕ} {signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C} {hcc : c₁ ≤ c} {hY : 0 ≤ sc.Y}
    {beta_in_t : 1 ≤ g.β * sc.T} {hT : 1 ≤ sc.T} {F : Finset (𝓞 L)} (linear_recurrence_and_polynomial_bounds : main_construction_data_field_galois_approximation (indicator_energy_bound signed_divisors hcc hY beta_in_t hT) F) :
    main_construction_data_field_galois_approximation signed_divisors F :=
  { linear_recurrence_and_polynomial_bounds with }

end cone_foldr_summability

theorem apply_equiv_x (hH : uniform_nonempty_property L) : main_separation_property L := by
  classical
  obtain ⟨c₁, hc₁⟩ := existence_bounded_solution_family hH
  refine ⟨max c₁ 1000, ?_⟩
  intro w sc g sieve_card_bound σ₀ σ₁ _ _ _ _ witt_vector_root_data hp_decomp _ _ _ _ N _ algebraic_closure_Q_in_C _ signed_divisors p hpT lo hi term_sytkvn hlh h_hi_le_g_beta_t_sq h_ratio_in_oval h_ball_bound_2 u u' hu hu'
    log_height_bound_8 modular_diff_deriv V₀ V₀' v_bound h_15 term_zzwcgh h_deriv_arg x x' hx hx'
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have h_beta_bound_3 : sc.T ^ (max c₁ 1000) ≤ g.β := sieve_card_bound.1.2.2.2.1
  have h_pow_bound_10 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ analytic_approx_3 (by omega)) h_beta_bound_3
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx_3).trans h_beta_bound_3
  have h_product_ge_one : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx_3
  have log_height_nonneg_2 : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := prime_weight_structure.weight_sum_equals_one sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.scaled_component_has P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  obtain ⟨h_galois_result_3⟩ := hc₁ w sc g (main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.mono w (le_max_left _ _) sieve_card_bound) σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C
    (cone_foldr_summability.indicator_energy_bound signed_divisors (le_max_left _ _) log_height_nonneg_2 h_product_ge_one analytic_approx_3) {signed_divisors.τ • u, signed_divisors.τ • u'} Finset.card_le_two
  let linear_recurrence_and_polynomial_bounds : main_construction_data_field_galois_approximation signed_divisors {signed_divisors.τ • u, signed_divisors.τ • u'} := cone_foldr_summability.height_shift_x h_galois_result_3
  clear hc₁ hH
  have t_pow_le_k : sc.T ^ 60 ≤ (linear_recurrence_and_polynomial_bounds.k : ℝ) := by rw [linear_recurrence_and_polynomial_bounds.hk]; exact Nat.le_ceil _
  have transfer_prop_a : 2 ≤ linear_recurrence_and_polynomial_bounds.k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ analytic_approx_3 (by norm_num)
    have : (2 : ℝ) ≤ linear_recurrence_and_polynomial_bounds.k := by linarith
    exact_mod_cast this
  have h_bool_weight : ∀ v, signed_divisors.τ • u ≠ ((linear_recurrence_and_polynomial_bounds.cN v : ℤ) : 𝓞 L) := fun v h => linear_recurrence_and_polynomial_bounds.cn_not_in_f v (h ▸ by simp)
  have h_neq_forall : ∀ v, signed_divisors.τ • u' ≠ ((linear_recurrence_and_polynomial_bounds.cN v : ℤ) : 𝓞 L) := fun v h => linear_recurrence_and_polynomial_bounds.cn_not_in_f v (h ▸ by simp)
  have h_log_abs_norm : sc.T ≤ sc.T ^ 2 := le_self_pow₀ analytic_approx_3 (by norm_num)
  have moller_column_decomposition := linear_recurrence_and_polynomial_bounds.h_house_bound_9 u h_bool_weight (log_height_bound_8.trans h_log_abs_norm) V₀ v_bound term_zzwcgh x hx
  have modular_difference_expression_derivative := linear_recurrence_and_polynomial_bounds.h_house_bound_9 u' h_neq_forall (modular_diff_deriv.trans h_log_abs_norm) V₀' h_15 h_deriv_arg x' hx'
  have eval_linear_fiber_at_infinity : ∀ a : 𝓞 L, (∀ v, a ≠ ((linear_recurrence_and_polynomial_bounds.cN v : ℤ) : 𝓞 L)) → linear_recurrence_and_polynomial_bounds.D.bounded_prime_predicate (algebraMap (𝓞 L) L a, 1) := by
    intro a ha
    refine ⟨by simp [Prod.ext_iff], fun v boolean_component_weight => ha v ?_⟩
    have h_val_bound_10 : linear_recurrence_and_polynomial_bounds.D.g v 0 0 = 1 := by rw [linear_recurrence_and_polynomial_bounds.hg]; simp [toF, modified_weights]
    have height_zero_one_bound_2 : linear_recurrence_and_polynomial_bounds.D.g v 0 1 = -algebraMap (𝓞 L) L ((linear_recurrence_and_polynomial_bounds.cN v : ℤ) : 𝓞 L) := by rw [linear_recurrence_and_polynomial_bounds.hg]; simp [toF, modified_weights]
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations] at boolean_component_weight
    rw [h_val_bound_10, height_zero_one_bound_2] at boolean_component_weight
    have h2 : algebraMap (𝓞 L) L a = algebraMap (𝓞 L) L ((linear_recurrence_and_polynomial_bounds.cN v : ℤ) : 𝓞 L) := by linear_combination boolean_component_weight
    exact FaithfulSMul.algebraMap_injective (𝓞 L) L h2
  have h_u_le_pow13 : signed_divisors.τ • u - signed_divisors.τ • u' ∈ p.1.ker_2 := by
    rw [Pair.ker_2, RingHom.mem_ker, map_sub, hu, hu', sub_zero]
  obtain ⟨weighted_matrix_sum, matrix_sum_def⟩ : ∃ weighted_matrix_sum : ℕ, weighted_matrix_sum = ⌈g.β / sc.T ^ 10⌉₊ := ⟨_, rfl⟩
  have h_beta_times_t_ge_ten : 1 ≤ g.β / sc.T ^ 10 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact le_trans (pow_le_pow_right₀ analytic_approx_3 (by norm_num)) h_pow_bound_10
  have h_beta_over_t_pow : g.β / sc.T ^ 10 ≤ weighted_matrix_sum := matrix_sum_def ▸ Nat.le_ceil _
  have h_weighted_sum_le : (weighted_matrix_sum : ℝ) ≤ g.β / sc.T ^ 10 + 1 := matrix_sum_def ▸ (Nat.ceil_lt_add_one (by linarith only [h_beta_times_t_ge_ten])).le
  have h_fourth_component : 1 ≤ weighted_matrix_sum := by
    have : (1 : ℝ) ≤ weighted_matrix_sum := by linarith only [h_beta_over_t_pow, h_beta_times_t_ge_ten]
    exact_mod_cast this
  have bilinear_form_sub_left := field_bridge_data.dist_bound_congruent_points (w.fromBlocks_2 p) (w.res p) linear_recurrence_and_polynomial_bounds.D transfer_prop_a (R₀ := signed_divisors.R₀) (fun v => (linear_recurrence_and_polynomial_bounds.hR v).le) h_fourth_component h_u_le_pow13
    (eval_linear_fiber_at_infinity _ h_bool_weight) (eval_linear_fiber_at_infinity _ h_neq_forall)
  haveI : NeZero (p.1.P : ℕ) := ⟨p.1.P.prop.ne_zero⟩
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.prop⟩
  have h_tau_fixes_int : ∀ n : ℤ, signed_divisors.τ • (n : 𝓞 L) = n := fun n =>
    map_intCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) signed_divisors.τ) n
  have int_cast_preserved : ∀ n : ℤ, p.1.ι (n : 𝓞 L) = n := fun n => map_intCast _ _
  let ul : ZMod (p.1.P : ℕ) → 𝓞 L := fun v => (((v.val : ℕ) : ℤ) : 𝓞 L)
  have hul : Function.Injective fun v => p.1.ι (signed_divisors.τ • ul v) := by
    intro v v' h
    simp only [ul] at h
    rw [h_tau_fixes_int, h_tau_fixes_int, int_cast_preserved, int_cast_preserved] at h
    push_cast at h
    have h' : algebraMap (ZMod (p.1.P : ℕ)) (algebraic_closure_zmod p.1.P) v = algebraMap (ZMod (p.1.P : ℕ)) (algebraic_closure_zmod p.1.P) v' := by
      rw [← ZMod.natCast_zmod_val v, ← ZMod.natCast_zmod_val v', map_natCast, map_natCast]
      exact h
    exact (algebraMap (ZMod (p.1.P : ℕ)) (algebraic_closure_zmod p.1.P)).injective h'
  have h_tau_ne_cn : ∀ v v', signed_divisors.τ • ul v ≠ ((linear_recurrence_and_polynomial_bounds.cN v' : ℤ) : 𝓞 L) := by
    intro v v' h
    rw [h_tau_fixes_int] at h
    have h2 : (((v.val : ℕ) : ℤ) : L) = ((linear_recurrence_and_polynomial_bounds.cN v' : ℤ) : L) := by
      have := congrArg (algebraMap (𝓞 L) L) h
      rwa [map_intCast, map_intCast] at this
    have h3 : ((v.val : ℕ) : ℤ) = linear_recurrence_and_polynomial_bounds.cN v' := by exact_mod_cast h2
    have := (linear_recurrence_and_polynomial_bounds.h_cn_range v').2
    omega
  have house_bound_3 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
    intro v
    have h2 : (v.val : ℝ) ≤ sc.T := le_trans (by exact_mod_cast (ZMod.val_lt v).le) hpT
    have h3 : sc.T ≤ sc.T ^ 62 := le_self_pow₀ analytic_approx_3 (by norm_num)
    show NumberField.house ((((v.val : ℕ) : ℤ) : 𝓞 L) : L) ≤ _
    generalize v.val = m at h2 ⊢
    rw [show ((((m : ℕ) : ℤ) : 𝓞 L) : L) = (((m : ℕ) : ℤ) : L) from map_intCast (algebraMap (𝓞 L) L) _,
      NumberField.house_intCast]
    calc _ = (m : ℝ) := by simp
      _ ≤ sc.T ^ 62 := h2.trans h3
  have h_discrepancy_bound : ∀ v, probability_x (fun o => w.twisted_module_map 1 (w.elementary_row_map 1 signed_divisors.X (fun o => ul v * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o)) o ≠
      w.twisted_module_map 1 signed_divisors.X o + ul v * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o) ≤ (sc.T ^ 901)⁻¹ :=
    fun v => cone_foldr_summability.lattice_point_approximation_bound signed_divisors (le_max_right _ _) hpT (ZMod.val_lt v).le
  have hC : (Fintype.card (ZMod (p.1.P : ℕ)) : ℝ) ≤ sc.T := by rw [ZMod.card]; exact hpT
  have h_ratio_in_o : hi / lo ≤ (Fintype.card (ZMod (p.1.P : ℕ)) : ℝ) * (1 - 1 / sc.T) := by
    rw [ZMod.card]; exact h_ratio_in_oval
  have witness_exists_2 := local_height_bound_field_galois_approximation linear_recurrence_and_polynomial_bounds (le_max_right _ _) sieve_card_bound p hC ul hul h_tau_ne_cn house_bound_3 h_discrepancy_bound term_sytkvn hlh h_hi_le_g_beta_t_sq h_ball_bound_2 h_ratio_in_o 0 weighted_matrix_sum
  have existence_special_eigenvector : (p.1.ι (signed_divisors.τ • ul 0) : OnePoint (algebraic_closure_zmod p.1.P)) = (p.1.ι (signed_divisors.τ • u) : OnePoint (algebraic_closure_zmod p.1.P)) := by
    rw [hu]; simp [ul, h_tau_fixes_int, int_cast_preserved]
  rw [existence_special_eigenvector] at witness_exists_2
  have h_r0_upper_bound : (signed_divisors.R₀ : ℝ) ≤ 3 * g.β * sc.T ^ 6 := by
    have h_sup_nonneg : 0 ≤ signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := le_trans (by linarith) signed_divisors.beta_le_complexity
    have h0 : 0 ≤ 2 * signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.T ^ 4 := by positivity
    have h1 : (signed_divisors.R₀ : ℝ) ≤ 2 * signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.T ^ 4 + 5 := by
      unfold structured_data.R₀
      push_cast
      have := Nat.ceil_lt_add_one h0
      linarith
    have h2 : 2 * signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.T ^ 4 ≤ 2 * (g.β * sc.T ^ 2) * sc.T ^ 4 := by
      gcongr
      exact signed_divisors.masking_complexity_bound
    have h3 : sc.T ≤ sc.T ^ 6 := le_self_pow₀ analytic_approx_3 (by norm_num)
    have h4 : sc.T ^ 6 ≤ g.β * sc.T ^ 6 := le_mul_of_one_le_left (by positivity) one_le_exp_beta
    have h5 : 2 * (g.β * sc.T ^ 2) * sc.T ^ 4 = 2 * (g.β * sc.T ^ 6) := by ring
    linarith
  have hnum := cone_foldr_summability.field_discriminant_bound hT h_pow_bound_10 t_pow_le_k h_beta_over_t_pow h_weighted_sum_le (Nat.cast_nonneg _) h_r0_upper_bound
    ((w.res p).z_function_nonneg _ _ _) witness_exists_2
  have dist_scale_selection : dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one ((linear_recurrence_and_polynomial_bounds.k : ℝ≥0)⁻¹ • (linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.box_sum_over_finite_set (((signed_divisors.τ • u : 𝓞 L) : L), 1)).is_rat_of))
      ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one ((linear_recurrence_and_polynomial_bounds.k : ℝ≥0)⁻¹ • (linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.box_sum_over_finite_set (((signed_divisors.τ • u' : 𝓞 L) : L), 1)).is_rat_of)) ≤
      √(4 * (8 * weighted_matrix_sum * signed_divisors.R₀ + 4 * (signed_divisors.R₀ + 1) *
        (w.res p).integrated linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing (p.1.ι (signed_divisors.τ • u) : OnePoint (algebraic_closure_zmod p.1.P)) weighted_matrix_sum / (weighted_matrix_sum * linear_recurrence_and_polynomial_bounds.k) + 20 * (signed_divisors.R₀ + 1))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt bilinear_form_sub_left)
  have e1 : dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x))
      ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one ((linear_recurrence_and_polynomial_bounds.k : ℝ≥0)⁻¹ • (linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.box_sum_over_finite_set (((signed_divisors.τ • u : 𝓞 L) : L), 1)).is_rat_of)) ≤ g.β / sc.T ^ 9 :=
    (entropy_decomposition_determinant.theory_with_continuous_lub.is_lipschitz_continuous_lub_embedding (w.valuation_subring_from_prime_ideal_valuation_galois_descent p) _ _).trans ((dist_comm _ _).le.trans moller_column_decomposition)
  have e2 : dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one ((linear_recurrence_and_polynomial_bounds.k : ℝ≥0)⁻¹ • (linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.box_sum_over_finite_set (((signed_divisors.τ • u' : 𝓞 L) : L), 1)).is_rat_of))
      ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x')) ≤ g.β / sc.T ^ 9 :=
    (entropy_decomposition_determinant.theory_with_continuous_lub.is_lipschitz_continuous_lub_embedding (w.valuation_subring_from_prime_ideal_valuation_galois_descent p) _ _).trans modular_difference_expression_derivative
  calc dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x)) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x'))
      ≤ dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x))
          ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one ((linear_recurrence_and_polynomial_bounds.k : ℝ≥0)⁻¹ • (linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.box_sum_over_finite_set (((signed_divisors.τ • u : 𝓞 L) : L), 1)).is_rat_of)) +
        dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one ((linear_recurrence_and_polynomial_bounds.k : ℝ≥0)⁻¹ • (linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.box_sum_over_finite_set (((signed_divisors.τ • u : 𝓞 L) : L), 1)).is_rat_of))
          ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one ((linear_recurrence_and_polynomial_bounds.k : ℝ≥0)⁻¹ • (linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.box_sum_over_finite_set (((signed_divisors.τ • u' : 𝓞 L) : L), 1)).is_rat_of)) +
        dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one ((linear_recurrence_and_polynomial_bounds.k : ℝ≥0)⁻¹ • (linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.box_sum_over_finite_set (((signed_divisors.τ • u' : 𝓞 L) : L), 1)).is_rat_of))
          ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x')) := dist_triangle4 _ _ _ _
    _ ≤ g.β / sc.T := by linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
