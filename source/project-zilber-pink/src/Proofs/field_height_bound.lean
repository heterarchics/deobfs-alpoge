module
public import Proofs.height_evaluation
public import Proofs.galois_field_decomposition
public import Proofs.sum_preservation_properties
public import Proofs.localization_bilinear_bound
public import Proofs.quotient_kernel_cardinality
public import Proofs.polynomial_inequality_threshold
public import Proofs.discriminant_divisibility
public import Proofs.uniform_fiber_cardinality
public import Proofs.projection_orth_decomp

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem field_height_bound_existence_main_existence_theorem (hH : uniform_nonempty_property L) : ∃ threshold_nat : ℕ, 10 ≤ threshold_nat ∧ ∀ c₂ : ℕ, threshold_nat ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (V : ∀ α, saturation_set → Θ α) (Ps : Finset (transcendental_witness L)) (s : κ → transcendental_witness L → ℝ),
      tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s →
      σ = 1 →
    ∀ U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA commuting_subalgebra_def S q J X V Ps, letI := U.lv.h_lv_instance; ∀ p (hp : p ∈ Ps),
      height_evaluation_function w J X V U.lv.pure_shimura_bounds_composite_structure s p ≤ bounding_sum_expression sc g iA Θ s p := by
  obtain ⟨threshold_nat, eval_sum_result, hG⟩ := main_construction_bounds.existence_large_threshold_bound hH
  refine ⟨threshold_nat, eval_sum_result, fun c₂ hc₂ cF hcF => ?_⟩
  obtain ⟨g_prime_witness, hG'⟩ := hG c₂ hc₂ cF hcF
  clear hG
  obtain ⟨large_threshold, hN⟩ := main_construction_bounds.large_threshold_existence_main_construction_bounds (L := L) c₂ cF
  refine ⟨max (max g_prime_witness large_threshold) 10, fun c hc => ?_⟩
  have hcg : g_prime_witness ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have derivation_valuation_transfer_from_hypotheses : large_threshold ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have c1_nonneg : 10 ≤ c := le_trans (le_max_right _ _) hc
  intro w sc g σ κ _ _ iA commuting_subalgebra_def S q _ J Θ _ _ _ X V Ps s hC hσ U p hp
  letI := U.lv.h_lv_instance
  have not_in_t1 : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h_red : p_adic_norm_formula (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field) ≤ sc.T ^ 3 := by
    have h2 := hN c derivation_valuation_transfer_from_hypotheses w sc g σ κ iA commuting_subalgebra_def S q J Θ X V Ps s hC hσ U
    have h0 : 0 ≤ p_adic_norm_formula (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field) := norm_nonneg_normed_cone_structure_3 _
    by_contra hcon
    push_neg at hcon
    have : (sc.T ^ 3) ^ 2 < p_adic_norm_formula (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field) ^ 2 := by
      have h3 : 0 ≤ sc.T ^ 3 := by positivity
      nlinarith
    nlinarith
  clear hN
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_beta_bound_3 : sc.T ^ c ≤ g.β := hC.jacobian_u_bound_exp.1.2.2.2.1
  have hβ : sc.T ^ 10 ≤ g.β := le_trans (pow_le_pow_right₀ analytic_approx_3 c1_nonneg) h_beta_bound_3
  have beta_ne_zero : (0 : ℝ) < g.β := lt_of_lt_of_le (by positivity) hβ
  have iterated_tower_bounds_3 : U.sc₂.T = sc.T ^ 30 := U.inner.1.2.2.2.2
  have h_sieve_params := (indep_pi_iff (E := fun α o => (X α o, V α o))).1 hC.equiv_extension_preserves_injectivity
  have h_det_unit : ∀ α, proper_analytic_action_data (X α) := fun α => proper_analytic_action_data.prod_fst_x (h_sieve_params.1 α)
  have h_not_in_ideal_4 : mutually_independent X := additive_combinatorics_sieve.composition_preserves_property_additive_combinatorics_sieve h_sieve_params.2 (fun α (x : uniform_ball w.D (q α) × Θ α) => x.1)
  have hX : proper_analytic_action_data fun o α => X α o := indep_pi_iff.2 ⟨h_det_unit, h_not_in_ideal_4⟩
  obtain ⟨s', hs'⟩ : ∃ s' : κ → ℝ≥0, s' = fun α => (s α p).toNNReal := ⟨_, rfl⟩
  have h_cast_eq : ∀ α, (s' α : ℝ) = s α p := fun α => by
    rw [hs']; exact Real.coe_toNNReal _ (hC.weights α p).1
  obtain ⟨minkowski_construction, infl_s_le_iterate_2⟩ : ∃ m : ℝ≥0, m = Finset.univ.sup s' := ⟨_, rfl⟩
  have hle : ∀ α, s' α ≤ minkowski_construction := fun α => infl_s_le_iterate_2 ▸ Finset.le_sup (Finset.mem_univ α)
  obtain ⟨t, ht⟩ : ∃ t : κ → ℝ≥0, t = fun α => s' α / minkowski_construction := ⟨_, rfl⟩
  have hst : s' = minkowski_construction • t := by
    funext α
    rw [ht, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : minkowski_construction = 0
    · have : s' α = 0 := le_antisymm (h0 ▸ hle α) (by positivity)
      rw [this, h0, zero_mul]
    · exact (mul_div_cancel₀ _ h0).symm
  have main_hypothesis_bundle_instance : ∀ α, t α ≤ 1 := fun α => by rw [ht]; exact div_le_one_of_le₀ (hle α) (by positivity)
  have h_le_gt : (minkowski_construction : ℝ) ≤ g.β * sc.T := by
    have : minkowski_construction ≤ (g.β * sc.T).toNNReal :=
      infl_s_le_iterate_2 ▸ Finset.sup_le fun α _ => by rw [hs']; exact Real.toNNReal_le_toNNReal (hC.weights α p).2
    have h' := NNReal.coe_le_coe.2 this
    rwa [Real.coe_toNNReal _ (by positivity)] at h'
  have h_norm_bound_10 := main_construction_bounds.main_construction_result_main_construction_bounds w sc g σ κ iA commuting_subalgebra_def S q J Θ X V Ps s hC U p
  have bound_monotone_exponent := main_construction_bounds.scaled_bilinear_bound_main_construction_bounds w p X hX (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field) s' t minkowski_construction hst
  have h_triangle_ineq := hG' c hcg w sc g σ κ iA commuting_subalgebra_def S q J Θ X V Ps s hC hσ U p hp t main_hypothesis_bundle_instance
  clear hG'
  have res_weighted_sum_eq : res_weighted_sum w p U.lv.doubly_stoch_matrix_field Sum.inl t = convex_combination_probabilistic_independence_bounds_3 (w.A.res p.1.P) (fun α => compose_projection_inclusion p (X α)) t := by
    have hE : ∀ α, compose_projection_inclusion p (U.lv.doubly_stoch_matrix_field (Sum.inl α)) = compose_projection_inclusion p (X α) := fun α => by rw [U.lv.left_inl_eq]; rfl
    unfold res_weighted_sum
    exact congrArg (fun F => convex_combination_probabilistic_independence_bounds_3 (w.A.res p.1.P) F t) (funext hE)
  rw [res_weighted_sum_eq] at h_triangle_ineq
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = (p.1.P : ℕ) :=
    main_construction_bounds.card_quotient_ker_eq_p p fun a => by
      have := (hC.prime_count_in_range p hp).1 a
      rwa [hσ, one_smul] at this
  rw [hcard] at h_triangle_ineq
  have h_val_ideal : p_adic_norm_formula (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field).is_rat_of ≤ sc.T ^ 3 := le_trans (step_function_structure_entropy_decomposition_determinant.le_R (finite_strict_complete_distance.val_eq_M_val.trans w.W.mass) _) h_red
  have fourier_parity : U.sc₂.T ^ (-10 : ℤ) ≤ ((sc.T ^ 4)⁻¹) ^ 2 := by
    rw [iterated_tower_bounds_3, show ((sc.T ^ 30) ^ (-10 : ℤ)) = (sc.T ^ 300)⁻¹ by rw [zpow_neg, zpow_ofNat, ← pow_mul], inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx_3 (by norm_num))
  have h_e_eq_zero : 0 ≤ U.sc₂.T ^ (-10 : ℤ) := by rw [iterated_tower_bounds_3]; positivity
  have hsq : √(U.sc₂.T ^ (-10 : ℤ)) ≤ (sc.T ^ 4)⁻¹ := by
    calc √(U.sc₂.T ^ (-10 : ℤ)) ≤ √(((sc.T ^ 4)⁻¹) ^ 2) := Real.sqrt_le_sqrt fourier_parity
      _ = (sc.T ^ 4)⁻¹ := Real.sqrt_sq (by positivity)
  have eight_le_e : U.sc₂.T ^ (-10 : ℤ) ≤ (sc.T ^ 8)⁻¹ := by
    calc _ ≤ ((sc.T ^ 4)⁻¹) ^ 2 := fourier_parity
      _ = (sc.T ^ 8)⁻¹ := by rw [inv_pow, ← pow_mul]
  have intro_hypothesis_10 : sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) ≤ 2 * (sc.T ^ 3)⁻¹ := by
    have h1 : sc.T * √(U.sc₂.T ^ (-10 : ℤ)) ≤ (sc.T ^ 3)⁻¹ := by
      calc sc.T * √(U.sc₂.T ^ (-10 : ℤ)) ≤ sc.T * (sc.T ^ 4)⁻¹ := by gcongr
        _ = (sc.T ^ 3)⁻¹ := by field_simp
    have h2 : (sc.T ^ 8)⁻¹ ≤ (sc.T ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx_3 (by norm_num))
    linarith
  have h_nonneg_product_29 : 0 ≤ sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) := by positivity
  have hsum : (minkowski_construction : ℝ) * ∑ α, (t α : ℝ) * Real.log ((p.1.P : ℕ) : ℝ) = ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← h_cast_eq α, hst, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  have hs0 : (0 : ℝ) ≤ minkowski_construction := minkowski_construction.2
  have hb : (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (weighted_morphism_construction w p X s')) ≤
      ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) + g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) + 2 * sc.T ^ 3 := by
    refine bound_monotone_exponent.trans ?_
    have hm : (minkowski_construction : ℝ) * fin_sum_inclusion (w.field_map p (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field)) (convex_combination_probabilistic_independence_bounds_3 (w.A.res p.1.P) (fun α => compose_projection_inclusion p (X α)) t) ≤
        (minkowski_construction : ℝ) * (∑ α, (t α : ℝ) * Real.log ((p.1.P : ℕ) : ℝ) +
          (sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ))) := by
      refine mul_le_mul_of_nonneg_left ?_ hs0
      linarith [h_triangle_ineq]
    have exponential_inverse_for_level_two : (minkowski_construction : ℝ) * (sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ)) ≤ g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) :=
      mul_le_mul h_le_gt intro_hypothesis_10 h_nonneg_product_29 (by positivity)
    rw [mul_add, hsum] at hm
    linarith
  have h_fg_finset : s' = fun α => (s α p).toNNReal := hs'
  rw [h_fg_finset] at hb
  have hR : bounding_sum_expression sc g iA Θ s p = ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) +
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) +
      ∑ α, (s α p * (3 * g.η) + 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) +
      g.β / sc.T := by
    simp only [bounding_sum_expression, mul_add, Finset.sum_add_distrib]
    ring
  have hη : 0 ≤ g.η := le_trans (by positivity) hC.eta
  have h_log_decay_bound : 0 ≤ Real.log (g.β * sc.T) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ analytic_approx_3) hβ) analytic_approx_3)
  have h_prod_bound : 0 ≤ ∑ α, (s α p * (3 * g.η) + 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) := by
    refine Finset.sum_nonneg fun α _ => ?_
    have := (hC.weights α p).1
    positivity
  have h_j_bound_2 : g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) + 2 * (2 * sc.T ^ 3) ≤ g.β / sc.T := by
    have e1 : g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) = 2 * g.β / sc.T ^ 2 := by field_simp
    have a1 : 2 * g.β / sc.T ^ 2 ≤ g.β / (2 * sc.T) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ g.β * sc.T * (sc.T - 4) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    have reduction_coordinate_height_dichotomy : (8 : ℝ) ≤ sc.T ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 6)
    have h_valuation_sum_2 : 8 * sc.T ^ 4 ≤ sc.T ^ 10 := by
      calc 8 * sc.T ^ 4 ≤ sc.T ^ 6 * sc.T ^ 4 := mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy (by positivity)
        _ = sc.T ^ 10 := by ring
    have a2 : 2 * (2 * sc.T ^ 3) ≤ g.β / (2 * sc.T) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have a3 : g.β / (2 * sc.T) + g.β / (2 * sc.T) = g.β / sc.T := by field_simp; ring
    rw [e1]
    linarith
  have implies_chain_step : 0 ≤ sc.T ^ 3 := by positivity
  rw [hR]
  linarith [h_norm_bound_10, hb, h_j_bound_2, h_prod_bound]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
