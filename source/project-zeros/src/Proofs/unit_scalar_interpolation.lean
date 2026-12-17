module
public import Proofs.uniform_torsion_bound
public import Proofs.admissible_valuation_limit
public import Proofs.projection_orth_decomp
public import Proofs.witt_vector_frobenius
public import Proofs.valuation_height_asymptotics
public import Proofs.truncation_bound_preservation
public import Proofs.p_adic_approximation_distance
public import Proofs.evaluation_continuity
public import Proofs.lattice_projection_contraction
public import Proofs.metric_space_integral_dist
public import Proofs.sup_convolution_approximation
public import Proofs.step_function_lattice_metric

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {N : filtration_pair M}

private theorem unit_scalar_preserves_distance_cone_evaluation_bounds_3 {L : Type} [valued_complete_lattice L] (e : val_preserving_equiv_subgroup L) (a b : step_function_structure_entropy_decomposition_determinant L) :
    dist (e • a) (e • b) = dist a b := by
  have hsq : ∀ u v : step_function_structure_entropy_decomposition_determinant L, dist u v ^ 2 = inner_product_form u u + inner_product_form v v - 2 * inner_product_form u v := by
    intro u v
    simp only [inner_product_form, dist_self]
    ring
  have h2 : dist (e • a) (e • b) ^ 2 = dist a b ^ 2 := by
    rw [hsq, hsq, val_preserving_equiv_subgroup.smul_invariant_dist, val_preserving_equiv_subgroup.smul_invariant_dist, val_preserving_equiv_subgroup.smul_invariant_dist]
  have := congrArg Real.sqrt h2
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at this

theorem existence_of_interpolating_function_cone_evaluation_bounds_3 (zeta_vanishes_on_singleton : ∀ a, N.up.pushforward_measure {a} = 0) (h_nu_in_lattice : N.up.step_mean = 0) (h_det_nonzero : N.eval_composed_with_w_nonzero.step_mean = 0)
    {y : M.F} (hy : y.step_mean = 0) (hfp : eventually_bounded_family N p fun _ (_ : Unit) => y) (x : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p → M.F)
    (hx : ∀ s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ, spectral_character_approximation.witt_vector_p_adic_framework.cauchy_seq_witt_vector p (fun D => units_to_order_iso_sub (N.tor p D (spectral_character_approximation.witt_vector_p_adic_framework.inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D s))⁻¹ • y) (x s)) :
    ∃ ξ : linear_recurrence_and_polynomial_bounds p M, ξ.martingale_integrable ∧
      (∀ s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p, s ≠ 0 → s ≠ 1 → ξ.support_pair (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = x s) ∧
      martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) N.up ξ = -inner_product_form N.eval_composed_with_w_nonzero y ∧
      martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty N.eval_composed_with_w_nonzero ξ = -inner_product_form N.up y ∧
      ξ.sup_value ≤ -inner_product_form N.up y - inner_product_form N.eval_composed_with_w_nonzero y := by
  classical
  haveI : CompleteSpace (linear_recurrence_and_polynomial_bounds p M) := step_function_structure_entropy_decomposition_determinant.space_is_complete_orthogonal_pair_lattice_steps
  obtain ⟨c, hc⟩ := hfp
  obtain ⟨D₀, h_eventually⟩ := eventually_atTop.1 hc
  have hA : ∀ n : ℕ, (0 : ℝ) ≤ ((n : ℝ≥0) : ℝ) := fun n => (n : ℝ≥0).2
  have h_step_top : ∀ n : ℕ, ∀ a, a < -((n : ℝ≥0) : ℝ) → (y.is_rat_trunc n).step a = ⊤ := by
    intro n a ha
    rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, if_pos ha.le]
  have unit_dilation_trivial : ∀ n : ℕ, ∀ a, ((n : ℝ≥0) : ℝ) < a → (y.is_rat_trunc n).step a = ⊥ := by
    intro n a ha
    rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, if_neg (by linarith [hA n]), if_neg (not_le.2 ha)]
  have h_flat_3 : ∀ n : ℕ, ∀ D, D₀ ≤ D → N.bounded_lattice_approximation p D (max c 0) (y.is_rat_trunc n) :=
    fun n D hD => truncation_asymptotic_bounds.truncation_preserves_bound (h_eventually D hD ()) _
  choose ξ hfin hfin_prop h_not_le_2 chosen_prop main_theorem_assembly_3 using fun n : ℕ =>
    truncation_asymptotic_bounds.existence_of_bounded_function_with_asymptotics zeta_vanishes_on_singleton h_nu_in_lattice h_det_nonzero (h_step_top n) (unit_dilation_trivial n) (h_flat_3 n)
  have last_component_7 : ∀ (n : ℕ) (s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ), (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ≠ 1 →
      (ξ n).support_pair ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = (x s).is_rat_trunc n := by
    intro n s hs
    obtain ⟨K, hK⟩ := hfin_prop n
    obtain ⟨c', hc'⟩ := hx s
    refine spectral_character_approximation.witt_vector_p_adic_framework.p_adic_separation_and_convergence.ultrametric_separation p (c := |K| + |c'|) ?_
    filter_upwards [hc'] with D hD
    have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have h1 := (hK s hs D).mono (div_le_div_of_nonneg_right (le_abs_self K) hpos.le)
    rw [truncation_asymptotic_bounds.scalar_mul_commutes_truncation] at h1
    have h2 := truncation_asymptotic_bounds.truncation_preserves_relation (div_nonneg (abs_nonneg c') hpos.le)
      (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le)) (n : ℝ≥0)
    rw [add_div]
    exact h1.trans h2
  have h_dist_bound_6 : ∀ (n : ℕ) (s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ), dist ((x s).is_rat_trunc n) (x s) ≤ dist y (y.is_rat_trunc n) := by
    intro n s
    obtain ⟨c', hc'⟩ := hx s
    have lim : Tendsto (fun D : ℕ => dist y (y.is_rat_trunc n) +
        2 * (|c'| / (p : ℝ) ^ D * √(entropy_decomposition_determinant.top_val (M.Sub Unit)))) atTop (𝓝 (dist y (y.is_rat_trunc n))) := by
      have := (((spectral_character_approximation.witt_vector_p_adic_framework.p_adic_separation_and_convergence.geometric_decay_to_zero p |c'|).mul_const
        (√(entropy_decomposition_determinant.top_val (M.Sub Unit)))).const_mul 2).const_add (dist y (y.is_rat_trunc n))
      simpa using this
    refine ge_of_tendsto lim ?_
    filter_upwards [hc'] with D hD
    have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    set g := units_to_order_iso_sub (N.tor p D (spectral_character_approximation.witt_vector_p_adic_framework.inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D s))⁻¹ with hg
    have hd : dist (g • y) (x s) ≤ |c'| / (p : ℝ) ^ D * √(entropy_decomposition_determinant.top_val (M.Sub Unit)) :=
      spectral_character_approximation.witt_vector_p_adic_framework.p_adic_separation_and_convergence.dist_bound_by_epsilon (div_nonneg (abs_nonneg c') hpos.le)
        (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le))
    have e1 : dist ((x s).is_rat_trunc n) ((g • y).is_rat_trunc n) ≤ dist (x s) (g • y) := by
      simpa using (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (n : ℝ≥0)).dist_le_mul (x s) (g • y)
    have e2 : (g • y).is_rat_trunc n = g • (y.is_rat_trunc n) := (truncation_asymptotic_bounds.scalar_mul_commutes_truncation _ _ _).symm
    have eval_rename_sum_inr_eq_aeval_map : dist ((g • y).is_rat_trunc n) (g • y) = dist y (y.is_rat_trunc n) := by
      rw [e2, unit_scalar_preserves_distance_cone_evaluation_bounds_3, dist_comm]
    have t := dist_triangle4 ((x s).is_rat_trunc n) ((g • y).is_rat_trunc n) (g • y) (x s)
    have bounded_rational_projection_from_linear_map := dist_comm (x s) (g • y)
    linarith
  set e : ℕ → ℝ := fun n => dist y (y.is_rat_trunc n) with he
  have he0 : Tendsto e atTop (𝓝 0) := step_function_structure_entropy_decomposition_determinant.shift_approximates_x y
  haveI : Infinite (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :=
    Infinite.of_injective (fun a : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p => (a : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) OnePoint.coe_injective
  have h_product_bound_2 : ∀ᶠ s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) in cofinite,
      ∃ u : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ, (u : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ≠ 1 ∧ s = ((u : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
    have hfin : ({((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)), ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)), OnePoint.infty} :
        Set (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))).Finite := Set.toFinite _
    rw [Filter.eventually_cofinite]
    refine hfin.subset ?_
    intro s hs
    simp only [Set.mem_setOf_eq] at hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe a =>
      by_contra kernel_nonzero_2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at kernel_nonzero_2
      obtain ⟨h0, h1, -⟩ := kernel_nonzero_2
      have k_nonneg : a ≠ 0 := fun h => h0 (by rw [h])
      have h_coeff_eq_5 : a ≠ 1 := fun h => h1 (by rw [h])
      exact hs ⟨Units.mk0 a k_nonneg, h_coeff_eq_5, rfl⟩
  have hdist : ∀ n m, dist (ξ n) (ξ m) ≤ e n + e m := by
    intro n m
    have key : ∀ a b : M.F, norm_from_origin a ^ 2 + norm_from_origin b ^ 2 - 2 * inner_product_form a b = dist a b ^ 2 := by
      intro a b
      simp only [inner_product_form]
      ring
    have lim : Tendsto (fun s => norm_from_origin (ξ n) ^ 2 + norm_from_origin (ξ m) ^ 2 - 2 * inner_product_form ((ξ n).support_pair s) ((ξ m).support_pair s))
        cofinite (𝓝 (dist (ξ n) (ξ m) ^ 2)) := by
      have := ((martingale_type_via_monotone_linear_growth.projection_tendsto (ξ n) (ξ m)).const_mul 2).const_sub (norm_from_origin (ξ n) ^ 2 + norm_from_origin (ξ m) ^ 2)
      convert this using 2
      simp only [inner_product_form]
      ring
    have hb : ∀ᶠ s in cofinite,
        norm_from_origin (ξ n) ^ 2 + norm_from_origin (ξ m) ^ 2 - 2 * inner_product_form ((ξ n).support_pair s) ((ξ m).support_pair s) ≤ (e n + e m) ^ 2 := by
      filter_upwards [h_product_bound_2] with s hs
      obtain ⟨u, hu, rfl⟩ := hs
      rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 (ξ n) ((u : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)),
        ← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 (ξ m) ((u : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)), last_component_7 n u hu, last_component_7 m u hu, key]
      have t := dist_triangle ((x u).is_rat_trunc n) (x u) ((x u).is_rat_trunc m)
      have h1 := h_dist_bound_6 n u
      have h2 := h_dist_bound_6 m u
      have h3 := dist_comm (x (u : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) ((x u).is_rat_trunc m)
      have h4 : dist ((x u).is_rat_trunc n) ((x u).is_rat_trunc m) ≤ e n + e m := by
        simp only [he]
        linarith
      gcongr
    have := le_of_tendsto lim hb
    have lift_zeros_mod_nilpotent : 0 ≤ e n := dist_nonneg
    have hem : 0 ≤ e m := dist_nonneg
    nlinarith [dist_nonneg (x := ξ n) (y := ξ m)]
  have cauchy_seq_f_zero : CauchySeq ξ := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨valuation_bound_submodule, valuation_bound_submodule_2⟩ := eventually_atTop.1 (he0.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨valuation_bound_submodule, fun m hm n hn => ?_⟩
    have := hdist m n
    linarith [valuation_bound_submodule_2 m hm, valuation_bound_submodule_2 n hn]
  obtain ⟨h_cauchy_seq, hlim⟩ := cauchySeq_tendsto_of_complete cauchy_seq_f_zero
  have h_tendsto : Tendsto (fun n : ℕ => y.is_rat_trunc n) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa [dist_comm] using step_function_structure_entropy_decomposition_determinant.shift_approximates_x y)
  have h_support_pair_eq : ∀ s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p, s ≠ 0 → s ≠ 1 → h_cauchy_seq.support_pair (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = x s := by
    intro s h0 h1
    have hA' : Tendsto (fun n => (ξ n).support_pair (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) atTop (𝓝 (h_cauchy_seq.support_pair s)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => martingale_type_via_monotone_linear_growth.projection_distance_contraction (ξ n) h_cauchy_seq _)
        (tendsto_iff_dist_tendsto_zero.1 hlim)
    have hB : Tendsto (fun n => (ξ n).support_pair (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) atTop (𝓝 (x s)) := by
      have bounded_height_and_index_main_implication : ∀ n, (ξ n).support_pair (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = (x s).is_rat_trunc n :=
        fun n => last_component_7 n (Units.mk0 s h0) h1
      simp_rw [bounded_height_and_index_main_implication]
      exact tendsto_iff_dist_tendsto_zero.2 (by simpa [dist_comm] using step_function_structure_entropy_decomposition_determinant.shift_approximates_x (x s))
    exact tendsto_nhds_unique hA' hB
  have hc0 : martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) N.up h_cauchy_seq = -inner_product_form N.eval_composed_with_w_nonzero y := by
    have h1 := frobenius_approximation_convergence.evaluation_tendsto ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (tendsto_const_nhds (x := N.up)) hlim
    have h2 : Tendsto (fun n => martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) N.up (ξ n)) atTop
        (𝓝 (-inner_product_form N.eval_composed_with_w_nonzero y)) := by
      simp_rw [h_not_le_2]
      exact (frobenius_approximation_convergence.tendsto_midpoint tendsto_const_nhds h_tendsto).neg
    exact tendsto_nhds_unique h1 h2
  have h_is_integral_16 : martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty N.eval_composed_with_w_nonzero h_cauchy_seq = -inner_product_form N.up y := by
    have h1 := frobenius_approximation_convergence.evaluation_tendsto OnePoint.infty (tendsto_const_nhds (x := N.eval_composed_with_w_nonzero)) hlim
    have h2 : Tendsto (fun n => martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty N.eval_composed_with_w_nonzero (ξ n)) atTop (𝓝 (-inner_product_form N.up y)) := by
      simp_rw [chosen_prop]
      exact (frobenius_approximation_convergence.tendsto_midpoint tendsto_const_nhds h_tendsto).neg
    exact tendsto_nhds_unique h1 h2
  have hb : Tendsto (fun n : ℕ => -inner_product_form N.up (y.is_rat_trunc n) - inner_product_form N.eval_composed_with_w_nonzero (y.is_rat_trunc n)) atTop
      (𝓝 (-inner_product_form N.up y - inner_product_form N.eval_composed_with_w_nonzero y)) :=
    (frobenius_approximation_convergence.tendsto_midpoint tendsto_const_nhds h_tendsto).neg.sub
      (frobenius_approximation_convergence.tendsto_midpoint tendsto_const_nhds h_tendsto)
  have hB : 0 ≤ -inner_product_form N.up y - inner_product_form N.eval_composed_with_w_nonzero y :=
    ge_of_tendsto' hb fun n => le_trans ENNReal.toReal_nonneg (main_theorem_assembly_3 n)
  have h_clearable_product : ∀ n, (ξ n).residual_half_max ≤ ENNReal.ofReal (-inner_product_form N.up (y.is_rat_trunc n) - inner_product_form N.eval_composed_with_w_nonzero (y.is_rat_trunc n)) := by
    intro n
    rw [← ENNReal.ofReal_toReal (hfin n)]
    exact ENNReal.ofReal_le_ofReal (main_theorem_assembly_3 n)
  have hle : h_cauchy_seq.residual_half_max ≤ ENNReal.ofReal (-inner_product_form N.up y - inner_product_form N.eval_composed_with_w_nonzero y) := by
    refine (martingale_type_via_monotone_linear_growth.liminf_lower_semi_continuity h_cauchy_seq ξ hlim).trans ?_
    rw [← (ENNReal.tendsto_ofReal hb).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall h_clearable_product)
  have finite_dim_q : h_cauchy_seq.martingale_integrable := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have h_weighted_bound_3 : h_cauchy_seq.sup_value ≤ -inner_product_form N.up y - inner_product_form N.eval_composed_with_w_nonzero y := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hB] at this
  exact ⟨h_cauchy_seq, finite_dim_q, h_support_pair_eq, hc0, h_is_integral_16, h_weighted_bound_3⟩

end spectral_character_approximation.cone_evaluation_bounds
