module
public import Proofs.valuation_witness_choice
import Proofs.continuous_lub_embedding_2
import Proofs.entropy_subadditivity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)
theorem depth_weighted_sum_subadditivity {ι : Type} [Fintype ι] (𝔭 : ι → transcendental_witness) (p : ∀ a, (S.valuation_subring_from_prime_ideal_valuation_galois_descent (𝔭 a)).B) (x z : S.X)
    (h : ∀ a, (𝔭 a).base_change_data R) (hd : Pairwise fun a a' => (𝔭 a).places_are_coprime R (𝔭 a')) :
    (-S.D x + ∑ a, (𝔭 a).depth R * (S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch x (p a)) + (-S.D z + ∑ a, (𝔭 a).depth R * (S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch z (p a)) ≤
      -S.D (x ⊞ z) + ∑ a, (𝔭 a).depth R * (S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch (x ⊞ z) (p a) := by
  have key := depth_weighted_submodularity h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at key
  linarith

theorem finite_product_vn_bound (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (transcendental_witness.fin fun i => ∏ P ∈ Ps i, P).base_change_data R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin P)).ν x) ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin P)).ν y) ≤ e) :
    dist ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, surj_witness_2, hle⟩ := S.exists_prime_factor_dominating_distance_witness_weighted_valuation_3 h (fun i => product_of_primes_is_squarefree (hP i)) x y
  refine hle.trans (he P ?_)
  filter_upwards [surj_witness_2] with i hi
  rwa [Nat.primeFactors_prod (hP i)] at hi

private theorem difference_bounded_by_depth_times_distance {v : ℕ → ℕ} (boolean_component_weight : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements v)) {x z x' z' : S.X} {y w y' w' : ℕ → S.A.M.F}
    (hy : S.structure_lt_m y x.1) (hw : S.structure_lt_m w z.1) (hy' : S.structure_lt_m y' x'.1) (hw' : S.structure_lt_m w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((transcendental_witness.fin v).depth R * (dist x x' * p_adic_norm_formula z + p_adic_norm_formula x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.power_param (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.power_param (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  have nonvanishing_log_representation : Tendsto (fun i => Real.log (v i) / R.J i) (R.U : Filter ℕ) (𝓝 ((transcendental_witness.fin v).depth R)) :=
    boolean_component_weight.log_limit_convergence.1
  refine ⟨_, nonvanishing_log_representation.mul (((structure_lt_m.approx_dist_over_lam hy hy').mul (structure_lt_m.approx_norm_over_lam hw)).add
    ((structure_lt_m.approx_norm_over_lam hy').mul (structure_lt_m.approx_dist_over_lam hw hw'))), ?_⟩
  filter_upwards [S.lam_and_J_eventually_ge_one] with i hi
  have hl : (S.lam i : ℝ) ≠ 0 := by linarith [hi.1]
  have left_kernel_of_one_minus_eps : R.J i ≠ 0 := by linarith [hi.2]
  have h := S.A.global_factor_continuity_bound (v i) (y i) (y' i) (w i) (w' i)
  rw [Int.cast_natCast, Nat.abs_cast] at h
  rw [← sub_div, div_le_iff₀ (mul_pos (pow_pos (by linarith [hi.1]) 2) (by linarith [hi.2]))]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem normalized_sum_converges_to {v : ℕ → ℕ} (boolean_component_weight : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements v)) {x z : S.X} {y y'} (h : S.structure_lt_m y x.1) (h' : S.structure_lt_m y' z.1) :
    Tendsto (fun i => S.A.power_param (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.pair_interaction_sum v x z)) := by
  have hr := S.rep_satisfies_relation x
  have hr' := S.rep_satisfies_relation z
  have h0 : S.structure_lt_m (fun _ => 0) (0 : S.X).1 := S.zero_is_approximable_witness_weighted_valuation
  obtain ⟨f₁, t₁, b₁⟩ := difference_bounded_by_depth_times_distance S boolean_component_weight hr hr' h0 h0
  obtain ⟨f₂, t₂, b₂⟩ := difference_bounded_by_depth_times_distance S boolean_component_weight h0 h0 hr hr'
  obtain ⟨C₁, hC₁⟩ : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), f₁ i ≤ C :=
    ⟨_, (t₁.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), f₂ i ≤ C :=
    ⟨_, (t₂.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  have hlim : Tendsto (fun i => S.A.power_param (v i) (S.rep x i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.pair_interaction_sum v x z)) := by
    refine ultrafilter_growth_data.bounded_seq_converges_along_R_U (C := max C₁ C₂) ?_
    filter_upwards [b₁, b₂, hC₁, hC₂] with i h1 h2 h3 h4
    simp only [matroid_structure_entropy_decomposition_determinant_3.adelic_sum_vanishes_at_zero, zero_div, sub_zero, zero_sub] at h1 h2
    exact abs_le.2 ⟨by linarith [le_max_right C₁ C₂], by linarith [le_max_left C₁ C₂]⟩
  obtain ⟨f₃, t₃, b₃⟩ := difference_bounded_by_depth_times_distance S boolean_component_weight h h' hr hr'
  obtain ⟨f₄, t₄, b₄⟩ := difference_bounded_by_depth_times_distance S boolean_component_weight hr hr' h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at t₃ t₄
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using hlim.sub t₄)
    (by simpa only [add_zero] using hlim.add t₃) ?_ ?_
  · filter_upwards [b₄] with i hi
    linarith
  · filter_upwards [b₃] with i hi
    linarith

theorem lipschitz_bound_witness_weighted_valuation (v) (y z y' z' : S.X) (boolean_component_weight : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements v)) : S.pair_interaction_sum v y z - S.pair_interaction_sum v y' z' ≤
    (transcendental_witness.fin v).depth R * (dist y y' * p_adic_norm_formula z + p_adic_norm_formula y' * dist z z') := by
  obtain ⟨f, hf, hb⟩ := difference_bounded_by_depth_times_distance S boolean_component_weight (S.rep_satisfies_relation y) (S.rep_satisfies_relation z) (S.rep_satisfies_relation y') (S.rep_satisfies_relation z')
  exact le_of_tendsto_of_tendsto ((S.normalized_sum_converges_to boolean_component_weight (S.rep_satisfies_relation y) (S.rep_satisfies_relation z)).sub
    (S.normalized_sum_converges_to boolean_component_weight (S.rep_satisfies_relation y') (S.rep_satisfies_relation z'))) hf hb

theorem power_factorization_of (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (transcendental_witness.fin u).base_change_data R)
    (hd : (transcendental_witness.fin v').depth R = 0) (boolean_component_weight : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.pair_interaction_sum v y z = (transcendental_witness.fin u).depth R * (S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch y ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin u)).ν ((r : ℝ≥0) • z)) := by
  have hhy_2 := S.rep_satisfies_relation y
  have hu2 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := hu.1
  obtain ⟨w, hw, -, box_extension_bound, -⟩ := structure_lt_m.smul (S.rep_satisfies_relation z) (r : ℝ≥0)
  have hL := S.finite_case_property hu
  obtain ⟨homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hν⟩ := hL.homogeneous_eval_relation ((r : ℝ≥0) • z) w hw
  have h_parallelogram := hL.tendsto_condition y (S.rep y) _ hhy_2 homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  rw [← hν] at h_parallelogram
  have cl_plus_aj_bound := S.rescale_log_to_J hu (f := fun i => S.A.power_param (u i) (S.rep y i) (w i)) (h_parallelogram.congr' (by
    filter_upwards [hu2] with i hi
    have kernel_nonzero : ((u i : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (show u i ≠ 0 by omega)
    rw [matroid_structure_entropy_decomposition_determinant_3.global_pairing_decomposes_over_primes kernel_nonzero _ _ (support_function_set (u i)) fun ℓ hℓ =>
      prime_divisor_iff_mem_prime_factors.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, by omega⟩)]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [matroid_structure_entropy_decomposition_determinant_3.local_log_bilinear_form, padicValInt.of_nat, ← Nat.factorization_def _ ℓ.2]))
  have t₁ : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    have := boolean_component_weight.log_limit_convergence.1
    rwa [show R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (v' i : ℝ)) = 0 from hd] at this
  have t₂ : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((transcendental_witness.fin u).depth R)) :=
    hu.tendsto_log_u_div_J
  have mk_indexed_function := structure_lt_m.approx_norm_over_lam hhy_2
  have poly_size_bound := structure_lt_m.approx_norm_over_lam (S.rep_satisfies_relation z)
  have height_of_evaluation : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun i => div_le_div_of_nonneg_right (box_extension_bound i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.lam_tends_to_atTop_witness_weighted_valuation_4)
  have hb := (t₁.mul (mk_indexed_function.mul poly_size_bound)).add (t₂.mul (mk_indexed_function.mul height_of_evaluation))
  rw [zero_mul, mul_zero, mul_zero, add_zero] at hb
  have hdiff : Tendsto (fun i => S.A.power_param (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
      S.A.power_param (u i) (S.rep y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hu2, h0, S.lam_and_J_eventually_ge_one] with i hi cons_le_sum_pairs hs
    have hl : (S.lam i : ℝ) ≠ 0 := by linarith [hs.1]
    have left_kernel_of_one_minus_eps : R.J i ≠ 0 := by linarith [hs.2]
    have hpos : (0 : ℝ) < (S.lam i : ℝ) ^ 2 * R.J i := mul_pos (by positivity) (by linarith [hs.2])
    have key := S.A.evaluate_at_flat_scaled_argument_difference_bound (v' := v' i) (u := u i) (by exact_mod_cast cons_le_sum_pairs)
      (by exact_mod_cast (show u i ≠ 0 by omega)) r (S.rep y i) (S.rep z i) (w i)
    rw [Int.cast_natCast, Int.cast_natCast, Nat.abs_cast, Nat.abs_cast] at key
    rw [e i, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    push_cast
    refine key.trans (le_of_eq ?_)
    field_simp
  have hsum := cl_plus_aj_bound.add hdiff
  rw [add_zero] at hsum
  exact (hsum.congr fun i => by ring).limUnder_eq

theorem zero_depth_implies_zero (v) (y z : S.X) (hd : (transcendental_witness.fin v).depth R = 0) (boolean_component_weight : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements v)) : S.pair_interaction_sum v y z = 0 := by
  have h0 : S.pair_interaction_sum v 0 z = 0 := tendsto_nhds_unique (S.normalized_sum_converges_to boolean_component_weight (x := 0) S.zero_is_approximable_witness_weighted_valuation (S.rep_satisfies_relation z))
    (by simpa only [matroid_structure_entropy_decomposition_determinant_3.adelic_sum_vanishes_at_zero, zero_div] using tendsto_const_nhds)
  have h1 := S.lipschitz_bound_witness_weighted_valuation v y z 0 z boolean_component_weight
  have h2 := S.lipschitz_bound_witness_weighted_valuation v 0 z y z boolean_component_weight
  rw [hd, zero_mul] at h1 h2
  linarith

private theorem u0_log_bounds :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ 2 ≤ u₀ R i ∧
      R.J i ≤ Real.log (u₀ R i) ∧ Real.log (u₀ R i) ≤ R.J i + 1 := by
  filter_upwards [R.hU (R.left_kernel_of_one_minus_eps.eventually_ge_atTop 1)] with i hi
  have hle : Real.exp (R.J i) ≤ (u₀ R i : ℝ) := Nat.le_ceil _
  have hlt : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h1 := Real.add_one_le_exp (R.J i)
  have h2 : Real.exp (R.J i) + 1 ≤ Real.exp (R.J i + 1) := by
    rw [Real.exp_add]; nlinarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨hi, by exact_mod_cast (show (2 : ℝ) ≤ u₀ R i by linarith), ?_, ?_⟩
  · simpa using Real.log_le_log (Real.exp_pos _) hle
  · simpa using Real.log_le_log (by linarith) (hlt.le.trans h2)

theorem inf_u0_has_depth_one : (transcendental_witness.inf (u₀ R)).base_change_data R ∧ (transcendental_witness.inf (u₀ R)).depth R = 1 := by
  have left_kernel_of_one_minus_eps : Tendsto (fun i => (R.J i)⁻¹) (R.U : Filter ℕ) (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp R.left_kernel_of_one_minus_eps).mono_left R.hU
  have h_key_3 : (transcendental_witness.inf (u₀ R)).depth R = 1 := by
    refine ultrafilter_growth_data.ultralimit_unique (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using left_kernel_of_one_minus_eps.const_add (1 : ℝ)) ?_ ?_) <;>
      filter_upwards [u0_log_bounds] with i hi <;> simp only [transcendental_witness.u]
    · rw [le_div_iff₀ (by linarith [hi.1])]; linarith [hi.2.2.1]
    · rw [div_le_iff₀ (by linarith [hi.1]), add_mul, one_mul, inv_mul_cancel₀ (by linarith [hi.1])]
      linarith [hi.2.2.2]
  refine ⟨⟨?_, ⟨2, ?_⟩, fun _ _ => by rw [h_key_3]; exact one_pos⟩, h_key_3⟩ <;>
    filter_upwards [u0_log_bounds] with i hi
  · exact hi.2.1
  · have hpos : (0 : ℝ) < u₀ R i := Nat.cast_pos.2 (by omega)
    have := (Real.log_le_iff_le_exp hpos).1 (show Real.log (u₀ R i) ≤ 2 * R.J i by linarith)
    simpa [transcendental_witness.u] using this

variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements c))
include hac hc

private theorem log_ratio_convergence_nonneg :
    Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ) (𝓝 (R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (c i / a i))) ∧
      0 ≤ R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (c i / a i) := by
  obtain ⟨C, hC⟩ := hc
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧ Real.log (c i / a i) / R.J i ≤ C := by
    filter_upwards [hC, R.hU (R.left_kernel_of_one_minus_eps.eventually_gt_atTop 0)] with i hi left_kernel_of_one_minus_eps
    have ha : (1 : ℝ) ≤ a i := by exact_mod_cast (hac i).1
    have a_le_c : (a i : ℝ) ≤ c i := by exact_mod_cast (hac i).2
    have hc1 : (0 : ℝ) < c i := by linarith
    refine ⟨div_nonneg (Real.log_nonneg ((one_le_div (by linarith)).2 a_le_c)) left_kernel_of_one_minus_eps.le, (div_le_iff₀ left_kernel_of_one_minus_eps).2 ?_⟩
    calc Real.log (c i / a i) ≤ Real.log (c i) := Real.log_le_log (by positivity) (div_le_self hc1.le ha)
      _ ≤ C * R.J i := (Real.log_le_log hc1 (by simpa using hi)).trans_eq (Real.log_exp _)
  have ht := ultrafilter_growth_data.bounded_seq_converges_along_R_U (homogeneous_poly_eval_bound_galois_valuation_analytic_structure.mono fun i hi => abs_le.2 ⟨by linarith [hi.1], hi.2⟩)
  exact ⟨ht, ge_of_tendsto ht (homogeneous_poly_eval_bound_galois_valuation_analytic_structure.mono fun i hi => hi.1)⟩

omit hc in
private theorem asymptotic_density_limit {u : ℕ → ℕ} (hu : (transcendental_witness.inf u).base_change_data R) {ξ : ℝ≥0}
    (hlim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ) (𝓝 (ξ * (transcendental_witness.inf u).depth R)))
    {x z : S.X} {w w' : ℕ → S.A.M.F} {ρ ρ' : ℕ → ℕ} {C : ℝ} (hw : S.structure_lt_m w x.1) (hw' : S.structure_lt_m w' z.1)
    (almost_every : ∀ᶠ i in (R.U : Filter ℕ), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (w i) (ρ i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (w' i) (ρ' i) ∧
      (ρ i : ℝ) ≤ C * S.lam i ∧ (ρ' i : ℝ) ≤ C * S.lam i) :
    Tendsto (fun i => S.d.cross_entropy_sum (w i) (w' i) (ρ i) (ρ' i) ((c i : ℚ) / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((transcendental_witness.inf u).depth R * (S.valuation_subring_from_prime_ideal_valuation_galois_descent (.inf u)).eval_right_branch x ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.inf u)).ν (ξ • z)))) := by
  have hpos : 0 < (transcendental_witness.inf u).depth R := hu.2.2 u rfl
  have h_ratio_in_oval : Tendsto (fun i => Real.log |(((c i : ℚ) / a i : ℚ) : ℝ)| / Real.log (u i))
      (R.U : Filter ℕ) (𝓝 (ξ : ℝ)) := by
    have := hlim.div hu.tendsto_log_u_div_J hpos.ne'
    rw [mul_div_cancel_right₀ _ hpos.ne'] at this
    refine this.congr' ?_
    filter_upwards [R.hU (R.left_kernel_of_one_minus_eps.eventually_gt_atTop 0)] with i left_kernel_of_one_minus_eps
    have hq : |(((c i : ℚ) / a i : ℚ) : ℝ)| = (c i : ℝ) / a i := by
      push_cast; exact abs_of_nonneg (by positivity)
    simp only [Pi.div_apply, hq, div_div_div_cancel_right₀ left_kernel_of_one_minus_eps.ne']
    rfl
  have house_one_le_one_house_function_and_theta_polynomials : ∀ᶠ i in (R.U : Filter ℕ), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (w i) (ρ i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (w' i) (ρ' i) ∧
      (ρ i : ℝ) ≤ C * S.lam i ∧ (ρ' i : ℝ) ≤ C * S.lam i ∧ 1 ≤ |((c i : ℚ) / a i)| := by
    filter_upwards [almost_every] with i h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ((one_le_div (by exact_mod_cast (hac i).1)).2
      (by exact_mod_cast (hac i).2)).trans (le_abs_self _)⟩
  refine S.rescale_log_to_J hu (f := fun i => S.d.cross_entropy_sum (w i) (w' i) (ρ i) (ρ' i) ((c i : ℚ) / a i))
    (((S.inf_valuation_property hu).cross_entropy_sum x z w w' ρ ρ' C (fun i => (c i : ℚ) / a i) ξ hw hw' house_one_le_one_house_function_and_theta_polynomials h_ratio_in_oval).congr fun i => ?_)
  show _ / _ = _ / _
  rw [mul_comm]
  rfl

theorem tendsto_normalized_distance {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.structure_lt_m y x.1) (h' : S.structure_lt_m y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.cross_entropy_sum (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.valuation_weight_function_infinite_case a c x z)) := by
  obtain ⟨-, hs0⟩ := log_ratio_convergence_nonneg hac hc
  obtain ⟨h_u0_le_u, hd₀⟩ := inf_u0_has_depth_one (R := R)
  have := asymptotic_density_limit S hac h_u0_le_u (ξ := (R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (c i / a i)).toNNReal)
    (by rw [hd₀, mul_one, Real.coe_toNNReal _ hs0]; exact (log_ratio_convergence_nonneg hac hc).1) h h' hρ
  rwa [hd₀, one_mul] at this

theorem depth_scaling_identity (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (transcendental_witness.inf u).base_change_data R)
    (hξ : R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (c i / a i)) = ξ * (transcendental_witness.inf u).depth R) :
    S.valuation_weight_function_infinite_case a c y z = (transcendental_witness.inf u).depth R * (S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch y ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.inf u)).ν (ξ • z)) := by
  obtain ⟨hs, hs0⟩ := log_ratio_convergence_nonneg hac hc
  obtain ⟨h_u0_le_u, hd₀⟩ := inf_u0_has_depth_one (R := R)
  set s := R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (c i / a i)
  have equivariant_data (A : ℝ≥0) : (S.valuation_subring_from_prime_ideal_valuation_galois_descent (.inf (u₀ R))).eval_right_branch (S.is_rat_trunc A y)
      ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.inf (u₀ R))).ν (s.toNNReal • S.is_rat_trunc A z)) =
      (transcendental_witness.inf u).depth R * (S.valuation_subring_from_prime_ideal_valuation_galois_descent (.inf u)).eval_right_branch (S.is_rat_trunc A y) ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.inf u)).ν (ξ • S.is_rat_trunc A z)) := by
    obtain ⟨w, hw, -, hwl⟩ := exists_bounded_approximation_witness_weighted_valuation_3 (in_double_ball A y) (Nat.le_ceil (2 * A))
    obtain ⟨w', hw', -, h_final_5⟩ := exists_bounded_approximation_witness_weighted_valuation_3 (in_double_ball A z) (Nat.le_ceil (2 * A))
    have almost_every : ∀ᶠ i in (R.U : Filter ℕ),
        matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (w i) (⌈2 * A⌉₊ * S.lam i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (w' i) (⌈2 * A⌉₊ * S.lam i) ∧
          ((⌈2 * A⌉₊ * S.lam i : ℕ) : ℝ) ≤ (⌈2 * A⌉₊ : ℝ) * S.lam i ∧
          ((⌈2 * A⌉₊ * S.lam i : ℕ) : ℝ) ≤ (⌈2 * A⌉₊ : ℝ) * S.lam i :=
      Eventually.of_forall fun i => ⟨hwl i, h_final_5 i, by push_cast; rfl, by push_cast; rfl⟩
    have := tendsto_nhds_unique
      (asymptotic_density_limit S hac h_u0_le_u (by rwa [hd₀, mul_one, Real.coe_toNNReal _ hs0]) hw hw' almost_every)
      (asymptotic_density_limit S hac hu (by rwa [← hξ]) hw hw' almost_every)
    rwa [hd₀, one_mul] at this
  have hl := (S.f_prime_additive h_u0_le_u).tendsto_scaled_pair_eval s.toNNReal y z
  simp only [equivariant_data] at hl
  exact tendsto_nhds_unique hl (((S.f_prime_additive hu).tendsto_scaled_pair_eval ξ y z).const_mul _)
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
