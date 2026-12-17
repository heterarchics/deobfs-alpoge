import Proofs.symmetric_matrix_coefficient_param
import Proofs.spectral_sum_symmetry
import Proofs.growth_bound_lattice_tools
import Proofs.analytic_derivative_composition

set_option autoImplicit false
noncomputable section
namespace good_triples_height.C.adjoin_generation_property
open matrix_quadratic_form_bounds approximation_growth_bounds approximation_growth_bounds.P approximation_growth_bounds.analysis_matrix_tools Matrix Complex Filter Topology Finset
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym restrict_upper transcendence_flatness_framework)
open theta_series_lie_algebra (extended_siegel_domain delta_i twist_unit coefficient_sum_type)
open zero_count_main (bracket_structure theta_function_properties_trace_identities_and_valuation_bounds list_is_alpha_good)
variable {g r : ℕ}

def over_morphism_component_properties (o : Option (finset_inr_univ r)) (j : Fin r) : ℝ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def conditional_vector_map (k : Option (finset_inr_univ r) × Bool) (T : triplet_structure (g + r)) : congruent_mod_n g := cond k.2 (twist_unit T *ᵥ map_submodule_by_linear k.1) 0
def option_degree_weight (k : Option (finset_inr_univ r) × Bool) (T : triplet_structure (g + r)) : ℂ := cond k.2 0 (map_submodule_by_linear k.1 ⬝ᵥ bound_n_H T *ᵥ map_submodule_by_linear k.1)

theorem select_as_sum (o : Option (finset_inr_univ r)) (j : Fin r) : map_submodule_by_linear o j = over_morphism_component_properties o j := by
  cases o
  · rfl
  · simp only [map_submodule_by_linear, over_morphism_component_properties, Option.elim]; split_ifs <;> rfl

theorem iterate_R_ge_two (o : Option (finset_inr_univ r)) {a : Fin r → ℝ} {C : ℝ} (h0 : 0 ≤ C) (h : ∀ j, |a j| ≤ C) : |∑ j, a j * over_morphism_component_properties o j| ≤ 2 * C := by
  rcases o with _ | p
  · simpa [over_morphism_component_properties] using h0
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun j => (if j = p.1.1 then C else 0) + if j = p.1.2 then C else 0)
    fun j _ => ?_).trans (by simp [sum_add_distrib, two_mul]))
  have := h j
  show |a j * (if j = p.1.1 ∨ j = p.1.2 then 1 else 0)| ≤ (if j = p.1.1 then C else 0) + if j = p.1.2 then C else 0
  split_ifs <;> first | (rw [mul_one]; linarith) | (rw [mul_zero, abs_zero]; linarith) | tauto

theorem box {T : triplet_structure (g + r)} (h : bounded_strip_region T) (k : Option (finset_inr_univ r) × Bool) : ∃ α : Fin g → ℝ, (∀ j, |α j| ≤ 3) ∧
    (fun i => (conditional_vector_map k T i).im) = (delta_i T).map im *ᵥ α ∧ (∀ i, |(conditional_vector_map k T i).re| ≤ 2 * (g + 2) ^ 2) ∧
    |(option_degree_weight k T).re| ≤ 2 * (2 * (g + 2) ^ 2) := by
  obtain ⟨-, -, h1, α, h2, h3⟩ := h
  obtain ⟨o, _ | _⟩ := k
  · refine ⟨0, by simp, by simp [conditional_vector_map, funext_iff], fun i => by simp [conditional_vector_map, sq_nonneg], ?_⟩
    have := iterate_R_ge_two o (a := fun i => ∑ j, (bound_n_H T i j).re * over_morphism_component_properties o j) (by positivity) fun i => iterate_R_ge_two o (by positivity) fun j => h1 _ _
    simpa [option_degree_weight, dotProduct, mulVec, select_as_sum, mul_comm (over_morphism_component_properties o _)] using this
  · refine ⟨α *ᵥ over_morphism_component_properties o, fun j => (iterate_R_ge_two o (by norm_num) (h2 j)).trans (by norm_num), funext fun i => ?_, fun i => ?_,
      by simp [option_degree_weight, sq_nonneg]⟩
    · rw [mulVec_mulVec, ← h3]
      simp [conditional_vector_map, dotProduct, mulVec, select_as_sum]
    · simpa [conditional_vector_map, dotProduct, mulVec, select_as_sum] using iterate_R_ge_two o (a := fun j => (twist_unit T i j).re) (by positivity) fun j => h1 _ _

theorem j_invariant_like (complement_mul_mu : strong_lift_property) {T : triplet_structure (g + r)} (h : bounded_strip_region T) (k : Option (finset_inr_univ r) × Bool) {K l : ℝ} (hK : K = 6 * (g + 2) ^ 2)
    (hl : 2 * ∑ i, ∑ j, |(delta_i T i j).im| + 1 - (option_degree_weight k T).im / K ^ 2 ≤ l) :
    good_symmetric_matrix (sym (p_lifts_to_ring (restrict_upper (delta_i T)) ((K : ℂ)⁻¹ • conditional_vector_map k T) (option_degree_weight k T / K ^ 2 + l * I))) := by
  obtain ⟨α, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := box h k
  have witt_trunc_lift : sym (restrict_upper (delta_i T)) = delta_i T := sym_is_symm_inv h.2.1.1
  have g_at_base : (0 : ℝ) ≤ g := g.cast_nonneg
  have K0 : 0 < K := by rw [hK]; positivity
  refine (complement_mul_mu g _ _ _ (K⁻¹ • α)).2 (witt_trunc_lift.symm ▸ h.2.1) (fun i => ?_) ?_ (fun i => ?_) (funext fun i => ?_) ?_
  · rw [Pi.smul_apply, smul_eq_mul, ← ofReal_inv, re_ofReal_mul, abs_mul, abs_of_pos (inv_pos.2 K0), inv_mul_le_iff₀ K0]
    nlinarith [a3 i]
  · rw [← ofReal_pow, add_re, div_ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, abs_div, abs_of_pos (pow_pos K0 2),
      div_le_iff₀ (pow_pos K0 2)]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ K by nlinarith) K0.le]
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 K0), mul_left_comm, inv_mul_le_iff₀ K0]
    nlinarith [mul_le_mul_of_nonneg_left (a1 i) (show (0 : ℝ) ≤ g + 1 by positivity)]
  · rw [witt_trunc_lift, mulVec_smul, ← a2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← ofReal_inv, im_ofReal_mul, smul_eq_mul]
  · rw [← ofReal_pow, add_im, div_ofReal_im, mul_I_im, ofReal_re]
    simp only [tail_2, witt_trunc_lift]
    linarith

theorem property_preservation_under_map_bounded_polynomial_box_construction (complement_mul_mu : strong_lift_property) {X : Type} {P : (X → ℂ) → Prop} {τ : X → upper_triangle_function g} {z : X → congruent_mod_n g} {w : X → ℂ}
    (h1 : ∀ p, P fun x => τ x p) (h2 : ∀ i, P fun x => z x i) (h3 : P w) (p : finset_inr_univ (g + 1)) :
    P fun x => p_lifts_to_ring (τ x) (z x) (w x) p := by
  obtain ⟨⟨i, j⟩, h⟩ := p
  simp only [← sym_eq_v_of_le _ h]
  have k := fun x => (complement_mul_mu g (τ x) (z x) (w x) 0).1
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp only [(k _).1]; exact h3
  · simp only [((k _).2 _).2.1]; exact h2 _
  · simp only [((k _).2 _).1]; exact h2 _
  · rename_i i j
    obtain ⟨p, hp⟩ := sym_exists_pair (g := g) i j
    simp only [((k _).2 _).2.2, hp]; exact h1 p

variable {I : Type} [Fintype I] [DecidableEq I] {L L' : List (bracket_structure I)} {c b : ℕ}

theorem property_monotone_in_cardinality {b' : ℕ} (h : bounded_degree_property_approximation_growth_bounds L c b) (hb : b ≤ b') : bounded_degree_property_approximation_growth_bounds L c b' := fun κ _ _ n e S H P h1 => h κ n e S H P (hb.trans h1)

theorem extension_increases_bound (adj : list_extension_degree_bound) (hb : 16 ≤ b) (h : bounded_degree_property_approximation_growth_bounds L c b) (hL : ∀ f ∈ L, theta_function_properties_trace_identities_and_valuation_bounds f) {ν : Type} [Fintype ν] (hν : Fintype.card ν ≤ b)
    {ψ : ν → complex_valued_function I} (hψ : ∀ a, smooth_complex_function (ψ a)) (hq : ∀ a, ∃ q q', re_im_in_power_of_W L b q ∧ re_im_in_power_of_W L b q' ∧ ∀ x, q' x ≠ 0 ∧ q' x * ψ a x = q x)
    (hE : Ext L ψ L') : bounded_degree_property_approximation_growth_bounds L' (c + 1) b := by
  choose q q' q_bracket_bound pm_identity ev_negation_identity using hq
  refine adj I L L' c b ν ψ (fun a k x => (if k = 1 then 1 else 0) * q' a x + (if k = 0 then -1 else 0) * q a x) hb h hL hν hψ
    (fun a k => sum_of_bounded_functions (scalar_mult_of_bounded_function _ (pm_identity a)) (scalar_mult_of_bounded_function _ (q_bracket_bound a))) (fun a x => ?_) (fun a => dense_univ.mono fun x _ => ?_) hE
  · simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_range, if_pos (show 1 < b + 1 by omega),
      if_pos (show 0 < b + 1 by omega), pow_one, pow_zero, mul_one, (ev_negation_identity a x).2, neg_mul, add_neg_cancel]
  · rw [Set.mem_setOf_eq, sum_eq_single 0 (fun k _ hk => by simp [hk]) fun hk => absurd (mem_range.2 (by omega)) hk]
    simpa using (ev_negation_identity a x).1

theorem chain_rule_derivative_formula {τ : (I → ℝ) → upper_triangle_function g} {s : (I → ℝ) → congruent_mod_n g} (h1 : ∀ p, smooth_complex_function fun x => τ x p) (h2 : ∀ k, smooth_complex_function fun x => s x k)
    {f : upper_triangle_function g × congruent_mod_n g → ℂ} (hf : ∀ x, AnalyticAt ℂ f (τ x, s x)) : (smooth_complex_function fun x => f (τ x, s x)) ∧ ∀ j,
      (partial_derivative_complex j fun x => f (τ x, s x)) = fun x => ∑ p, partial_derivative_complex j (fun x => τ x p) x * fderiv ℂ f (τ x, s x) (Pi.single p 1, 0) +
        ∑ k, partial_derivative_complex j (fun x => s x k) x * fderiv ℂ f (τ x, s x) (0, Pi.single k 1) := by
  have d1 := fun (k : ℕ) => contDiff_pi.2 fun p => h1 p k
  have d2 := fun (k : ℕ) => contDiff_pi.2 fun p => h2 p k
  refine ⟨fun k => contDiff_iff_contDiffAt.2 fun x => (((hf x).contDiffAt (n := k)).restrict_scalars ℝ).comp x
    ((d1 k).prodMk (d2 k)).contDiffAt, fun j => funext fun x => ?_⟩
  have e1 := (d1 1).differentiable (by simp) x
  have e2 := (d2 1).differentiable (by simp) x
  rw [partial_derivative_complex, (chain_rule_complex_real (T := fun x => (τ x, s x)) (hf x).differentiableAt (e1.prodMk e2) _).2, e1.fderiv_prodMk e2,
    fderiv_pi (differentiableAt_pi.1 e1), fderiv_pi (differentiableAt_pi.1 e2)]
  simp only [← smul_eq_mul, ← map_smul, ← map_sum, ← map_add]
  refine congrArg _ (Prod.ext (funext fun p => ?_) (funext fun p => ?_)) <;>
    simp [partial_derivative_complex, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem exponential_half_derivative {w : complex_valued_function I} (h : smooth_complex_function w) : (smooth_complex_function fun x => ex (w x / 2)) ∧ ∀ j,
    (partial_derivative_complex j fun x => ex (w x / 2)) = fun x => Real.pi * Complex.I * (ex (w x / 2) * partial_derivative_complex j w x) := by
  refine ⟨fun k => (contDiff_const.mul ((h k).div_const 2)).cexp, fun j => funext fun x => ?_⟩
  have d := (((hasDerivAt_id' (w x)).div_const 2).const_mul (2 * Real.pi * Complex.I)).cexp
  rw [partial_derivative_complex, (chain_rule_complex_real (f := fun u => ex (u / 2)) d.differentiableAt ((h 1).differentiable (by simp) x) _).2,
    HasFDerivAt.fderiv (f := fun u => ex (u / 2)) d.hasFDerivAt]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, partial_derivative_complex, ex]
  ring

theorem theta_ratio_finset {M R : ℕ} (h_mu_property : approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds (g + 1) M b) (hb : b ≤ R) (hr : g + r ≤ R) {n o : ℕ}
    (hn : n ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2) (ho : o ≤ r * r) : 2 * (6 * (g + 2) ^ 2) < M ∧ 9 * (R * R) ≤ E 4 R ∧
      (o + 1) * (M ^ (g + g) * ((g + 1) * (g + 1)) + M ^ (g + g) * ((g + 1) * (g + 1)) + n) + (o + 1) ≤ E 4 R := by
  have hR : growth_param_conditions R := h_mu_property.tower_one_lower_bound.mono hb
  have h1 : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (4 + (g + 2) * 2) ≤ iterated_power_tower_bounded_height_finiteness 2 (g + 1 + 8) := Nat.pow_le_pow_right two_pos (by
    show _ ≤ 2 ^ (g + 2 + 7); rw [pow_add 2 (g + 2)]; omega)
  have h3 := (iterated_op_monotone (show 2 ≤ 3 by norm_num) (g + 1 + 8)).trans h_mu_property.low
  have h4 := Nat.pow_lt_pow_left h1 two_ne_zero
  rw [pow_add, pow_mul] at h2
  have m : M ^ (2 * g) ≤ R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (h_mu_property.le.2.trans hb)
  have a : ∀ j, Le j R R := fun _ => Le.le_of_le_R le_rfl
  have g1 : Le 0 R (g + 1) := Le.le_of_le_R (h_mu_property.g_le_b.trans hb)
  have r1 : Le 0 R r := Le.le_of_le_R (by omega)
  have one_le_I_one : Le 2 R (o + 1) := Le.add ((r1.mul r1).Le_antitone ho) Le.rational_num_bound
  have m1 : Le 2 R (M ^ (g + g) * ((g + 1) * (g + 1))) := (Le.le_of_le_R (two_mul g ▸ m)).mul (g1.mul g1)
  have n1 : Le 4 R n := (Le.add (Le.mul (Le.pow g1 Le.rational_num_bound) (Le.le_of_le_R m)) Le.rational_num_bound : Le 4 R ((g + 1) ^ 2 * M ^ (2 * g) + 2)).Le_antitone hn
  exact ⟨by omega, up (le_one_of_le_enum hR (Le.mul Le.rational_num_bound ((a 0).mul (a 0)) : Le 2 R (9 * (R * R))).mono),
    up (le_one_of_le_enum hR (((one_le_I_one.mono (k := 5)).mul (((m1.add m1).mono (k := 4)).add n1)).add (one_le_I_one.mono (k := 6))).mono)⟩

theorem differentiability_of_evaluation (weighted_step_sum : analytic_framework_hypotheses) (twisted_eval_hom : p_henselian_separation_property) {M : ℕ} (hM : auxiliary_structure_hypotheses_transcendence_flatness_framework g M) (d : monic_weighted_homogeneous_structure g M) {v : upper_triangle_function g} (boolean_component_weight : v ∈ divisibility_structure g) :
    DifferentiableAt ℝ (fun v => monomial_to_poly M d (v, 0)) v := by
  have t : ∀ i : Option (Fin g), maximal_ideal_lift_condition (basis_product i) := fun i => by cases i; exacts [const_one_is_polynomial weighted_step_sum, coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum _]
  exact (((coeff_function_is_polynomial weighted_step_sum M d.1).analytic _ (moderate_growth_mul weighted_step_sum (moderate_growth_mul weighted_step_sum (t d.2.1) (t d.2.2)) (character_is_polynomial weighted_step_sum 0)) _ (member_implies_in_span weighted_step_sum boolean_component_weight)).fun_div
    ((weighted_sum_is_polynomial weighted_step_sum hM 0 0).analytic 1 (const_one_is_polynomial weighted_step_sum) _ (member_implies_in_span weighted_step_sum boolean_component_weight)) (nonvanishing_of_opaque_evaluation twisted_eval_hom hM boolean_component_weight 0)).differentiableAt.restrictScalars ℝ

theorem main_theorem_bounded_polynomial_box_construction (weighted_step_sum : analytic_framework_hypotheses) (analytic_framework_implies_fourier_decomposition : fourier_decomposition_existence) (twisted_eval_hom : p_henselian_separation_property) (adj : list_extension_degree_bound) (cls : list_extension_existence) (h_degree_bound_3 : degree_bound_closure_properties_approximation_growth_bounds) : main_theorem_implication_analytic_parametrization := by
  intro main_parametrization_existence_analytic_parametrization_3 ch complement_mul_mu nz coe main_construction_result_analytic_quotient_approximant_construction norm_bound_via_real_span lim g r M b R h_mu_property hb hr
  classical
  have hM1 : auxiliary_structure_hypotheses_transcendence_flatness_framework (g + 1) M := ⟨h_mu_property.low, dvd_trans ⟨16, rfl⟩ h_mu_property.dvd⟩
  have hM : auxiliary_structure_hypotheses_transcendence_flatness_framework g M := ⟨(mono_right_2 3 (by omega)).trans h_mu_property.low, hM1.2⟩
  obtain ⟨Λ, _, _, L, T, t1, t2, sum_bounded_by_next_growth, opaque_implication_3, implies_four_properties, implies_conjunction_of_properties, roundtrip⟩ := main_parametrization_existence_analytic_parametrization_3.2 _ M b h_mu_property
  obtain ⟨I, _, _, Y, one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term, h_self_of_nhds_2, h_pred⟩ := ch g r
  obtain ⟨ν, _, den, delta_x_expansion_sum, delta_eq_difference, h_main_implication⟩ := main_construction_result_analytic_quotient_approximant_construction g M hM
  have cs : ∀ n, Fintype.card (finset_inr_univ n) ≤ n * n := fun n => by
    simpa using Fintype.card_subtype_le fun p : Fin n × Fin n => p.1 ≤ p.2
  obtain ⟨n1, shift_two, degree_triple⟩ := theta_ratio_finset h_mu_property hb hr delta_x_expansion_sum (cs r)
  have pair_relation_def : 65536 ≤ R := h_mu_property.tower_one_lower_bound.mono hb
  have seq_E6_toM : g + 1 ≤ R := h_mu_property.g_le_b.trans hb
  have transfer_relation_at_N : M ≤ R := h_mu_property.le.1.trans hb
  have is_real_vector : 65536 * R ≤ R * R := Nat.mul_le_mul_right R pair_relation_def
  have g_inverse_lipschitz : E 3 b ≤ E 4 R := up (E_monotone 3 hb)
  have eventually_property_c_at_top : E 4 b ≤ E 4 R := E_monotone 4 hb
  have opaque_ten_hypothesis_implication_chain : E 4 R ≤ E 8 R := E_mono_left (by norm_num) R
  have nat_seq_to_real_seq : Fintype.card I ≤ 2 * (R * R) := one_le_y_x.trans (Nat.mul_le_mul_left 2 (sq R ▸ Nat.pow_le_pow_left hr 2))
  generalize E 8 R = B' at opaque_ten_hypothesis_implication_chain ⊢
  generalize E 4 R = B at shift_two degree_triple g_inverse_lipschitz eventually_property_c_at_top opaque_ten_hypothesis_implication_chain
  choose Φ cf hΦ using norm_bound_via_real_span g M _ hM1 n1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6 * (g + 2) ^ 2 := ⟨_, rfl⟩
  have K1 : ((6 * (g + 2) ^ 2 : ℕ) : ℝ) = K := by rw [hK]; push_cast; rfl
  have K0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by rw [hK]; positivity)
  rw [← ofReal_natCast, K1] at hΦ
  have witt_trunc_lift : ∀ x, sym (restrict_upper (delta_i (Y x))) = delta_i (Y x) := fun x => sym_is_symm_inv (h_self_of_nhds_2 x).2.1.1
  have gamma_existence_2 : ∀ x, restrict_upper (delta_i (Y x)) ∈ divisibility_structure g := fun x => main_parametrization_existence_analytic_parametrization_3.1 _ _ ((witt_trunc_lift x).symm ▸ (h_self_of_nhds_2 x).2.1)
  have integrated_counting_function : ∀ k x, (restrict_upper (delta_i (Y x)), (2 * Real.pi * Complex.I) • conditional_vector_map k (Y x)) ∈ nonvanishing_evaluation_set g M := fun k x =>
    let ⟨α, a1, a2, _⟩ := box (h_self_of_nhds_2 x) k; ⟨gamma_existence_2 x, nz g M hM _ (gamma_existence_2 x) _ α a1 ((witt_trunc_lift x).symm ▸ a2)⟩
  have w_of_EE_identity : ∀ p, re_im_in_power_of_W (inverse_norm_list I) (3 * g + 9) fun x => restrict_upper (delta_i (Y x)) p := fun p => def_delta_weighted_term _ _
  have w_of_WEx_identity : ∀ (z : ℂ) k i, re_im_in_power_of_W (inverse_norm_list I) (3 * g + 9) fun x => (z • conditional_vector_map k (Y x)) i := fun z k i => scalar_mult_of_bounded_function z (by
    obtain ⟨o, _ | _⟩ := k
    exacts [constant_function_is_bounded_analysis_matrix_tools _ 0, finite_sum_of_bounded_functions univ fun j => product_of_bounded_functions_analysis_matrix_tools (def_delta_weighted_term _ _) (constant_function_is_bounded_analysis_matrix_tools 0 (map_submodule_by_linear o j))])
  have W_cubed_zero : ∀ k, re_im_in_power_of_W (inverse_norm_list I) (3 * g + 9) fun x => option_degree_weight k (Y x) := fun k => by
    obtain ⟨o, _ | _⟩ := k
    exacts [finite_sum_of_bounded_functions univ fun i => scalar_mult_of_bounded_function (map_submodule_by_linear o i) (finite_sum_of_bounded_functions univ fun j => product_of_bounded_functions_analysis_matrix_tools (def_delta_weighted_term _ _) (constant_function_is_bounded_analysis_matrix_tools 0 (map_submodule_by_linear o j))), constant_function_is_bounded_analysis_matrix_tools _ 0]
  have W_Ex_zero_if_EE_eigen : ∀ k, re_im_in_power_of_W (inverse_norm_list I) (3 * g + 9) fun x => option_degree_weight k (Y x) / K ^ 2 := fun k => by
    simpa only [div_eq_inv_mul] using scalar_mult_of_bounded_function ((K : ℂ) ^ 2)⁻¹ (W_cubed_zero k)
  have pc := fun k a => chain_rule_derivative_formula (fun p => (relation_decomposition_with_shift h_degree_bound_3 (w_of_EE_identity p) y2).1) (fun i => (relation_decomposition_with_shift h_degree_bound_3 (w_of_WEx_identity _ k i) y2).1)
    fun x => (h_main_implication a).1 _ (integrated_counting_function k x)
  have perm_cond_apply := fun k => exponential_half_derivative (relation_decomposition_with_shift h_degree_bound_3 (W_cubed_zero k) y2).1
  have hs := fun x k l h => member_implies_in_span weighted_step_sum (main_parametrization_existence_analytic_parametrization_3.1 _ _ (j_invariant_like complement_mul_mu (h_self_of_nhds_2 x) k (l := l) hK h))
  obtain ⟨L₁, a1, a2, a3, -⟩ := (h_degree_bound_3 I (inverse_norm_list I) 0 0 0 0).2.2.2.2 _ fun (a : (Option (finset_inr_univ r) × Bool) × monic_weighted_homogeneous_structure g M) x =>
    ex (option_degree_weight a.1 (Y x) / 2) * monomial_to_poly M a.2 (restrict_upper (delta_i (Y x)), (2 * Real.pi * Complex.I) • conditional_vector_map a.1 (Y x))
  have s1 : ∀ a : (Option (finset_inr_univ r) × Bool) × monic_weighted_homogeneous_structure g M, smooth_complex_function fun x =>
      ex (option_degree_weight a.1 (Y x) / 2) * monomial_to_poly M a.2 (restrict_upper (delta_i (Y x)), (2 * Real.pi * Complex.I) • conditional_vector_map a.1 (Y x)) :=
    fun a k => ((perm_cond_apply a.1).1 k).mul ((pc a.1 (.inl (.inr a.2))).1 k)
  have matrix_right_inverse := lim I Λ _ _ _ L L₁ 10 B T
    (fun q k x => p_lifts_to_ring (restrict_upper (delta_i (Y x))) ((K : ℂ)⁻¹ • conditional_vector_map k (Y x)) (option_degree_weight k (Y x) / K ^ 2 + (-Real.log q / Real.pi : ℝ) * Complex.I))
    (fun q a v => Real.exp (Real.pi * (-Real.log q / Real.pi) * K ^ 2) * ∑ d, cf a d * monomial_to_poly M d (v, 0)) _
    (fun a p => Φ a.2 (p_lifts_to_ring (restrict_upper (delta_i (Y p.1))) ((K : ℂ)⁻¹ • conditional_vector_map a.1 (Y p.1)) (option_degree_weight a.1 (Y p.1) / K ^ 2), p.2))
    (by omega) (property_monotone_in_cardinality t2 g_inverse_lipschitz) sum_bounded_by_next_growth (by omega) (by
      have := (cs r).trans (Nat.mul_le_mul (show r ≤ R by omega) (show r ≤ R by omega))
      simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool]; omega)
    (by have := (cs (g + 1)).trans (Nat.mul_le_mul seq_E6_toM seq_E6_toM); omega) t1 (fun p => degree_monotonicity_analysis_matrix_tools (implies_conjunction_of_properties p) g_inverse_lipschitz) (fun t => (opaque_implication_3 t).2)
    (fun q k p => degree_monotonicity_analysis_matrix_tools (property_preservation_under_map_bounded_polynomial_box_construction complement_mul_mu w_of_EE_identity (w_of_WEx_identity _ k) (sum_of_bounded_functions (W_Ex_zero_if_EE_eigen k) (constant_function_is_bounded_analysis_matrix_tools _ _)) p) (by omega))
    (fun q a => ⟨scalar_mult_of_bounded_function _ (finite_sum_of_bounded_functions _ fun d => scalar_mult_of_bounded_function _ (degree_monotonicity_analysis_matrix_tools (roundtrip d) eventually_property_c_at_top)), fun t =>
      .const_mul (.fun_sum fun d _ => .const_mul (differentiability_of_evaluation weighted_step_sum twisted_eval_hom hM1 d (opaque_implication_3 t).1) _) _⟩) s1
    (fun a x => by
      obtain ⟨u1, double_submodule_via_product⟩ := (hΦ a.2 _ _ _).1 (gamma_existence_2 x) ⟨_, hs x a.1 _ le_rfl⟩
      refine ⟨u1.comp (x, 0) (((contDiff_pi.2 fun p => (relation_decomposition_with_shift h_degree_bound_3 (property_preservation_under_map_bounded_polynomial_box_construction complement_mul_mu w_of_EE_identity (w_of_WEx_identity _ a.1) (W_Ex_zero_if_EE_eigen a.1) p) y2).1 1).comp
        contDiff_fst).prodMk contDiff_snd).contDiffAt, double_submodule_via_product.trans ?_⟩
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 K0), smul_smul, mul_inv_cancel_right₀ K0])
    (fun x₀ => by
      refine (eventually_congr (.of_forall fun p => imp_forall_iff)).2 (eventually_all.2 fun k => ?_)
      obtain ⟨h, hh⟩ : ∃ h : (I → ℝ) → ℝ, h = fun x => 2 * ∑ i, ∑ j, |(delta_i (Y x) i j).im| + 1 - (option_degree_weight k (Y x)).im / K ^ 2 :=
        ⟨_, rfl⟩
      have ch : Continuous h := hh ▸ ((continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_im.comp ((relation_decomposition_with_shift h_degree_bound_3 (def_delta_weighted_term _ _) y2).1 0).continuous).abs)).add continuous_const).sub
          ((continuous_im.comp ((relation_decomposition_with_shift h_degree_bound_3 (W_cubed_zero k) y2).1 0).continuous).div_const _)
      filter_upwards [(ch.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (lt_add_one (h x₀)),
        continuous_snd.continuousAt.eventually_lt continuousAt_const (Real.exp_pos (-((h x₀ + 1) * Real.pi)))] with p p1 p2 p0
      have hl : h p.1 ≤ -Real.log p.2 / Real.pi := p1.le.trans ((le_div_iff₀ Real.pi_pos).2
        (le_neg.1 ((Real.log_le_iff_le_exp p0).2 p2.le)))
      rw [hh] at hl
      refine ⟨implies_four_properties _ (j_invariant_like complement_mul_mu (h_self_of_nhds_2 _) k hK hl), fun a => Eq.trans ?_ ((hΦ a _ _ _).2 _ (hs _ k _ hl))⟩
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, neg_neg, Real.exp_log p0]) a1
  obtain ⟨L₂, c1, c2, abs_le_one_cases, main_result_step_three⟩ := (h_degree_bound_3 I (inverse_norm_list I) B 0 0 0).2.2.2.2 (Option (finset_inr_univ r) × ((monic_weighted_homogeneous_structure g M ⊕ monic_weighted_homogeneous_structure g M) ⊕ ν) ⊕ Option (finset_inr_univ r))
    (Sum.elim (fun a x => Sum.elim (double_poly_map M) (fun a p => (den a p)⁻¹) a.2
      (restrict_upper (delta_i (Y x)), (2 * Real.pi * Complex.I) • conditional_vector_map (a.1, true) (Y x))) fun o x => ex (option_degree_weight (o, false) (Y x) / 2))
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have m1 : ∀ o a, re_im_in_power_of_W L₁ 1 fun x => double_poly_map M a (restrict_upper (delta_i (Y x)), (2 * Real.pi * Complex.I) • conditional_vector_map (o, true) (Y x)) := by
    rintro o (a | a)
    · simpa only [conditional_vector_map, option_degree_weight, cond, smul_zero, show map_submodule_by_linear (r := r) none = 0 from rfl, zero_dotProduct, x0, one_mul, double_poly_map,
        Sum.elim_inl] using a3 ((none, false), a)
    · simpa only [option_degree_weight, cond, x0, one_mul, double_poly_map, Sum.elim_inr] using a3 ((o, true), a)
  have matrix_left_inverse := extension_increases_bound adj (by omega) matrix_right_inverse (fun f hf k => by
      rcases a1 f hf with u | ⟨a, rfl | rfl⟩
      exacts [(y2 f u).1 k, reCLM.contDiff.comp (s1 a k), imCLM.contDiff.comp (s1 a k)])
    (by simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] using degree_triple)
    (by
      rintro (a | o)
      exacts [(pc _ _).1, (perm_cond_apply _).1])
    (by
      rintro (⟨o, a | a⟩ | o)
      · exact ⟨_, _, degree_monotonicity_analysis_matrix_tools (m1 o a) (by omega), constant_function_is_bounded_analysis_matrix_tools _ 1, fun x => ⟨one_ne_zero, one_mul _⟩⟩
      · obtain ⟨⟨P, p1, p2⟩, two_pow_le_ack_three⟩ := delta_eq_difference a
        exact ⟨_, _, constant_function_is_bounded_analysis_matrix_tools _ 1, degree_monotonicity_analysis_matrix_tools ((h_degree_bound_3 I L₁ 1 _ 0 0).2.2.2.1 _ _ P (m1 o) p1) (by omega), fun x => by
          rw [← p2 _ (integrated_counting_function _ x)]; exact ⟨two_pow_le_ack_three _ (integrated_counting_function _ x), mul_inv_cancel₀ (two_pow_le_ack_three _ (integrated_counting_function _ x))⟩⟩
      · obtain ⟨z, -, hz⟩ := analytic_framework_implies_fourier_decomposition g M 0 0 hM.to_nat_primrec hM.iterate_R_ge_two
        refine ⟨_, _, degree_monotonicity_analysis_matrix_tools (finite_sum_of_bounded_functions univ fun d => scalar_mult_of_bounded_function (z d) (a3 ((o, false), d, none, none))) (by omega), constant_function_is_bounded_analysis_matrix_tools _ 1,
          fun x => ⟨one_ne_zero, ?_⟩⟩
        have e : (fun u : congruent_mod_n g => basis_product none u * basis_product none u * int_weight_to_lie 0 u) = 1 := funext fun u => by simp [basis_product, int_weight_to_lie]
        simp only [conditional_vector_map, cond, smul_zero, monomial_to_poly, e, mul_left_comm (z _), ← mul_sum, ← mul_div_assoc (z _), ← sum_div,
          ← hz 1 (const_one_is_polynomial weighted_step_sum) _ (member_implies_in_span weighted_step_sum (gamma_existence_2 x)), Sum.elim_inr]
        rw [mul_comm, P.spec_condition_a, div_self (nonvanishing_of_opaque_evaluation twisted_eval_hom hM (gamma_existence_2 x) 0)])
    fun f hf => (c1 f hf).imp_left (a2 f)
  obtain ⟨power_bound_property, hKc⟩ := cls I L₂ 14 B' (by omega) (by omega) (monotonicity_of_relation_in_D (main_result_step_three (monotonicity_of_relation_in_D y2 (by omega)) (by
    rintro (a | o)
    · refine ⟨(pc _ _).1, fun j => ?_⟩
      have d := fun ξ => show re_im_in_power_of_W L₂ (M * 1) fun x => fderiv ℂ (Sum.elim (double_poly_map M) (fun a p => (den a p)⁻¹) a.2)
          (restrict_upper (delta_i (Y x)), (2 * Real.pi * Complex.I) • conditional_vector_map (a.1, true) (Y x)) ξ by
        obtain ⟨P, p1, p2⟩ := (h_main_implication a.2).2 ξ
        rw [funext fun x => p2 _ (integrated_counting_function (a.1, true) x)]
        exact (h_degree_bound_3 I L₂ 1 M 0 0).2.2.2.1 _ _ P (fun b => abs_le_one_cases (.inl (a.1, b))) p1
      rw [Sum.elim_inl, (pc (a.1, true) a.2).2 j]
      exact degree_monotonicity_analysis_matrix_tools (sum_of_bounded_functions (finite_sum_of_bounded_functions _ fun p => product_of_bounded_functions_analysis_matrix_tools (lattice_extension c2 ((relation_decomposition_with_shift h_degree_bound_3 (w_of_EE_identity p) y2).2 j)) (d _))
        (finite_sum_of_bounded_functions _ fun i => product_of_bounded_functions_analysis_matrix_tools (lattice_extension c2 ((relation_decomposition_with_shift h_degree_bound_3 (w_of_WEx_identity _ _ i) y2).2 j)) (d _))) (by omega)
    · refine ⟨(perm_cond_apply _).1, fun j => ?_⟩
      rw [Sum.elim_inr, (perm_cond_apply (o, false)).2 j]
      exact degree_monotonicity_analysis_matrix_tools (scalar_mult_of_bounded_function _ (product_of_bounded_functions_analysis_matrix_tools (abs_le_one_cases (.inr o)) (lattice_extension c2 ((relation_decomposition_with_shift h_degree_bound_3 (W_cubed_zero _) y2).2 j)))) (by omega))) opaque_ten_hypothesis_implication_chain) (property_monotone_in_cardinality matrix_left_inverse opaque_ten_hypothesis_implication_chain)
  refine ⟨I, inferInstance, inferInstance, L₂, power_bound_property, Y, fun x => (P.spec_condition_a M (restrict_upper (delta_i (Y x))))⁻¹, by omega, hKc,
    continuous_matrix fun i j => ((relation_decomposition_with_shift h_degree_bound_3 (def_delta_weighted_term i j) y2).1 0).continuous, h_zero_set_cover,
    fun x => ⟨⟨(h_self_of_nhds_2 x).1, show delta_i (Y x) ∈ symm_implies g from witt_trunc_lift x ▸ member_implies_in_span weighted_step_sum (gamma_existence_2 x)⟩, inv_ne_zero (nonvanishing_of_opaque_evaluation twisted_eval_hom hM (gamma_existence_2 x) 0)⟩,
    h_pred R (hM.1.trans transfer_relation_at_N), fun i j => degree_monotonicity_analysis_matrix_tools (lattice_extension c2 (def_delta_weighted_term i j)) (by omega), fun k => ?_⟩
  refine Eq.mp (congrArg _ (funext fun x => ?_))
    (degree_monotonicity_analysis_matrix_tools (product_of_bounded_functions_analysis_matrix_tools (abs_le_one_cases (.inr k.1)) (abs_le_one_cases (.inl (k.1, .inl (.inr (k.2, none, none)))))) (show 1 + 1 ≤ B' by omega))
  simp only [coe g r M _ k (h_self_of_nhds_2 x).1, Sum.elim_inl, Sum.elim_inr, double_poly_map, monomial_to_poly, basis_product, Option.elim, one_mul, conditional_vector_map, option_degree_weight, cond]
  ring

end good_triples_height.C.adjoin_generation_property
