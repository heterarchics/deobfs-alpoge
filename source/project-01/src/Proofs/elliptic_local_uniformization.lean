import Mathlib
import Proofs.transcendence_approximation
import Proofs.analytic_closure_operations
import Proofs.analytic_closure_operations_2
import Proofs.transcendence_approx_instance
import Proofs.upper_half_plane_countability

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main.A

open Filter Topology MvPolynomial ideal_geometry_conjectures

theorem lift_matrix_equation (y : Fin 4 → ℂ) (hQ : y 2 ≠ 0) (hR : y 3 ≠ 0) (h : y 2 ^ 3 ≠ y 3 ^ 2) :
    ∃ (z : ℂ → ℂ) (Y : ℂ → Fin 4 → ℂ) (a b c d : ℂ), Y (y 0) = y ∧ a * d - b * c ≠ 0 ∧ ∀ᶠ T in 𝓝 (y 0),
      0 < (z T).im ∧ DifferentiableAt ℂ z T ∧ (∀ e, HasDerivAt (fun u => Y u e) (flat_energy (Y T) e) T) ∧ Y T 0 = T ∧
      upper_half_part (z T) = 1728 * Y T 2 ^ 3 / (Y T 2 ^ 3 - Y T 3 ^ 2) ∧ c * z T + d ≠ 0 ∧ T * (c * z T + d) = a * z T + b := by
  obtain ⟨τ, hτ⟩ := abc_analytic_foundation.J.j_hecke_relation_j_invariant_3 (1728 * y 2 ^ 3 / (y 2 ^ 3 - y 3 ^ 2))
  have hp : 0 < (τ : ℂ).im := τ.im_pos
  obtain ⟨aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ := j_invariant_formula_analytic_closure_operations hp
  rw [show upper_half_part τ = _ from (dif_pos hp).trans hτ, div_eq_div_iff (sub_ne_zero.2 h) aeval_ring_hom_transcendence_composite_result] at j_cusp_form_discriminant_decay
  generalize (τ : ℂ) = p at hp aeval_ring_hom_transcendence_composite_result j_cusp_form_discriminant_decay
  have h_main_implication : y 2 ^ 3 * x_var_high p 3 ^ 2 = y 3 ^ 2 * x_var_high p 2 ^ 3 := by linear_combination (-1 / 1728) * j_cusp_form_discriminant_decay
  have reduction_coordinate_height_dichotomy : x_var_high p 3 ≠ 0 := fun h0 => aeval_ring_hom_transcendence_composite_result (by
    rw [h0, zero_pow two_ne_zero, mul_zero] at h_main_implication
    rw [h0, (mul_eq_zero.1 h_main_implication.symm).resolve_left (pow_ne_zero _ hR)]; simp)
  have h4 : x_var_high p 2 ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 3 hQ) (pow_ne_zero 2 reduction_coordinate_height_dichotomy) (by rw [h_main_implication, h0]; simp)
  obtain ⟨w, kronecker_delta_index, period_matrix_col1, third_moment_residual⟩ : ∃ w : ℂ, w ≠ 0 ∧ w ^ 2 * x_var_high p 2 = y 2 ∧ w ^ 3 * x_var_high p 3 = y 3 := by
    refine ⟨y 3 * x_var_high p 2 / (y 2 * x_var_high p 3), div_ne_zero (mul_ne_zero hR h4) (mul_ne_zero hQ reduction_coordinate_height_dichotomy), ?_, ?_⟩
    · field_simp
      linear_combination -h_main_implication
    · field_simp
      linear_combination -h_main_implication
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = 2 * Real.pi * Complex.I / 12 := ⟨_, rfl⟩
  have kappa_witness : κ ≠ 0 := by simp [hκ]
  obtain ⟨e, he⟩ : ∃ e, e = y 1 - w * x_var_high p 1 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ → ℂ, ρ = fun T => (1 - e * (T - y 0))⁻¹ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ → ℂ, z = fun T => p + w / κ * ((T - y 0) * ρ T) := ⟨_, rfl⟩
  have product_triple_homomorphism : ρ (y 0) = 1 := by simp [hρ]
  have z0 : z (y 0) = p := by simp [hz]
  have h1 : ∀ᶠ T in 𝓝 (y 0), ρ T * (1 - e * (T - y 0)) = 1 ∧ HasDerivAt ρ (e * ρ T ^ 2) T ∧
      HasDerivAt z (w / κ * ρ T ^ 2) T := by
    filter_upwards [(show ContinuousAt (fun T => 1 - e * (T - y 0)) (y 0) by fun_prop).eventually_ne
      (y := 0) (by simp)] with T hT
    have nat_index_eq : ρ T * (1 - e * (T - y 0)) = 1 := by rw [hρ]; exact inv_mul_cancel₀ hT
    have pair_two_eq_add : HasDerivAt ρ (e * ρ T ^ 2) T := by
      rw [hρ]
      refine (((((hasDerivAt_id' T).sub_const (y 0)).const_mul e).const_sub 1).fun_inv hT).congr_deriv ?_
      field_simp
    refine ⟨nat_index_eq, pair_two_eq_add, ?_⟩
    rw [hz]
    refine (((((hasDerivAt_id' T).sub_const (y 0)).fun_mul pair_two_eq_add).const_mul (w / κ)).const_add p).congr_deriv ?_
    linear_combination (-(w / κ) * ρ T) * nat_index_eq
  refine ⟨z, fun T => ![T, w * ρ T ^ 2 * x_var_high (z T) 1 + e * ρ T, (w * ρ T ^ 2) ^ 2 * x_var_high (z T) 2,
    (w * ρ T ^ 2) ^ 3 * x_var_high (z T) 3], κ * (1 + e * y 0), y 0 * w - κ * p * (1 + e * y 0), e * κ, w - e * κ * p,
    funext fun i => by fin_cases i <;> simp [product_triple_homomorphism, z0, he, period_matrix_col1, third_moment_residual], fun h0 => mul_ne_zero kappa_witness kronecker_delta_index (by
      linear_combination h0), ?_⟩
  filter_upwards [h1, h1.self_of_nhds.2.2.continuousAt.eventually
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (show 0 < (z _).im from z0 ▸ hp))] with T ⟨nat_index_eq, pair_two_eq_add, pair_three_eq_mul⟩ pair_four_eq_neg
  have pair_five_eq_inv : ∀ i, HasDerivAt (fun u => x_var_high (z u) i) (flat_energy (x_var_high (z T)) i * (w * ρ T ^ 2)) T := fun i =>
    ((modular_form_derivative_relation pair_four_eq_neg i).comp T pair_three_eq_mul).congr_deriv (by rw [← hκ]; field_simp)
  have bounded_isotropic_set_cardinality := (pair_two_eq_add.fun_pow 2).const_mul w
  have ackermann_7_realization : w * ρ T ≠ 0 := mul_ne_zero kronecker_delta_index (left_ne_zero_of_mul_eq_one nat_index_eq)
  have ackermann_8_realization : κ * (z T - p) = w * ((T - y 0) * ρ T) := by rw [hz]; field_simp; ring
  refine ⟨pair_four_eq_neg, pair_three_eq_mul.differentiableAt, fun i => ?_, rfl, ?_, fun h0 => ackermann_7_realization ?_, ?_⟩
  · fin_cases i
    · exact hasDerivAt_id' T
    · exact ((bounded_isotropic_set_cardinality.fun_mul (pair_five_eq_inv 1)).fun_add (pair_two_eq_add.const_mul e)).congr_deriv (by simp [flat_energy]; ring)
    · exact ((bounded_isotropic_set_cardinality.fun_pow 2).fun_mul (pair_five_eq_inv 2)).congr_deriv (by simp [flat_energy]; ring)
    · exact ((bounded_isotropic_set_cardinality.fun_pow 3).fun_mul (pair_five_eq_inv 3)).congr_deriv (by simp [flat_energy]; ring)
  · have ackermann_9_realization := mul_ne_zero ackermann_7_realization (left_ne_zero_of_mul_eq_one nat_index_eq)
    rw [(j_invariant_formula_analytic_closure_operations pair_four_eq_neg).2, ← mul_div_mul_left _ _ (pow_ne_zero 6 ackermann_9_realization)]
    congr 1 <;> simp <;> ring
  · linear_combination h0 - e * ackermann_8_realization + w * nat_index_eq
  · linear_combination (e * T - 1 - e * y 0) * ackermann_8_realization - w * (T - y 0) * nat_index_eq

theorem F_gl_action_compat (a b c d : Fin 2 → ℂ) (h : ∀ i, a i * d i - b i * c i ≠ 0) (H : MvPolynomial (Fin 2) ℂ) (hH : H ≠ 0) :
    ∃ H' : MvPolynomial (Fin 2) ℂ, H' ≠ 0 ∧ ∀ z T : Fin 2 → ℂ, (∀ i, T i * (c i * z i + d i) = a i * z i + b i) →
      eval T H = 0 → eval z H' = 0 := by
  have key : ∀ H : MvPolynomial (Fin 2) ℂ, ∃ (n : ℕ) (H' : MvPolynomial (Fin 2) ℂ), ∀ z T : Fin 2 → ℂ,
      (∀ i, T i * (c i * z i + d i) = a i * z i + b i) → eval z H' = (∏ i, (c i * z i + d i)) ^ n * eval T H := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C u => exact ⟨0, C u, by simp⟩
    | add p q hp hq =>
      obtain ⟨n, p', hp⟩ := hp
      obtain ⟨m, q', hq⟩ := hq
      refine ⟨n + m, p' * (∏ i, (C (c i) * X i + C (d i))) ^ m + q' * (∏ i, (C (c i) * X i + C (d i))) ^ n,
        fun z T e => ?_⟩
      simp only [map_add, map_mul, map_pow, map_prod, eval_C, eval_X, hp z T e, hq z T e]
      ring
    | mul_X p k hp =>
      obtain ⟨n, p', hp⟩ := hp
      refine ⟨n + 1, p' * ((C (a k) * X k + C (b k)) * ∏ i ∈ Finset.univ.erase k, (C (c i) * X i + C (d i))),
        fun z T e => ?_⟩
      simp only [map_add, map_mul, map_prod, eval_C, eval_X, hp z T e, ← e k]
      rw [mul_assoc (T k), Finset.mul_prod_erase _ (fun i => c i * z i + d i) (Finset.mem_univ k)]
      ring
  obtain ⟨n, H', k⟩ := key H
  refine ⟨H', fun h0 => hH (funext_set (fun i => {a i / c i}ᶜ)
    (fun i => (Set.finite_singleton _).infinite_compl) fun T hT => ?_), fun z T e h0 => by rw [k z T e, h0, mul_zero]⟩
  have h1 : ∀ i, a i - c i * T i ≠ 0 := fun i h2 => by
    by_cases hc : c i = 0
    · exact h i (by linear_combination d i * h2 + (d i * T i - b i) * hc)
    · exact hT i trivial (by rw [Set.mem_singleton_iff, eq_div_iff hc]; linear_combination -h2)
  have h2 := k (fun i => (d i * T i - b i) / (a i - c i * T i)) T fun i => by
    linear_combination -div_mul_cancel₀ (d i * T i - b i) (h1 i)
  rw [h0, map_zero] at h2
  refine ((mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ h3 => h i ?_))).trans
    (map_zero _).symm
  linear_combination (a i - c i * T i) * h3 - c i * div_mul_cancel₀ (d i * T i - b i) (h1 i)

theorem pair_val_one_component_in_k (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin 2 → ℂ) (H G : MvPolynomial (Fin 2) C)
    (h : ∀ i, D (t i) ≠ 0 ∧ all_splitting_conditions D (t i) (P i) (Q i) (R i)) (h1 : D (t 0) = 1) (hH : H ≠ 0) (hG : G ≠ 0)
    (height_axiom_structure : aeval t H = 0) (unit_separated_ring : aeval (append_five Q R) G = 0) : ∃ N ≤ G.totalDegree, abc_analytic_foundation.j_related_by_hecke N (append_five Q R 0) (append_five Q R 1) := by
  have ind : AlgebraicIndependent C fun i : ({0} : Finset (Fin 2)) => t i :=
    implies_alg_closed _ Empty.elim (fun a => a.elim) algebraicIndependent_empty_type fun F hF i _ => by
      have := derivation_aeval_formula_analytic_closure_operations D (fun i : ({0} : Finset (Fin 2)) => t i) F
      rw [hF, map_zero, Fintype.sum_subsingleton _ i] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (h i).1
  have dep : ¬ AlgebraicIndependent C t := fun hi => hH (algebraicIndependent_iff.1 hi H height_axiom_structure)
  obtain ⟨F, ackermann_13, weighted_summable_submodule⟩ : ∃ F : MvPolynomial (Fin 2) C, aeval t F = 0 ∧ aeval t (pderiv 1 F) ≠ 0 := by
    by_contra! hc
    refine dep (implies_alg_closed t _ Subtype.val_injective ind fun F hF i hi => ?_)
    fin_cases i
    · exact absurd ⟨⟨0, by simp⟩, rfl⟩ hi
    · exact hc F hF
  obtain ⟨θ, h_lift_indep, lift_component, h_alg_indep_6⟩ := analytic_lift_algebraic_independent t {0} ind (fun i => by
    fin_cases i
    · exact isAlgebraic_algebraMap (⟨t 0, IntermediateField.subset_adjoin _ _ ⟨⟨0, by simp⟩, rfl⟩⟩ :
        IntermediateField.adjoin C (Set.range fun i : ({0} : Finset (Fin 2)) => t i))
    · refine IntermediateField.isAlgebraic_adjoin_iff.2 (by_contra fun ht => dep ?_)
      convert ((ind.option_iff_transcendental (t 1)).2 ht).comp ![some ⟨0, by simp⟩, none] (by decide) using 1
      exact funext fun k => by fin_cases k <;> rfl) (fun i u => t i + u) fun i => ⟨by fun_prop, by simp⟩
  have hQ : ∀ i, Q i ≠ 0 := fun i h0 => by
    obtain ⟨a, b, -, c, -⟩ := h i
    rw [h0] at b c
    rw [map_zero, zero_eq_mul, or_iff_right a] at c
    exact b (by rw [show R i = 0 by linear_combination (-1 / 4) * c]; simp)
  have hR : ∀ i, R i ≠ 0 := fun i h0 => by
    obtain ⟨a, -, -, -, c⟩ := h i
    rw [h0, map_zero, zero_eq_mul, or_iff_right a] at c
    exact pow_ne_zero 2 (hQ i) (by linear_combination (-1 / 6) * c)
  choose z Y a b c d s1 s2 main_theorem_chain_2_main_implication_chains using fun i => lift_matrix_equation ![t i, P i, Q i, R i] (hQ i) (hR i) (h i).2.1
  have ev := fun i => (show Tendsto (θ i) (𝓝 0) (𝓝 (t i)) from (h_lift_indep i).2 ▸ (h_lift_indep i).1.continuousAt).eventually (main_theorem_chain_2_main_implication_chains i)
  have and_of_pred := fun i => (h_lift_indep i).1.eventually_analyticAt
  have theta_eq_t : (fun i => θ i 0) = t := funext fun i => (h_lift_indep i).2
  let f : Fin 2 × Fin 4 → ℂ → ℂ := fun p u => Y p.1 (θ p.1 u) p.2
  have pair_zero_eq_eq : ∀ i, Y i (θ i 0) = ![t i, P i, Q i, R i] := fun i => by rw [(h_lift_indep i).2]; exact s1 i
  have fd : ∀ p, ∀ᶠ u in 𝓝 (0 : ℂ), HasDerivAt (f p) (flat_energy (Y p.1 (θ p.1 u)) p.2 * deriv (θ p.1) u) u := fun p => by
    filter_upwards [ev p.1, and_of_pred p.1] with u nat_index_eq pair_two_eq_add using (nat_index_eq.2.2.1 p.2).comp u pair_two_eq_add.differentiableAt.hasDerivAt
  have fa : ∀ p, AnalyticAt ℂ (f p) 0 := fun p =>
    Complex.analyticAt_iff_eventually_differentiableAt.2 ((fd p).mono fun _ k => k.differentiableAt)
  have h_closure_ops : ∀ i, closure_under_ops_analytic_closure_operations C f (θ i) := fun i => (closure_under_ops_analytic_closure_operations.gen (i, 0)).congr ((ev i).mono fun _ k => k.2.2.2.1)
  have d0 : deriv (θ 0) =ᶠ[𝓝 0] fun _ => 1 := (lift_component ⟨0, by simp⟩).deriv.mono fun u k => by simpa using k
  have choice_I2_lower_bound := closure_under_ops_analytic_closure_operations.aeval h_closure_ops (pderiv 1 F)
  have d1 : ∀ᶠ u in 𝓝 (0 : ℂ), aeval (fun i => θ i u) (pderiv 0 F) + aeval (fun i => θ i u) (pderiv 1 F) *
      deriv (θ 1) u = 0 := by
    filter_upwards [d0, eventually_all.2 and_of_pred, (h_alg_indep_6 F ackermann_13).eventually_nhds] with u nat_index_eq pair_two_eq_add pair_three_eq_mul
    simpa [nat_index_eq] using vanishing_derivative_sum (fun i => (pair_two_eq_add i).differentiableAt.hasDerivAt) pair_three_eq_mul
  have h_total_degree_5 : ∀ i, D (t i) = deriv (θ i) 0 ∧ closure_under_ops_analytic_closure_operations C f (deriv (θ i)) := Fin.forall_fin_two.2
    ⟨⟨h1.trans d0.self_of_nhds.symm, (closure_under_ops_analytic_closure_operations.padic_alg_cl_nat_cast 1).congr (d0.mono fun u k => by simp [k])⟩, by
      have nat_index_eq := derivation_aeval_formula_analytic_closure_operations D t F
      have pair_two_eq_add := d1.self_of_nhds
      rw [ackermann_13, map_zero, Fin.sum_univ_two, h1] at nat_index_eq
      rw [theta_eq_t] at pair_two_eq_add
      exact mul_left_cancel₀ weighted_summable_submodule (by linear_combination -nat_index_eq - pair_two_eq_add),
    ((closure_under_ops_analytic_closure_operations.aeval h_closure_ops (pderiv 0 F)).int_neg_primrec.mul (choice_I2_lower_bound.inv (theta_eq_t ▸ weighted_summable_submodule))).congr (by
      filter_upwards [d1, (choice_I2_lower_bound.and_of_pred fa).continuousAt.eventually_ne (theta_eq_t ▸ weighted_summable_submodule)] with u nat_index_eq pair_two_eq_add
      rw [mul_inv_eq_iff_eq_mul₀ pair_two_eq_add]
      linear_combination -nat_index_eq)⟩
  have hf : ∀ p, AnalyticAt ℂ (f p) 0 ∧ D (f p 0) = deriv (f p) 0 ∧ closure_under_ops_analytic_closure_operations C f (deriv (f p)) := by
    rintro ⟨i, e⟩
    refine ⟨fa _, ?_, (closure_under_ops_analytic_closure_operations.mul (g := fun u => flat_energy (Y i (θ i u)) e) ?_ (h_total_degree_5 i).2).congr
      ((fd (i, e)).mono fun u k => k.deriv.symm)⟩
    · rw [(fd (i, e)).self_of_nhds.deriv, ← (h_total_degree_5 i).1]
      obtain ⟨-, -, r1, r2, real_inequality_convexity⟩ := h i
      simp only [f, pair_zero_eq_eq]
      fin_cases e <;> simp [flat_energy, r1, r2, real_inequality_convexity, mul_comm]
    · have g1 := closure_under_ops_analytic_closure_operations.gen (C := C) (f := f) (i, 1)
      have g2 := closure_under_ops_analytic_closure_operations.gen (C := C) (f := f) (i, 2)
      have eta2_over_eta3_cubed := closure_under_ops_analytic_closure_operations.gen (C := C) (f := f) (i, 3)
      fin_cases e
      · exact (closure_under_ops_analytic_closure_operations.padic_alg_cl_nat_cast 1).congr (Eventually.of_forall fun u => by simp [flat_energy])
      · exact (g1.pow 2).sub_2 g2
      · exact (closure_under_ops_analytic_closure_operations.padic_alg_cl_nat_cast 4).mul ((g1.mul g2).sub_2 eta2_over_eta3_cubed)
      · exact (closure_under_ops_analytic_closure_operations.padic_alg_cl_nat_cast 6).mul ((g1.mul eta2_over_eta3_cubed).sub_2 (g2.pow 2))
  have x0 : ∀ i, upper_half_part (z i (θ i 0)) = append_five Q R i := fun i => by rw [(ev i).self_of_nhds.2.2.2.2.1, pair_zero_eq_eq]; rfl
  have index_reindexing_map : ∀ i, closure_under_ops_analytic_closure_operations C f fun u => upper_half_part (z i (θ i u)) := fun i =>
    (((closure_under_ops_analytic_closure_operations.padic_alg_cl_nat_cast 1728).mul ((closure_under_ops_analytic_closure_operations.gen (i, 2)).pow 3)).mul ((((closure_under_ops_analytic_closure_operations.gen (i, 2)).pow 3).sub_2 ((closure_under_ops_analytic_closure_operations.gen (i, 3)).pow 2)).inv
      (by simpa [f, pair_zero_eq_eq, sub_eq_zero] using (h i).2.1))).congr ((ev i).mono fun u k => k.2.2.2.2.1.symm)
  have complex_norm_bound : ∀ i, AnalyticAt ℂ (fun u => z i (θ i u)) 0 := fun i => Complex.analyticAt_iff_eventually_differentiableAt.2 (by
    filter_upwards [ev i, and_of_pred i] with u nat_index_eq pair_two_eq_add using nat_index_eq.2.1.comp u pair_two_eq_add.differentiableAt)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_all.2 fun i => (ev i).and
    ((complex_norm_bound i).eventually_analyticAt.and ((index_reindexing_map i).and_of_pred fa).eventually_analyticAt)).and ((h_alg_indep_6 H height_axiom_structure).and
      ((closure_under_ops_analytic_closure_operations.aeval index_reindexing_map G).zero_2 D hf (by simpa only [x0] using unit_separated_ring))))
  have local_coefficient : ∀ i, AnalyticOnNhd ℂ (fun u => z i (θ i u)) (Metric.ball 0 δ) := fun i u hu => ((hb u hu).1 i).2.1
  have inj := map_injective (σ := Fin 2) (algebraMap C ℂ) (algebraMap C ℂ).injective
  obtain ⟨H', nat_index_eq, pair_two_eq_add⟩ := F_gl_action_compat a b c d s2 (map (algebraMap C ℂ) H) ((map_ne_zero_iff _ inj).2 hH)
  have primrec_composition_preserves_relation : ∀ i, ∃ s s', (transcendence_degree_and_diophantine_approximation.bounded_growth_conditions.restrict_analytic_to_real_segment hδ _ (local_coefficient i)).1 s ≠ (transcendence_degree_and_diophantine_approximation.bounded_growth_conditions.restrict_analytic_to_real_segment hδ _ (local_coefficient i)).1 s' := fun i => by
    by_contra! hc
    obtain ⟨v, ratio_le_sum_cross⟩ : ∃ v, ∀ᶠ u in 𝓝 (0 : ℂ), z i (θ i u) = v :=
      ⟨_, (transcendence_degree_and_diophantine_approximation.bounded_growth_conditions.constant_on_segment_iff_eventually_constant hδ _ (local_coefficient i) (z i (θ i ((δ * (1 / 2 : ℝ) : ℝ) : ℂ)))).1 fun s => by
        simpa [transcendence_degree_and_diophantine_approximation.bounded_growth_conditions.restrict_analytic_to_real_segment] using hc s ⟨1 / 2, by norm_num⟩⟩
    refine (h i).1 ((h_total_degree_5 i).1.trans ((hasDerivAt_const 0 ((a i * v + b i) / (c i * v + d i))).congr_of_eventuallyEq
      ?_).deriv)
    filter_upwards [ratio_le_sum_cross, ev i] with u pair_three_eq_mul pair_four_eq_neg
    rw [← pair_three_eq_mul]
    exact eq_div_of_mul_eq pair_four_eq_neg.2.2.2.2.2.1 pair_four_eq_neg.2.2.2.2.2.2
  have hm := fun s : Z.unit_interval => hb _ (transcendence_degree_and_diophantine_approximation.bounded_growth_conditions.scaled_real_in_ball hδ s.2)
  have e2 : ∀ v : Fin 2 → ℂ, ![v 0, v 1] = v := fun v => funext fun k => by fin_cases k <;> rfl
  obtain ⟨N, n1, real_combined_power_bound⟩ := Z.hypotheses_for_monodromy Z.germ_properties.analytic_subring_zero_sets_countable _ _ (transcendence_degree_and_diophantine_approximation.bounded_growth_conditions.restrict_analytic_to_real_segment hδ _ (local_coefficient 0)).2 (transcendence_degree_and_diophantine_approximation.bounded_growth_conditions.restrict_analytic_to_real_segment hδ _ (local_coefficient 1)).2
    (fun s => ((hm s).1 0).1.1) (fun s => ((hm s).1 1).1.1) (primrec_composition_preserves_relation 0) (primrec_composition_preserves_relation 1) H' (map (algebraMap C ℂ) G) nat_index_eq
    ((map_ne_zero_iff _ inj).2 hG) (fun s => (congrArg (eval · H') (e2 fun i => z i (θ i _))).trans
      (pair_two_eq_add _ _ (fun i => ((hm s).1 i).1.2.2.2.2.2.2) ((eval_map ..).trans (hm s).2.1)))
    fun s => (congrArg (eval · _) (e2 fun i => upper_half_part (z i (θ i _)))).trans ((eval_map ..).trans (hm s).2.2)
  obtain ⟨Φ, -, hΦ⟩ := structural_property_instance_transcendence_approximation_main N (Nat.pos_of_ne_zero fun h0 =>
    abc_analytic_foundation.no_hecke_zero _ _ (h0 ▸ real_combined_power_bound ⟨1 / 2, by norm_num⟩))
  refine ⟨N, n1.trans ((degreeOf_le_totalDegree _ _).trans (Finset.sup_mono (support_map_subset _ _))), (hΦ _ _).1 ?_⟩
  have pair_three_eq_mul := (transcendence_degree_and_diophantine_approximation.bounded_growth_conditions.constant_on_segment_iff_eventually_constant hδ (fun u => aeval (fun i => upper_half_part (z i (θ i u))) Φ) (fun u hu =>
    Z.polynomial_specialization.mv_poly_aeval_analytic _ u (fun i => ((hb u hu).1 i).2.2) Φ) 0).1 fun s =>
      (congrArg (aeval · Φ) (e2 _).symm).trans ((hΦ _ _).2 (real_combined_power_bound s))
  simpa only [x0, e2] using pair_three_eq_mul.self_of_nhds

end transcendence_approximation_main.A

theorem transcendence_approximation_main.main_implication_9 : transcendence_approximation_main.degree_bound_with_logarithmic_growth → transcendence_approximation_main.homomorphism_height_bound := by
  intro _ C D t P Q R H G h
  refine transcendence_approximation_main.A.pair_val_one_component_in_k C ((D (t 0))⁻¹ • D) t P Q R H G (fun i => ?_) (inv_mul_cancel₀ (h 0).1)
  obtain ⟨a, b, r1, r2, real_inequality_convexity⟩ := h i
  refine ⟨mul_ne_zero (inv_ne_zero (h 0).1) a, b, ?_, ?_, ?_⟩ <;>
    simp only [Derivation.smul_apply, smul_eq_mul, r1, r2, real_inequality_convexity, mul_assoc]
