module

public import Proofs.probabilistic_independence_bounds_3
import Proofs.lipschitz_gamma_construction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

def lo (η l : ℝ) : ℝ := l * (1 - η / 4)
def hi_embedding (η l : ℝ) : ℝ := l * (1 + η / 2)
def eval_option_pl_u (η : ℝ) : ℝ := Real.log ((1 + η / 2) / (1 - η / 4))
def shift_join (η l : ℝ) : Set ℝ := Set.Ioo (lo η l) (hi_embedding η l)
def scaled_width_nnreal (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal
def upper_endpoint_nnreal (η l : ℝ) : ℝ≥0 := (hi_embedding η l).toNNReal
def teichmuller_product (η l : ℝ) (μ : ℝ) : ℝ≥0 := (min (hi_embedding η l - μ) (2 * μ - 2 * lo η l)).toNNReal
def interval_indicator_probabilistic_independence_bounds_2 (η l : ℝ) : ℝ → ℝ≥0 := (shift_join η l).indicator 1
structure sieve_parameter_conditions (p : ℕ) (η l : ℝ) : Prop where
  prime_bound : 7 ≤ p
  eta_pos : 0 < η
  eta_lt_quarter : η < 1 / 4
  q_times_H1_times_exp_le_H1_pi : 2 ≤ l
  lp : 2 * l ≤ p

variable {p : ℕ} [Fact p.Prime]
private theorem sieve_parameter_conditions.lower_endpoint_bound {η l : ℝ} (h : sieve_parameter_conditions p η l) : 15 / 16 * l ≤ lo η l := by
  rw [lo]; nlinarith [h.eta_lt_quarter, h.q_times_H1_times_exp_le_H1_pi]
private theorem sieve_parameter_conditions.lo_lt {η l : ℝ} (h : sieve_parameter_conditions p η l) : lo η l < hi_embedding η l := by
  rw [lo, hi_embedding]; nlinarith [h.eta_pos, h.q_times_H1_times_exp_le_H1_pi]
private theorem sieve_parameter_conditions.le_one_plus_eta_times_lo {η l : ℝ} (h : sieve_parameter_conditions p η l) : hi_embedding η l ≤ 9 / 8 * l := by
  rw [hi_embedding]; nlinarith [h.eta_lt_quarter, h.q_times_H1_times_exp_le_H1_pi]
theorem sieve_parameter_conditions.support_subset_Ico_one_p {η l : ℝ} (h : sieve_parameter_conditions p η l) : shift_join η l ⊆ Set.Ico 1 (p : ℝ) := fun _ hμ =>
  ⟨by linarith [hμ.1, h.lower_endpoint_bound, h.q_times_H1_times_exp_le_H1_pi], by linarith [hμ.2, h.le_one_plus_eta_times_lo, h.q_times_H1_times_exp_le_H1_pi, h.lp]⟩
theorem satisfies_probabilistic_independence_bounds_3 (η l : ℝ) : measurable_bdd_above_condition p (interval_indicator_probabilistic_independence_bounds_2 η l) := (measurable_bdd_above_condition.const 1).admissible_indicator measurableSet_Ioo
theorem indicator_identity (η l : ℝ) : measurable_bdd_above_condition p (teichmuller_product η l) := by
  refine ⟨by unfold teichmuller_product; fun_prop, (hi_embedding η l).toNNReal, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_mono ((min_le_left _ _).trans (by linarith [hμ.1]))
private theorem sieve_parameter_conditions.integral_measure_eq_interval_integral {η l : ℝ} (h : sieve_parameter_conditions p η l) (f : ℝ → ℝ) :
    ∫ μ in shift_join η l, f μ ∂inverse_density_measure p = ∫ μ in lo η l..hi_embedding η l, μ⁻¹ * f μ := by
  have lp_element_measurable : MeasurableSet (shift_join η l) := measurableSet_Ioo
  rw [inverse_density_measure, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop) (by simp) _ lp_element_measurable,
    Measure.restrict_restrict lp_element_measurable, Set.inter_eq_left.2 h.support_subset_Ico_one_p, intervalIntegral.integral_of_le h.lo_lt.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun lp_element_measurable fun μ hμ => ?_
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 (zero_le_one.trans (h.support_subset_Ico_one_p hμ).1)), smul_eq_mul]
private theorem sieve_parameter_conditions.moment_integral_formula {η l : ℝ} (h : sieve_parameter_conditions p η l) (n : ℕ) :
    ∫ μ, μ ^ (n + 1) * (interval_indicator_probabilistic_independence_bounds_2 η l μ : ℝ) ∂inverse_density_measure p = (hi_embedding η l ^ (n + 1) - lo η l ^ (n + 1)) / (n + 1) := by
  have ind : (fun μ => μ ^ (n + 1) * (interval_indicator_probabilistic_independence_bounds_2 η l μ : ℝ)) = (shift_join η l).indicator fun μ => μ ^ (n + 1) := by
    funext μ
    by_cases hμ : μ ∈ shift_join η l <;> simp [interval_indicator_probabilistic_independence_bounds_2, hμ]
  rw [ind, integral_indicator (s := shift_join η l) measurableSet_Ioo, h.integral_measure_eq_interval_integral, ← integral_pow]
  refine intervalIntegral.integral_congr fun μ hμ => ?_
  rw [Set.uIcc_of_le h.lo_lt.le] at hμ
  have : μ ≠ 0 := by linarith [hμ.1, h.lower_endpoint_bound, h.q_times_H1_times_exp_le_H1_pi]
  rw [pow_succ', inv_mul_cancel_left₀ this]
theorem sieve_parameter_conditions.first_three_moments {η l : ℝ} (h : sieve_parameter_conditions p η l) : ∫ μ, (interval_indicator_probabilistic_independence_bounds_2 η l μ : ℝ) ∂inverse_density_measure p = eval_option_pl_u η ∧
    ∫ μ, μ * (interval_indicator_probabilistic_independence_bounds_2 η l μ : ℝ) ∂inverse_density_measure p = hi_embedding η l - lo η l ∧
    ∫ μ, μ ^ 2 * (interval_indicator_probabilistic_independence_bounds_2 η l μ : ℝ) ∂inverse_density_measure p = (hi_embedding η l ^ 2 - lo η l ^ 2) / 2 := by
  refine ⟨?_, by simpa using h.moment_integral_formula 0, by simpa [one_add_one_eq_two] using h.moment_integral_formula 1⟩
  have ind : (fun μ => (interval_indicator_probabilistic_independence_bounds_2 η l μ : ℝ)) = (shift_join η l).indicator fun _ => 1 := by
    funext μ
    by_cases hμ : μ ∈ shift_join η l <;> simp [interval_indicator_probabilistic_independence_bounds_2, hμ]
  have pos : 0 < lo η l := by linarith [h.lower_endpoint_bound, h.q_times_H1_times_exp_le_H1_pi]
  rw [ind, integral_indicator (s := shift_join η l) measurableSet_Ioo, h.integral_measure_eq_interval_integral]
  simp only [mul_one]
  rw [integral_inv_of_pos pos (pos.trans h.lo_lt), hi_embedding, lo, mul_div_mul_left _ _ (by linarith [h.q_times_H1_times_exp_le_H1_pi]), eval_option_pl_u]
theorem sieve_parameter_conditions.bounds_and_support {η l : ℝ} (h : sieve_parameter_conditions p η l) (μ : ℝ) :
    (teichmuller_product η l μ : ℝ) ≤ η * l / 2 ∧ (0 < teichmuller_product η l μ ↔ μ ∈ shift_join η l) := by
  constructor
  · have h₁ := min_le_left (hi_embedding η l - μ) (2 * μ - 2 * lo η l)
    have h₂ := min_le_right (hi_embedding η l - μ) (2 * μ - 2 * lo η l)
    rw [teichmuller_product, Real.coe_toNNReal']
    refine max_le ?_ (by nlinarith [h.eta_pos, h.q_times_H1_times_exp_le_H1_pi])
    simp only [hi_embedding, lo] at h₁ h₂ ⊢
    linarith
  · rw [teichmuller_product, Real.toNNReal_pos, lt_min_iff]
    exact ⟨fun e => ⟨by linarith [e.2], by linarith [e.1]⟩, fun e => ⟨by linarith [e.2], by linarith [e.1]⟩⟩
theorem sieve_parameter_conditions.le_eta {η l : ℝ} (h : sieve_parameter_conditions p η l) : η / 2 ≤ eval_option_pl_u η ∧ eval_option_pl_u η ≤ η ∧ Real.exp (eval_option_pl_u η) ≤ 1 + η := by
  have h₀ := h.eta_pos
  have h₁ : 0 < 1 - η / 4 := by linarith [h.eta_lt_quarter]
  have pos : 0 < (1 + η / 2) / (1 - η / 4) := by positivity
  have le : (1 + η / 2) / (1 - η / 4) ≤ 1 + η := by rw [div_le_iff₀ h₁]; nlinarith [h.eta_lt_quarter]
  refine ⟨le_trans ?_ (Real.one_sub_inv_le_log_of_pos pos), (Real.log_le_sub_one_of_pos pos).trans (by linarith),
    by rwa [eval_option_pl_u, Real.exp_log pos]⟩
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith [h.eta_lt_quarter]
private theorem max_minus_x_squared_exp_bound {l x : ℝ} (hl : 0 < l) : (max (l - x) 0) ^ 2 ≤ l ^ 2 * Real.exp (-2 * x / l) := by
  have h₁ : l - x ≤ l * Real.exp (-x / l) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x / l)) hl.le
    rwa [mul_add, mul_div_cancel₀ _ hl.ne', mul_one, neg_add_eq_sub] at this
  rw [show -2 * x / l = (2 : ℕ) * (-x / l) by push_cast; ring, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le h₁ (by positivity)) 2
theorem sieve_parameter_conditions.truncated_loss_integral_bound_probabilistic_independence_bounds_2 {η l : ℝ} (h : sieve_parameter_conditions p η l) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ μ in shift_join η l, (max (l - ρ * teichmuller_product η l μ) 0) ^ 2 ∂inverse_density_measure p ≤ l ^ 2 / ρ := by
  have hl : 0 < l := by linarith [h.q_times_H1_times_exp_le_H1_pi]
  have hlo : 0 < lo η l := by linarith [h.lower_endpoint_bound]
  have h_one_le_rho : 0 < ρ := zero_lt_one.trans_le hρ
  let E₁ : ℝ → ℝ := fun μ => Real.exp (-2 * (ρ * (hi_embedding η l - μ)) / l)
  let E₂ : ℝ → ℝ := fun μ => Real.exp (-2 * (ρ * (2 * μ - 2 * lo η l)) / l)
  have deriv : ∀ μ, HasDerivAt (fun μ => l / (2 * ρ) * E₁ μ - l / (4 * ρ) * E₂ μ) (E₁ μ + E₂ μ) μ := fun μ => by
    have d₁ := (((((hasDerivAt_id μ).const_sub (hi_embedding η l)).const_mul ρ).const_mul (-2)).div_const l).exp
    have d₂ := ((((((hasDerivAt_id μ).const_mul 2).sub_const (2 * lo η l)).const_mul ρ).const_mul (-2)).div_const
      l).exp
    refine ((d₁.const_mul (l / (2 * ρ))).sub (d₂.const_mul (l / (4 * ρ)))).congr_deriv ?_
    simp only [E₁, E₂, id]
    field_simp
    ring
  have cont : Continuous fun μ => E₁ μ + E₂ μ := by fun_prop
  have bound : ∀ μ ∈ Set.Icc (lo η l) (hi_embedding η l),
      μ⁻¹ * (max (l - ρ * teichmuller_product η l μ) 0) ^ 2 ≤ (lo η l)⁻¹ * l ^ 2 * (E₁ μ + E₂ μ) := fun μ hμ => by
    rw [mul_assoc]
    refine mul_le_mul (inv_anti₀ hlo hμ.1) ((max_minus_x_squared_exp_bound hl).trans ?_) (sq_nonneg _) (by positivity)
    rw [teichmuller_product, Real.coe_toNNReal _ (le_min (by linarith [hμ.2]) (by linarith [hμ.1]))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg l)
    rcases min_choice (hi_embedding η l - μ) (2 * μ - 2 * lo η l) with e | e <;> rw [e]
    exacts [le_add_of_nonneg_right (Real.exp_pos _).le, le_add_of_nonneg_left (Real.exp_pos _).le]
  have int : IntervalIntegrable (fun μ => μ⁻¹ * (max (l - ρ * teichmuller_product η l μ) 0) ^ 2) volume (lo η l) (hi_embedding η l) := by
    refine (ContinuousOn.mul (continuousOn_inv₀.mono fun μ hμ => ?_) (by unfold teichmuller_product; fun_prop)).intervalIntegrable
    rw [Set.uIcc_of_le h.lo_lt.le] at hμ
    exact (hlo.trans_le hμ.1).ne'
  rw [h.integral_measure_eq_interval_integral]
  refine (intervalIntegral.integral_mono_on h.lo_lt.le int
    ((cont.const_mul _).intervalIntegrable _ _) bound).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun μ _ => deriv μ)
    (cont.intervalIntegrable _ _)]
  have e₁ : E₁ (hi_embedding η l) = 1 := by simp [E₁]
  have e₂ : E₂ (lo η l) = 1 := by simp [E₂]
  have p₁ : 0 ≤ l / (2 * ρ) * E₁ (lo η l) := by positivity
  have p₂ : 0 ≤ l / (4 * ρ) * E₂ (hi_embedding η l) := by positivity
  calc _ ≤ (lo η l)⁻¹ * l ^ 2 * (l / (2 * ρ) + l / (4 * ρ)) := by
        rw [e₁, e₂]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = l ^ 2 / ρ * (3 / 4 * l / lo η l) := by field_simp; ring
    _ ≤ l ^ 2 / ρ := mul_le_of_le_one_right (by positivity) ((div_le_one hlo).2 (by linarith [h.lower_endpoint_bound]))

namespace admissible_data_probabilistic_independence_bounds
variable {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (B : admissible_data_probabilistic_independence_bounds p M) {d d' : finsupp_zmod_p p} (hd : LinearIndependent (ZMod p) ![d, d'])
  {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ)
include hd hγ
theorem split_over_sum (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → M.F) (hy : ∀ v ∈ N, B.is_invariant (y v)) (s) :
    map_fiber_function p N (fun v => B.F γ (one_point_linear_evaluation p d d' v) ⊞₂ y v) s = map_fiber_function p N (fun v => B.F γ (one_point_linear_evaluation p d d' v)) s ⊞₂ map_fiber_function p N y s ∧
    inner_product_form (map_fiber_function p N (fun v => B.F γ (one_point_linear_evaluation p d d' v)) s) (map_fiber_function p N y s) = 0 := by
  obtain ⟨B', -, eval_with_bound, e⟩ := lipschitz_homomorphism_fiber_function.basis_change_preserves_F B hd
  have hy' := fun v boolean_component_weight => eval_with_bound _ (hy v boolean_component_weight)
  simp only [e γ hγ]
  rw [lipschitz_homomorphism_fiber_function.equals_lipschitz_homomorphism_fiber_function B' N s hγ, dist_symm_normed_cone_structure]
  exact ⟨lipschitz_homomorphism_fiber_function.commutes_with_binary_op_general B' N s hy' hγ, (lipschitz_homomorphism_fiber_function.structure_property_gamma N s hγ).field_orthogonal_to_support B' (B'.invariant_set_is_open.fib N y s hy')⟩
theorem additive_gamma_splitting {γ' : ℝ → ℝ≥0} (hγ' : measurable_bdd_above_condition p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) (N : Finset (OnePoint (ZMod p))) (s) :
    map_fiber_function p N (fun v => B.F (γ + γ') (one_point_linear_evaluation p d d' v)) s =
      map_fiber_function p N (fun v => B.F γ (one_point_linear_evaluation p d d' v)) s ⊞₂ map_fiber_function p N (fun v => B.F γ' (one_point_linear_evaluation p d d' v)) s := by
  obtain ⟨B', -, -, e⟩ := lipschitz_homomorphism_fiber_function.basis_change_preserves_F B hd
  simp only [e γ hγ, e γ' hγ', e _ (hγ.add hγ')]
  rw [lipschitz_homomorphism_fiber_function.equals_lipschitz_homomorphism_fiber_function B' N s hγ, lipschitz_homomorphism_fiber_function.equals_lipschitz_homomorphism_fiber_function B' N s hγ', lipschitz_homomorphism_fiber_function.equals_lipschitz_homomorphism_fiber_function B' N s (hγ.add hγ'), lipschitz_homomorphism_fiber_function.map_additive_on_disjoint_support B' N s hγ hγ' h0]
theorem cardinality_weighted_gamma_decomposition (N : Finset (OnePoint (ZMod p)))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) {s t} (hst : s ≠ t) :
    map_fiber_function p N (fun v => B.F γ (one_point_linear_evaluation p d d' v)) s =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (one_point_linear_evaluation p d d' s) ⊞₂
        B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (one_point_linear_evaluation p d d' t) := by
  obtain ⟨B', -, -, e⟩ := lipschitz_homomorphism_fiber_function.basis_change_preserves_F B hd
  have structure_property_gamma := lipschitz_homomorphism_fiber_function.structure_property_gamma N s hγ
  have r := fun μ (hμ : μ ∈ Set.Ico (1 : ℝ) p) => lipschitz_homomorphism_fiber_function.hom_sum_formula N s hμ.1 (h μ hμ)
  have h₁ : measurable_bdd_above_condition p fun μ => N.card * γ μ - μ.toNNReal := (hγ.smul N.card).sub_2 measurable_real_toNNReal
  have h₂ : measurable_bdd_above_condition p ({μ | γ μ ≠ 0}.indicator Real.toNNReal) :=
    measurable_bdd_above_condition.to_nnreal_instance.admissible_indicator (hγ.1 (measurableSet_singleton 0).compl)
  simp only [e γ hγ]
  rw [e _ h₁, e _ h₂, lipschitz_homomorphism_fiber_function.equals_lipschitz_homomorphism_fiber_function B' N s hγ, lipschitz_homomorphism_fiber_function.finset_sum_zf, structure_property_gamma.field_decompose_two_nonzero B' hst fun u hu _ μ hμ => (r μ hμ).2.1 u hu]
  congr 1
  · exact lipschitz_homomorphism_fiber_function.f_well_defined_ae B' (structure_property_gamma.base.add (structure_property_gamma.distance_p1X_2L s)) h₁ (one_point_map_nonzero_probabilistic_independence_bounds s) fun μ hμ => (r μ hμ).2.2
  · exact lipschitz_homomorphism_fiber_function.f_well_defined_ae B' (structure_property_gamma.base.add (structure_property_gamma.distance_p1X_2L t)) h₂ (one_point_map_nonzero_probabilistic_independence_bounds t) fun μ hμ => by
      rw [Pi.add_apply, (r μ hμ).1, (r μ hμ).2.1 t hst.symm, add_zero]
end admissible_data_probabilistic_independence_bounds
theorem variance_integral_representation (N : Finset (OnePoint (ZMod p))) : ∃ Q : ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, measurable_bdd_above_condition p γ → ∀ m : Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (B : admissible_data_probabilistic_independence_bounds p M) (d d' : finsupp_zmod_p p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, measurable_bdd_above_condition p γ → ∀ s, norm_from_origin (map_fiber_function p N (fun v => B.F γ (one_point_linear_evaluation p d d' v)) s) ^ 2 = ∫ μ, Q μ (γ μ) ∂B.m := by
  refine ⟨fun μ τ => lipschitz_homomorphism_fiber_function.quadratic_form_value_lipschitz_homomorphism_fiber_function (lipschitz_homomorphism_fiber_function.hom (lipschitz_homomorphism_fiber_function.pair_def N) (fun _ => τ) μ)
    fun t => lipschitz_homomorphism_fiber_function.hom (lipschitz_homomorphism_fiber_function.distance_p1X_2L N OnePoint.infty t) (fun _ => τ) μ, fun μ => ?_,
    fun γ hγ m _ hm => (lipschitz_homomorphism_fiber_function.structure_property_gamma N _ hγ).quadratic_form_integrable_field_decomposition_admissible_set_2 hm, fun M B d d' hd γ hγ s => ?_⟩
  · simp [lipschitz_homomorphism_fiber_function.quadratic_form_value_lipschitz_homomorphism_fiber_function, (lipschitz_homomorphism_fiber_function.card_property_lipschitz_homomorphism_fiber_function_2 N).hom_zero_gamma_hom_lipschitz_continuity_properties_2, (lipschitz_homomorphism_fiber_function.card_property_lipschitz_homomorphism_fiber_function_3 N _ _).hom_zero_gamma_hom_lipschitz_continuity_properties_2]
  · obtain ⟨B', hm, -, e⟩ := lipschitz_homomorphism_fiber_function.basis_change_preserves_F B hd
    simp only [e γ hγ]
    rw [lipschitz_homomorphism_fiber_function.independent_of_choice N s OnePoint.infty, lipschitz_homomorphism_fiber_function.equals_lipschitz_homomorphism_fiber_function B' N _ hγ, lipschitz_homomorphism_fiber_function.finset_sum_zf, (lipschitz_homomorphism_fiber_function.structure_property_gamma N _ hγ).field_norm_squared_integral, hm]
    rfl
private theorem sieve_parameter_conditions.auxiliary_triple_bound_identity {η l : ℝ} (h : sieve_parameter_conditions p η l) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) {x x_nnreal g₂ : ℝ≥0}
    (hx : x = lipschitz_homomorphism_fiber_function.hom (lipschitz_homomorphism_fiber_function.pair_def (small_primes_finset p)) (fun _ => l.toNNReal) μ)
    (h₆ : x_nnreal = lipschitz_homomorphism_fiber_function.hom (lipschitz_homomorphism_fiber_function.distance_p1X_2L (small_primes_finset p) (6 : ZMod p) (6 : ZMod p)) (fun _ => l.toNNReal) μ)
    (h₂ : g₂ = lipschitz_homomorphism_fiber_function.hom (lipschitz_homomorphism_fiber_function.distance_p1X_2L (small_primes_finset p) (6 : ZMod p) (2 : ZMod p)) (fun _ => l.toNNReal) μ) :
    x + g₂ ≤ scaled_width_nnreal η l ∧ x + x_nnreal - scaled_width_nnreal η l = teichmuller_product η l μ ∧ (x + x_nnreal + (x + g₂) : ℝ) = 3 * l := by
  have hl : 0 < l := by linarith [h.q_times_H1_times_exp_le_H1_pi]
  have pos : 0 < μ := zero_lt_one.trans_le hμ.1
  set ω : ℝ≥0 := l.toNNReal / μ.toNNReal
  have hω : μ * ω = l := by rw [lipschitz_homomorphism_fiber_function.div_toNNReal_coeq pos.le, Real.coe_toNNReal l hl.le]; field_simp
  have hθ : (scaled_width_nnreal η l : ℝ) = 3 * l - hi_embedding η l := by
    rw [scaled_width_nnreal, Real.coe_toNNReal _ (by nlinarith [h.eta_lt_quarter]), hi_embedding]; ring
  have h_theta_2 : (scaled_width_nnreal η l : ℝ) = 2 * lo η l := by rw [hθ, hi_embedding, lo]; ring
  have ex : (x : ℝ) = (3 * l - μ * limit_delta_constant_weight (small_primes_finset p) ω) / 2 := by
    rw [hx, lipschitz_homomorphism_fiber_function.hom_coeq_real pos.le, lipschitz_homomorphism_fiber_function.real_eq_card_mul_omega_minus_defect_div_two, lipschitz_homomorphism_fiber_function.p_card_eq_three h.prime_bound]
    change μ * (((3 : ℕ) * ω - limit_delta_constant_weight (small_primes_finset p) ω) / 2) = _
    push_cast
    linarith
  have eg : (x_nnreal + g₂ : ℝ) = μ * limit_delta_constant_weight (small_primes_finset p) ω := by
    rw [h₆, h₂, lipschitz_homomorphism_fiber_function.hom_coeq_real pos.le, lipschitz_homomorphism_fiber_function.hom_coeq_real pos.le, ← mul_add, ← NNReal.coe_add, (lipschitz_homomorphism_fiber_function.six_two_decomposition h.prime_bound ω).1]
  have hlo := h.lower_endpoint_bound
  have hhi := h.le_one_plus_eta_times_lo
  have nn : 0 ≤ μ * limit_delta_constant_weight (small_primes_finset p) ω := by positivity
  rw [← NNReal.coe_le_coe, ← NNReal.coe_inj, teichmuller_product, Real.coe_toNNReal', NNReal.coe_sub_def, NNReal.coe_add,
    NNReal.coe_add]
  refine and_assoc.1 ⟨?_, by linarith⟩
  by_cases shift_join : 2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4
  · have w := lipschitz_homomorphism_fiber_function.min_formula h.prime_bound shift_join.1 shift_join.2 (6 : ZMod p)
    have e₂ : (g₂ : ℝ) = 0 := by
      simp [h₂, lipschitz_homomorphism_fiber_function.hom, ω, (lipschitz_homomorphism_fiber_function.decomposition_lipschitz_homomorphism_fiber_function_3 _ _ _ fun _ => w.2).2 _ (lipschitz_homomorphism_fiber_function.six_ne_two_onepoint_zmod_p h.prime_bound).symm]
    have gp : μ * limit_delta_constant_weight (small_primes_finset p) ω = min (3 * l - 2 * μ) (4 * μ - 3 * l) := by
      rw [w.1, mul_min_of_nonneg _ _ pos.le, ← hω]
      congr 1 <;> ring
    refine ⟨by linarith, congrArg (max · 0) ?_⟩
    rcases le_total (3 * l - 2 * μ) (4 * μ - 3 * l) with c | c
    · rw [min_eq_left c] at gp
      rw [min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right c] at gp
      rw [min_eq_right (by linarith)]
      linarith
  · have w := lipschitz_homomorphism_fiber_function.upper_bound_lipschitz_homomorphism_fiber_function h.prime_bound (ω := ω) (by nlinarith [hμ.2, h.q_times_H1_times_exp_le_H1_pi, ω.coe_nonneg])
      (by nlinarith [hμ.1, h.lp, ω.coe_nonneg]) shift_join
    have gp : 5 * (μ * limit_delta_constant_weight (small_primes_finset p) ω) ≤ 3 * l := by nlinarith
    refine ⟨by linarith [x_nnreal.coe_nonneg], ?_⟩
    rw [max_eq_right (by linarith [g₂.coe_nonneg]), max_eq_right]
    rcases not_and_or.1 shift_join with c | c
    · exact (min_le_left _ _).trans (by nlinarith [not_lt.1 c])
    · exact (min_le_right _ _).trans (by nlinarith [not_lt.1 c])
theorem existence_of_pair_with_integral_decomposition {η l : ℝ} (h : sieve_parameter_conditions p η l) : ∃ modular_pair_construction h_pair_function : ℝ → ℝ≥0, measurable_bdd_above_condition p modular_pair_construction ∧ measurable_bdd_above_condition p h_pair_function ∧
    (∀ μ ∈ Set.Ico (1 : ℝ) p, h_pair_function μ ≤ scaled_width_nnreal η l ∧ modular_pair_construction μ - scaled_width_nnreal η l = teichmuller_product η l μ ∧ (modular_pair_construction μ + h_pair_function μ : ℝ) = 3 * l) ∧
    ∀ (M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (B : admissible_data_probabilistic_independence_bounds p M) (d d' : finsupp_zmod_p p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S : Set ℝ, MeasurableSet S →
        map_fiber_function p (small_primes_finset p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (one_point_linear_evaluation p d d' v)) (6 : ZMod p) =
          B.F (S.indicator modular_pair_construction) (one_point_linear_evaluation p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator h_pair_function) (one_point_linear_evaluation p d d' (2 : ZMod p)) := by
  have hc : measurable_bdd_above_condition p fun _ => l.toNNReal := .const _
  have structure_property_gamma := lipschitz_homomorphism_fiber_function.structure_property_gamma (small_primes_finset p) (6 : ZMod p) hc
  have hp := structure_property_gamma.base.add (structure_property_gamma.distance_p1X_2L (6 : ZMod p))
  have hm := structure_property_gamma.base.add (structure_property_gamma.distance_p1X_2L (2 : ZMod p))
  refine ⟨_, _, hp, hm, fun μ hμ => h.auxiliary_triple_bound_identity hμ rfl rfl rfl, fun M B d d' hd S hS => ?_⟩
  obtain ⟨B', -, -, e⟩ := lipschitz_homomorphism_fiber_function.basis_change_preserves_F B hd
  simp only [e _ (hc.admissible_indicator hS)]
  rw [e _ (hp.admissible_indicator hS), e _ (hm.admissible_indicator hS), lipschitz_homomorphism_fiber_function.equals_lipschitz_homomorphism_fiber_function B' _ _ (hc.admissible_indicator hS), lipschitz_homomorphism_fiber_function.finset_sum_zf,
    (lipschitz_homomorphism_fiber_function.structure_property_gamma _ _ (hc.admissible_indicator hS)).field_decompose_two_nonzero B' (lipschitz_homomorphism_fiber_function.six_ne_two_onepoint_zmod_p h.prime_bound)
      fun u h₆ h₂ μ _ => by simp [lipschitz_homomorphism_fiber_function.hom, (lipschitz_homomorphism_fiber_function.six_two_decomposition h.prime_bound _).2 u h₆ h₂]]
  simp only [(lipschitz_homomorphism_fiber_function.card_property_lipschitz_homomorphism_fiber_function_2 _).hom_commutes_with_indicator, (lipschitz_homomorphism_fiber_function.card_property_lipschitz_homomorphism_fiber_function_3 _ _ _).hom_commutes_with_indicator, ← Set.indicator_add']

end entropy_decomposition_determinant.probabilistic_independence_bounds
