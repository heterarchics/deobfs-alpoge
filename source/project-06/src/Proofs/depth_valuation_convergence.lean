module

public import Proofs.witness_valuation_weight
import Proofs.adelic_sum_bounds
import Proofs.valuation_subadditivity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)
theorem depth_subadditivity {ι : Type} [Fintype ι] (𝔭 : ι → place_type_measure_minkowski_constructions) (p : ∀ a, (S.eval_sparse_power_series (𝔭 a)).B) (x z : S.X)
    (h : ∀ a, (𝔭 a).valid_encoding_structure_conditional_midpoint_protocol R) (hd : Pairwise fun a a' => (𝔭 a).places_are_coprime R (𝔭 a')) :
    (-S.D x + ∑ a, (𝔭 a).depth R * (S.eval_sparse_power_series _).eval_right_branch x (p a)) + (-S.D z + ∑ a, (𝔭 a).depth R * (S.eval_sparse_power_series _).eval_right_branch z (p a)) ≤
      -S.D (x ⊞ z) + ∑ a, (𝔭 a).depth R * (S.eval_sparse_power_series _).eval_right_branch (x ⊞ z) (p a) := by
  have := general_subadditivity_bound h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
  linarith
theorem uniform_distance_bound_via_products (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (place_type_measure_minkowski_constructions.fin fun i => ∏ P ∈ Ps i, P).valid_encoding_structure_conditional_midpoint_protocol R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.eval_sparse_power_series (.fin P)).ν x) ((S.eval_sparse_power_series (.fin P)).ν y) ≤ e) :
    dist ((S.eval_sparse_power_series (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.eval_sparse_power_series (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, mem, le⟩ := S.exists_prime_factor_dominating_distance_witness_weighted_valuation_2 h (fun i => product_of_primes_squarefree (hP i)) x y
  exact le.trans (he P (mem.mono fun i hi => Nat.primeFactors_prod (hP i) ▸ hi))

private theorem tendsto_log_product_ratio {u : ℕ → ℕ} {p q : ℕ → ℝ} {d p₀ q₀ : ℝ}
    (hu : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 d))
    (hp : Tendsto (fun i => p i / S.lam i) (R.U : Filter ℕ) (𝓝 p₀))
    (hq : Tendsto (fun i => q i / S.lam i) (R.U : Filter ℕ) (𝓝 q₀)) :
    Tendsto (fun i => Real.log |((u i : ℤ) : ℝ)| * (p i * q i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (d * (p₀ * q₀))) :=
  (hu.mul (hp.mul hq)).congr fun i => by rw [Int.cast_natCast, Nat.abs_cast]; ring

private theorem germ_J_nonneg : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i :=
  S.lam_and_J_eventually_ge_one.mono fun _ h => mul_nonneg (sq_nonneg _) (zero_le_one.trans h.2)

private theorem difference_bound_by_convergent_function {v : ℕ → ℕ} (boolean_component_weight : R.subexponential_growth_ultrafilter_limit_independence (card_le_pow_self v)) {x z x' z' : S.X} {y w y' w'}
    (hy : S.homogeneous_eval_membership_relation y x.1) (hw : S.homogeneous_eval_membership_relation w z.1) (hy' : S.homogeneous_eval_membership_relation y' x'.1) (hw' : S.homogeneous_eval_membership_relation w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((place_type_measure_minkowski_constructions.fin v).depth R * (dist x x' * poly_resultant z + poly_resultant x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.power_param (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.power_param (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  rw [mul_add]
  refine ⟨_, (S.tendsto_log_product_ratio boolean_component_weight.tendsto_log_approximation.1 (hy.tendsto_scaled_dist_to_dist hy') hw.tendsto_scaled_seq_to_value).add
    (S.tendsto_log_product_ratio boolean_component_weight.tendsto_log_approximation.1 hy'.tendsto_scaled_seq_to_value (hw.tendsto_scaled_dist_to_dist hw')), ?_⟩
  filter_upwards [S.germ_J_nonneg] with i hi
  rw [← sub_div, ← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right (adelic_structure.adelic_sum_lipschitz_bound _ _ _ _ _) hi

private theorem absolute_value_bound_by_convergent_function {v : ℕ → ℕ} (boolean_component_weight : R.subexponential_growth_ultrafilter_limit_independence (card_le_pow_self v)) {x z : S.X} {y w}
    (hy : S.homogeneous_eval_membership_relation y x.1) (hw : S.homogeneous_eval_membership_relation w z.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((place_type_measure_minkowski_constructions.fin v).depth R * (poly_resultant x * poly_resultant z))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), |S.A.power_param (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ f i := by
  refine ⟨_, S.tendsto_log_product_ratio boolean_component_weight.tendsto_log_approximation.1 hy.tendsto_scaled_seq_to_value hw.tendsto_scaled_seq_to_value, ?_⟩
  filter_upwards [S.germ_J_nonneg] with i hi
  rw [abs_div, abs_of_nonneg hi]
  exact div_le_div_of_nonneg_right (adelic_structure.adelic_sum_absolute_bound _ _ _) hi

private theorem tendsto_normalized_coefficient {v : ℕ → ℕ} (boolean_component_weight : R.subexponential_growth_ultrafilter_limit_independence (card_le_pow_self v)) {x z : S.X} {y w}
    (hy : S.homogeneous_eval_membership_relation y x.1) (hw : S.homogeneous_eval_membership_relation w z.1) :
    Tendsto (fun i => S.A.power_param (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (ultrafilter_limit_ennreal R.U fun i => S.A.power_param (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i))) := by
  obtain ⟨f, lim, le⟩ := S.absolute_value_bound_by_convergent_function boolean_component_weight hy hw
  refine ultrafilter_limit_tendsto_ultrafilter_limit_completeness R.U (C := (place_type_measure_minkowski_constructions.fin v).depth R * (poly_resultant x * poly_resultant z) + 1) ?_
  filter_upwards [le, lim.eventually_lt_const (lt_add_one _)] with i h₁ h₂ using h₁.trans h₂.le

theorem tendsto_limit_equals_pairing {v : ℕ → ℕ} (boolean_component_weight : R.subexponential_growth_ultrafilter_limit_independence (card_le_pow_self v)) {x z : S.X} {y y'} (h : S.homogeneous_eval_membership_relation y x.1) (h' : S.homogeneous_eval_membership_relation y' z.1) :
    Tendsto (fun i => S.A.power_param (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.pair_interaction_sum v x z)) := by
  have lim := S.tendsto_normalized_coefficient boolean_component_weight h h'
  have h_tendsto_inv := S.tendsto_normalized_coefficient boolean_component_weight (S.rep_satisfies_homogeneous_polynomial_eval x) (S.rep_satisfies_homogeneous_polynomial_eval z)
  obtain ⟨f, hf, le⟩ := S.difference_bound_by_convergent_function boolean_component_weight h h' (S.rep_satisfies_homogeneous_polynomial_eval x) (S.rep_satisfies_homogeneous_polynomial_eval z)
  obtain ⟨g, hg, le'⟩ := S.difference_bound_by_convergent_function boolean_component_weight (S.rep_satisfies_homogeneous_polynomial_eval x) (S.rep_satisfies_homogeneous_polynomial_eval z) h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at hf hg
  have up := le_of_tendsto_of_tendsto (lim.sub h_tendsto_inv) hf le
  have low := le_of_tendsto_of_tendsto (h_tendsto_inv.sub lim) hg le'
  exact lim.mono_right (le_of_eq (congrArg 𝓝 (le_antisymm (sub_nonpos.1 up) (sub_nonpos.1 low))))

private theorem pairing_factorization_fin {u : ℕ → ℕ} (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (y z : S.X) :
    S.pair_interaction_sum u y z = (place_type_measure_minkowski_constructions.fin u).depth R * (S.eval_sparse_power_series _).eval_right_branch y ((S.eval_sparse_power_series (.fin u)).ν z) := by
  obtain ⟨b, e⟩ := (S.finite_case_property hu).homogeneous_eval_relation z _ (S.rep_satisfies_homogeneous_polynomial_eval z)
  rw [e]
  refine ultrafilter_val_eq_of_equiv ((S.replace_J_with_log_u hu ((S.finite_case_property hu).tendsto_condition y _ _ (S.rep_satisfies_homogeneous_polynomial_eval y) b)).congr' ?_)
  filter_upwards [hu.1] with i hi
  have h0 : u i ≠ 0 := fun h => by simp [place_type_measure_minkowski_constructions.u, h] at hi
  rw [adelic_structure.adelic_pairing_prime_decomposition (Int.natCast_ne_zero.2 h0) _ _ (support_function_set (u i)) fun ℓ hℓ =>
    prime_in_set_iff_prime_factor.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, h0⟩)]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [adelic_structure.local_log_bilinear_form, padicValInt.of_nat, Nat.factorization_def _ ℓ.2]

theorem pairing_factorization_power (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R)
    (hd : (place_type_measure_minkowski_constructions.fin v').depth R = 0) (boolean_component_weight : R.subexponential_growth_ultrafilter_limit_independence (card_le_pow_self v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.pair_interaction_sum v y z = (place_type_measure_minkowski_constructions.fin u).depth R * (S.eval_sparse_power_series _).eval_right_branch y ((S.eval_sparse_power_series (.fin u)).ν ((r : ℝ≥0) • z)) := by
  obtain ⟨w, hw, -, of_target, -⟩ := (S.rep_satisfies_homogeneous_polynomial_eval z).smul (r : ℝ≥0)
  have lim := S.tendsto_limit_equals_pairing hu.2.1 (z := (r : ℝ≥0) • z) (S.rep_satisfies_homogeneous_polynomial_eval y) hw
  have small : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun i => by positivity) (fun i => div_le_div_of_nonneg_right (of_target i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.lam_tends_to_atTop_witness_weighted_valuation_3)
  have depth : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := hd ▸ boolean_component_weight.tendsto_log_approximation.1
  have err := (S.tendsto_log_product_ratio depth (S.rep_satisfies_homogeneous_polynomial_eval y).tendsto_scaled_seq_to_value (S.rep_satisfies_homogeneous_polynomial_eval z).tendsto_scaled_seq_to_value).add
    (S.tendsto_log_product_ratio hu.depth_tendsto_nonneg (S.rep_satisfies_homogeneous_polynomial_eval y).tendsto_scaled_seq_to_value small)
  simp only [zero_mul, mul_zero, add_zero] at err
  rw [← S.pairing_factorization_fin hu]
  refine ultrafilter_val_eq_of_equiv (lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err))
  filter_upwards [S.germ_J_nonneg, h0, hu.1] with i hi hv' hi₂
  have hu0 : u i ≠ 0 := fun h => by simp [place_type_measure_minkowski_constructions.u, h] at hi₂
  rw [dist_comm, Real.dist_eq, ← sub_div, ← add_div, abs_div, abs_of_nonneg hi, e, Nat.cast_mul, Nat.cast_pow]
  exact div_le_div_of_nonneg_right
    (adelic_structure.adelic_sum_power_approximation (Int.natCast_ne_zero.2 hv') (Int.natCast_ne_zero.2 hu0) r _ _ _) hi
theorem pairing_vanishes_depth_zero (v) (y z : S.X) (hd : (place_type_measure_minkowski_constructions.fin v).depth R = 0) (boolean_component_weight : R.subexponential_growth_ultrafilter_limit_independence (card_le_pow_self v)) : S.pair_interaction_sum v y z = 0 := by
  obtain ⟨f, lim, le⟩ := S.absolute_value_bound_by_convergent_function boolean_component_weight (S.rep_satisfies_homogeneous_polynomial_eval y) (S.rep_satisfies_homogeneous_polynomial_eval z)
  rw [hd, zero_mul] at lim
  exact ultrafilter_val_eq_of_equiv (squeeze_zero_norm' le lim)
theorem pairing_lipschitz_bound_witness_weighted_valuation (v) (y z y' z' : S.X) (boolean_component_weight : R.subexponential_growth_ultrafilter_limit_independence (card_le_pow_self v)) : S.pair_interaction_sum v y z - S.pair_interaction_sum v y' z' ≤
    (place_type_measure_minkowski_constructions.fin v).depth R * (dist y y' * poly_resultant z + poly_resultant y' * dist z z') := by
  obtain ⟨f, lim, le⟩ := S.difference_bound_by_convergent_function boolean_component_weight (S.rep_satisfies_homogeneous_polynomial_eval y) (S.rep_satisfies_homogeneous_polynomial_eval z) (S.rep_satisfies_homogeneous_polynomial_eval y') (S.rep_satisfies_homogeneous_polynomial_eval z')
  exact le_of_tendsto_of_tendsto ((S.tendsto_limit_equals_pairing boolean_component_weight (S.rep_satisfies_homogeneous_polynomial_eval y) (S.rep_satisfies_homogeneous_polynomial_eval z)).sub
    (S.tendsto_limit_equals_pairing boolean_component_weight (S.rep_satisfies_homogeneous_polynomial_eval y') (S.rep_satisfies_homogeneous_polynomial_eval z'))) lim le

private theorem u0_log_exp_bounds {i : ℕ} (h : 1 ≤ R.J i) :
    2 ≤ u₀ R i ∧ R.J i ≤ Real.log (u₀ R i) ∧ (u₀ R i : ℝ) ≤ Real.exp (R.J i + 1) := by
  have low : Real.exp (R.J i) ≤ u₀ R i := Nat.le_ceil _
  have up : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have two := Real.add_one_le_exp (R.J i)
  refine ⟨by exact_mod_cast (by linarith : (2 : ℝ) ≤ u₀ R i),
    (Real.le_log_iff_exp_le (by linarith)).2 low, ?_⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp (1 : ℝ)]

theorem inf_u0_properties : (place_type_measure_minkowski_constructions.inf (u₀ R)).valid_encoding_structure_conditional_midpoint_protocol R ∧ (place_type_measure_minkowski_constructions.inf (u₀ R)).depth R = 1 := by
  have ev := R.ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1
  have depth : (place_type_measure_minkowski_constructions.inf (u₀ R)).depth R = 1 := by
    have up : Tendsto (fun i => 1 + 1 / R.J i) (R.U : Filter ℕ) (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop R.ultrafilter_J_tendsto_atTop (a := 1)).const_add 1
    refine ultrafilter_growth_data.limit_of_eventually_constant (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_)
    · filter_upwards [ev] with i hi using (one_le_div (by linarith)).2 (u0_log_exp_bounds hi).2.1
    · filter_upwards [ev] with i hi
      obtain ⟨two, -, le⟩ := u0_log_exp_bounds hi
      rw [one_add_div (by linarith)]
      exact div_le_div_of_nonneg_right
        ((Real.log_le_iff_le_exp (by exact_mod_cast two_pos.trans_le two)).2 le) (by linarith)
  refine ⟨⟨ev.mono fun i hi => (u0_log_exp_bounds hi).1, ⟨2, ev.mono fun i hi => ?_⟩, fun _ _ => depth ▸ one_pos⟩, depth⟩
  rw [place_type_measure_minkowski_constructions.u, card_le_pow_self, Int.cast_natCast, Nat.abs_cast]
  exact (u0_log_exp_bounds hi).2.2.trans (Real.exp_le_exp.2 (by linarith))

variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.subexponential_growth_ultrafilter_limit_independence (card_le_pow_self c))
include hac hc
omit hc in
private theorem ratio_c_over_a_at_least_one (i : ℕ) : (1 : ℚ) ≤ c i / a i :=
  (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)

private theorem log_ratio_tendsto_nonneg_witness_weighted_valuation : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
    (𝓝 (R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (c i / a i))) ∧ 0 ≤ R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (c i / a i) := by
  have ev : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧
      Real.log (c i / a i) / R.J i ≤ Real.log (c i) / R.J i := by
    filter_upwards [R.ultrafilter_J_tendsto_atTop.eventually_ge_atTop 0] with i hi
    have one : (1 : ℝ) ≤ c i / a i :=
      (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)
    exact ⟨div_nonneg (Real.log_nonneg one) hi, div_le_div_of_nonneg_right (Real.log_le_log (by linarith)
      (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (hac i).1))) hi⟩
  have lim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
      (𝓝 (R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (c i / a i))) := by
    refine ultrafilter_growth_data.bounded_implies_ultrafilter_converges (C := R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (c i)) + 1) ?_
    filter_upwards [ev, hc.tendsto_log_approximation.1.eventually_lt_const (lt_add_one _)] with i hi lt
    rw [abs_of_nonneg hi.1]
    exact hi.2.trans lt.le
  exact ⟨lim, ge_of_tendsto lim (ev.mono fun _ h => h.1)⟩

private theorem tendsto_discrepancy_inf_depth {u : ℕ → ℕ} {ξ : ℝ≥0} (hu : (place_type_measure_minkowski_constructions.inf u).valid_encoding_structure_conditional_midpoint_protocol R)
    (hξ : R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (c i / a i)) = ξ * (place_type_measure_minkowski_constructions.inf u).depth R)
    {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.homogeneous_eval_membership_relation y x.1) (h' : S.homogeneous_eval_membership_relation y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.cross_entropy_sum (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((place_type_measure_minkowski_constructions.inf u).depth R * (S.eval_sparse_power_series _).eval_right_branch x ((S.eval_sparse_power_series (.inf u)).ν (ξ • z)))) := by
  have hd := hu.2.2 u rfl
  have ratio := (log_ratio_tendsto_nonneg_witness_weighted_valuation hac hc).1.div hu.depth_tendsto_nonneg hd.ne'
  rw [hξ, mul_div_cancel_right₀ _ hd.ne'] at ratio
  refine S.replace_J_with_log_u hu (((S.infinite_case_property hu).cross_entropy_sum x z y y' ρ ρ' e (fun i => c i / a i) ξ h h' ?_
    (ratio.congr' ?_)).congr fun i => by rw [mul_comm]; rfl)
  · filter_upwards [hρ] with i ⟨h₁, h₂, h₃, h₄⟩ using ⟨h₁, h₂, h₃, h₄, (ratio_c_over_a_at_least_one hac i).trans (le_abs_self _)⟩
  · filter_upwards [S.lam_and_J_eventually_ge_one] with i ⟨_, left_kernel_of_one_minus_eps⟩
    rw [Pi.div_apply, div_div_div_cancel_right₀ (by linarith), Real.log_abs, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast]
    rfl

theorem tendsto_discrepancy_limit {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.homogeneous_eval_membership_relation y x.1) (h' : S.homogeneous_eval_membership_relation y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.cross_entropy_sum (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.valuation_weight_function_infinite_case a c x z)) := by
  have lim := S.tendsto_discrepancy_inf_depth hac hc (ξ := (R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (c i / a i)).toNNReal) inf_u0_properties.1
    (by rw [inf_u0_properties.2, mul_one, Real.coe_toNNReal _ (log_ratio_tendsto_nonneg_witness_weighted_valuation hac hc).2]) h h' hρ
  rwa [inf_u0_properties.2, one_mul] at lim
theorem pairing_factorization (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (place_type_measure_minkowski_constructions.inf u).valid_encoding_structure_conditional_midpoint_protocol R)
    (hξ : R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (c i / a i)) = ξ * (place_type_measure_minkowski_constructions.inf u).depth R) :
    S.valuation_weight_function_infinite_case a c y z = (place_type_measure_minkowski_constructions.inf u).depth R * (S.eval_sparse_power_series _).eval_right_branch y ((S.eval_sparse_power_series (.inf u)).ν (ξ • z)) := by
  refine tendsto_nhds_unique ((S.f_is_additive inf_u0_properties.1).tendsto_scaled _ y z)
    ((((S.f_is_additive hu).tendsto_scaled ξ y z).const_mul _).congr fun A => ?_)
  obtain ⟨w, hw, -, int⟩ := exists_approximation_bounded (in_ball_2a A y) (Nat.le_ceil _)
  obtain ⟨w', hw', -, pair_snd_has_int_bound⟩ := exists_approximation_bounded (in_ball_2a A z) (Nat.le_ceil _)
  have hρ := Eventually.of_forall (f := (R.U : Filter ℕ)) fun i =>
    And.intro (int i) (And.intro (pair_snd_has_int_bound i) (And.intro (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le
      (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le))
  exact tendsto_nhds_unique (S.tendsto_discrepancy_inf_depth hac hc hu hξ hw hw' hρ) (S.tendsto_discrepancy_limit hac hc hw hw' hρ)
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
