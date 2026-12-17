module
public import Proofs.asymptotic_low_rank_witness
import Proofs.vandermonde_determinant_bound
import Proofs.asymptotic_big_o_bounds

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.shear_update_and_product_bounds
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {k : ℕ} {x z : S.X} {u h w : S.bounded_lattice_approximation} {δ μ : ℕ × Nat.Primes → ℝ} {drop_prefix_x m : ℝ}

private theorem asymptotic_bound_with_epsilon_shear_update_and_product_bounds_3 (hk : 0 < k) (hx : S.approximable_by_witness x u) (hz : S.approximable_by_witness z w)
    (Z_satisfies_relation : ∀ᶠ p in R.density_zero_filter_primes, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.density_zero_filter_primes (𝓝 (k * drop_prefix_x)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.density_zero_filter_primes (𝓝 m))
    (norm : ∀ᶠ p in R.density_zero_filter_primes, normed_smul_metric_space.p_adic_norm_formula (h p) ≤ k * normed_smul_metric_space.p_adic_norm_formula (w p)) {ε : ℝ}
    (c2 : ∀ᶠ p in R.density_zero_filter_primes, k * normed_smul_metric_space.p_adic_norm_formula (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ normed_smul_metric_space.fin_sum_inclusion (h p) (w p)) :
    k * p_adic_norm_formula z ^ 2 - (m + ε) - k * drop_prefix_x * p_adic_norm_formula z ≤ fin_sum_inclusion x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ drop_prefix_x + √(2 * (m + ε) / k) := by
  have pos : ∀ᶠ p in R.density_zero_filter_primes, (0 : ℝ) < S.lam p.1 :=
    ((asymptotic_bounds_and_scaling.lam_tendsto_atTop_asymptotic_bounds_and_scaling S).comp R.fst_tendsto_ultrafilter_limit_independence_3).eventually_gt_atTop 0
  have perturbation_weight := hz.tendsto_norm_smul_seq
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  constructor
  ·
    have low := ((((perturbation_weight.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub (perturbation_weight.mul hδ))
    have key : ∀ᶠ p in R.density_zero_filter_primes, (k : ℝ) * (normed_smul_metric_space.p_adic_norm_formula (w p) / S.lam p.1) ^ 2 - (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) -
        normed_smul_metric_space.p_adic_norm_formula (w p) / S.lam p.1 * (δ p / S.lam p.1) ≤ normed_smul_metric_space.fin_sum_inclusion (u p) (w p) / (S.lam p.1 : ℝ) ^ 2 := by
      filter_upwards [pos, Z_satisfies_relation, c2] with p hp hn hc
      have minimizer_stability := normed_smul_metric_space.inner_lipschitz_in_second_arg (w p) (h p) (u p)
      rw [normed_smul_metric_space.hermitian_trace_form_symmetric (w p), normed_smul_metric_space.hermitian_trace_form_symmetric (w p), dist_comm] at minimizer_stability
      have pair_component := mul_le_mul_of_nonneg_left hn (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (w p))
      have e : (k : ℝ) * (normed_smul_metric_space.p_adic_norm_formula (w p) / S.lam p.1) ^ 2 - (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) -
          normed_smul_metric_space.p_adic_norm_formula (w p) / S.lam p.1 * (δ p / S.lam p.1) =
          (k * normed_smul_metric_space.p_adic_norm_formula (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 - normed_smul_metric_space.p_adic_norm_formula (w p) * δ p) / (S.lam p.1 : ℝ) ^ 2 := by
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have := le_of_tendsto_of_tendsto low (hx.binary_op_continuous hz) key
    linarith
  ·
    have inv : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (k : ℝ)⁻¹ := by push_cast; rfl
    have high := (hδ.const_mul (k : ℝ)⁻¹).add (((hμ.add_const ε).const_mul 2).div_const (k : ℝ)).sqrt
    rw [← mul_assoc, inv_mul_cancel₀ hk'.ne', one_mul] at high
    refine le_of_tendsto_of_tendsto ((hx.smul _).lift_distance_convergence hz) high ?_
    filter_upwards [pos, Z_satisfies_relation, c2, norm] with p hp hn hc hh
    have d1 : dist ((k : ℝ≥0)⁻¹ • u p) ((k : ℝ≥0)⁻¹ • h p) ≤ (k : ℝ)⁻¹ * δ p := by
      rw [normed_smul_metric_space.dist_smul_nnreal, inv]
      exact mul_le_mul_of_nonneg_left hn (inv_nonneg.2 hk'.le)
    have sq : dist ((k : ℝ≥0)⁻¹ • h p) (w p) ^ 2 ≤ 2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k := by
      rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.inner_smul_left_nnreal, inv, le_div_iff₀ hk']
      have h0 := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (h p)
      have hsq : normed_smul_metric_space.p_adic_norm_formula (h p) ^ 2 ≤ (k * normed_smul_metric_space.p_adic_norm_formula (w p)) ^ 2 := pow_le_pow_left₀ h0 hh 2
      have e : ((k : ℝ)⁻¹ * normed_smul_metric_space.p_adic_norm_formula (h p)) ^ 2 * k = normed_smul_metric_space.p_adic_norm_formula (h p) ^ 2 / k := by field_simp
      have e' : (k : ℝ)⁻¹ * normed_smul_metric_space.fin_sum_inclusion (h p) (w p) * k = normed_smul_metric_space.fin_sum_inclusion (h p) (w p) := by field_simp
      have : normed_smul_metric_space.p_adic_norm_formula (h p) ^ 2 / k ≤ k * normed_smul_metric_space.p_adic_norm_formula (w p) ^ 2 := by
        rw [div_le_iff₀ hk']
        nlinarith
      nlinarith
    have d2 := (le_abs_self _).trans (Real.abs_le_sqrt sq)
    have three_way_shifted_sum := (dist_triangle _ ((k : ℝ≥0)⁻¹ • h p) (w p)).trans (add_le_add d1 d2)
    have e : √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) / S.lam p.1 =
        √(2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k) := by
      rw [← Real.sqrt_sq hp.le, ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hp.le]
      congr 1
      field_simp
    rw [← e, mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right three_way_shifted_sum hp.le

theorem divisibility_lift_existence (hk : 0 < k) (hx : S.approximable_by_witness x u) (hz : S.approximable_by_witness z w) (Z_satisfies_relation : ∀ᶠ p in R.density_zero_filter_primes, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.density_zero_filter_primes (𝓝 (k * drop_prefix_x)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.density_zero_filter_primes (𝓝 m))
    (norm : ∀ᶠ p in R.density_zero_filter_primes, normed_smul_metric_space.p_adic_norm_formula (h p) ≤ k * normed_smul_metric_space.p_adic_norm_formula (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.density_zero_filter_primes,
      k * normed_smul_metric_space.p_adic_norm_formula (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ normed_smul_metric_space.fin_sum_inclusion (h p) (w p)) :
    k * p_adic_norm_formula z ^ 2 - m - k * drop_prefix_x * p_adic_norm_formula z ≤ fin_sum_inclusion x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ drop_prefix_x + √(2 * m / k) := by
  refine ⟨le_of_forall_pos_le_add fun ε hε => ?_, ?_⟩
  · have := (asymptotic_bound_with_epsilon_shear_update_and_product_bounds_3 hk hx hz Z_satisfies_relation hδ hμ norm (c2 ε hε)).1
    linarith
  · have lim : Tendsto (fun ε : ℝ => drop_prefix_x + √(2 * (m + ε) / k)) (𝓝[>] 0) (𝓝 (drop_prefix_x + √(2 * m / k))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have c : Continuous fun ε : ℝ => drop_prefix_x + √(2 * (m + ε) / k) := by fun_prop
      simpa using c.tendsto 0
    exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε =>
      (asymptotic_bound_with_epsilon_shear_update_and_product_bounds_3 hk hx hz Z_satisfies_relation hδ hμ norm (c2 ε hε)).2)

theorem ultraproduct_tendsto (S : mirror_pair_structure R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => lift_sum_formula R.n (S.iterate_f_bound p.1) a / (S.lam p.1 : ℝ) ^ 2) R.density_zero_filter_primes (𝓝 (lift_sum_formula R.n S.κ a)) := by
  have lim := S.deriv_val_tendsto.comp R.fst_tendsto_ultrafilter_limit_independence_3
  refine (tendsto_finsetSum _ fun j _ => lim.const_mul ((a j : ℝ) * ((j : ℕ) + 1))).congr fun p => ?_
  simp only [lift_sum_formula, Finset.sum_div, Function.comp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end entropy_decomposition_determinant.measure_minkowski_constructions.shear_update_and_product_bounds
