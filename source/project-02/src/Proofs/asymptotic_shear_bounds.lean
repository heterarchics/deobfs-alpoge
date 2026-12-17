module

public import Proofs.asymptotic_closeness_valuation
import Proofs.shear_matrix_discriminant
import Proofs.ultrafilter_asymptotic_scaling

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.shear_update_and_product_bounds
variable {R : ultrafilter_growth_data} {S : ramification_data_hahn_series_order_ramification R} {k : ℕ} {x z : S.X} {u h w : S.bounded_lattice_approximation} {δ μ : ℕ × Nat.Primes → ℝ} {drop_prefix_x m : ℝ}

private theorem asymptotic_bound_with_epsilon_shear_update_and_product_bounds_2 (hk : 0 < k) (hx : S.valuation_compatibility_lattice_reduction_main x u) (hz : S.valuation_compatibility_lattice_reduction_main z w)
    (of_target : ∀ᶠ p in R.density_zero_filter_primes, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.density_zero_filter_primes (𝓝 (k * drop_prefix_x)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.density_zero_filter_primes (𝓝 m))
    (norm : ∀ᶠ p in R.density_zero_filter_primes, normed_smul_metric_space.norm_from_origin (h p) ≤ k * normed_smul_metric_space.norm_from_origin (w p)) {ε : ℝ}
    (c2 : ∀ᶠ p in R.density_zero_filter_primes, k * normed_smul_metric_space.norm_from_origin (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ normed_smul_metric_space.inner_product_form (h p) (w p)) :
    k * norm_from_origin z ^ 2 - (m + ε) - k * drop_prefix_x * norm_from_origin z ≤ inner_product_form x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ drop_prefix_x + √(2 * (m + ε) / k) := by
  have reindex_valuation : ∀ᶠ p in R.density_zero_filter_primes, (0 : ℝ) < S.lam p.1 ∧
      k * normed_smul_metric_space.norm_from_origin (w p) ^ 2 - (μ p + ε * (S.lam p.1 : ℝ) ^ 2) - δ p * normed_smul_metric_space.norm_from_origin (w p) ≤ normed_smul_metric_space.inner_product_form (u p) (w p) ∧
      dist ((k : ℝ≥0)⁻¹ • u p) (w p) ≤ δ p / k + √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) := by
    filter_upwards [of_target, norm, c2, R.fst_tendsto_ultrafilter_nat.eventually (asymptotic_bounds_and_scaling.lam_ge_one_parameter_bounds_inequalities S)] with p of_target norm c2 one
    exact ⟨by linarith, metric_energy_inequality hk norm rfl (by rwa [← sub_sub]) of_target⟩
  constructor
  · refine le_of_tendsto_of_tendsto ((((hz.tendsto_evaluation_at_limit.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub
      (hδ.mul hz.tendsto_evaluation_at_limit)) (hx.inner_product_tendsto hz) (reindex_valuation.mono fun p ⟨pos, prod, _⟩ => ?_)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right prod (sq_nonneg _))
    field_simp
  · have bound := (hδ.div_const k).add (((hμ.add_const ε).const_mul 2).div_const k).sqrt
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hk.ne')] at bound
    refine le_of_tendsto_of_tendsto ((hx.smul _).distance_tendsto hz) bound (reindex_valuation.mono fun p ⟨pos, _, distance_p1X_2L⟩ => ?_)
    refine (div_le_div_of_nonneg_right distance_p1X_2L pos.le).trans (le_of_eq ?_)
    have root : 2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k =
        2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k / (S.lam p.1 : ℝ) ^ 2 := by field_simp
    simp only [root]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq pos.le, add_div, div_right_comm]

theorem limit_bound_quadratic (hk : 0 < k) (hx : S.valuation_compatibility_lattice_reduction_main x u) (hz : S.valuation_compatibility_lattice_reduction_main z w) (of_target : ∀ᶠ p in R.density_zero_filter_primes, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.density_zero_filter_primes (𝓝 (k * drop_prefix_x)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.density_zero_filter_primes (𝓝 m))
    (norm : ∀ᶠ p in R.density_zero_filter_primes, normed_smul_metric_space.norm_from_origin (h p) ≤ k * normed_smul_metric_space.norm_from_origin (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.density_zero_filter_primes,
      k * normed_smul_metric_space.norm_from_origin (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ normed_smul_metric_space.inner_product_form (h p) (w p)) :
    k * norm_from_origin z ^ 2 - m - k * drop_prefix_x * norm_from_origin z ≤ inner_product_form x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ drop_prefix_x + √(2 * m / k) := by
  have all := fun ε hε => asymptotic_bound_with_epsilon_shear_update_and_product_bounds_2 hk hx hz of_target hδ hμ norm (c2 ε hε)
  refine ⟨le_of_forall_pos_le_add fun ε hε => by linarith [(all ε hε).1], ?_⟩
  have cont : Tendsto (fun ε : ℝ => drop_prefix_x + √(2 * (m + ε) / k)) (𝓝 0) (𝓝 (drop_prefix_x + √(2 * m / k))) :=
    (by fun_prop : Continuous fun ε : ℝ => drop_prefix_x + √(2 * (m + ε) / k)).tendsto' 0 _ (by rw [add_zero])
  exact ge_of_tendsto (cont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun ε hε => (all ε hε).2)

theorem rank_tendsto_limit (S : ramification_data_hahn_series_order_ramification R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => top_val R.n (S.derivation_value_valuation_bound p.1) a / (S.lam p.1 : ℝ) ^ 2) R.density_zero_filter_primes (𝓝 (top_val R.n S.κ a)) := by
  simp only [top_val, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun j _ => (S.deriv_val_tendsto.comp R.fst_tendsto_ultrafilter_nat).const_mul _

end entropy_decomposition_determinant.measure_minkowski_constructions.shear_update_and_product_bounds
