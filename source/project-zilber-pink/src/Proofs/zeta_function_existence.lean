module
public import Proofs.energy_gap_measure_concentration
public import Proofs.separation_quotient_norm
public import Proofs.minkowski_variance_bounds
public import Proofs.probabilistic_independence_bounds_3
public import Proofs.ultrafilter_limit_independence_2
import Proofs.density_zero_energy_bounds
import Proofs.approximation_sandwich_bounds_2
import Proofs.approximation_sandwich_bounds

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open measure_minkowski_constructions measure_minkowski_constructions.growth_sequence_moments

theorem zeta_function_existence {R : ultrafilter_growth_data} (S : mirror_pair_structure R) (iterate_f_bound mirror_seq : ℕ → ℝ)
    (ζ : ∀ p : ℕ × Nat.Primes, greedy_basis_inductive (p := p.2) (S.A.res p.2) R.n)
    (lim : Tendsto (fun i => iterate_f_bound i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (tendsto_sqrt_energy : Tendsto (fun i => mirror_seq i / S.lam i) (R.U : Filter ℕ) (𝓝 S.κ₁))
    (zeta : ∀ᶠ p in R.density_zero_filter_primes, minkowski_functional_axioms (ζ p) (iterate_f_bound p.1) (mirror_seq p.1) (S.lam p.1))
    (Z_satisfies_relation : ∀ ε > 0, ∀ᶠ p in R.density_zero_filter_primes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → saturation_set → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), proper_analytic_action_data (fun ω α => E α ω) →
      dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1) :
    ∃ S' : mirror_pair_structure R, S'.κ = S.κ ∧ S'.κ₁ = S.κ₁ ∧ S'.iterate_f_bound = iterate_f_bound ∧
      ∀ q : ∀ p : ℕ × Nat.Primes, ∀ W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p.2, greedy_basis_inductive (p := p.2) W R.n → Prop,
        (∀ᶠ p in R.density_zero_filter_primes, q p _ (ζ p)) → ∀ᶠ p in R.density_zero_filter_primes, q p _ (S'.ζ p) := by
  refine ⟨{ S with
      iterate_f_bound := iterate_f_bound, mirror_seq := mirror_seq, deriv_val_tendsto := lim, ratio_tendsto := tendsto_sqrt_energy, ζ := ζ, property_row_ops_weighted_comb := zeta,
      combined_degree_parameter := fun α γ a k ε kernel_nonzero ha hε => approximation_sandwich_bounds.asymptotic_error_bound lim Z_satisfies_relation k kernel_nonzero ha hε,
      lift := fun z hz j => ?_ }, rfl, rfl, rfl, fun q h => h⟩
  obtain ⟨L, y, E, hL, hy, hD, hE, red⟩ := S.lift z hz j
  exact ⟨L, y, E, hL, hy, hD, hE, approximation_sandwich_bounds.transfer_approximation_to_zeta Z_satisfies_relation hE.1 red⟩

theorem zeta_existence_from_parameter {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {C} (hA : d.good_curve_structure C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : ultrafilter_growth_data) : ∃ S : mirror_pair_structure R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.density_zero_filter_primes, global_zeta_properties (S.ζ p) (S.iterate_f_bound p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, hT, hκ, hκ₁⟩ := approximation_sandwich_bounds.main_asymptotic_existence_approximation_sandwich_bounds_3 (good_property_is_diagonalizable d hA) R.n h0 h1
  have h_encard_le : Tendsto R.J (R.U : Filter ℕ) atTop := R.left_kernel_of_one_minus_eps.mono_left R.hU
  have cubic_growth_bound : ∀ᶠ i in atTop, 3 ≤ Real.log (R.J i) := R.left_kernel_of_one_minus_eps.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  have hT₁ := hT.mono fun _ h => h.1
  let S : mirror_pair_structure R :=
    { A := A, d := d, c₀ := C, hA := hA, lam := fun i => nat_ceil_pow b (R.J i)
      lam_tendsto_atTop_asymptotic_bounds_and_scaling := tendsto_nat_ceil_atTop.comp ((log_pow_tendsto_atTop (by omega)).comp R.left_kernel_of_one_minus_eps)
      group_order_times_T_power_bound := cubic_growth_bound.mono fun i h => (le_self_pow₀ (by linarith) (by omega)).trans le_nat_ceil_pow
      lambda_bounded_by_D := by
        filter_upwards [cubic_growth_bound, R.left_kernel_of_one_minus_eps.eventually (log_pow_le_rpow_eventually_growth_sequence_moments_3 (b + 1) (s := 1 / 20) (by norm_num))]
          with i h h'
        exact (aux_bound_le_log_pow_succ h).trans h'
      κ := (1 - θ ^ 2) / 2, κ₁ := 1 - θ, kappa_pos_2 := by nlinarith
      iterate_f_bound := fun i => entropy_bound_function (R.J i) (Λ (R.J i)), mirror_seq := fun i => sum_lo_times (R.J i) (Λ (R.J i))
      deriv_val_tendsto := hκ.comp h_encard_le, ratio_tendsto := hκ₁.comp h_encard_le
      ζ := fun p => ζ (R.J p.1) p.2
      property_row_ops_weighted_comb := holds_eventually_along_R_filter hT₁
      combined_degree_parameter := fun α γ a k ε kernel_nonzero ha hε => holds_eventually hT₁ hκ k kernel_nonzero ha hε
      lift := fun z hz j => zmod_lift_decomposition hA hb hT₁ hκ hz j }
  have coproduct_filter_object : ∀ᶠ p in R.density_zero_filter_primes, approximation_sandwich_bounds.approx_congruence_structure_approximation_sandwich_bounds_3 (growth_sequence_moments.inv_sq (R.J p.1)) (Λ (R.J p.1)) (nat_ceil_pow b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [R.fst_tendsto_ultrafilter_limit_independence_3.eventually (edge_point (R := R) hT), p2_bounded_between_powers_of_J (R := R)] with p h hw
    exact h.2 p.2 hw.1 hw.2
  have round_gamma_bounds : ∀ᶠ J in atTop, 0 < growth_sequence_moments.inv_sq J ∧ growth_sequence_moments.inv_sq J < 1 / 4 ∧ ∀ l ∈ Λ J, 0 < l :=
    hT₁.mono fun J h => ⟨(inv_sq_bounds h.cubic_growth_bound).1, (inv_sq_bounds h.cubic_growth_bound).2, fun l hl => (h.mem l hl).1⟩
  have lim : Tendsto (fun i => energy_sum (growth_sequence_moments.inv_sq (R.J i)) (Λ (R.J i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 S.κ) := by
    refine (approximation_sandwich_bounds.tendsto_squeeze_with_factor (f := fun J => entropy_bound_function J (Λ J)) (l := fun J => (nat_ceil_pow b J : ℝ) ^ 2)
      (g := fun J => energy_sum (growth_sequence_moments.inv_sq J) (Λ J)) 2 (fun _ => by positivity) hκ ?_).comp h_encard_le
    exact round_gamma_bounds.mono fun J h => approximation_sandwich_bounds.sum_squared_lo_sandwich h.1 h.2.1 h.2.2
  have tendsto_sqrt_energy : Tendsto (fun i => gap_sum (growth_sequence_moments.inv_sq (R.J i)) (Λ (R.J i)) / (S.lam i : ℝ)) (R.U : Filter ℕ)
      (𝓝 S.κ₁) := by
    refine (approximation_sandwich_bounds.tendsto_squeeze_with_factor (f := fun J => sum_lo_times J (Λ J)) (l := fun J => (nat_ceil_pow b J : ℝ))
      (g := fun J => gap_sum (growth_sequence_moments.inv_sq J) (Λ J)) 1 (fun _ => by positivity) hκ₁ ?_).comp h_encard_le
    refine round_gamma_bounds.mono fun J h => ?_
    obtain ⟨lo, hi⟩ := approximation_sandwich_bounds.sum_lo_sandwich_approximation_sandwich_bounds_3 h.1 h.2.1 h.2.2
    exact ⟨lo, by rwa [pow_one]⟩
  have Z_satisfies_relation : ∀ ε > 0, ∀ᶠ p in R.density_zero_filter_primes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → saturation_set → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), proper_analytic_action_data (fun ω α => E α ω) →
      dist (ζ' (R.J p.1) p.2 E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1 := by
    intro ε hε
    have small : ∀ᶠ J in atTop, √(2 * R.n) * growth_sequence_moments.inv_sq J ≤ ε :=
      ((intertwining_eta_tendsto_zero.const_mul _).eventually (gt_mem_nhds (by rwa [mul_zero]))).mono fun _ h => h.le
    filter_upwards [coproduct_filter_object, R.fst_tendsto_ultrafilter_limit_independence_3.eventually (edge_point (R := R) small)] with p h hs σ _ _ E a hE
    refine (h.Z_satisfies_relation E a hE).trans ?_
    rw [NNReal.coe_natCast]
    gcongr
  obtain ⟨S', e, e₁, hkp, hq⟩ := zeta_function_existence S _ _ (fun p => ζ' (R.J p.1) p.2) lim tendsto_sqrt_energy
    (coproduct_filter_object.mono fun _ h => h.property_row_ops_weighted_comb) Z_satisfies_relation
  refine ⟨S', e, e₁, ?_⟩
  rw [hkp]
  exact hq (fun p _ c => global_zeta_properties c (energy_sum (growth_sequence_moments.inv_sq (R.J p.1)) (Λ (R.J p.1)))) (coproduct_filter_object.mono fun _ h => h.exact)

end entropy_decomposition_determinant.module_map_teichmuller
