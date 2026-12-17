module
public import Proofs.shifted_submodule_measure
public import Proofs.separation_quotient_norm
public import Proofs.quadratic_form_correction
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.perturbation_independence
import Proofs.neron_eventual_bounds
import Proofs.approximation_sandwich_bounds
import Proofs.sandwich_approximation_bounds

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open measure_minkowski_constructions measure_minkowski_constructions.growth_sequence_moments

theorem exists_modified_structure_preserving_limits {R : ultrafilter_growth_data} (S : mirror_pair_structure R) (derivation_value_valuation_bound mirror_seq : ℕ → ℝ)
    (ζ : ∀ p : ℕ × Nat.Primes, greedy_basis_inductive (p := p.2) (S.A.res p.2) R.n)
    (lim : Tendsto (fun i => derivation_value_valuation_bound i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (tendsto_sqrt_energy : Tendsto (fun i => mirror_seq i / S.lam i) (R.U : Filter ℕ) (𝓝 S.κ₁))
    (zeta : ∀ᶠ p in R.density_zero_filter_primes, minkowski_functional_axioms (ζ p) (derivation_value_valuation_bound p.1) (mirror_seq p.1) (S.lam p.1))
    (of_target : ∀ ε > 0, ∀ᶠ p in R.density_zero_filter_primes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → product_finite_type → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), uniform_random_variable (fun ω α => E α ω) →
      dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1) :
    ∃ S' : mirror_pair_structure R, S'.κ = S.κ ∧ S'.κ₁ = S.κ₁ ∧ S'.derivation_value_valuation_bound = derivation_value_valuation_bound ∧
      ∀ q : ∀ p : ℕ × Nat.Primes, ∀ W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p.2, greedy_basis_inductive (p := p.2) W R.n → Prop,
        (∀ᶠ p in R.density_zero_filter_primes, q p _ (ζ p)) → ∀ᶠ p in R.density_zero_filter_primes, q p _ (S'.ζ p) :=
  ⟨{ S with
      derivation_value_valuation_bound := derivation_value_valuation_bound
      mirror_seq := mirror_seq
      deriv_val_tendsto := lim
      ratio_tendsto := tendsto_sqrt_energy
      ζ := ζ
      weighted_sum_is_homomorphism := zeta
      main_theorem_diophantine_counting_height_bounds_2 := fun _ _ _ k _ kernel_nonzero_3 ha hε => approximation_sandwich_bounds.relation_holds_asymptotically lim of_target k kernel_nonzero_3 ha hε
      lift := fun z hz j => by
        obtain ⟨L, y, E, size, adm, height, hat, red⟩ := S.lift z hz j
        exact ⟨L, y, E, size, adm, height, hat, approximation_sandwich_bounds.error_transfer_via_approximation of_target hat.1 red⟩ },
    rfl, rfl, rfl, fun _ h => h⟩

theorem exists_structure_with_given_kappa {A : adelic_structure} (d : entropy_structure A) {C} (hA : d.good_curve_structure C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : ultrafilter_growth_data) : ∃ S : mirror_pair_structure R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.density_zero_filter_primes, global_zeta_properties (S.ζ p) (S.derivation_value_valuation_bound p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, both, hκ, hκ₁⟩ := approximation_sandwich_bounds.main_asymptotic_existence_approximation_sandwich_bounds_2 (good_covering_is_property d hA) R.n h0 h1
  have hT := both.mono fun _ h => h.1
  have cubic_growth_dominance := R.left_kernel_of_one_minus_eps.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  let S : mirror_pair_structure R := {
    A := A
    d := d
    c₀ := C
    hA := hA
    lam := fun i => log_pow_ceil b (R.J i)
    lam_tendsto_at_top_asymptotic_bounds_and_scaling := tendsto_nat_ceil_atTop.comp ((log_pow_tendsto_atTop (by omega)).comp R.left_kernel_of_one_minus_eps)
    group_order_times_T_power_bound := cubic_growth_dominance.mono fun i ht => (le_self_pow₀ (by linarith) (by omega)).trans log_pow_le_log_pow_ceil
    lam_bound_exp := by
      filter_upwards [cubic_growth_dominance, R.left_kernel_of_one_minus_eps.eventually (log_pow_le_rpow_eventually_growth_sequence_moments_2 (b + 1) (by norm_num : (0 : ℝ) < 1 / 20))]
        with i ht le using (log_power_upper_bound ht).trans le
    κ := (1 - θ ^ 2) / 2
    κ₁ := 1 - θ
    kappa_pos_2 := by nlinarith
    derivation_value_valuation_bound := fun i => node_ceil_bound (R.J i) (Λ (R.J i))
    mirror_seq := fun i => sum_lo_times_log_ratio_endpoints (R.J i) (Λ (R.J i))
    deriv_val_tendsto := hκ.comp R.ultrafilter_J_tendsto_atTop
    ratio_tendsto := hκ₁.comp R.ultrafilter_J_tendsto_atTop
    ζ := fun p => ζ (R.J p.1) p.2
    weighted_sum_is_homomorphism := eventually_holds_growth_sequence_moments hT
    main_theorem_diophantine_counting_height_bounds_2 := fun _ _ _ k _ kernel_nonzero_3 ha hε => eventually_bounded_coefficient hT hκ k kernel_nonzero_3 ha hε
    lift := fun _ hz j => gen_sub_iterate hA hb hT hκ hz j }
  have lim := approximation_sandwich_bounds.squeeze_tendsto_ratio (g := fun J => energy_sum (inverse_log_squared J) (Λ J)) 2 (fun _ => sq_nonneg _) hκ
    (hT.mono fun _ h => approximation_sandwich_bounds.sum_lo_squared_sandwich (sieve_in_unit_interval h.cubic_growth_dominance).1 (sieve_in_unit_interval h.cubic_growth_dominance).2 fun l hl => (h.mem l hl).1)
  have tendsto_sqrt_energy := approximation_sandwich_bounds.squeeze_tendsto_ratio (g := fun J => gap_sum (inverse_log_squared J) (Λ J)) 1 (fun _ => Nat.cast_nonneg _) hκ₁
    (hT.mono fun _ h => by
      simpa only [pow_one] using
        approximation_sandwich_bounds.sum_lo_sandwich_approximation_sandwich_bounds_2 (sieve_in_unit_interval h.cubic_growth_dominance).1 (sieve_in_unit_interval h.cubic_growth_dominance).2 fun l hl => (h.mem l hl).1)
  have coproduct_filter_object : ∀ᶠ p in R.density_zero_filter_primes, approximation_sandwich_bounds.approx_congruence_structure_approximation_sandwich_bounds_2 (inverse_log_squared (R.J p.1)) (Λ (R.J p.1)) (log_pow_ceil b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [J_power_sandwich, R.fst_tendsto_ultrafilter_nat.eventually (edge_point both)] with p shift_join h using h.2 p.2 shift_join.1 shift_join.2
  have small := (valuation_ring_derivation_tendsto_zero.const_mul √(2 * R.n)).comp (R.ultrafilter_J_tendsto_atTop.comp R.fst_tendsto_ultrafilter_nat)
  rw [mul_zero] at small
  obtain ⟨S', e, e₁, derivation_value_valuation_bound, keep⟩ := exists_modified_structure_preserving_limits S (fun i => energy_sum (inverse_log_squared (R.J i)) (Λ (R.J i)))
    (fun i => gap_sum (inverse_log_squared (R.J i)) (Λ (R.J i))) (fun p => ζ' (R.J p.1) p.2) (lim.comp R.ultrafilter_J_tendsto_atTop)
    (tendsto_sqrt_energy.comp R.ultrafilter_J_tendsto_atTop) (coproduct_filter_object.mono fun _ h => h.weighted_sum_is_homomorphism) fun ε hε => by
      filter_upwards [coproduct_filter_object, small.eventually_le_const hε] with p h le σ _ _ E a hE
      exact (h.of_target E a hE).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right le (by positivity)) (Nat.cast_nonneg _))
  refine ⟨S', e, e₁, ?_⟩
  rw [derivation_value_valuation_bound]
  exact keep (fun p _ ξ => global_zeta_properties ξ (energy_sum (inverse_log_squared (R.J p.1)) (Λ (R.J p.1)))) (coproduct_filter_object.mono fun _ h => h.exact)

end entropy_decomposition_determinant.module_map_teichmuller
