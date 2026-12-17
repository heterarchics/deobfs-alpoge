module

public import Proofs.zmod_lift_equidistribution
public import Proofs.zmod_sieve_equidistribution
public import Proofs.free_lattice_independence
public import Proofs.distributional_discrepancy
public import Proofs.bijective_transfer_bound
public import Proofs.crt_map_bijectivity
public import Proofs.lift_compatibility

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q q Q' q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (Q' α)] [∀ α, NeZero (q' α)]

theorem approximation_error_bound_sieve_equidistribution {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (v : option_int_type) (boolean_component_weight : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (ξ : approximation_data_field_sieve_construction w (∀ α, ZMod (Q α))) (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) {δ S Λ e : ℝ}
    (h : Le zmod_shift_add ξ Y δ) (hξ : valuation_ordering_property ξ S Λ e) (hS : Real.log (∏ α, (Q α : ℝ)) ≤ S)
    (hQ' : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α)
    (hq : ∀ α β, 3 ^ r * (r + 1) * (q' β : ℝ) * sc.T ^ 4 ≤ q α)
    (nonvanishing_log_representation : Real.log (∏ α, (Q' α : ℝ)) + Real.log (∏ α, (Q α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le zmod_shift_add (indicator_map Q' v ρ₀ ξ) (indicator_map q' v ρ₀ Y)
      (δ + e + Λ * sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S + zmod_equidistribution_main.sieve_decay_power sc 5) := by
  classical
  have hbij : ∀ {a b : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (a α)] (d : ∀ α, ZMod (b α)),
      Function.Bijective fun x : (∀ α, ZMod (a α)) => zmod_shift_add x d := by
    intro a b _ d
    refine ⟨fun x y hxy => ?_, fun z => ⟨fun α => z α - ((d α).val : ZMod (a α)), ?_⟩⟩
    · funext α
      have h1 := congrFun hxy α
      simpa [zmod_shift_add] using h1
    · funext α
      simp [zmod_shift_add]
  have h_act_def : ∀ d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)),
      Function.Bijective fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => (zmod_shift_add p.1 d.1, zmod_shift_add p.2 d.2) :=
    fun d => (hbij d.1).prodMap (hbij d.2)
  have analytic_approx : (1 : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
    exact h1.trans eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have hτ1 : sc.T ^ (-3 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
  have hA := measure_discrepancy_and_crt_bounds.transfer_le_bound_via_bijections h hξ (τ := sc.T ^ (-3 : ℝ)) (by positivity) hτ1
    (fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => add_int_to_zmod p.2 (apply_sieve_equidistribution v (lift p.1)))
    (measure_discrepancy_and_crt_bounds.lift_compatibility_single v)
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => add_int_to_zmod p.2 (apply_sieve_equidistribution v (lift p.1)))
    (measure_discrepancy_and_crt_bounds.lift_compatibility_single v) h_act_def
    (fun P R hPR => measure_discrepancy_and_crt_bounds.lift_compatibility_pair v P R hPR)
    (fun P R hPR => measure_discrepancy_and_crt_bounds.distributional_discrepancy_bound eval2_homogeneous_scaling_compatible_embedding_lifting v boolean_component_weight hQ' hq hnm P R hPR)
  have hB := measure_discrepancy_and_crt_bounds.le_of_crt_map_with_v_weighted (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') v ρ₀
  have hAB := le_additivity hA hB
  have hE : Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)))
        (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => (zmod_shift_add p.1 d.1, zmod_shift_add p.2 d.2))
      (mk_lifted_product_field (q' := Q') v ρ₀ ξ) (mk_lifted_product_field (q' := q') v ρ₀ Y)
      (δ + e + Λ * sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S + 0) := by
    refine ⟨hAB.1, fun A X h_mul_le_16 => ?_⟩
    have h2 := hAB.2 A X h_mul_le_16
    simpa only [add, approximation_data_field_sieve_construction.cycle_add, preimage_2, approximation_data_field_sieve_construction.preimage_2, zero_2, mk_lifted_product_field, lifted_mean_field, normed_smul_metric_space.midpoint_zero_left] using h2
  have hP := le_product_projection (hbij (a := Q') (b := q')) (fun _ _ => rfl) hE
  have h_sum_bound_3 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  exact le_monotone_in_delta hP (by linarith)

end spectral_character_approximation.sieve_equidistribution
