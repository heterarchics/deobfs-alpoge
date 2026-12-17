module

public import Proofs.canonical_energy_state
public import Proofs.seminorm_perturbation_bounds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.convolution_scaling_limits

variable {F : Flat} {I : Finset Nat_index_type} {x : path_x Nat_index_type} {j : ℕ}

theorem nonempty_eventually (I : Finset Nat_index_type) : ∀ᶠ j in (ultrafilter_on_naturals : Filter ℕ), Nonempty (evaluation_continuity_factorization I j) :=
  ((eventually_ge_atTop #I).mono fun _ => evaluation_continuity_factorization.nonempty_when_card_le_j).filter_mono Nat.hyperfilter_le_atTop

theorem exists_nonzero_component_convolution_scaling_limits [Nonempty (evaluation_continuity_factorization I j)] (x : path_x Nat_index_type) : ∃ ω, (canonical_energy_state I j x).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty (evaluation_continuity_factorization I j)›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (canonical_energy_state I j x).T ω (Option.rec ω fun e => ω.approximation_step_frobenius_approximation_convergence (x e)) = 0 := congrFun h _
  simp [canonical_energy_state, extended_state_with_energy_construction] at h1

theorem tendsto_to_zero_convolution_scaling_limits (I : Finset Nat_index_type) (x : path_x Nat_index_type) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun j => ((canonical_energy_state I j x).loc_scale a).max_distance) atTop (𝓝 0) := by
  simpa only [weighted_family.scalar_mul_norm _ ha, mul_zero] using (opaque_theorem_18 I x).const_mul a

theorem exponential_limit (hF : F.diophantine_approximation_main_4) (hx : x.exact_normal_structure) (boolean_component_weight : asymptotic_moment_conditions F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    Tendsto (fun j => (computable_pair_computable_function_closure_5_2 s (weighted_family.delta_family _) ((canonical_energy_state I j x).loc_scale (s * a))).ex F s) ultrafilter_on_naturals
      (𝓝 (Real.exp (a ^ 2 * indexed_norm I x ^ 2 / 2))) := by
  refine (boolean_component_weight.one a ha).congr fun j => ?_
  have h := flat_instance_indexed_norm_entropy_fiber.scaling_entropy_invariance F (G := 1) hF (computable_pair_computable_function_closure_5_2 1 (weighted_family.delta_family _) ((canonical_energy_state I j x).loc_scale a)) hs
  rw [← convolution_shift_commutes, shift_zero_is_identity_convolution_scaling_limits, scale_scale_mul, mul_one] at h
  rw [h]
  exact le_antisymm (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 F (entailment_congruence_indexed_norm_entropy_fiber_2 (weighted_family.structure_dominance_transitive_closure.Le_refl _) (opaque_theorem_16 hx ha).1) one_pos)
    (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 F (entailment_congruence_indexed_norm_entropy_fiber_2 (weighted_family.structure_dominance_transitive_closure.Le_refl _) (opaque_theorem_16 hx ha).2) one_pos)

theorem scaled_limit (hF : F.diophantine_approximation_main_4) (hx : x.exact_normal_structure) (boolean_component_weight : asymptotic_moment_conditions F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    Tendsto (fun j => (computable_pair_computable_function_closure_5_2 s (weighted_family.delta_family _) ((canonical_energy_state I j x).loc_scale (s * a))).flat_energy F) ultrafilter_on_naturals
      (𝓝 (s * (a ^ 2 * indexed_norm I x ^ 2 / 2))) := by
  have h := ((exponential_limit hF hx boolean_component_weight hs ha).log (Real.exp_pos _).ne').const_mul s
  rw [Real.log_exp] at h
  refine h.congr' ((nonempty_eventually I).mono fun j hj => ?_)
  beta_reduce
  rw [ex_equals_exp_ratio F (convolution_preserves_nonzero_T s (by exact exists_nonzero_component_convolution_scaling_limits x)), Real.log_exp, mul_div_cancel₀ _ hs.ne']

theorem general_limit (hF : F.diophantine_approximation_main_4) (hx : x.exact_normal_structure) (boolean_component_weight : asymptotic_moment_conditions F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (β : ℝ) : Tendsto (fun j => (bool_perturbation_config s ((canonical_energy_state I j x).loc_scale (s * a)) (s * β)).ex F s) ultrafilter_on_naturals
      (𝓝 (softplus_gaussian_expectation (a * indexed_norm I x) β 0)) := by
  refine (boolean_component_weight.two a ha β).congr fun j => ?_
  have h := ex_scaling_invariance F hF hs 1 1 (fun _ : Unit => weighted_family.delta_family _)
    (fun o : Bool => if o then ((canonical_energy_state I j x).loc_scale a).up β else weighted_family.delta_family _) fun _ _ => 1
  simp only [apply_ite (weighted_family.loc_scale · s), shift_zero_is_identity_convolution_scaling_limits, scale_up_commute, scale_scale_mul, mul_one] at h
  rw [bool_perturbation_config, h]
  refine le_antisymm (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 F (entailment_congruence_indexed_norm_entropy_fiber_3 (fun _ => weighted_family.structure_dominance_transitive_closure.Le_refl _) (fun o => ?_) _) one_pos)
    (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 F (entailment_congruence_indexed_norm_entropy_fiber_3 (fun _ => weighted_family.structure_dominance_transitive_closure.Le_refl _) (fun o => ?_) _) one_pos)
  · cases o
    · exact weighted_family.structure_dominance_transitive_closure.Le_refl _
    · exact (opaque_theorem_16 hx ha).1.up le_rfl
  · cases o
    · exact weighted_family.structure_dominance_transitive_closure.Le_refl _
    · exact (opaque_theorem_16 hx ha).2.up le_rfl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.convolution_scaling_limits
