module

public import Proofs.canonical_energy_state
public import Proofs.rank_subadditivity_config

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.convolution_scaling_limits

variable {F : Flat} {I : Finset Nat_index_type} {x : path_x Nat_index_type} {j : ℕ}

theorem eventually_nonempty_fiber (I : Finset Nat_index_type) : ∀ᶠ j in (big_theorem : Filter ℕ), Nonempty (evaluation_continuity_factorization I j) :=
  Nat.hyperfilter_le_atTop ((eventually_ge_atTop _).mono fun _ => evaluation_continuity_factorization.omega_S_nonempty)

theorem nonzero_component_of_canonical_energy_state_exists [Nonempty (evaluation_continuity_factorization I j)] (x : path_x Nat_index_type) : ∃ ω, (canonical_energy_state I j x).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty (evaluation_continuity_factorization I j)›
  exact ⟨ω, fun h => by
    simpa [canonical_energy_state, extended_state_with_energy_construction] using congrFun h fun t => Option.rec ω (fun e => evaluation_continuity_factorization.scaled_ker_projection (x e) ω) t⟩

theorem scaling_quantity_tends_to_zero (I : Finset Nat_index_type) (x : path_x Nat_index_type) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun j => ((canonical_energy_state I j x).scaling a).max_distance) atTop (𝓝 0) := by
  simp_rw [weighted_family.scalar_mul_weight _ ha]
  simpa using (tendsto_norm_to_zero I x).const_mul a

theorem exponential_limit_formula (hF : F.diophantine_approximation_main_3) (hx : x.exact_normal_structure) (boolean_component_weight : flat_moment_conditions F I x) {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) :
    Tendsto (fun j => (pair_height_add s (weighted_family.pair_bounded _) ((canonical_energy_state I j x).scaling (s * a))).ex F s) big_theorem
      (𝓝 (Real.exp (a ^ 2 * indexed_norm I x ^ 2 / 2))) := by
  refine (boolean_component_weight.one a ha).congr fun j => ?_
  have h := flat_instance_indexed_norm_entropy_fiber.ex_scale_invariant F (G := 1) hF (pair_height_add 1 (weighted_family.pair_bounded _) ((canonical_energy_state I j x).scaling a)) hs
  rw [← flow_time_rescaling, shift_zero_is_identity_convolution_scaling_limits, scale_mul, mul_one] at h; rw [h]
  exact le_antisymm (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 F (bilinear_form_congr (.identity_2 _) (opaque_theorem_14 hx ha).1) one_pos)
    (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 F (bilinear_form_congr (.identity_2 _) (opaque_theorem_14 hx ha).2) one_pos)

theorem log_exponential_limit (hF : F.diophantine_approximation_main_3) (hx : x.exact_normal_structure) (boolean_component_weight : flat_moment_conditions F I x) {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) :
    Tendsto (fun j => (pair_height_add s (weighted_family.pair_bounded _) ((canonical_energy_state I j x).scaling (s * a))).int_to_real_add_hom F) big_theorem
      (𝓝 (s * (a ^ 2 * indexed_norm I x ^ 2 / 2))) := by
  have h := exponential_limit_formula hF hx boolean_component_weight hs ha
  rw [← Real.log_exp (a ^ 2 * indexed_norm I x ^ 2 / 2)]
  refine ((h.log (Real.exp_pos _).ne').const_mul s).congr' ?_
  filter_upwards [h.eventually (lt_mem_nhds (Real.exp_pos _))] with j hj
  simp only [flat_instance_indexed_norm_entropy_fiber.ex] at hj ⊢
  split_ifs at hj ⊢ <;> [exact absurd hj (lt_irrefl 0); (rw [Real.log_exp]; field_simp)]

theorem mixed_exponential_limit (hF : F.diophantine_approximation_main_3) (hx : x.exact_normal_structure) (boolean_component_weight : flat_moment_conditions F I x) {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) (β : ℝ) :
    Tendsto (fun j => (boolean_choice_weighted_config s ((canonical_energy_state I j x).scaling (s * a)) (s * β)).ex F s) big_theorem
      (𝓝 (softplus_gaussian_expectation (a * indexed_norm I x) β 0)) := by
  refine (boolean_component_weight.two a ha β).congr fun j => ?_
  have h := matrix_form_scaling_invariance F hF hs 1 1 (fun _ : Unit => weighted_family.pair_bounded (evaluation_continuity_factorization I j))
    (fun o : Bool => if o then ((canonical_energy_state I j x).scaling a).up β else weighted_family.pair_bounded _) fun _ _ => 1
  simp only [apply_ite (weighted_family.scaling · s), up_T_commute_with_scaling, scale_mul, shift_zero_is_identity_convolution_scaling_limits, mul_one] at h
  rw [boolean_choice_weighted_config, h]
  have e := @opaque_theorem_14 I x j hx a ha
  refine le_antisymm (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 F (matrix_form_congr (fun _ => .identity_2 _) ?_ _) one_pos)
    (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 F (matrix_form_congr (fun _ => .identity_2 _) ?_ _) one_pos) <;> intro o <;> cases o
  exacts [.identity_2 _, e.1.up le_rfl, .identity_2 _, e.2.up le_rfl]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.convolution_scaling_limits
