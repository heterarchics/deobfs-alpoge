import Proofs.lift_measure_construction
import Proofs.convolution_shift_identity

section
open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l η' l' : ℝ} {G : modular_function_space W j}
  [W.IsDense]

theorem lift_indicator_existence (O : valuation_lift_structure D η l G) (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
    (h' : probabilistic_independence_bounds.sieve_parameter_conditions p η' l') {S : Set ℝ}
    (hS : MeasurableSet S) {x : modular_function_space W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (upper_endpoint_nnreal η' l') (S.indicator (teichmuller_product η' l')) q ∧ ∀ E₁ E₂, uniform_random_variable (shifted_pair E₁ E₂) →
      step_indicator_diff_orthogonal_pair_lattice_steps W (scaled_width_nnreal η' l') (map_fiber_function p (small_primes_finset p) (approximation_step_frobenius_approximation_convergence x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂)
                                                        (6 : ZMod p)) =
        approximation_step_frobenius_approximation_convergence q (fun E => upper_endpoint_nnreal η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨modular_pair_construction, h_pair_function, hb⟩ := probabilistic_independence_bounds.modular_pair_constructions.pair_function_existence h'
  obtain ⟨g, hg⟩ := probabilistic_independence_bounds.modular_pair_constructions.exists_base_element_modular_pair_constructions_2 (j := j) h
  let K : main_sieve_estimate.measurable_set_class := ⟨S, hS⟩
  have hu := module_map_teichmuller.scaled_convolution_norm.def_X h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := main_sieve_estimate.full_limit_construction (K := K) h hG h' hb hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have h_disjoint_surj_2 := probabilistic_independence_bounds.modular_pair_constructions.lattice_condition_holds g zero_ne_one
  have base := hq.lift_mobius_action h hG h_disjoint_surj_2 _ (probabilistic_independence_bounds.modular_pair_constructions.transition_matrix_is_unit_modular_pair_constructions h) (6 : ZMod p)
    ((probabilistic_independence_bounds.modular_pair_constructions.cast_zmod_val_lift_eq 6).trans
        ((mul_one _).symm.trans (congrArg _ probabilistic_independence_bounds.modular_pair_constructions.teichmuller_lift_one_modular_pair_constructions_2.symm)))
  have fix : stabilizer_of_fixed_point (probabilistic_independence_bounds.modular_pair_constructions.modular_function_lifted_from_index p j 0) (proj_onto_config_range (probabilistic_independence_bounds.modular_pair_constructions.modular_function_lifted_from_index p j 0) Φ) :=
      (projection_properties_probabilistic_independence_bounds_2 (config_range_nonempty_closed _).1 (config_range_nonempty_closed _).2 Φ).1
  rw [hg.integral_step_zero_fn, hg.matrix_row_one_eq_component, (equiv_and_proj_fixed_point (probabilistic_independence_bounds.modular_pair_constructions.singleton_relation 0).bool_generator fix).2, add2_comm,
      ← hΦ.split h hG] at base
  obtain ⟨σ, hσ⟩ := probabilistic_independence_bounds.modular_pair_constructions.exists_equiv_of_measurable h_disjoint_surj_2 hE
  obtain rfl : loc_rename σ (lift_to_zmod_p_pow (step_update g 0)) = E₁ := funext fun ω => congrArg Prod.fst (congrFun hσ ω)
  obtain rfl : loc_rename σ (lift_to_zmod_p_pow (step_update g 1)) = E₂ := funext fun ω => congrArg Prod.snd (congrFun hσ ω)
  have move : ∀ {x : modular_function_space W (j + 1)} (c : ℝ≥0), Eqv x → ∀ s : OnePoint (ZMod p),
      σ • approximation_step_frobenius_approximation_convergence x (fun E => c • G.up (j + 1) E) (lift_to_zmod_p_pow (step_update g 0)) (lift_to_zmod_p_pow (step_update g 1)) s =
        approximation_step_frobenius_approximation_convergence x (fun E => c • G.up (j + 1) E) (loc_rename σ (lift_to_zmod_p_pow (step_update g 0))) (loc_rename σ (lift_to_zmod_p_pow (step_update g 1))) s :=
                                                               fun c hx s => by
    obtain ⟨u, u', -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (single_row_update_preserves_independence h_disjoint_surj_2 s).1
    rw [approximation_step_frobenius_approximation_convergence, smul_add_2, hx σ _ u, (probabilistic_independence_bounds.modular_pair_constructions.equiv_smul_nonneg
        (probabilistic_independence_bounds.modular_pair_constructions.G_up_j_plus_1_property h hG) c).eqv σ _ u']
    cases s <;> rfl
  rw [← move _ hq.Z_equiv.eqv, ← (hΦ.cut (hΦ.flat_implies h hG)).trans base,
    flow_commutes_with_group_action_probabilistic_independence_bounds_2 σ (hu.fix.satisfies_loc_implies_periodic (probabilistic_independence_bounds.modular_pair_constructions.pair_relation_modular_pair_constructions zero_ne_one).bool_generator.1), one_point_group_action_compat]
  simp only [move _ hx.Z_equiv.eqv]

end bounded_height_framework.E.lattice_approximation_construction
