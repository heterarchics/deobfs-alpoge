module
public import Proofs.lift_measure_construction
import Proofs.decomposition_operator_split

@[expose] public section
open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l η' l' : ℝ} {G : reduction_structure_residue_map_module_structure W j} [W.IsDense]

theorem lift_compatibility_with_evaluation (O : valuation_lift_structure D η l G) (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) (h' : probabilistic_independence_bounds.sieve_parameter_conditions p η' l') {S : Set ℝ}
    (hS : MeasurableSet S) {x : reduction_structure_residue_map_module_structure W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (residue_field_of_W η' l') (S.indicator (teichmuller_product η' l')) q ∧ ∀ E₁ E₂, uniform_random_variable (shifted_pair E₁ E₂) →
      step_indicator_diff_orthogonal_pair_lattice_steps W (root_element η' l') (map_fiber_function p (small_primes_finset p) (approximation_step_frobenius_approximation_convergence x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        approximation_step_frobenius_approximation_convergence q (fun E => residue_field_of_W η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨modular_pair_construction, h_pair_function, hb⟩ := probabilistic_independence_bounds.modular_pair_constructions.pair_function_existence h'
  obtain ⟨g, hg⟩ := probabilistic_independence_bounds.modular_pair_constructions.algebraic_independence_factorization (j := j) h
  let K : main_sieve_estimate.measurable_set_class := ⟨S, hS⟩
  have hu := module_map_teichmuller.scaled_convolution_norm.to_multilinear_map h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := main_sieve_estimate.full_limit_construction (K := K) h hG h' hb hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have h_disjoint_surj_2 := probabilistic_independence_bounds.modular_pair_constructions.lattice_condition_holds g zero_ne_one
  have base := hq.lift_mobius_action h hG h_disjoint_surj_2 _ (probabilistic_independence_bounds.modular_pair_constructions.transition_matrix_is_unit_modular_pair_constructions h) (6 : ZMod p)
    ((probabilistic_independence_bounds.modular_pair_constructions.cast_zmod_val_lift_eq 6).trans ((mul_one _).symm.trans (congrArg _ probabilistic_independence_bounds.modular_pair_constructions.teichmuller_lift_one_modular_pair_constructions_2.symm)))
  have fix : stabilizer_of_fixed_point (probabilistic_independence_bounds.modular_pair_constructions.modular_function_lifted_from_index p j 0) (proj_onto_config_range (probabilistic_independence_bounds.modular_pair_constructions.modular_function_lifted_from_index p j 0) Φ) := (projection_properties_probabilistic_independence_bounds_2 (config_range_nonempty_closed _).1 (config_range_nonempty_closed _).2 Φ).1
  rw [hg.integral_step_zero_fn, hg.matrix_row_one_eq_component, (equiv_and_proj_fixed_point (probabilistic_independence_bounds.modular_pair_constructions.singleton_relation 0).pair_AD_satisfies fix).2, add2_comm, ← hΦ.split h hG] at base
  obtain ⟨σ, hσ⟩ := probabilistic_independence_bounds.modular_pair_constructions.exists_equiv_of_measurable h_disjoint_surj_2 hE
  obtain rfl : loc_rename σ (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) = E₁ := funext fun ω => congrArg Prod.fst (congrFun hσ ω)
  obtain rfl : loc_rename σ (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1)) = E₂ := funext fun ω => congrArg Prod.snd (congrFun hσ ω)
  have move : ∀ {x : reduction_structure_residue_map_module_structure W (j + 1)} (c : ℝ≥0), Eqv x → ∀ s : OnePoint (ZMod p),
      σ • approximation_step_frobenius_approximation_convergence x (fun E => c • G.up (j + 1) E) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1)) s =
        approximation_step_frobenius_approximation_convergence x (fun E => c • G.up (j + 1) E) (loc_rename σ (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0))) (loc_rename σ (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1))) s := fun c hx s => by
    obtain ⟨u, u', -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (single_row_update_preserves_independence h_disjoint_surj_2 s).1
    rw [approximation_step_frobenius_approximation_convergence, smul_add_2, hx σ _ u, (probabilistic_independence_bounds.modular_pair_constructions.equiv_smul_nonneg (probabilistic_independence_bounds.modular_pair_constructions.G_up_j_plus_1_property h hG) c).eqv σ _ u']
    cases s <;> rfl
  rw [← move _ hq.Z_equiv.eqv, ← (hΦ.cut (hΦ.holds_operator_norm_indicator_properties h hG)).trans base,
    flow_commutes_with_group_action_probabilistic_independence_bounds_2 σ (hu.fix.satisfies_loc_implies_periodic (probabilistic_independence_bounds.modular_pair_constructions.pair_relation_modular_pair_constructions zero_ne_one).pair_AD_satisfies.1), one_point_group_action_compat]
  simp only [move _ hx.Z_equiv.eqv]

end bounded_height_framework.E.lattice_approximation_construction
