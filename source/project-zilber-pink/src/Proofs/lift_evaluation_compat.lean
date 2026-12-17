module
public import Proofs.lift_decomposition
import Proofs.decomposition_operator_split

@[expose] public section
open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l η' l' : ℝ} {G : divisibility_structure W j} [W.IsDense]

theorem lift_compatibility_with_evaluation (O : valuation_lift_structure D η l G) (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) (h' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l') {S : Set ℝ}
    (hS : MeasurableSet S) {x : divisibility_structure W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (eigendecomposition_data η' l') (S.indicator (min_gap_nnreal η' l')) q ∧ ∀ E₁ E₂, proper_analytic_action_data (pair_height_add E₁ E₂) →
      predicate_monotone_in_radius_v2 W (scaled_length η' l') (fibonacci_map_zmod_p p (small_primes_finset p) (scaled_ker_projection x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        scaled_ker_projection q (fun E => eigendecomposition_data η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨modular_pair_construction, h_pair_function, hb⟩ := probabilistic_independence_bounds.modular_pair_constructions.existence_of_pair_satisfying_partition h'
  obtain ⟨g, hg⟩ := probabilistic_independence_bounds.modular_pair_constructions.exists_base_element_modular_pair_constructions_3 (j := j) h
  let K : involutive_structure.measurable_set_class := ⟨S, hS⟩
  have hu := module_map_teichmuller.scaled_convolution_norm.base_structure_exists h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := involutive_structure.existence_of_phi_good_function_structure (K := K) h hG h' hb hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have h_disjoint_surj_3 := probabilistic_independence_bounds.modular_pair_constructions.pair_element_join_is_witness g zero_ne_one
  have base := hq.scaled_sum_eq_smul h hG h_disjoint_surj_3 _ (probabilistic_independence_bounds.modular_pair_constructions.unit_under_hypothesis h) (6 : ZMod p)
    ((probabilistic_independence_bounds.modular_pair_constructions.teichmuller_lift_coeq 6).trans ((mul_one _).symm.trans (congrArg _ probabilistic_independence_bounds.modular_pair_constructions.teichmuller_lift_one_modular_pair_constructions_3.symm)))
  have fix : stabilizer_of_coloring (probabilistic_independence_bounds.modular_pair_constructions.modular_function_lifted_from_index p j 0) (preserves_truncation (probabilistic_independence_bounds.modular_pair_constructions.modular_function_lifted_from_index p j 0) Φ) := (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed _).1 (fixed_set_of_cocycle_nonempty_closed _).2 Φ).1
  rw [hg.base_zero_as, hg.base_one_as, (section_action_is_equiv_and_identity (probabilistic_independence_bounds.modular_pair_constructions.coset_membership_single_index 0).equiv_extension_preserves_injectivity fix).2, op_commutativity, ← hΦ.split h hG] at base
  obtain ⟨σ, hσ⟩ := probabilistic_independence_bounds.modular_pair_constructions.equiv_basis_exists h_disjoint_surj_3 hE
  obtain rfl : loc_action σ (lift_to_zmod_p_pow (apply_group_element_at_index g 0)) = E₁ := funext fun ω => congrArg Prod.fst (congrFun hσ ω)
  obtain rfl : loc_action σ (lift_to_zmod_p_pow (apply_group_element_at_index g 1)) = E₂ := funext fun ω => congrArg Prod.snd (congrFun hσ ω)
  have move : ∀ {x : divisibility_structure W (j + 1)} (c : ℝ≥0), Eqv x → ∀ s : OnePoint (ZMod p),
      σ • scaled_ker_projection x (fun E => c • G.up (j + 1) E) (lift_to_zmod_p_pow (apply_group_element_at_index g 0)) (lift_to_zmod_p_pow (apply_group_element_at_index g 1)) s =
        scaled_ker_projection x (fun E => c • G.up (j + 1) E) (loc_action σ (lift_to_zmod_p_pow (apply_group_element_at_index g 0))) (loc_action σ (lift_to_zmod_p_pow (apply_group_element_at_index g 1))) s := fun c hx s => by
    obtain ⟨u, u', -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (single_update_comb_eq h_disjoint_surj_3 s).1
    rw [scaled_ker_projection, smul_add_distributive, hx σ _ u, (probabilistic_independence_bounds.modular_pair_constructions.scalar_mult_preserves_equidistribution (probabilistic_independence_bounds.modular_pair_constructions.group_up_property h hG) c).eqv σ _ u']
    cases s <;> rfl
  rw [← move _ hq.Z_is_equivalence.eqv, ← (hΦ.cut (hΦ.span_implies h hG)).trans base,
    flow_commutes_with_group_action_probabilistic_independence_bounds_3 σ (hu.fix.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer (probabilistic_independence_bounds.modular_pair_constructions.distinct_cosets_dependence_pair zero_ne_one).equiv_extension_preserves_injectivity.1), sum_map_equivariance]
  simp only [move _ hx.Z_is_equivalence.eqv]

end bounded_height_framework.E.lattice_approximation_construction
