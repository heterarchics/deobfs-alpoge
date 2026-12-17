module
public import Proofs.submodule_index_structure
public import Proofs.tower_lift_interpolation
import Proofs.teichmuller_lift_construction_2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] {η l : ℝ}

def def_a {n : ℕ} (x y : modular_function_space W n) (X Y : product_finite_type → ZMod (p ^ n)) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → W.M.F :=
  one_point_case_split_module_map_teichmuller (x X) (x (fun ω => X ω + Y ω) ⊞₂ y Y) (x Y)
def def_b {n : ℕ} (x y : modular_function_space W n) (X Y : product_finite_type → ZMod (p ^ n)) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → W.M.F :=
  one_point_case_split_module_map_teichmuller (x X ⊞₂ y Y) (x fun ω => X ω + Y ω) (x Y)
def def_c {n : ℕ} (x y : modular_function_space W n) (X Y : product_finite_type → ZMod (p ^ n)) (s : ZMod p) : W.M.F :=
  (x X ⊞₂ x Y) ⊞₂ (x (fun ω => X ω + (s.val : ZMod (p ^ n)) * Y ω) ⊞₂ y Y)

omit [W.IsDense] in
private theorem smul_commute_module_map_teichmuller (σ : equiv_relabeling_as_monodromy_matrix) (a b c : W.M.F) (v : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    σ • one_point_case_split_module_map_teichmuller a b c v = one_point_case_split_module_map_teichmuller (σ • a) (σ • b) (σ • c) v := by
  unfold one_point_case_split_module_map_teichmuller
  split_ifs <;> rfl

theorem main_inequality (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (L : step_finite_decomposition D η l) (j : ℕ) {X Y : product_finite_type → ZMod (p ^ (j + 1))}
    (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 X Y)) :
    let x := modular_function_space.mul (lo η l).toNNReal (L.G (j + 1))
    let y := modular_function_space.mul (lo η l).toNNReal ((L.G j).up (j + 1))
    limit_under_at_top_construction p (three_point_finset p) (def_a x y X Y) = limit_under_at_top_construction p (three_point_finset p) (def_b x y X Y) ∧
      ∀ s : ZMod p, dist (limit_of_frobenius_twists p (three_point_finset p) (def_a x y X Y) (onepoint_embedding_zmodp_to_k p s)) (def_c x y X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * eval_option_pl_u η := by
  intro x y
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hx : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_2 η l) x := by
    simpa using hG'.smul h hG (lo η l).toNNReal
  have ex := hx.Z_equiv.eqv
  have eval_mv_poly_map : Eqv y := (O.lift_at_zero h hG _).Z_equiv.eqv
  obtain ⟨σ, teichmuller_lift_zero_teichmuller_lift_aggregation, mv_polynomial_split_var_equiv⟩ := sc_teichmuller_lift.exists_equiv_of_measurable hE
  have sum : ∀ c : ZMod (p ^ (j + 1)), σ • x (fun ω => X ω + c * Y ω) =
      x fun ω => teichmuller_lift_aggregation.teichmuller_lift_zero_teichmuller_lift_aggregation p j ω + c * teichmuller_lift_aggregation.mv_polynomial_split_var_equiv p j ω := fun c => by
    rw [ex σ _ (hE.indep_pair_add_translation (c * ·)).computable_fst_computable_function_closure_5, teichmuller_lift_aggregation.teichmuller_lift_zero_teichmuller_lift_aggregation, teichmuller_lift_aggregation.mv_polynomial_split_var_equiv, ← teichmuller_lift_zero_teichmuller_lift_aggregation, ← mv_polynomial_split_var_equiv]
    rfl
  have h_sum_one := sum 1
  simp only [one_mul] at h_sum_one
  refine ⟨teichmuller_lift_aggregation.aggregation_well_defined_off_N fun s hs => MulAction.injective σ ?_, fun s => ?_⟩
  · obtain ⟨intermediate_field_element_is_algebraic, h_lift_property_2⟩ := teichmuller_lift_aggregation.lift_property_under_lift_condition h hG hx (.inl hs)
    obtain ⟨h_teichmuller_lift, h_lift_property⟩ := teichmuller_lift_aggregation.lift_property_second_variant h hG hx (.inl hs)
    simp only [teichmuller_lift_aggregation.aggregation_commutes_with_scalar_action, def_a, def_b, smul_commute_module_map_teichmuller, smul_add_2, ex σ _ hE.computable_fst_computable_function_closure_5, ex σ _ hE.snd, eval_mv_poly_map σ _ hE.snd, h_sum_one, teichmuller_lift_zero_teichmuller_lift_aggregation, mv_polynomial_split_var_equiv]
    exact O.map_injective_spectral_lift_constructions h hG intermediate_field_element_is_algebraic h_teichmuller_lift (h_lift_property_2.trans h_lift_property.symm)
  · rw [← dist_smul σ]
    simp only [teichmuller_lift_aggregation.aggregation_commutes_with_scalar_action, def_a, def_c, smul_commute_module_map_teichmuller, smul_add_2, ex σ _ hE.computable_fst_computable_function_closure_5, ex σ _ hE.snd, eval_mv_poly_map σ _ hE.snd, h_sum_one, sum, teichmuller_lift_zero_teichmuller_lift_aggregation, mv_polynomial_split_var_equiv]
    exact teichmuller_lift_aggregation.lift_nnreal_smul_construction h hG hx s

end entropy_decomposition_determinant.module_map_teichmuller
