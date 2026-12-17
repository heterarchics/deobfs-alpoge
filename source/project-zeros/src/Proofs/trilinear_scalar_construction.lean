module
public import Proofs.submodule_index_structure
public import Proofs.convex_lift_invariance
import Proofs.teichmuller_lift_construction

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] {η l : ℝ}

def def_a {n : ℕ} (x y : modular_function_space W n) (X Y : product_finite_type → ZMod (p ^ n)) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → W.M.F :=
  three_branch_moment_function (x X) (x (fun ω => X ω + Y ω) ⊞₂ y Y) (x Y)
def def_b {n : ℕ} (x y : modular_function_space W n) (X Y : product_finite_type → ZMod (p ^ n)) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → W.M.F :=
  three_branch_moment_function (x X ⊞₂ y Y) (x fun ω => X ω + Y ω) (x Y)
def def_c {n : ℕ} (x y : modular_function_space W n) (X Y : product_finite_type → ZMod (p ^ n)) (s : ZMod p) : W.M.F :=
  (x X ⊞₂ x Y) ⊞₂ (x (fun ω => X ω + (s.val : ZMod (p ^ n)) * Y ω) ⊞₂ y Y)

omit [W.IsDense] in
private theorem scalar_commutes_with (σ : equiv_relabeling_as_monodromy_matrix) (a b c : W.M.F) (v : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    σ • three_branch_moment_function a b c v = three_branch_moment_function (σ • a) (σ • b) (σ • c) v := by
  unfold three_branch_moment_function; split_ifs <;> rfl
theorem partial_statement_truncated (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (L : step_finite_decomposition D η l) (j : ℕ)
    {X Y : product_finite_type → ZMod (p ^ (j + 1))}
    (hE : uniform_random_variable (shifted_pair X Y)) :
    let x := modular_function_space.mul (lo η l).toNNReal (L.G (j + 1))
    let y := modular_function_space.mul (lo η l).toNNReal ((L.G j).up (j + 1))
    complex_place_gaussian_factor p (three_point_finset p) (def_a x y X Y) = complex_place_gaussian_factor p (three_point_finset p) (def_b x y X Y) ∧
      ∀ s : ZMod p, dist (limit_of_frobenius_twists p (three_point_finset p) (def_a x y X Y) (onepoint_embedding_zmodp_to_k p s)) (def_c x y X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * log_ratio_expr η := by
  intro x y
  obtain ⟨O, wronskian_valuation_bounds_2, -⟩ := L.step j
  have hG := L.good j
  have hq := wronskian_valuation_bounds_2.smul h hG (lo η l).toNNReal
  rw [mul_one] at hq
  have hP := modular_pair_constructions.partition_preserves_property (1 : transfer_structure_congruence p j) zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := uniform_random_variable.conj_pair_local hP hE
  have hy (E) (h_k_exists_2 : uniform_random_variable E) :
      σ • ((lo η l).toNNReal • (L.G j).up (j + 1) E) = y (loc_action σ E) := by
    rw [smul_comm, sc_teichmuller_lift.equiv_up_j_plus_one h hG σ E h_k_exists_2]
  have uS (s) := (single_update_comb_eq (p := p) hP s).1
  have uXY : uniform_random_variable fun ω => teichmuller_lift_aggregation.teichmuller_lift_zero_teichmuller_lift_aggregation p j ω + teichmuller_lift_aggregation.teichmuller_lift_one_teichmuller_lift_aggregation p j ω := (hP.add_shift id).fst_2
  refine ⟨teichmuller_lift_aggregation.sum_congruence_outside_support fun s hs => ?_, fun s => ?_⟩
  on_goal 2 =>
    have := teichmuller_lift_aggregation.lift_y_construction h hG hq s
    dsimp only at this
    rw [← _root_.dist_smul σ] at this
  on_goal 1 =>
    obtain ⟨a1, a2⟩ := teichmuller_lift_aggregation.lift_construction_z h hG hq (Or.inl hs)
    obtain ⟨choice_2_aI1_n1_le_k0_2T, choice_a_n1_bound⟩ := teichmuller_lift_aggregation.lift_construction_z_alt h hG hq (Or.inl hs)
    have := congrArg (σ • ·) (O.O_injective h hG a1 choice_2_aI1_n1_le_k0_2T (a2.trans choice_a_n1_bound.symm))
  all_goals
    simp only [teichmuller_lift_aggregation.sum_commutes_with_scalar, scalar_commutes_with, smul_add_distributive, sc_teichmuller_lift.scaled_grid_construction, approximation_step_frobenius_approximation_convergence, hq.output_satisfies.eqv σ _ hP.fst_2,
      hq.output_satisfies.eqv σ _ hP.snd, hy _ hP.snd, hq.output_satisfies.eqv σ _ uXY, hq.output_satisfies.eqv σ _ (uS _).fst_2,
      hy _ (uS _).snd] at this
    exact this
end entropy_decomposition_determinant.module_map_teichmuller
