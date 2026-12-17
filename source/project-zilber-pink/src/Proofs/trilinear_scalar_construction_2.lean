module
public import Proofs.submodule_index_log
public import Proofs.convex_lift_tower_data
import Proofs.teichmuller_lift_aggregation_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller
open _root_.entropy_decomposition_determinant
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] {η l : ℝ}

def def_a {n : ℕ} (x y : divisibility_structure W n) (X Y : saturation_set → ZMod (p ^ n)) : OnePoint (positive_valuation_set p) → W.M.F :=
  one_point_case_split_module_map_teichmuller (x X) (x (fun ω => X ω + Y ω) ⊞₂ y Y) (x Y)
def def_b {n : ℕ} (x y : divisibility_structure W n) (X Y : saturation_set → ZMod (p ^ n)) : OnePoint (positive_valuation_set p) → W.M.F :=
  one_point_case_split_module_map_teichmuller (x X ⊞₂ y Y) (x fun ω => X ω + Y ω) (x Y)
def def_c {n : ℕ} (x y : divisibility_structure W n) (X Y : saturation_set → ZMod (p ^ n)) (s : ZMod p) : W.M.F :=
  (x X ⊞₂ x Y) ⊞₂ (x (fun ω => X ω + (s.val : ZMod (p ^ n)) * Y ω) ⊞₂ y Y)

omit [W.IsDense] in
private theorem scalar_commutes_with (σ : equiv_relabeling_as_monodromy_matrix) (a b c : W.M.F) (v : OnePoint (positive_valuation_set p)) :
    σ • one_point_case_split_module_map_teichmuller a b c v = one_point_case_split_module_map_teichmuller (σ • a) (σ • b) (σ • c) v := by
  unfold one_point_case_split_module_map_teichmuller; split_ifs <;> rfl
theorem partial_statement_truncated (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (L : iterative_sequence_structure D η l) (j : ℕ)
    {X Y : saturation_set → ZMod (p ^ (j + 1))}
    (hE : proper_analytic_action_data (pair_height_add X Y)) :
    let x := divisibility_structure.mul (lo η l).toNNReal (L.G (j + 1))
    let y := divisibility_structure.mul (lo η l).toNNReal ((L.G j).up (j + 1))
    omega_comap p (three_point_finset p) (def_a x y X Y) = omega_comap p (three_point_finset p) (def_b x y X Y) ∧
      ∀ s : ZMod p, dist (limit_of_frobenius_twists p (three_point_finset p) (def_a x y X Y) (proportional_entries_from p s)) (def_c x y X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * log_ratio_expr η := by
  intro x y
  obtain ⟨O, wronskian_valuation_bounds, -⟩ := L.step j
  have hG := L.good j
  have hq := wronskian_valuation_bounds.smul h hG (lo η l).toNNReal
  rw [mul_one] at hq
  have hP := modular_pair_constructions.pair_element_join_is_witness (1 : transfer_structure_congruence p j) zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := proper_analytic_action_data.exists_equiv_pair hP hE
  have hy (E) (h_k_exists_3 : proper_analytic_action_data E) :
      σ • ((lo η l).toNNReal • (L.G j).up (j + 1) E) = y (loc_action σ E) := by
    rw [smul_comm, sc_teichmuller_lift.equiv_up_j_plus_one h hG σ E h_k_exists_3]
  have uS (s) := (single_update_comb_eq (p := p) hP s).1
  have uXY : proper_analytic_action_data fun ω => teichmuller_lift_aggregation.teichmuller_lift_zero_teichmuller_lift_aggregation p j ω + teichmuller_lift_aggregation.teichmuller_lift_one_teichmuller_lift_aggregation p j ω := (hP.add_shift id).prod_fst_x
  refine ⟨teichmuller_lift_aggregation.sum_congruence_outside_support fun s hs => ?_, fun s => ?_⟩
  on_goal 2 =>
    have := teichmuller_lift_aggregation.lift_y_construction h hG hq s
    dsimp only at this
    rw [← _root_.dist_smul σ] at this
  on_goal 1 =>
    obtain ⟨a1, a2⟩ := teichmuller_lift_aggregation.lift_construction_z h hG hq (Or.inl hs)
    obtain ⟨bound_iterated, k_leq_R_bound⟩ := teichmuller_lift_aggregation.lift_construction_z_alt h hG hq (Or.inl hs)
    have := congrArg (σ • ·) (O.O_injective h hG a1 bound_iterated (a2.trans k_leq_R_bound.symm))
  all_goals
    simp only [teichmuller_lift_aggregation.sum_commutes_with_scalar, scalar_commutes_with, smul_add_distributive, sc_teichmuller_lift.scaled_grid_construction, scaled_ker_projection, hq.Z_is_equivalence.eqv σ _ hP.prod_fst_x,
      hq.Z_is_equivalence.eqv σ _ hP.snd, hy _ hP.snd, hq.Z_is_equivalence.eqv σ _ uXY, hq.Z_is_equivalence.eqv σ _ (uS _).prod_fst_x,
      hy _ (uS _).snd] at this
    exact this
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller
