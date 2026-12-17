module

public import Proofs.empty_module_11
import Proofs.gamma_convex_lift_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : reduction_structure_residue_map_module_structure W j}

namespace valuation_lift_structure
variable [W.IsDense] {O : valuation_lift_structure D η l G} (h : sieve_parameter_conditions p η l) (hG : good_basis_data D η l j G)
variable {ϱ bound_3 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : reduction_structure_residue_map_module_structure W (j + 1)}
include h hG
theorem Lift.lift_two_element_decomposition (hq : O.Lift ϱ γ q) (g : transfer_structure_congruence p j) (s) :
    eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ))
      (approximation_step_frobenius_approximation_convergence q (fun E => ϱ • G.up (j + 1) E) (lift_to_zmod_p_pow (adjugate_matrix_from_b g 0)) (lift_to_zmod_p_pow (adjugate_matrix_from_b g 1)) s) ∧
    O.subring_of_pairs (approximation_step_frobenius_approximation_convergence q (fun E => ϱ • G.up (j + 1) E) (lift_to_zmod_p_pow (adjugate_matrix_from_b g 0)) (lift_to_zmod_p_pow (adjugate_matrix_from_b g 1)) s) =
      O.Z.F γ (one_point_linear_evaluation p (reduce_mod_p_probabilistic_independence_bounds_2 (adjugate_matrix_from_b g 0)) (reduce_mod_p_probabilistic_independence_bounds_2 (adjugate_matrix_from_b g 1)) s) ⊞₂ ϱ • (O.G' (adjugate_matrix_from_b g 0) ⊞₂ O.G' (adjugate_matrix_from_b g 1)) := by
  obtain ⟨mem, subring_of_pairs⟩ := sc_teichmuller_lift.lift_decomposition_single_cocycle h hG hq g s
  exact ⟨mem, subring_of_pairs⟩
theorem Lift.lift_finset_card_scaling (hq : O.Lift ϱ γ q) (g : transfer_structure_congruence p j) (C : Finset (OnePoint (ZMod p))) (s) :
    O.subring_of_pairs (map_fiber_function p C (approximation_step_frobenius_approximation_convergence q (fun E => ϱ • G.up (j + 1) E) (lift_to_zmod_p_pow (adjugate_matrix_from_b g 0)) (lift_to_zmod_p_pow (adjugate_matrix_from_b g 1))) s) =
      ((C.card : ℝ≥0) * ϱ) • (O.G' (adjugate_matrix_from_b g 0) ⊞₂ O.G' (adjugate_matrix_from_b g 1)) ⊞₂
        map_fiber_function p C (fun v => O.Z.F γ (one_point_linear_evaluation p (reduce_mod_p_probabilistic_independence_bounds_2 (adjugate_matrix_from_b g 0)) (reduce_mod_p_probabilistic_independence_bounds_2 (adjugate_matrix_from_b g 1)) v)) s :=
  (sc_teichmuller_lift.lift_finset_sum_evaluation h hG hq g C s).2.trans (add2_comm _ _)
variable {E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) (C : Finset (OnePoint (ZMod p)))
include hE
theorem Lift.lift_additivity_over_finset (hq : O.Lift ϱ γ q) {Δ : Type} {Z : product_finite_type → Δ} (morphism_evaluation_at_points : Indep (computable_pair_computable_function_closure_5_2 E₁ E₂) Z)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ C, stabilizer_of_fixed_point Z (y v)) (s) :
    map_fiber_function p C (fun v => approximation_step_frobenius_approximation_convergence q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v ⊞₂ y v) s =
      map_fiber_function p C (approximation_step_frobenius_approximation_convergence q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ map_fiber_function p C y s := by
  obtain ⟨σ, e₁, e₂, I, hI, off⟩ := sc_teichmuller_lift.good_independent_triple_normalization hE morphism_evaluation_at_points
  have move := sc_teichmuller_lift.equivariant_construction_commutes_with_symmetry hq.Z_equiv.eqv (sc_teichmuller_lift.lift_at_zero O h hG ϱ).Z_equiv.eqv hE σ
  refine MulAction.injective σ ?_
  simp only [smul_add_2, one_point_group_action_compat, move, e₁, e₂]
  exact sc_teichmuller_lift.split h hG hq C (fun v ratio_le_sum_cross => ⟨I, ((hy v ratio_le_sum_cross).smul σ).atom_in_empty_support hI, off⟩) s
theorem Lift.lift_card_bound_and_extension (hq : O.Lift ϱ γ q) (h3 : 3 ≤ C.card) {s} (hs : s ∉ C) :
    witt_congruence_pair (m_f_from_family W (j + 1) ![E₁, E₂]) (map_fiber_function p C (approximation_step_frobenius_approximation_convergence q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s)
      (((C.card : ℝ≥0) * ϱ) • lifted_convolution_mf D η l j E₁ E₂ ⊞₂ weighted_convolution_mf D η l j γ C E₁ E₂ s) ∧
    ∀ t : ℝ≥0, is_nonpositive_on_special_set (map_fiber_function p C (approximation_step_frobenius_approximation_convergence q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ t • m_f_from_family W (j + 1) ![E₁, E₂]) := by
  obtain ⟨σ, e₁, e₂⟩ := sc_teichmuller_lift.exists_equiv_of_measurable hE
  have hy := sc_teichmuller_lift.lift_at_zero O h hG ϱ
  refine (main_variance_bound_with_integral h hq.invariant_extends_to_all_levels hq.Z_equiv.eqv hy.Z_equiv.eqv hq.of_target hy.of_target hE C s).2 (le_of_eq ?_) h3 hs
  rw [← sc_teichmuller_lift.symmetry_preserves_invariant σ, one_point_group_action_compat]
  simp only [sc_teichmuller_lift.equivariant_construction_commutes_with_symmetry hq.Z_equiv.eqv hy.Z_equiv.eqv hE σ, e₁, e₂]
  rw [sc_teichmuller_lift.lift_finset_norm_squared_formula h hG hq, (variance_integral_representation C).choose_spec.2.2 _ O.Z _ _ (sc_teichmuller_lift.finite_product_ghost_components 1) γ hq.invariant_extends_to_all_levels, O.ad_equiv_t_scalar_action h hG]
theorem Lift.lift_unit_scale_construction {G' : reduction_structure_residue_map_module_structure W (j + 1)} (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_2 η l) G') {α : ℝ≥0} (hα : α ≤ 1)
    (hk : 2 * Real.exp (eval_option_pl_u η) ≤ C.card * α) (s) :
    let galois_module_structure_galois_lattice_decomposition : ℝ≥0 → reduction_structure_residue_map_module_structure W (j + 1) := fun α E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • approximation_step_frobenius_approximation_convergence (galois_module_structure_galois_lattice_decomposition α) (G.up (j + 1)) E₁ E₂ v
    hermitian_norm (map_fiber_function p C x s) ^ 2 = C.card ^ 2 * hermitian_norm (x s) ^ 2 - 2 * C.card * α * lo η l * (hi_embedding η l - lo η l) +
      (hi_embedding η l ^ 2 - lo η l ^ 2) ∧
    dist (map_fiber_function p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi_embedding η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • map_fiber_function p C x s) (approximation_step_frobenius_approximation_convergence (galois_module_structure_galois_lattice_decomposition (α - (C.card : ℝ≥0)⁻¹)) (galois_module_structure_galois_lattice_decomposition (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * eval_option_pl_u η) / C.card := by
  intro galois_module_structure_galois_lattice_decomposition c x
  obtain ⟨σ, e₁, e₂⟩ := sc_teichmuller_lift.exists_equiv_of_measurable hE
  have eqv : ∀ α, Eqv (galois_module_structure_galois_lattice_decomposition α) := fun α g E u => by
    simp only [galois_module_structure_galois_lattice_decomposition, smul_add_2, smul_comm g, sc_teichmuller_lift.equivalence_up_j_plus_one h hG g E u, hG'.Z_equiv.eqv g E u]
  have move : sc_teichmuller_lift.map_to_w_mf (fun E => c • galois_module_structure_galois_lattice_decomposition α E) (fun E => c • G.up (j + 1) E) 1 = fun v => σ • x v := funext fun v => by
    rw [smul_comm σ, sc_teichmuller_lift.equivariant_construction_commutes_with_symmetry (eqv α) (sc_teichmuller_lift.equivalence_up_j_plus_one h hG) hE σ, e₁, e₂]
    exact (smul_sup_2 _ _ _).symm
  have last : ∀ a b, sc_teichmuller_lift.map_to_w_mf (galois_module_structure_galois_lattice_decomposition a) (galois_module_structure_galois_lattice_decomposition b) 1 s = σ • approximation_step_frobenius_approximation_convergence (galois_module_structure_galois_lattice_decomposition a) (galois_module_structure_galois_lattice_decomposition b) E₁ E₂ s := fun a b => by
    rw [sc_teichmuller_lift.equivariant_construction_commutes_with_symmetry (eqv a) (eqv b) hE σ, e₁, e₂]
  have base_case_implies_step := sc_teichmuller_lift.lift_convex_combination_decomposition h hG hG' hα 1 C hk s
  dsimp only at base_case_implies_step
  rwa [move, last, ← one_point_group_action_compat, sc_teichmuller_lift.symmetry_preserves_invariant, sc_teichmuller_lift.symmetry_preserves_invariant, ← smul_comm σ, ← smul_comm σ, _root_.dist_smul,
    _root_.dist_smul] at base_case_implies_step
set_option linter.unusedVariables false in
theorem Lift.lift_scaled_construction (hq : O.Lift (lattice_structure η l) (teichmuller_product η l) q) (h3 : 3 ≤ C.card) (s) :
    let Φ := approximation_step_frobenius_approximation_convergence q (fun E => lattice_structure η l • G.up (j + 1) E) E₁ E₂
    dist (map_fiber_function p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(eval_option_pl_u η) := by
  intro Φ
  obtain ⟨σ, e₁, e₂⟩ := sc_teichmuller_lift.exists_equiv_of_measurable hE
  rw [← dist_smul σ, smul_comm σ, one_point_group_action_compat]
  simp only [Φ, sc_teichmuller_lift.equivariant_construction_commutes_with_symmetry hq.Z_equiv.eqv (sc_teichmuller_lift.lift_at_zero O h hG _).Z_equiv.eqv hE σ, e₁, e₂]
  exact sc_teichmuller_lift.lift_phi_decomposition h hG hq 1 C s
end valuation_lift_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
