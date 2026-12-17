module

public import Proofs.admissible_packing_bound
public import Proofs.flat_height_transform
import Proofs.fiber_sum_bound
import Proofs.tree_weight_pushforward_bounds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem existence_of_nonzero_t_with_convex_hull_bound (F : Flat) {T : compatible_family_truncated_gauge_approximation B Z W V X} {y : V → grid_pair} (h0 : T ≠ 0)
    (hy : 0 < Flat.eval_subst_valuation y) {D : mesh_data B} {ε γ₀ : ℝ} (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) (hγ : 0 < γ₀)
    (hR : ∀ b, D.node_image b ⊆ convex_hull_of_map y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (mean_width (D.node_image b) - mean_width (D.modified_node_set t b)) ≤
        epsilon_lift F T y fun b => convexHull ℝ (D.modified_node_set t b))
    {ε' : ℝ} (hε' : 0 < ε') (q : ℕ) (hq : 0 < q) :
    ∃ N > 0, q ∣ N ∧ ∃ t : data_structure_indexed_norm_entropy_fiber D (Fin N → Z) (Fin N → W), t.marginalize_to_index (T.nat_poly_bound_growth_bound_predicates N) ≠ 0 ∧
      (∀ i, κ * N * D.cell_weight i ≤ t.defect_term_definition i) ∧
      ∑ b, t.entropy_weight b + N * (e₀ - ε') ≤
        F.val (approx_of_leq_R (t.marginalize_to_index (T.nat_poly_bound_growth_bound_predicates N)) (D.mesh_data_sum_elimination y)) := by
  obtain ⟨n, hn, t, hact, group_action_jet_smoothness, complex_sign_to_zmod2⟩ := augmented_fiber_approximation.main_lower_bound_theorem_augmented_fiber_approximation F (T := T.nat_poly_bound_growth_bound_predicates q)
    (convex_approximation_information_bounds.tensor_power_nonzero h0 q) hy hD hγ hR (κ := q * κ) (e₀ := q * e₀)
    (mul_nonneg q.cast_nonneg hκ) (fun t ψ hA => by
      rw [ψ.pow]
      simp only [augmented_fiber_approximation.local_height_defect]
      linarith [mul_le_mul_of_nonneg_left
        ((h (fun j => t j) fun j => (t j).2).trans (infimum_is_lower_bound F hA)) q.cast_nonneg])
    (mul_pos (Nat.cast_pos.2 hq) hε')
  obtain ⟨t', h_prop_6, h_t_bound, hres⟩ := augmented_fiber_approximation.transport_structure_equiv t
    ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z)))
    (fun w k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun _ x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    fun z w x => augmented_fiber_approximation.tensor_reindexing T n q z w x
  refine ⟨n * q, Nat.mul_pos hn hq, dvd_mul_left q n, t', approximation_data_structure_inner_product_convergence.equiv_nonzero_T hres hact,
    fun i => by rw [h_t_bound]; push_cast; linarith [group_action_jet_smoothness i], ?_⟩
  simp only [h_prop_6]
  push_cast
  linarith [F.tovaluation_class_entropy_decomposition_determinant_3.lift_zmod_equidistribution_approximation hres (D.mesh_data_sum_elimination y)]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
