module

public import Proofs.canonical_energy_state
public import Proofs.multidim_tendsto_convergence
import Proofs.dyadic_entropy_convergence
import Proofs.flat_limit_height_bound

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open character_equivalence_chain

variable {F : Flat} {r : finite_gen_and_algebraic_trivial (path_2 Nat_index_type) (path_2 Nat_index_type)} (h : flat_limit_convergence_indexed_norm_entropy_fiber_2 F r)
include h

theorem flat_limit_convergence_indexed_norm_entropy_fiber_2.parametrized_family_existence (I : Finset Nat_index_type) (x : Bool → path_2 Nat_index_type) (hx : ∀ j, (x j).chain_of_boxes)
    (hc : path_2.comparable_admissible_path_inner_product I (x false) (x true)) :
    gaussian_embedding_chernoff r (fun j => truncated_shift (x j)) (fun j => truncated_shift (x j)) fun j j' => path_2.step_repr_inner_product_formula I (x j) (x j') := by
  have hon : ∀ o, is_valid_indexed_element I (x o) := fun o => ⟨hx o, by cases o; exacts [hc.1, hc.2.1]⟩
  obtain ⟨c, ξ, hξ⟩ : ∃ (c : chain_data I) (ξ : Bool → Fin c.q → ℝ), ∀ o, c.chain_threshold_structure (x o) (ξ o) := by
    obtain ⟨c, ξ, index_map_x, h₀, h₁⟩ := equivalent_step_functions_share_representation (hon false) (hon true) hc
    exact ⟨c, Bool.rec ξ index_map_x, Bool.rec h₀ h₁⟩
  obtain ⟨n, hR, hn⟩ := exists_dyadic_partition_with_log_limit c
  refine flat_limit_implies_height_bound F n c.e c.polynomial_e_positive hn ξ (fun o => (hξ o).nonneg)
    (fun o o' => ((hξ o).step_repr_inner_product_formula (hξ o') (hon o) (hon o')).symm) fun b a m => ?_
  refine (h I (fun k => ⟨truncated_shift (x (b k).1) (b k).2.1, (b k).2.2⟩) (fun i => ⟨truncated_shift (x (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => (hon _).truncated_shift _) fun i => (hon _).truncated_shift _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  obtain ⟨R⟩ := hR j hj
  have equiv_centers : ∀ o (y : ℝ≥0), equiv_valuation_padic_valuation_properties (canonical_energy_state I j (truncated_shift (x o) y)) ((multi_index_state_construction (n j) j ((y : ℝ) • ξ o)).reindex_T R.e) :=
    fun o y => R.equiv_centers ((hξ o).truncated_shift y.2) ((hon o).truncated_shift y).1.1
  exact (equivalent_characters_matrix_invariance F one_pos (fun k => (equiv_centers _ _).up _) (fun i => (equiv_centers _ _).up _) m).trans
    (invariant_under_relabeling F R.e 1 1 (fun k => (multi_index_state_construction (n j) j _).up _) (fun i => (multi_index_state_construction (n j) j _).up _) m)

theorem flat_limit_convergence_indexed_norm_entropy_fiber_2.add (I I' : Finset Nat_index_type) (x x' : path_2 Nat_index_type) (hx : is_valid_indexed_element I x) (hx' : is_valid_indexed_element I' x') (hd : Disjoint I I') :
    gaussian_embedding_chernoff r (fun j => truncated_shift (![x, x', x.add x'] j)) (fun j => truncated_shift (![x, x', x.add x'] j))
      !![path_2.step_repr_inner_product_formula I x x, 0, path_2.step_repr_inner_product_formula I x x;
        0, path_2.step_repr_inner_product_formula I' x' x', path_2.step_repr_inner_product_formula I' x' x';
        path_2.step_repr_inner_product_formula I x x, path_2.step_repr_inner_product_formula I' x' x', path_2.step_repr_inner_product_formula I x x + path_2.step_repr_inner_product_formula I' x' x'] := by
  obtain ⟨c, ξ, -, hξ, -⟩ := equivalent_step_functions_share_representation hx hx hx.supported_implies_self_comparable
  obtain ⟨c', index_map_x, -, neg_varpi_le_xi, -⟩ := equivalent_step_functions_share_representation hx' hx' hx'.supported_implies_self_comparable
  obtain ⟨n, hR, hn⟩ := exists_dyadic_partition_with_log_limit c
  obtain ⟨n', hR', hn'⟩ := exists_dyadic_partition_with_log_limit c'
  let α : Fin 3 → ℝ := ![1, 0, 1]
  let α' : Fin 3 → ℝ := ![0, 1, 1]
  have hα : ∀ o, 0 ≤ α o ∧ 0 ≤ α' o := fun o => by fin_cases o <;> simp [α, α']
  let z : Fin 3 → ℝ → path_2 Nat_index_type × path_2 Nat_index_type := fun o y => (truncated_shift x (y * α o), truncated_shift x' (y * α' o))
  have hz : ∀ o y, is_valid_indexed_element I (z o y).1 ∧ is_valid_indexed_element I' (z o y).2 := fun o y => ⟨hx.truncated_shift _, hx'.truncated_shift _⟩
  have height_sum_bound_root_of_unity_height : ∀ o y, (z o y).1.add (z o y).2 = truncated_shift (![x, x', x.add x'] o) y := fun o y => by
    have h0 : ∀ w : path_2 Nat_index_type, truncated_shift w 0 = path_2.zero_2 := fun w => ite_eq_left le_rfl
    fin_cases o <;> simp [z, α, α', h0, add_zero_right, scalar_mul_distributes_over_add]
  refine flat_limit_implies_height_bound F (fun j => lift_concat (n j) (n' j)) (lift_concat c.e c'.e) (fun i => ?_) (fun i => ?_)
    (fun o => lift_concat (α o • ξ) (α' o • index_map_x)) (fun o i => ?_) (fun o o' => ?_) fun b a m => ?_
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [fin_sum_fin_concat_equiv]
    exacts [c.polynomial_e_positive p, c'.polynomial_e_positive p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [fin_sum_fin_concat_equiv]
    exacts [hn p, hn' p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [fin_sum_fin_concat_equiv]
    exacts [mul_nonneg (hα o).1 (hξ.nonneg p), mul_nonneg (hα o).2 (neg_varpi_le_xi.nonneg p)]
  · rw [sum_split_fin_sum_fin, hξ.step_repr_inner_product_formula hξ hx hx, neg_varpi_le_xi.step_repr_inner_product_formula neg_varpi_le_xi hx' hx']
    simp only [fin_sum_fin_concat_equiv, Sum.elim_inl, Sum.elim_inr]
    fin_cases o <;> fin_cases o' <;> simp [α, α']
  have hP := h (I ∪ I') (fun k => ⟨truncated_shift (![x, x', x.add x'] (b k).1) (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨truncated_shift (![x, x', x.add x'] (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => height_sum_bound_root_of_unity_height _ _ ▸ (hz _ _).1.add (hz _ _).2) fun i => height_sum_bound_root_of_unity_height _ _ ▸ (hz _ _).1.add (hz _ _).2
  refine (tendsto_ratio_comparison (by simpa only [height_sum_bound_root_of_unity_height] using hP) fun η hη => Nat.hyperfilter_le_atTop
    (opaque_theorem_6 F hd (fun k => ⟨z (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨z (a i).1 (a i).2.1, (a i).2.2⟩) m
      (fun k => hz _ _) (fun i => hz _ _) hη)).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop ((eventually_ge_atTop #I).and (eventually_ge_atTop #I'))] with j hj
  obtain ⟨R⟩ := hR j hj.1
  obtain ⟨R'⟩ := hR' j hj.2
  have equiv_centers : ∀ o (y : ℝ≥0), ∃ e, equiv_valuation_padic_valuation_properties ((canonical_energy_state I j (z o y).1).mul (canonical_energy_state I' j (z o y).2)) e ∧
      equiv_valuation_padic_valuation_properties e ((multi_index_state_construction (lift_concat (n j) (n' j)) j ((y : ℝ) • lift_concat (α o • ξ) (α' o • index_map_x))).reindex_T
        ((R.e.prodCongr R'.e).trans (pi_sum_fin_equiv (n j) (n' j)))) := fun o y => by
    rw [fin_sum_fin_concat_smul, smul_smul, smul_smul]
    exact R.mul_product_character_equivalence_chain R' (hξ.truncated_shift (mul_nonneg y.2 (hα o).1)) (neg_varpi_le_xi.truncated_shift (mul_nonneg y.2 (hα o).2))
      (hz o y).1.1.1 (hz o y).2.1.1
  choose e h₁ h₂ using equiv_centers
  exact ((equivalent_characters_matrix_invariance F one_pos (fun k => (h₁ _ _).up _) (fun i => (h₁ _ _).up _) m).trans
    (equivalent_characters_matrix_invariance F one_pos (fun k => (h₂ _ _).up _) (fun i => (h₂ _ _).up _) m)).trans
    (invariant_under_relabeling F _ 1 1 (fun k => (multi_index_state_construction _ j _).up _) (fun i => (multi_index_state_construction _ j _).up _) m)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
