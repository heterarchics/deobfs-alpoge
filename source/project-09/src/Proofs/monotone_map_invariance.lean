module

public import Proofs.step_function_valuation_2
public import Proofs.lattice_hom_norm_duality
import Proofs.submodule_valuation_bounds

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.step_function_valuation
open matroid_structure_entropy_decomposition_determinant_2.Sub

def tag_morphism {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem relation_permutation_invariance {r : tagged_rmk (path_x Nat_index_type) (path_x Nat_index_type)} (h : compatible_relation r) (ρ : relation_data_indexed_norm_entropy_fiber r) {ι σ : Type} [Fintype ι]
    [Fintype σ] (v : Matrix σ ι ℚ) {x : ι → path_x Nat_index_type} (hx : ∀ i, (x i).shift_admissible_point) (b : ι → ℝ)
    {g : Equiv.Perm (coordinate_function_space Nat_index_type)} (hg : is_renaming_perm g) :
    ρ.M.rel ((sup_map_matrix v fun i => sub_shifted_pair ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨path_x.zero_2, 0⟩))
        (pow σ (ρ.K ⟨path_x.zero_2, 0⟩)) =
      ρ.M.rel ((sup_map_matrix v fun i => sub_shifted_pair ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨path_x.zero_2, 0⟩))
        (pow σ (ρ.K ⟨path_x.zero_2, 0⟩)) := by
  let val : Tag {y : path_x Nat_index_type // y.shift_admissible_point} →o Tag (path_x Nat_index_type) := tag_morphism Subtype.val
  let indicator_weighted_sum_circuit_complexity_encoding : Tag {y : path_x Nat_index_type // y.shift_admissible_point} →o Tag (path_x Nat_index_type) := tag_morphism fun y => y.1.move g
  let k₀ : Tag {y : path_x Nat_index_type // y.shift_admissible_point} := ⟨⟨path_x.zero_2, (zero_step_function ∅).1⟩, 0⟩
  have steps := mixed_sub_approximation_convergence.equiv_preserves_matrix_sup v fun i => (ρ.pull val val).rel_eq_2 (ρ.pull indicator_weighted_sum_circuit_complexity_encoding indicator_weighted_sum_circuit_complexity_encoding) k₀
    (fun y => ⟨truncated_shift (x i) y, translation_preserves (hx i) y⟩) 0 (b i)
  have T_r_determine_point := relation_data_indexed_norm_entropy_fiber.simulation.rel_scaled_via_approx (c := 1) (fun b a m => (h.move (val ∘ b) (val ∘ a) m g (fun k => (b k).c.2)
    (fun i => (a i).c.2) hg).trans (one_mul _).symm) steps (mixed_sub_approximation_convergence.equiv_at_K_power k₀)
  rw [ENNReal.coe_one, one_mul] at T_r_determine_point
  refine Eq.trans ?_ T_r_determine_point
  change _ = ρ.M.rel ((sup_map_matrix v fun i => ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨path_x.zero_2.move g, 0⟩ (fun y => (truncated_shift (x i) y).move g) 0 (b i)) ⊔
    pow σ (ρ.K ⟨path_x.zero_2.move g, 0⟩)) (pow σ (ρ.K ⟨path_x.zero_2.move g, 0⟩))
  simp only [move_zero_eq_zero, ← translation_commutes_with_move]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.step_function_valuation
