module

public import Proofs.kernel_mixed_subobjects

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.mixed_sub_approximation_convergence
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

variable {r : finite_gen_and_algebraic_trivial (path_2 Nat_index_type) (path_2 Nat_index_type)} {I : Finset Nat_index_type} {A : indexed_extension_data r I}
  {ι σ : Type} [Fintype ι] [Fintype σ]

def tag_morphism {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
  ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem rel_equality_matrix (ρ : relation_data_indexed_norm_entropy_fiber r) (ρ' : relation_data_indexed_norm_entropy_fiber A.r) (v : Matrix σ ι ℚ) {x : ι → path_2 Nat_index_type} (hx : ∀ i, is_valid_indexed_element I (x i))
    (b : ι → ℝ) : ρ'.M.rel ((sup_map_matrix v fun i => mixed_sub ρ' (x i) 0 (b i)) ⊔ pow σ (kernel_sub ρ')) (pow σ (kernel_sub ρ')) =
      ρ.M.rel ((sup_map_matrix v fun i => sub_shifted_pair ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨path_2.zero_2, 0⟩))
        (pow σ (ρ.K ⟨path_2.zero_2, 0⟩)) := by
  let val : Tag {y // is_valid_indexed_element I y} →o Tag (path_2 Nat_index_type) := tag_morphism Subtype.val
  let ρ₀ := ρ.pull val val
  let ρ₁ := ρ'.pull (tag_morphism fun y : {y // is_valid_indexed_element I y} => A.pc y) (tag_morphism fun y : {y // is_valid_indexed_element I y} => A.pr y)
  let k₀ : Tag {y // is_valid_indexed_element I y} := ⟨⟨path_2.zero_2, zero_step_function I⟩, 0⟩
  have steps := equiv_preserves_matrix_sup v fun i => ρ₀.rel_eq_2 ρ₁ k₀ (fun y => ⟨truncated_shift (x i) y, (hx i).truncated_shift y⟩) 0 (b i)
  have := relation_data_indexed_norm_entropy_fiber.relation_structure.rel_scaled_via_approx (c := 1) (fun b a m => (A.agree (val ∘ b) (val ∘ a) m (fun k => (b k).c.2)
    fun i => (a i).c.2).trans (one_mul _).symm) steps (equiv_at_K_power k₀)
  rw [ENNReal.coe_one, one_mul] at this
  exact this

theorem step_function_identity_mixed_sub_approximation_convergence {ρ : relation_data_indexed_norm_entropy_fiber r} (m : step_readability_data ρ) (ρ' : relation_data_indexed_norm_entropy_fiber A.r) (v : Matrix σ ι ℤ) {x : ι → path_2 Nat_index_type}
    (hx : ∀ i, is_valid_indexed_element I (x i)) (β₀ : ι → ℝ) (β : ℝ) :
    finite_strict_complete_distance.r_log_bound (weighted_sup_of_submodules v fun i => (m.F (x i)).step (β - β₀ i)) = approximation_weight ρ' (v.map (↑)) x β₀ β := by
  have up : ∀ i, sub_shifted_pair ρ (x i) 0 (β - β₀ i) ≤ ρ.U ⟨path_2.zero_2, 0⟩ ⊔ ρ.K ⟨path_2.zero_2, 0⟩ := fun i => by
    simpa only [add_zero_identity_mixed_sub_approximation_convergence] using mixed_le_upper_zero_join_kernel ρ ⟨path_2.zero_2, 0⟩ (truncated_shift (x i)) 0 (β - β₀ i)
  rw [approximation_weight, approximating_set, rel_equality_matrix ρ ρ' _ hx, ← integer_matrix_read_to_real m.W le_sup_right v (fun i => k_bound_le ρ _ _ _ _) up]
  simp only [fun i => m.step (x i) (hx i).1]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.mixed_sub_approximation_convergence
