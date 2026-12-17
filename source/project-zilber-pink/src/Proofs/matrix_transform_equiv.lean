module

public import Proofs.truncated_shift_branching

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.mixed_sub_approximation_convergence
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

variable {r : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)} {I : Finset Nat_index_type} {A : indexed_extension_data r I}
  {ι σ : Type} [Fintype ι] [Fintype σ]

theorem rel_equiv_under_matrix_transform (ρ : relation_data_indexed_norm_entropy_fiber r) (ρ' : relation_data_indexed_norm_entropy_fiber A.r) (v : Matrix σ ι ℚ) {x : ι → path_x Nat_index_type}
    (hx : ∀ i, is_valid_indexed_element I (x i))
    (b : ι → ℝ) : ρ'.M.rel ((growth_from_cols v fun i => mixed_sub ρ' (x i) 0 (b i)) ⊔ pow σ (kernel_sub ρ'))
      (pow σ (kernel_sub ρ')) =
      ρ.M.rel ((growth_from_cols v fun i => sub_shifted_pair ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨path_x.integrable_zero_2, 0⟩))
        (pow σ (ρ.K ⟨path_x.integrable_zero_2, 0⟩)) := by
  let hom {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
    ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩
  let val := hom (Subtype.val (p := is_valid_indexed_element I))
  let A_factorial_bound := hom fun y : Subtype (is_valid_indexed_element I) => A.pc y
  let fr := hom fun y : Subtype (is_valid_indexed_element I) => A.pr y
  let k₀ : Tag (Subtype (is_valid_indexed_element I)) := ⟨⟨_, constant_is_step_function I⟩, 0⟩
  have joint_condition_transfer := relation_data_indexed_norm_entropy_fiber.relation_structure.rel_scaled_via_approx (c := 1) (fun b a m => (A.agree (val ∘ b) (val ∘ a) m
    (fun k => (b k).c.2) fun i => (a i).c.2).trans (one_mul _).symm)
    (matrix_weighted_sup v fun i => (ρ.pull val val).compatibility_of_under_morphism (ρ'.pull A_factorial_bound fr) k₀
      (fun y => ⟨supported_smul (x i) y, (hx i).supported_smul y⟩) 0 (b i)) (const_pow_x k₀)
  rwa [ENNReal.coe_one, one_mul] at joint_condition_transfer

theorem step_function_compatibility {ρ : relation_data_indexed_norm_entropy_fiber r} (m : step_readability_data ρ) (ρ' : relation_data_indexed_norm_entropy_fiber A.r) (v : Matrix σ ι ℤ)
    {x : ι → path_x Nat_index_type}
    (hx : ∀ i, is_valid_indexed_element I (x i)) (β₀ : ι → ℝ) (β : ℝ) :
    finite_strict_complete_distance.theta_log_map (weighted_sup_of_submodules v fun i => (m.F (x i)).step (β - β₀ i)) =
      approximation_weight ρ' (v.map (↑)) x β₀ β := by
  simp only [m.step _ (hx _).1]
  rw [integer_matrix_read_rel_to_real m.W le_sup_right v (fun i => comparison_via_construction ρ _ _ _ _) fun i => by
    simpa only [eval_zero_eq_default] using rho_upper_bound_mixed_sub_approximation_convergence ρ ⟨path_x.integrable_zero_2, 0⟩ (supported_smul (x i)) 0 (β - β₀ i),
    approximation_weight, min_remainder, rel_equiv_under_matrix_transform ρ ρ' _ hx]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.mixed_sub_approximation_convergence
