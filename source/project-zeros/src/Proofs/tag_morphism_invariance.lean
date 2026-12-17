module

public import Proofs.step_function_valuation
public import Proofs.bounded_lattice_norm_limit
import Proofs.submodule_valuation_norm

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.step_function_valuation
open matroid_structure_entropy_decomposition_determinant_4.Sub

def tag_morphism {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
  ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem relation_invariance_under_permutation {r : tagged_rmk (path_x Nat_index_type) (path_x Nat_index_type)} (h : rank_function_axioms r) (ρ : relation_data_indexed_norm_entropy_fiber r)
    {ι σ : Type} [Fintype ι] [Fintype σ] (v : Matrix σ ι ℚ) {x : ι → path_x Nat_index_type}
    (hx : ∀ i, (x i).filtration_data_field_galois_approximation) (b : ι → ℝ) {g : Equiv.Perm (coordinate_function_space Nat_index_type)} (hg : is_renaming_perm g) :
    ρ.M.rel ((pi_indexed_submodule v fun i => sub_unit_eval ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨path_x.zero_2, 0⟩))
        (pow σ (ρ.K ⟨path_x.zero_2, 0⟩)) =
      ρ.M.rel ((pi_indexed_submodule v fun i => sub_unit_eval ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨path_x.zero_2, 0⟩))
        (pow σ (ρ.K ⟨path_x.zero_2, 0⟩)) := by
  let P := {y : path_x Nat_index_type // y.filtration_data_field_galois_approximation}
  let f₁ : P → path_x Nat_index_type := Subtype.val
  let f₂ : P → path_x Nat_index_type := fun y => y.1.move g
  let ρ₂ := ρ.pull (tag_morphism f₂) (tag_morphism f₂)
  let z : Tag P := ⟨⟨path_x.zero_2, (constant_is_step_function ∅).1⟩, 0⟩
  let γ : ι → ℝ → P := fun i y => ⟨supported_smul (x i) y, step_function_shift_preserves_property (hx i) y⟩
  have hc := relation_data_indexed_norm_entropy_fiber.submodule_correspondence.rel_scaled_via_approx (c := 1) (by
      intro _ _ _ _ b a m; rw [one_mul]
      exact h.move (Tag.map f₁ ∘ b) (Tag.map f₁ ∘ a) m g (fun k => (b k).c.2) (fun i => (a i).c.2)
        hg)
    (mixed_sub_approximation_convergence.matrix_weighted_sup v fun i =>
      relation_data_indexed_norm_entropy_fiber.compatibility_of_under_morphism (ρ.pull (tag_morphism f₁) (tag_morphism f₁)) ρ₂ z (γ i) 0 (b i)) (mixed_sub_approximation_convergence.const_pow_x z)
  have e₁ (i : ι) : ρ₂.step_indicator_diff_orthogonal_pair_lattice_steps z (γ i) 0 (b i) = sub_unit_eval ρ ((x i).move g) 0 (b i) :=
    congrArg₂ (fun t γ => ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨t, 0⟩ γ 0 (b i)) (move_zero_fixed g) (funext (move_commutes_with_eval _ _ · |>.symm))
  have e₂ : ρ₂.K z = ρ.K ⟨path_x.zero_2, 0⟩ := congrArg (fun t => ρ.K ⟨t, 0⟩) (move_zero_fixed g)
  simp only [ENNReal.coe_one, one_mul, e₁, e₂] at hc
  exact hc

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.step_function_valuation
