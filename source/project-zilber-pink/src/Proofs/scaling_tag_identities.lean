module

public import Proofs.flat_instance_energy

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.scaling_tag_identities

variable {C R A B : Type}

theorem tag_double_unwrap_id (a : Tag C) : a.neg_2.neg_2 = a := Tag.ext rfl (neg_neg a.h)

theorem double_tag_N_eq_N (r : finite_generation_bound C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R)
    (a : ι → Tag C) (m : Matrix κ ι ℚ) : r.swap_parity_below_bound.swap_parity_below_bound.N b a m = r.N b a m := by
  simp only [matrix_norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec, Function.comp_def, tag_double_unwrap_id, Matrix.transpose_transpose]

theorem double_tag_implies {r : finite_generation_bound C R} {τ t₀ : R} (h : r.row_monotone_in_tag τ t₀) : r.swap_parity_below_bound.column_monotone_in_tag τ t₀ := by
  intro ι κ _ _ b a m x
  have e (u : R) : Tag.neg_2 ∘ (fun o : Option ι => o.elim ⟨u, x⟩ a) =
      fun o => o.elim ⟨u, -x⟩ (Tag.neg_2 ∘ a) := by
    funext o; cases o <;> rfl
  rw [matrix_norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec, matrix_norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec, e, e]
  exact h _ _ _ _

theorem up_commutes_with_scaling_tag_identities (e : weighted_family A) (c : ℝ) : (e.up c).swap_parity_below_bound = e.swap_parity_below_bound.up c := rfl

theorem eval_up_scalar_commute (e : weighted_family A) (c t : ℝ) : (e.up c).scaling t = (e.scaling t).up (t * c) := by
  simp only [weighted_family.up, weighted_family.scaling, mul_add]; rfl

theorem scale_mul (e : weighted_family A) (s t : ℝ) : (e.scaling s).scaling t = e.scaling (t * s) := by
  simp only [weighted_family.scaling, smul_smul, mul_assoc]

theorem smul_mul_smul_2 (e : weighted_family A) (f : weighted_family B) (t : ℝ) :
    (e.mul f).scaling t = (e.scaling t).mul (f.scaling t) := by
  simp only [weighted_family.scaling, weighted_family.mul, mul_add]
  congr 1 <;> funext l <;> cases l <;> rfl

theorem up_mul_adds_scalars_scaling_tag_identities_3 (e : weighted_family A) (f : weighted_family B) (c d : ℝ) :
    (e.up c).mul (f.up d) = (e.mul f).up (c + d) := by
  simp only [weighted_family.up, weighted_family.mul, add_add_add_comm]; rfl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.scaling_tag_identities
