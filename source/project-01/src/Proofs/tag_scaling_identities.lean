module

public import Proofs.flat_instance_energy_weight

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.scaling_tag_identities

variable {C R A B : Type}

theorem tag_double_projection_is_identity (a : Tag C) : a.int_neg_primrec.int_neg_primrec = a := by simp [Tag.int_neg_primrec]

theorem norm_double_wrap_eq_norm (r : finite_gen_and_algebraic_trivial C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) : r.swap_2.swap_2.N b a m = r.N b a m := by
  rw [norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec, norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec, Matrix.transpose_transpose]
  congr 1 <;> funext _ <;> exact tag_double_projection_is_identity _

theorem norm_implies_wrapped_norm {r : finite_gen_and_algebraic_trivial C R} {τ t₀ : R} (h : r.monotone_in_tau τ t₀) : r.swap_2.rmk_monotone_in_element τ t₀ := by
  intro ι κ _ _ b a m c
  rw [norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec, norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec]
  convert h (Tag.int_neg_primrec ∘ a) (Tag.int_neg_primrec ∘ b) m.transpose (-c) using 2 <;> funext o <;> cases o <;> rfl

theorem up_commutes_with_scaling_tag_identities (e : weighted_family A) (c : ℝ) : (e.up c).swap_2 = e.swap_2.up c := rfl

theorem up_interaction (e : weighted_family A) (c t : ℝ) : (e.up c).loc_scale t = (e.loc_scale t).up (t * c) := by
  simp only [weighted_family.up, weighted_family.loc_scale, mul_add]
  rfl

theorem scale_scale_mul (e : weighted_family A) (s t : ℝ) : (e.loc_scale s).loc_scale t = e.loc_scale (t * s) := by
  simp only [weighted_family.loc_scale, smul_smul, mul_assoc]

theorem mul_distributes (e : weighted_family A) (f : weighted_family B) (t : ℝ) : (e.mul f).loc_scale t = (e.loc_scale t).mul (f.loc_scale t) := by
  simp only [weighted_family.loc_scale, weighted_family.mul, mul_add]
  congr 1 <;> funext l <;> cases l <;> rfl

theorem up_mul_adds_scalars_scaling_tag_identities_2 (e : weighted_family A) (f : weighted_family B) (c d : ℝ) : (e.up c).mul (f.up d) = (e.mul f).up (c + d) := by
  simp only [weighted_family.up, weighted_family.mul]
  congr 1
  ring

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.scaling_tag_identities
