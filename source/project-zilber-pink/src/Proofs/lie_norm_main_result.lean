import Proofs.smoothness_elimination_density
import Proofs.bordered_matrix_killing_form

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.lie_algebra_main
open Matrix group_action_analytic_solution group_action_analytic_solution.polynomial_data_structure group_action_analytic_solution.bordered_matrix_and_killing_form W

theorem lie_def_norm_eq (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) : derivation_as_end D = c.N := by
  let R := re_part_linear_map D.n ∘ₗ c.B.mulVecLin.restrictScalars ℝ
  have inj : Function.Injective R := fun v w e => c.op.2.2.2.1 (by
    rw [← (pp_from_eigenvalue (mulvec_KB_eq_neg_I_smul c v)).2, ← (pp_from_eigenvalue (mulvec_KB_eq_neg_I_smul c w)).2]
    exact congrArg _ e)
  have t_is_divisible_by_p : LinearMap.range R = Lie.pp D.L D.y₀ := le_antisymm (by rintro _ ⟨v, rfl⟩; exact (pp_from_eigenvalue (mulvec_KB_eq_neg_I_smul c v)).1) fun b hb => by
    obtain ⟨w, hw⟩ := bordered_matrix_and_killing_form.matrix_image c hc ce (Lie.evaluated_family_in_kernel D.L D.y₀ b)
    exact ⟨w, by show re_part_linear_map _ (c.B *ᵥ w) = b; rw [hw, pm_fixes_neg_I_eigenvector (pp_complex_eigenvalue hb), Lie.evaluated_family_in_kernel, re_part_of_embedded]⟩
  have := LinearMap.finrank_range_of_inj inj
  rw [t_is_divisible_by_p, (hc _ D.L D.y₀ D.mem).2.2.2.2.1, finrank_real_of_complex, Module.finrank_fin_fun] at this
  exact Nat.eq_of_mul_eq_mul_left two_pos this

theorem lie_main_result (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (matrix_entry_bound_conjTranspose : domain_topology_conditions) : m_def_5 := by
  intro D
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  have hN := lie_def_norm_eq hc ce c
  have inj : Set.InjOn (D.co D.y₀) D.X := fun x hx y hy e => by
    rw [← (c.bij.2 x hx).2.1, ← (c.bij.2 y hy).2.1,
      c.op.2.2.2.1 ((c.bij.2 x hx).2.2.trans (e.trans (c.bij.2 y hy).2.2.symm))]
  refine ⟨⟨fun i => c.B *ᵥ Pi.basisFun ℂ _ (i.cast hN), ((Pi.basisFun ℂ _).linearIndependent.comp _ (Fin.cast_injective hN)).map'
    c.B.mulVecLin (LinearMap.ker_eq_bot.2 c.op.2.2.2.1), fun i => pm_fixes_neg_I_eigenvector (mulvec_KB_eq_neg_I_smul c _)⟩, inj, fun β hβ => ?_⟩
  choose w hw using fun i => bordered_matrix_and_killing_form.matrix_image c hc ce (β i)
  have h_pow_le_mul : ∀ v, c.B *ᵥ Fintype.linearCombination ℂ w v = ∑ i, v i • β i := fun v => by
    simp only [Fintype.linearCombination_apply, mulVec_sum, mulVec_smul, hw, hβ.2]
  let T := (LinearMap.linearEquivOfInjective (Fintype.linearCombination ℂ w) (fun v v' e =>
    hβ.1.fintypeLinearCombination_injective (((h_pow_le_mul v).symm.trans (congrArg _ e)).trans (h_pow_le_mul v'))) (by simp [hN])).toContinuousLinearEquiv
  have h_matrix_vec_eq_sum : ∀ v, c.B *ᵥ T v = ∑ i, v i • β i := h_pow_le_mul
  have e1 : ∀ v, T v ∈ c.Ω → D.co D.y₀ (c.pt (T v)) = ∑ i, v i • β i := fun v boolean_component_weight => by
    rw [← (c.bij.2 _ (c.bij.1 _ boolean_component_weight).1).2.2, (c.bij.1 _ boolean_component_weight).2, h_matrix_vec_eq_sum]
  have hO : saturation_set D β = T ⁻¹' c.Ω := Set.ext fun v => ⟨fun ⟨y, hy, e⟩ => by
    rw [Set.mem_preimage, ← c.op.2.2.2.1 ((c.bij.2 y hy).2.2.trans (e.trans (h_matrix_vec_eq_sum v).symm))]
    exact (c.bij.2 y hy).1, fun boolean_component_weight => ⟨_, (c.bij.1 _ boolean_component_weight).1, e1 v boolean_component_weight⟩⟩
  rw [hO]
  refine ⟨c.op.1.preimage T.continuous, c.op.2.1.linear_preimage (T.toLinearMap.restrictScalars ℝ),
    T.antilipschitz.isBounded_preimage c.op.2.2.1, (c.analytic.1.continuousOn.comp T.continuous.continuousOn fun _ h => h).congr
      fun v boolean_component_weight => ?_, fun y => T.symm (c.cd y), T.symm.continuous.comp_continuousOn c.analytic.2, fun y hy => ?_⟩
  · rw [scaled_y0, ← e1 v boolean_component_weight]
    exact inj.leftInvOn_invFunOn (c.bij.1 _ boolean_component_weight).1
  · rw [← h_matrix_vec_eq_sum, T.apply_symm_apply, (c.bij.2 y hy).2.2]

end almost_complex_lattice_automorphic.smoothness_elimination_density.lie_algebra_main
