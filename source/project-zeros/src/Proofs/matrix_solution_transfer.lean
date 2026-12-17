module
public import Proofs.modular_gauss_sum_operations
public import Proofs.zmod_crt_matrix_action

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace matrix_solution_transfer

theorem transfer_solution_via_matrix : ∀ E : main_structure_spectral_character_approximation L,
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (le_self_pow_one bounded_rat_expr : ι → ℕ) [∀ i, NeZero (le_self_pow_one i)]
      [∀ i, NeZero (bounded_rat_expr i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (le_self_pow_one i)) (D : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i))
      (H : ι → product_finite_type → vec_mod_q E.w.D (E.complement_power r)),
      (r : ℝ) ≤ E.Z ^ 3 → G.det = 1 → (∀ i, E.P ^ r ∣ bounded_rat_expr i) →
      uniform_random_variable (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      uniform_random_variable (shifted_pair (fun ω i => modular_reduction_counting_independence.modular_linear_combination E G r D H i ω) (fun ω i => modular_reduction_counting_independence.modular_subtraction (X i) (D i) ω)) := by
  intro E ι _ _ r G le_self_pow_one bounded_rat_expr _ _ X D H h_cubic_identity_2 hG hD h
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hr : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
    have h' : (r : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := h_cubic_identity_2.trans ((pow_le_pow_right₀ jac_det_field (by norm_num)).trans (Nat.le_ceil _))
    exact_mod_cast h'
  have h1 := independent_family_measure.indep_equiv_map h
    (modular_reduction_counting_independence.zmod_crt_matrix_action.zmod_shift_equiv_zmod_crt_matrix_action (D := E.w.D) (le_self_pow_one := le_self_pow_one) (bounded_rat_expr := bounded_rat_expr) (Y := ι → vec_mod_q E.w.D (E.complement_power r)))
  let Φ := (AddMonoidHom.id (∀ l, vec_mod_q E.w.D (le_self_pow_one l))).prodMap
    ((modular_reduction_counting_independence.zmod_crt_matrix_action.matrix_group_hom_action E G r hD).prodMap (AddMonoidHom.id (ι → vec_mod_q E.w.D (E.complement_power r))))
  have hΦ : Function.Surjective Φ := by
    simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
    exact Function.surjective_id.prodMap
      ((modular_reduction_counting_independence.zmod_crt_matrix_action.matrix_hom_surjective_det_one E G r hD hG).prodMap Function.surjective_id)
  have h2 := h1.comp (surjective_add_hom_is_measurable Φ hΦ)
  have h3 := independent_family_measure.indep_equiv_map h2
    (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (modular_reduction_counting_independence.zmod_crt_matrix_action.combine_pair_bijective E ι hr)))
  have h4 := independent_family_measure.indep_equiv_map h3 (Equiv.prodComm _ _)
  convert h4 using 1
  funext o
  refine Prod.ext ?_ rfl
  funext i j
  simp only [modular_reduction_counting_independence.modular_linear_combination, modular_reduction_counting_independence.zmod_crt_matrix_action.matrix_hom_eval_eq E G r hD]
  rfl

end matrix_solution_transfer

end spectral_character_approximation.main_structure_spectral_character_approximation

end
