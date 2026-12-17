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

namespace modular_reduction_counting_independence

theorem evaluation_identity_modular_reduction_counting_independence (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {le_self_pow_one bounded_rat_expr : ι → ℕ}
    [∀ i, NeZero (le_self_pow_one i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (le_self_pow_one i)) (D : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i))
    (H : ι → product_finite_type → vec_mod_q E.w.D (E.complement_power r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hX : ∀ i, E.P ^ r ∣ le_self_pow_one i)
    (hD : ∀ i, E.P ^ r ∣ bounded_rat_expr i) (i : ι) :
    E.lift_to_power r (modular_matrix_action E G (modular_linear_combination E G r D H) (fun l => modular_subtraction (X l) (D l)) i) = E.matrix_transformed_family G r X i :=
  zmod_crt_matrix_action.eval_compatible_with_matrix_transform E G r X D H hr hX i

theorem preservation_of_properties_under_transform (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {le_self_pow_one bounded_rat_expr : ι → ℕ} [∀ i, NeZero (le_self_pow_one i)] [∀ i, NeZero (bounded_rat_expr i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (le_self_pow_one i))
    (D : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i)) (H : ι → product_finite_type → vec_mod_q E.w.D (E.complement_power r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (hD : ∀ i, E.P ^ r ∣ bounded_rat_expr i) (hG : G.det = 1)
    (h : uniform_random_variable (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω))))) :
    (∀ i, uniform_random_variable (modular_subtraction (X i) (D i))) ∧ E.family_independence (modular_matrix_action E G (modular_linear_combination E G r D H) (fun l => modular_subtraction (X l) (D l))) ∧
      uniform_random_variable (fun ω => ((fun i => modular_subtraction (X i) (D i) ω), ((fun i => D i ω), (fun i => H i ω)))) ∧
      uniform_random_variable (fun ω => ((fun i => modular_subtraction (X i) (D i) ω),
        (fun i => modular_matrix_action E G (modular_linear_combination E G r D H) (fun l => modular_subtraction (X l) (D l)) i ω))) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h1 := independent_family_measure.indep_equiv_map h
    (zmod_crt_matrix_action.zmod_shift_equiv_zmod_crt_matrix_action (D := E.w.D) (le_self_pow_one := le_self_pow_one) (bounded_rat_expr := bounded_rat_expr) (Y := ι → vec_mod_q E.w.D (E.complement_power r)))
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · have hb : uniform_fiber_cardinality (((Pi.evalAddMonoidHom (fun l => vec_mod_q E.w.D (le_self_pow_one l)) i).comp
        (AddMonoidHom.fst _ ((∀ l, vec_mod_q E.w.D (bounded_rat_expr l)) × (ι → vec_mod_q E.w.D (E.complement_power r))))) :
        _ → vec_mod_q E.w.D (le_self_pow_one i)) := by
      refine surjective_add_hom_is_measurable _ fun c => ⟨(Pi.single i c, 0), ?_⟩
      simp
    exact h1.comp hb
  · let Φ := (AddMonoidHom.id (∀ l, vec_mod_q E.w.D (le_self_pow_one l))).prodMap
      ((zmod_crt_matrix_action.matrix_group_hom_action E G r hD).prodMap (AddMonoidHom.id (ι → vec_mod_q E.w.D (E.complement_power r))))
    have hΦ : Function.Surjective Φ := by
      simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
      exact Function.surjective_id.prodMap ((zmod_crt_matrix_action.matrix_hom_surjective_det_one E G r hD hG).prodMap Function.surjective_id)
    have h2 := h1.comp (surjective_add_hom_is_measurable Φ hΦ)
    have h3 := independent_family_measure.indep_equiv_map h2
      (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (zmod_crt_matrix_action.combine_pair_bijective E ι hr)))
    have h4 := independent_family_measure.indep_equiv_map h3 (zmod_crt_matrix_action.add_action_equiv (fun y : ∀ l, vec_mod_q E.w.D (le_self_pow_one l) =>
      fun i j => ∑ l, (G i l : ZMod E.top) * (((y l j).val : ℕ) : ZMod E.top)))
    have h5 := h4.comp (surjective_add_hom_is_measurable (AddMonoidHom.snd _ _) Prod.snd_surjective)
    unfold main_structure_spectral_character_approximation.family_independence
    convert h5 using 1
    funext o i j
    simp only [modular_matrix_action, modular_linear_combination, zmod_crt_matrix_action.matrix_hom_eval_eq E G r hD]
    rfl
  · convert h1 using 1
    funext o
    rfl
  · let Φ := (AddMonoidHom.id (∀ l, vec_mod_q E.w.D (le_self_pow_one l))).prodMap
      ((zmod_crt_matrix_action.matrix_group_hom_action E G r hD).prodMap (AddMonoidHom.id (ι → vec_mod_q E.w.D (E.complement_power r))))
    have hΦ : Function.Surjective Φ := by
      simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
      exact Function.surjective_id.prodMap ((zmod_crt_matrix_action.matrix_hom_surjective_det_one E G r hD hG).prodMap Function.surjective_id)
    have h2 := h1.comp (surjective_add_hom_is_measurable Φ hΦ)
    have h3 := independent_family_measure.indep_equiv_map h2
      (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (zmod_crt_matrix_action.combine_pair_bijective E ι hr)))
    have h4 := independent_family_measure.indep_equiv_map h3 (zmod_crt_matrix_action.add_action_equiv (fun y : ∀ l, vec_mod_q E.w.D (le_self_pow_one l) =>
      fun i j => ∑ l, (G i l : ZMod E.top) * (((y l j).val : ℕ) : ZMod E.top)))
    convert h4 using 1
    funext o
    refine Prod.ext rfl ?_
    funext i j
    simp only [modular_matrix_action, modular_linear_combination, zmod_crt_matrix_action.matrix_hom_eval_eq E G r hD]
    rfl

end modular_reduction_counting_independence

end spectral_character_approximation.main_structure_spectral_character_approximation

end
