module

public import Proofs.valuation_sub_level_sets
import Proofs.unit_lattice_valuation
import Proofs.submodule_smul_properties

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {Q : path_x N → Prop} {J f : functional_on_states_type N} {Δ : ℕ → functional_on_states_type N}

theorem existence_of_tangent_cover (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ) (hf : is_upper_bound_valuation Q J f) : Nonempty (valuation_data_entropy_decomposition_determinant_2 Q f) :=
  (hf.construct_weighted_sum_instance hQ h).real_structure_nonempty_matroid_realization_existence_3.map is_upper_bound_valuation.instance_unit_lattice_valuation

namespace valuation_data_entropy_decomposition_determinant_2
variable (R : valuation_data_entropy_decomposition_determinant_2 Q f) (hQ : closed_property Q)
theorem unit_in_M {x : path_x N} (hx : Q x) : R.U x ∈ R.T.L Unit := by
  simpa only [ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
private theorem shift_evaluates_to_theta {x : path_x N} (hx : Q x) (hf : entropy_admissibility Q f) (ϑ : ℝ) :
    R.T.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.T.power_2 (-ϑ) (R.U x)) = ϑ := by
  have := R.value (zeta_function_structure.const_map_witt_vector_valuation_filtration_2 (fun _ : Unit => x) fun _ => ϑ) (zeta_function_structure.satisfies_of_family (fun _ => hx) _)
  rw [hf.diag _ _ fun _ => hx, Fintype.sum_unique] at this
  simpa only [zeta_function_structure.const_map_witt_vector_valuation_filtration_2, matroid_structure_entropy_decomposition_determinant_2.Sub.one_matrix_is_id] using this
private theorem d_rt_to_eq_sup {x x' : path_x N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.T.power_2 (-β) (R.U x) ⊔ R.T.power_2 (-β') (R.U x')) = f (zeta_function_structure.computable_binary_composition_computable_function_closure_5 x β x' β') := by
  rw [← R.value _ (zeta_function_structure.pair_preserves_property_Q_basis_system_property_preservation hx hx' β β'), matroid_structure_entropy_decomposition_determinant_2.Sub.bool_matrix_decomposition]
  exact congrArg _ (congrArg₂ _ (matroid_structure_entropy_decomposition_determinant_2.Sub.one_is_id _).symm (matroid_structure_entropy_decomposition_determinant_2.Sub.one_is_id _).symm)
theorem rel_toReal_equals_f_minus_theta {x x' : path_x N} (hx : Q x) (hx' : Q x') (hf : entropy_admissibility Q f) (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.power_2 (-ϑ) (R.U x'))).toReal = f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) - ϑ := by
  have := R.d_rt_to_eq_sup hx hx' 0 ϑ
  rw [neg_zero, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (R.mem x hx)] at this
  rw [ring_like_structure_on_relation.rel_toReal (R.unit_in_M hx) (ring_like_structure_on_relation.eval_of_le_member_in_le _ (R.unit_in_M hx')), this, R.shift_evaluates_to_theta hx' hf]
  rfl
private theorem rel_shifted_point_formula {x x' : path_x N} (hx : Q x) (hx' : Q x') (hf : entropy_admissibility Q f) (r : ℝ) :
    valued_lattice.rel (⟨_, R.unit_in_M hx⟩ : R.T.L Unit) (shifted_valued_lattice.shift r ⟨_, R.unit_in_M hx'⟩) = f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' r) - r := by
  have e : (shifted_valued_lattice.shift r ⟨_, R.unit_in_M hx'⟩ : R.T.L Unit) = ⟨_, ring_like_structure_on_relation.eval_of_le_member_in_le (-r) (R.unit_in_M hx')⟩ :=
    Subtype.ext ((R.T.h_power_shift (-r) ⟨_, R.unit_in_M hx'⟩).trans (by rw [neg_neg]; rfl)).symm
  have := valued_lattice.val_add_lattice (⟨_, R.unit_in_M hx⟩ : R.T.L Unit) ⟨_, ring_like_structure_on_relation.eval_of_le_member_in_le (-r) (R.unit_in_M hx')⟩
  rw [← R.rel_toReal_equals_f_minus_theta hx hx' hf, ring_like_structure_on_relation.rel_toReal (R.unit_in_M hx) (ring_like_structure_on_relation.eval_of_le_member_in_le _ (R.unit_in_M hx')), e, valued_lattice.rel]
  exact sub_eq_sub_iff_add_eq_add.2 this.symm
private theorem integrability_on_positive_reals_tangent_valuation_rate_functionals {x x' : path_x N} (hx : Q x) (hx' : Q x') (hf : entropy_admissibility Q f) {d : ℝ}
    (h : ∀ r, f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' r) - r ≤ gaussian_truncated_expectation d r) : IntegrableOn (fun r =>
      valued_lattice.rel (⟨_, R.unit_in_M hx⟩ : R.T.L Unit) (shifted_valued_lattice.shift r ⟨_, R.unit_in_M hx'⟩)) (Set.Ioi 0) := by
  simp only [R.rel_shifted_point_formula hx hx' hf]
  refine integrable_on_positive_reals_by_domination (fun r r' hr => ?_) (fun r => sub_nonneg.2 (hf.shifted_pair_fst_bound hx hx' r)) h
  simp only [← R.rel_toReal_equals_f_minus_theta hx hx' hf]
  exact ENNReal.toReal_mono (ring_like_structure_on_relation.rel_finite_on_level_set (R.unit_in_M hx) (ring_like_structure_on_relation.eval_of_le_member_in_le _ (R.unit_in_M hx')))
    (R.T.rel_antimono_right _ (ring_like_structure_on_relation.shift_antitone_in_t (neg_le_neg hr) (R.mem x' hx')))
include hQ in
theorem existence_of_zero_tangent_under_bound (hf : entropy_admissibility Q f)
    (hp : ∀ I x x' ϑ, Q x → Q x' → path_x.comparable_admissible_path_inner_product I x x' →
      f (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) ≤ ϑ + gaussian_truncated_expectation (path_x.distance_x I x x') ϑ) {x : path_x N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.U x) = 0 := by
  have e : (shifted_valued_lattice.base : R.T.L Unit) = ⟨_, R.unit_in_M hQ.zero⟩ :=
    Subtype.ext ((matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id _).trans R.U_zero.symm)
  refine ⟨⟨⟨_, R.unit_in_M hx⟩, fun s hs => ?_, ?_, ?_⟩, rfl, ?_⟩
  · have := ring_like_structure_on_relation.shift_antitone_in_t (neg_nonpos.2 hs) (R.mem x hx)
    rwa [ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (R.mem x hx), R.T.h_power_shift (-s) ⟨_, R.unit_in_M hx⟩, neg_neg] at this
  · exact e ▸ R.integrability_on_positive_reals_tangent_valuation_rate_functionals hx hQ.zero hf fun r => (hQ.pairing_bound_from_hypothesis hp hx r).1
  · exact e ▸ R.integrability_on_positive_reals_tangent_valuation_rate_functionals hQ.zero hx hf fun r => (hQ.pairing_bound_from_hypothesis hp hx r).2
  · simpa only [neg_zero, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (R.mem x hx)] using R.shift_evaluates_to_theta hx hf 0
include hQ in
theorem congruence_one_map_shift (h : entropy_axioms_full Q J Δ) (hf : is_upper_bound_valuation Q J f) {x : path_x N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.U x) = 0 :=
  R.existence_of_zero_tangent_under_bound hQ hf.f_is_additive (hf.shifted_pair_snd_bound h) hx
include hQ in
private theorem sup_shift_composite_equals_f {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure N ρ κ)
    (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    R.T.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.T.shift_join φ (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image s.v fun i => R.T.power_2 (-s.β i) (R.U (s.x i)))) = f (s.shift_join φ) := by
  rw [← R.value _ (zeta_function_structure.solution_satisfies_property hQ.zero hx φ), ring_like_structure_on_relation.shift_join, ring_like_structure_on_relation.eval_commutes_with_pow _ (R.U_zero ▸ R.mem _ hQ.zero),
    ← matroid_structure_entropy_decomposition_determinant_2.Sub.one_matrix_pow, ← matroid_structure_entropy_decomposition_determinant_2.Sub.from_cols_decomp]
  congr 2
  funext i
  cases i <;> simp [zeta_function_structure.shift_join, R.U_zero]
include hQ in
theorem scaling_preserves_tangent_sup {infinite_place_coefficient_data : Type} (x x' : infinite_place_coefficient_data → path_x N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = path_x.zero_2 ∧ x' a = path_x.zero_2) (c : ℝ)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinite_place_coefficient_data) (β : κ → ℝ),
      has_standard_column_property v → f ⟨v, fun i => x' (a i), fun i => c * β i⟩ = c * f ⟨v, fun i => x (a i), β⟩) (hc : 0 < c)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (boolean_component_weight : surjective_pair_condition v) (a : κ → infinite_place_coefficient_data) (β : κ → ℝ) :
    R.T.tonorm_structure_entropy_decomposition_determinant.atom_2 (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => R.T.power_2 (c * β i) (R.U (x' (a i)))) =
      c * R.T.tonorm_structure_entropy_decomposition_determinant.atom_2 (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => R.T.power_2 (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨a₀, h₀, h₀'⟩ := z
  have hL := R.T.tonorm_structure_entropy_decomposition_determinant.span_target_in_B boolean_component_weight fun i => ring_like_structure_on_relation.eval_of_le_member_in_le (β i) (R.unit_in_M (hx (a i)))
  have hL' := R.T.tonorm_structure_entropy_decomposition_determinant.span_target_in_B boolean_component_weight fun i => ring_like_structure_on_relation.eval_of_le_member_in_le (c * β i) (R.unit_in_M (hx' (a i)))
  refine tendsto_nhds_unique ((ring_like_structure_on_relation.degree_continuous_at_top hL').comp (tendsto_id.const_mul_atTop hc))
    (((ring_like_structure_on_relation.degree_continuous_at_top hL).const_mul c).congr fun φ => ?_)
  have h₁ := R.sup_shift_composite_equals_f hQ ⟨v, fun i => x (a i), fun i => -β i⟩ (fun i => hx _) φ
  have h₂ := R.sup_shift_composite_equals_f hQ ⟨v, fun i => x' (a i), fun i => -(c * β i)⟩ (fun i => hx' _) (c * φ)
  have h₃ := e (Matrix.fromCols v 1) (Sum.elim a fun _ => a₀) (Sum.elim (fun i => -β i) fun _ => -φ)
    (zeta_function_structure.solution_satisfies_property (s := ⟨v, fun i => x (a i), β⟩) hQ.zero (fun i => hx _) φ).2
  simp only [neg_neg] at h₁ h₂
  simp only [Function.comp_apply, id, h₁, h₂, zeta_function_structure.shift_join]
  convert h₃.symm using 5 with i i i <;> cases i <;> simp [h₀, h₀']
include hQ in
theorem exists_action_lift (hf : entropy_admissibility Q f) :
    ∃ a : R.T.group_action_on_matroid (exists_renaming_subgroup N), ∀ (g : exists_renaming_subgroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  obtain ⟨a, ha⟩ := R.T.exists_action_lift _ R.gen
    (fun (g : exists_renaming_subgroup N) (p : {x // Q x} × ℝ) => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun _ => rfl)
    (fun _ _ _ => rfl)
    (fun g _ _ _ _ v α boolean_component_weight => by
      simpa only [one_mul] using R.scaling_preserves_tangent_sup hQ (fun p : {x // Q x} => p.1) (fun p => p.1.move g.1)
        (fun p => p.2) (fun p => hQ.move p.2 g.2) ⟨⟨_, hQ.zero⟩, rfl, path_x.move_zero_eq_zero _⟩ 1
        (fun v a β boolean_component_weight => by
          simpa only [one_mul] using! hf.move ⟨v, fun i => (a i).1, β⟩ g.1 ⟨fun i => (a i).2, boolean_component_weight⟩ g.2)
        one_pos v boolean_component_weight (fun i => (α i).1) fun i => (α i).2)
    ⟨(⟨_, hQ.zero⟩, 0), (ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (R.mem _ hQ.zero)).trans R.U_zero, fun g => by
      simp only [path_x.move_zero_eq_zero]
      exact (ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (R.mem _ hQ.zero)).trans R.U_zero⟩
    fun t p => ⟨(p.1, t + p.2), ring_like_structure_on_relation.power_additive_equiv _ _ (R.mem _ p.1.2),
      fun g => ring_like_structure_on_relation.power_additive_equiv _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩
  refine ⟨a, fun g x hx => ?_⟩
  simpa only [ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (R.mem _ hx), ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (R.mem _ (hQ.move hx g.2))] using ha g (⟨x, hx⟩, 0)

section Scalar
variable {q : ℤ} {t : ℝ}
  (H : ∀ s : zeta_function_structure N Unit Bool, s.valid_basis_conditions Q → (s.column_update true q t).valid_basis_conditions Q → f (s.column_update true q t) = f s)
include H
private theorem smul_invariance_of_sup_shift {x x' : path_x N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.T.power_2 (-β) (R.U x) ⊔ (R.T.power_2 (-(β' + t)) (R.U x')).smul q) =
      R.T.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.T.power_2 (-β) (R.U x) ⊔ R.T.power_2 (-β') (R.U x')) := by
  have hs := zeta_function_structure.pair_preserves_property_Q_basis_system_property_preservation hx hx' β β'
  have hs' : ((zeta_function_structure.computable_binary_composition_computable_function_closure_5 x β x' β').column_update true q t).valid_basis_conditions Q := ⟨hs.1, fun _ => ⟨false, fun _ => rfl⟩⟩
  rw [R.d_rt_to_eq_sup hx hx', ← H _ hs hs', ← R.value _ hs', matroid_structure_entropy_decomposition_determinant_2.Sub.bool_matrix_decomposition, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_smul_eq_map, ← matroid_structure_entropy_decomposition_determinant_2.Sub.smul_one_matrix_eq_map]
  simp [zeta_function_structure.column_update, zeta_function_structure.computable_binary_composition_computable_function_closure_5, matroid_structure_entropy_decomposition_determinant_2.Sub.one_is_id]
include hQ
private theorem eval_bound_under_predicate {x : path_x N} (hx : Q x) : R.T.good_shift_structure q t (R.U x) := by
  have hC := R.mem x hx
  have hL := R.unit_in_M hx
  have hA := ring_like_structure_on_relation.int_smul_preserves_chain q (R.T.power_in_span (-t) _ hC)
  have h₁ : (R.T.power_2 (-t) (R.U x)).smul q ≤ R.U x := by
    have e := R.smul_invariance_of_sup_shift H hx hx 0 0
    rw [neg_zero, zero_add, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hC, sup_idem, sup_comm] at e
    exact le_sup_left.trans (ring_like_structure_on_relation.eq_of_le_and_rank_le_shift_lift_convexity hL
      (R.T.map_sup_mem _ _ (ring_like_structure_on_relation.eval_of_le_member_in_le _ hL) _ hL) le_sup_right e.le).ge
  have h₂ : R.U x ≤ (R.T.power_2 (-t) (R.U x)).smul q := ring_like_structure_on_relation.le_of_forall_shift_le hC hA fun φ => by
    have e := R.smul_invariance_of_sup_shift H hQ.zero hx (-φ) 0
    rw [neg_neg, neg_zero, zero_add, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hC, R.U_zero, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id R.T.o, sup_comm,
      sup_comm _ (R.U x)] at e
    exact le_sup_left.trans (ring_like_structure_on_relation.eq_of_le_and_rank_le_shift_lift_convexity (ring_like_structure_on_relation.shift_maps_into_level_set φ hA) (ring_like_structure_on_relation.shift_maps_into_level_set φ hC)
      (sup_le_sup_right h₁ _) e.ge).ge
  refine ⟨hC, ?_⟩
  nth_rw 2 [le_antisymm h₂ h₁]
  rw [ring_like_structure_on_relation.int_smul_commute_with_op _ _ (R.T.power_in_span _ _ hC), ← ring_like_structure_on_relation.power_additive_equiv _ _ hC, add_neg_cancel, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hC]
private theorem smul_eq_transformed_eval {ι : Type} [Fintype ι] {S : R.T.Sub ι} (hS : S ∈ R.T.C ι) : S.smul q = R.T.power_2 t S :=
  ((R.U_zero ▸ R.eval_bound_under_predicate hQ H hQ.zero : R.T.good_shift_structure q t R.T.o).is_q_t_of_mem_C R.gen
    (fun p => (R.eval_bound_under_predicate hQ H p.1.2).power_2 p.2) hS).eq
end Scalar
end valuation_data_entropy_decomposition_determinant_2
theorem valuation_data_entropy_decomposition_determinant_2.action_is_finite {ℓ : ℕ} (hℓ : ℓ.Prime) (R : valuation_data_entropy_decomposition_determinant_2 Q (Δ ℓ)) (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ) :
    R.T.scalar_map_padic_val_property ℓ :=
  ring_like_structure_on_relation.prime_implies_shift_lift_convexity_2 (fun _ hS => R.smul_eq_transformed_eval hQ (fun s => h.limit_of_primewise_limit.prime ℓ hℓ s true) hS) hℓ
theorem valuation_data_entropy_decomposition_determinant_2.general_property_transfer (R : valuation_data_entropy_decomposition_determinant_2 Q J) (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ) : R.T.scalar_map_trivial_property := by
  intro ι _ _ S hS q hq
  rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_smul_eq_map, R.smul_eq_transformed_eval hQ (fun s => h.unit s true q hq) hS, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hS]
set_option linter.unusedVariables false in
theorem is_upper_bound_valuation.norm_sub_le_of_le_padic_norm_bounds_and_embeddings (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ) (hf : is_upper_bound_valuation Q J f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure N ρ κ) (x' : κ → path_x N) (hs : s.valid_basis_conditions Q) (hx' : ∀ i, Q (x' i)) :
    f s - f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (zeta_function_structure.computable_pair_computable_function_closure_5_2 (s.x i) (x' i) 0) := by
  have := hf.f_is_additive.multi_update_subadditivity (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β
  refine sub_le_iff_le_add'.2 (this.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)))
  rw [hf.f_is_additive.pair_function_symmetry (hx' i) (hs.1 i), hf.f_is_additive.pair_function_decomposition_shift (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (zeta_function_structure.pair_preserves_property_Q_basis_system_property_preservation (hs.1 i) (hx' i) _ _)

end entropy_decomposition_determinant
