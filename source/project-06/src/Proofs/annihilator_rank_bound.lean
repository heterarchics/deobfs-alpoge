import Proofs.submodule_distance_ratio
import Proofs.graded_ideal_witt_constructions
import Proofs.witt_vector_evaluation_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ℤ}

theorem eval_bounded_by_dual_annihilator (x : boolean_formula (move_type ι V)) :
    x.eval (zmod_to_submodule p dep N y) ≤ (submodule_from_lattice p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (zmod_to_submodule p dep N y) ⊔ x'.eval (zmod_to_submodule p dep N y) ≤ (submodule_from_lattice p dep N y x ⊓ submodule_from_lattice p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (zmod_to_submodule p dep N y) ⊓ x'.eval (zmod_to_submodule p dep N y) ≤ (submodule_from_lattice p dep N y x ⊔ submodule_from_lattice p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem map_subtype_le_ideal (x : boolean_formula (move_type ι V)) :
    (submodule_from_lattice p dep N y x).map (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).subtype ≤
      coannihilator_map_to_series p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N (x.eval (zmod_to_submodule p dep N y)) := by
  have h := coannihilator_order_reversing.1 (eval_bounded_by_dual_annihilator (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (submodule_from_lattice p dep N y x).dualAnnihilator =
      dual_annihilator_of_submodule p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N ((submodule_from_lattice p dep N y x).map (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).subtype) := by
    rw [dual_annihilator_of_submodule, Submodule.comap_map_eq_of_injective (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).injective_subtype]
  rw [e, coannihilator_galois_upper]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]

theorem finrank_bound_by_annihilator {b : Submodule K (filtration_dual p dep K N)} {F : computable_with_exp_bound K dep} {z : tree_truncation_data p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 θ, F * Q ∈ coannihilator_map_to_series p dep K N b) :
    (Module.finrank K (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 θ) : ℝ) ≤ relative_rank_complement (dual_annihilator_of_submodule p dep K N (comap_submodule_graded_ideal_witt_constructions dep K z (indicator_function_graded_ideal_witt_constructions Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [indicator_function_graded_ideal_witt_constructions]
  have := coannihilator_disjoint_dim_bound (a := dual_annihilator_of_submodule p dep K N (comap_submodule_graded_ideal_witt_constructions dep K z (indicator_function_graded_ideal_witt_constructions Finset.univ) θ)) (b := b)
    (M := (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 θ).map (LinearMap.mulLeft K F)) (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
      rw [coannihilator_galois_upper, h1, Submodule.disjoint_def]
      rintro _ ⟨Q, hQ, rfl⟩ ⟨h2, -⟩
      have h3 : sqrt_eight_lambda_eta dep K z Q ∈ weight_gt_submodule p dep K 1 θ := eval_divisibility_cancellation hF h2
      have h4 := shift_preserves_weighted_ideal_membership (fun _ => zero_le_one) z hQ
      have h5 : sqrt_eight_lambda_eta dep K z Q = 0 := by
        by_contra reduction_coordinate_height_dichotomy
        obtain ⟨a, ha⟩ := support_nonempty.2 reduction_coordinate_height_dichotomy
        exact lt_asymm (mem_open_superlevel_iff.1 h3 a ha) (mem_open_sublevel_iff.1 h4 a ha)
      have h7 := teichmuller_add_composition (-z) z Q
      rw [h5, map_zero, neg_add_cancel, teichmuller_zero_is_identity_graded_ideal_witt_constructions] at h7
      simp [show Q = 0 from h7])
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at this
  rw [relative_rank_complement, le_sub_iff_add_le]
  exact_mod_cast this
end

theorem atom_eval_equals_height {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} (v : V) (θ : ℝ) :
    (boolean_formula.atom (move_type.t v Finset.univ θ) : boolean_formula (move_type ι V)).eval (zmod_to_submodule p dep N y) =
      dual_annihilator_of_submodule p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N (comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y v)) (indicator_function_graded_ideal_witt_constructions Finset.univ) (θ * N)) :=
  rfl

theorem dimension_ratio_bound_public : dimension_ratio_bound := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (θ * N),
      F * Q ∈ coannihilator_map_to_series p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N (x'.eval (zmod_to_submodule p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).subtype) hA
    exact map_subtype_le_ideal x' hm
  have key := finrank_bound_by_annihilator (N := N) (b := x'.eval (zmod_to_submodule p dep N y)) (θ := θ * N) hF hb
  rw [← atom_eval_equals_height (N := N) (y := y) v θ] at key
  rw [height_data_distance]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end bounded_height_framework.hilbert_nullstellensatz_core
