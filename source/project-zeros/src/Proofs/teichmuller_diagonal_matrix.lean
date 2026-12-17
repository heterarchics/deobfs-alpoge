module

public import Proofs.matrix_predicate_preservation
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.probabilistic_independence
public import Proofs.sum_map_equivariance
public import Proofs.step_function_symmetry
public import Proofs.matroid_filtration_valuation
public import Proofs.step_norm_seminorm

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive corner_distance_structure transported_element)

namespace preserves_diagonal_teichmuller

variable {p : ℕ} [Fact p.Prime]

theorem teichmuller_diagonal_det_is_unit {B : Type} [Fintype B] [DecidableEq B] (l : B) (t : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    IsUnit (Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))).det := by
  rw [Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self]
    exact t.isUnit.map (WittVector.teichmuller p)
  · rw [Function.update_of_ne hk]
    exact isUnit_one

theorem matrix_mul_diagonal_teichmuller_eq_update {A σ : Type} [Fintype A] [DecidableEq A] (l : A) (t : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ)
    (w : Matrix σ A (witt_vector_over_Zp p)) :
    w * Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) = teichmuller_column_update_algebraic_number_theory_minkowski_2 l t w := by
  ext α k
  rw [Matrix.mul_diagonal, teichmuller_column_update_algebraic_number_theory_minkowski_2, Matrix.of_apply]
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self, ite_eq_left rfl, mul_comm]
  · rw [Function.update_of_ne hk, ite_eq_right hk, Pi.one_apply, mul_one]

theorem unit_gives_valid_frobenius_lift {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} (u : (entropy_decomposition_determinant.module_map_teichmuller.weighted_family W.M)ˣ) :
    ∃ (Φ : W.M.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4) (hΦ : finite_strict_complete_distance.preserves_length Φ), ∀ x, transported_element hΦ x = entropy_decomposition_determinant.module_map_teichmuller.units_to_order_iso_sub u • x := by
  obtain ⟨Φ, hΦ, app⟩ := finite_strict_complete_distance.exists_hom_extending_unit_action u
  exact ⟨Φ, hΦ, fun x => step_function_structure_entropy_decomposition_determinant.ext (funext fun s => by rw [entropy_decomposition_determinant.module_map_teichmuller.map_field_element_step_eq, entropy_decomposition_determinant.module_map_teichmuller.units_action_step_commutes, app])⟩

theorem pow_decay_eventually_small (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop, c / (p : ℝ) ^ D ≤ ε :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))).eventually (ge_mem_nhds hε)

end preserves_diagonal_teichmuller

open preserves_diagonal_teichmuller in
theorem diagonal_teichmuller_preserves_predicate : preserves_diagonal_teichmuller := by
  intro p _ _ _ _ _ ξ _ _ _ _ rule _ _ _ l t
  refine ⟨teichmuller_diagonal_det_is_unit l t, fun Z I τ _ _ L a one_point_weighted_sum_probabilistic_independence_bounds hL => ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, fun ε hε => ?_⟩⟩
  obtain ⟨N, -, eventual_property_implies_finite_dim_extension⟩ := rule.normalized_transfer_map Z l one_point_weighted_sum_probabilistic_independence_bounds
  choose c hc using fun i => eventual_property_implies_finite_dim_extension (L i) (a i) t (hL i)
  obtain ⟨D, hD⟩ := ((eventually_all.2 hc).and (eventually_all.2 fun i => pow_decay_eventually_small (p := p) (c i) hε)).exists
  obtain ⟨Φ, hΦ, h_diff_at_2⟩ := unit_gives_valid_frobenius_lift (N.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t))
  obtain ⟨Ψ, hΨ, h_frobenius_lift⟩ := unit_gives_valid_frobenius_lift (N.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t))⁻¹
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_, fun i => ?_⟩
  · rw [h_frobenius_lift, h_diff_at_2, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rw [h_diff_at_2, matrix_mul_diagonal_teichmuller_eq_update]
    exact (hD.1 i).mono (hD.2 i)

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
