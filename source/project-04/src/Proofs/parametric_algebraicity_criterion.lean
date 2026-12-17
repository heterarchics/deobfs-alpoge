import Proofs.valuation_covering_conditions
import Proofs.transcendence_basis_transfer_2
import Proofs.denominator_existence_valuation

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.delta_integrality_discriminant.W
open MvPolynomial Set
open derivation_approximation_framework (cubic_rational_function_identity cone_small_valuation pred_intersection_iff)
open transcendence_main_conjectures.degree_additivity_discriminant

theorem holds_operator_norm_indicator_properties (iterate_eval : transcendence_main_conjectures.W.valuation_encard_bound) (main_result_12 : transcendence_main_conjectures.valuation_discriminant_nonzero_bound) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) : transcendence_main_conjectures.W.algebraicity_criterion := by
  intro s k K _ _ _ _ fg σ _ _ z D teichmuller_rep_eval _ _ _ M _ x l u x1 top derivation_valuation_trivial_action_consequence rel algebraic_dependence_scaling_algebraic_dependence_bounds _ j f hf
  have lv := main_result_assembly_valuation_subring_algebra_extension_invariance k K fg σ z D teichmuller_rep_eval
  choose p p0 hp using fun q : Fin M × (σ → Fin M) => stabilizer_of_fixed_point.den (k := k) (fun a => x (q.2 a) / x q.1) f
  obtain ⟨e, he⟩ : ∃ e, ∀ q, (s + 1) * (p q).totalDegree ≤ e :=
    ⟨Finset.univ.sup fun q => (s + 1) * (p q).totalDegree, fun q => Finset.le_sup (f := fun q => (s + 1) * (p q).totalDegree) (Finset.mem_univ q)⟩
  have joint_filter : ∀ O m t γ, cone_small_valuation D O m t γ → O.valuation f * γ ≤ 1 → cone_small_valuation D O m (f * t) 1 := by
    rintro O m t γ ⟨w, h1, h2⟩ h3
    refine ⟨w, h1, ?_⟩
    rw [map_mul]
    exact (mul_le_mul_right h2 _).trans (by rw [← mul_assoc]; exact mul_le_mul_left h3 _)
  have u1 : u ∈ cubic_rational_function_identity D l := pred_intersection_iff.2 fun O o => by
    obtain ⟨w, h1, h2⟩ := algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.1 O o
    exact ⟨w, h1, h2.trans (mul_le_mul_left (inv_le_one_of_one_le₀ (le_max_left _ _)) _)⟩
  have un : ∀ n, u ^ n ∈ cubic_rational_function_identity D (l * n) := fun n => by
    induction n with
    | zero => exact pred_intersection_iff.2 fun O _ => ⟨fun _ => 0, fun _ => O.zero_mem, by simp⟩
    | succ n ih =>
      rw [pow_succ, Nat.mul_succ]
      exact (lv _).2.1 _ (Submodule.mul_mem_mul ih u1)
  refine (isIntegral_of_smul_mem_submodule (cubic_rational_function_identity D (l * j * e)) (fun h => ?_) (lv _).1 f fun t ht => ?_).isAlgebraic
  · have h1 := un (j * e)
    rw [← mul_assoc, h] at h1
    exact pow_ne_zero _ algebraic_dependence_scaling_algebraic_dependence_bounds.2.1 h1
  refine derivation_valuation_trivial_action_consequence _ _ fun O b J go => ?_
  obtain ⟨w, i, monomial_weight, -⟩ := go.1.2.2
  obtain ⟨height_data_distance, -, ⟨π, hπ⟩, -⟩ := valuation_extension_property_instance k K fg σ O w i monomial_weight
  rcases hf O b J π go hπ with g | g
  · have l := he (b, J)
    rw [add_mul, one_mul] at l
    obtain ⟨tb, h1⟩ : IsTranscendenceBasis k (fun a => x (J a) / x b) ∧ O.valuation π ^ e ≤ O.valuation (aeval (fun a => x (J a) / x b) (p (b, J))) := by
      rcases go.2 with eval_shifted | ⟨r, i', d⟩
      · exact ⟨eval_shifted.2.elim fun _ h => h.1.tb, (pow_le_pow_right_of_le_one' hπ.2.1.le (le_of_add_le_right l)).trans ((main_result_12 k K fg σ z D teichmuller_rep_eval O _ height_data_distance.2 eval_shifted).2.2 π hπ _ (p0 (b, J)))⟩
      · exact ⟨d.1, (pow_le_pow_right_of_le_one' hπ.2.1.le (le_of_add_le_left l)).trans (((iterate_eval k K fg σ z D teichmuller_rep_eval _ x top s _ i' x1 rel r).2 O π d hπ).1 _ (p0 (b, J)))⟩
    have h2 := (O.valuation_le_one_iff _).2 (hp (b, J) tb O height_data_distance.2 fun a => go.1.2.1 _)
    rw [map_mul, mul_comm] at h2
    exact joint_filter O _ t _ (g e t ht) ((mul_le_mul_right h1 _).trans h2)
  · exact joint_filter O _ t _ (pred_intersection_iff.1 ht O height_data_distance) (by rw [mul_one]; exact (O.valuation_le_one_iff _).2 g)

end transcendence_main_conjectures.delta_integrality_discriminant.W
