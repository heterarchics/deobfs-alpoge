module
public import Proofs.poly_coeff_norm_bounds
public import Proofs.wronskian_degree_bounds
public import Proofs.growth_derivative_bounds
public import Proofs.subst_rename_commute
public import Proofs.split_hom_eval_components

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.four_distinct_indices.main_conjecture_statements bounded_height_framework.V.four_distinct_indices.growth_bounds_and_derivative_estimates

theorem height_bound_conjecture_from_iterated_bound (hn : triple_iterate_schanzel_height_bound) (hs : sextuple_iterate_extended_schinzel) : height_bound_conjecture_main_conjecture_statements := by
  intro a G G' reduce_polynomial_identity_to_S hq hinv γ σ K _ _ _ _ iA s r g 𝒮 ρ c T threshold_val t ϑ H ha log_height_upper_bound_height_bounds_and_monotonicity hH hc hT hW exists_orthogonal_nilpotent_element hreg E _ _ z t₀ h_total_degree_bound_4 h hz
    hr0 hs0
  have : CharZero K := algebraRat.charZero K
  have e : iA = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst e
  have hsq := growth_lower_bound_growth_bounds_and_derivative_estimates reduce_polynomial_identity_to_S.1
  have hle : ∀ b, b ≤ G b := fun b => le_trans (by nlinarith) (hsq b)
  have h1 : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hsq g)
  have h_coeff_eq_15 : (1:ℝ) ≤ G g := by exact_mod_cast h1
  rcases hs a G reduce_polynomial_identity_to_S.1 (hn a G reduce_polynomial_identity_to_S.1 hinv hq) γ σ s r (G g) 𝒮 ρ c t ϑ (G g * H) K T threshold_val ha log_height_upper_bound_height_bounds_and_monotonicity (by nlinarith) hc
    hreg hT hW exists_orthogonal_nilpotent_element E z t₀ h_total_degree_bound_4 h hz hr0 hs0 with ⟨P, h0, hd, hh, frame_derivative_formula⟩ | h
  · left
    have a1 : G g ≤ G^[6] (G g) := Function.id_le_iterate_of_id_le (f := G) hle 6 (G g)
    have a2 : G^[6] (G g) * G g ≤ G (G^[6] (G g)) := le_trans (by nlinarith) (hsq _)
    have a3 : G (G^[6] (G g)) ≤ G' g := by
      refine le_trans (hle _) (le_trans (le_of_eq ?_) (reduce_polynomial_identity_to_S.2 g))
      simp [Function.iterate_succ_apply']
    have a_le_t_minus_invR_times_J_with_Q : ((G^[6] (G g) : ℕ) : ℝ) * G g ≤ G' g := by exact_mod_cast a2.trans a3
    refine ⟨P, h0, hd.trans (by nlinarith), fun α => (hh α).trans ?_, frame_derivative_formula⟩
    have := abs_nonneg h
    have n : (0:ℝ) ≤ (G^[6] (G g) : ℕ) := Nat.cast_nonneg _
    have exponential_size_bound : G g * H + |h| ≤ G g * (H + |h|) := by nlinarith
    calc _ ≤ ((G^[6] (G g) : ℕ) : ℝ) * (G g * (H + |h|)) := by gcongr
      _ = ((G^[6] (G g) : ℕ) : ℝ) * G g * (H + |h|) := by ring
      _ ≤ _ := by gcongr
  · exact Or.inr h

theorem base_result_placeholder : schanuel_height_main :=
  universal_implication_chain_from_conjectures subst_rename_commute.instance_subst_rename_commute extended_main_conjecture_holds
    (height_bound_conjecture_from_iterated_bound iterated_bound_under_vanishing_hypothesis main_result_14)

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive
