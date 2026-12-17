import Proofs.spectral_sl2_triple
import Proofs.lagrange_aeval_intertwining
set_option autoImplicit false

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem spectral_decomposition_axioms_hold : spectral_decomposition_axioms := by
  intro A _ _ n T
  obtain ⟨term_inv, st, re⟩ := index_type_main.sl3_generators n (pair_index_to_nat n) fun _ => rfl
  have s : ∀ T : A, sign_of_bool n T = Polynomial.aeval T (index_type_main.card_product_bound_T n (pair_index_to_nat n)) := fun T => index_type_main.mutual_span_equality T
  refine ⟨fun T' X h => ⟨fun k => index_type_main.stab_inter h _, ?_⟩, fun R T' a b c d => ?_,
    fun g => index_type_main.f_is_additive term_inv st g (fun k => probability_x n k T) (sign_of_bool n T) (fun _ => rfl) (s T), fun V _ _ ρ k v l h => ⟨fun j _ => ?_, ?_⟩⟩
  · rw [s, s]
    exact index_type_main.stab_inter h _
  · rw [s, s]
    exact index_type_main.rel re R a b c d
  · refine (index_type_main.eigenvector_derivation ρ h _).trans ?_
    rw [index_type_main.ev term_inv j l, ite_smul, one_smul, zero_smul]
  · rw [s, index_type_main.eigenvector_derivation ρ h, index_type_main.alternating_sum_eval_at_node term_inv l]

end ideal_saturation_main_theorems.spectral_sl2_analytic
