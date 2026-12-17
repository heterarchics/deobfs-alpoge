import Proofs.good_valuation_transfer
import Proofs.homogeneous_poly_evaluation_2

noncomputable section

open MvPolynomial

namespace ideal_saturation_main_theorems.B

theorem ambient_hypotheses_imply_axiom_structure : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → axiom_structure_exists := fun o N c d J _ => by
  obtain ⟨T, a, B, e, b, h⟩ := zero_sum_existence.from_avg o.toauxiliary_data_spectral_sl2_analytic.todiophantine_full_statement_extends_hypotheses N c d J
  have v : ∀ {A : Type} [CommRing A] (G : J → exponential_map_posdef N A) (w : zero_sum_existence.U J N d), eval_coeff_hom_ambient_hypotheses_valuation_transfer G (rename (fun u => (u.1, u.2.1)) w) = zero_sum_existence.card_product_bound_T d G w := fun G w => eval₂_rename _ _ _ _
  refine ⟨⟨T.card, fun l => rename (fun u => (u.1, u.2.1)) (T.equivFin.symm l).1, fun L _ O G g => (a L O G g).trans (and_congr_right' ?_), B, e, b, fun l G R g r u x m n => ?_⟩⟩
  · simp only [v]
    exact T.equivFin.symm.surjective.exists
  rw [v]
  exact h _ G R g r u x m n

end ideal_saturation_main_theorems.B
