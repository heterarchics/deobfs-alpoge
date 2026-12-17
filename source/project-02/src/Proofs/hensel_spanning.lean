import Proofs.hensel_dvr_implications
import Proofs.homogenize_trivariate_poly
import Proofs.coeff_vanishing_zero
import Proofs.hahn_series_order_evaluation
import Proofs.hahn_series_integrality

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main

open smooth_approximation_tools_2.hahn_series_homogeneous.homogenization_and_approximation

section Domain

variable {D : Type} [CommRing D] [IsDomain D]

private lemma span_of_range_is_top (hB : hensel_laurent_derivatives) (hK : kernel_intersection_bound) {δ : ℕ} {G : quotient_etale_pderiv_vanishing D} {X : Fin 3 → D⸨X⸩}
    (hP : normalized_hensel_setup δ G X) {E : ℕ → quotient_etale_pderiv_vanishing D} (hE : good_sequence_def_homogenization_and_approximation δ X E) (hD : IsField D) :
    Submodule.span D (Set.range (coeff_vector_of_good_seq δ E)) = ⊤ := by
  let := hD.toField
  exact smooth_approximation_tools_2.hahn_series_homogeneous.hahn_span_and_integrality.span_is_top_hahn_span_and_integrality hB hK hP hE fun c =>
    (smooth_approximation_tools_2.hahn_series_homogeneous.hahn_order_truncation_independence.linear_independence_iff hB hK hP hE c).mp

end Domain

theorem hensel_subalgebra_derivation_implication : prop_w_implies_v_implies_v2 := by
  intro hB hK δ R _ G X hP
  refine ⟨coeff_vector_of_good_seq δ (fun n => choose_remainder_poly hP (n + 1)), fun R' _ _ φ => ?_⟩
  have hP' := hahn_series_property_preserved_under_map hB hP φ
  have hE := preserves_property_under_ring_map hB hP φ
  simp only [← commutes_ring_map_with_sequence hP φ]
  exact ⟨smooth_approximation_tools_2.hahn_series_homogeneous.hahn_order_truncation_independence.linear_independence_iff hB hK hP' hE,
    smooth_approximation_tools_2.hahn_series_homogeneous.coeff_vanishing_zero.coeff_vanishing_implies_zero hB hK hP' hE, span_of_range_is_top hB hK hP' hE⟩

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
