import Proofs.diophantine_height_resolution

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system bounded_height_framework.F

namespace map_discriminant_log_house

theorem map_commutes_with_discriminant_instance {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : eval_two_var_poly (map f G) 0 1 = f (eval_two_var_poly G 0 1) := by
  have h : (f ∘ ![(0 : R), 1]) = ![0, 1] := by funext i; fin_cases i <;> simp
  rw [eval_two_var_poly, eval_two_var_poly, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, h, RingHom.comp_id]

theorem log_house_zero_is_zero {F : Type} [Field F] [NumberField F] : log_house (0 : 𝓞 F) = 0 := by
  simp [log_house, house]

end map_discriminant_log_house

open map_discriminant_log_house in
theorem main_result_39 : map_discriminant_log_house := by
  intro hAC analytic_bound h_nm F _ _ q G B' hq hG hsq height_zero_one_bound_2 hB' h_deg
  obtain ⟨h_exists_6, theta_exists⟩ := hAC (𝓞 F) q G hG
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have h_sigma_prop_4 : eval_two_var_poly (map (algebraMap (𝓞 F) F) G) 0 1 ≠ 0 := by
    rw [map_commutes_with_discriminant_instance]
    exact fun h => height_zero_one_bound_2 (hinj (h.trans (map_zero _).symm))
  obtain ⟨total_coeff_degree, hsep⟩ := analytic_bound F q _ (hG.map _) hsq h_sigma_prop_4
  rw [theta_exists] at total_coeff_degree hsep
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at total_coeff_degree
  refine h_nm F q (dehomogenize_mvpoly G) B' hq total_coeff_degree hsep hB' fun i => ?_
  rw [h_exists_6 i]
  split_ifs
  · exact h_deg _
  · rw [log_house_zero_is_zero]; exact hB'

end bounded_height_framework.height_bound_framework
