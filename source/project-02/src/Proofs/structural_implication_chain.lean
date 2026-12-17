import Proofs.place_degree_scalar_tower
noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open Module NumberField KaehlerDifferential smooth_proper_integral_curve
open Scheme (is_wth_power_form)
open scoped ENNReal NNReal
open place_degree_determinant
theorem place_degree_determinant : prop_a5_implication_chain := by
  intro hB hG hU E K _ _ _ _ hK d t m ht d1 hd hm L K' _ _ _ _ _ _ _ _ _ d' ha hd' hD' h hV n s γ γ' hs h1 h2 h3
  obtain ⟨⟨hK', ht'⟩, nonvanishing_log_representation, bound_monotone_exponent⟩ := hU E K hK d t m ht d1 hd hm L K' d' ha hd' hD'
  have valuation_ring_result : d' (algebraMap K K' t) = 1 := by rw [hd', d1, map_one]
  obtain ⟨f, hf, hsum⟩ := restrict_2 hB E L
  obtain ⟨hfin, hsum⟩ := hsum _ h3
  have key := hV n _ (fun w => (γ (w.comap (algebraMap E L))).map (algebraMap E L))
    (fun w => (γ' (f w)).map (algebraMap E L)) ((bound_monotone_exponent n s).1 hs)
    (fun w => ⟨by rw [det_commutes_with_ring_hom_place_degree_determinant]; exact (_root_.map_ne_zero _).2 (h1 _).1, fun i τ hτ => by
      rw [← (hG L K' hK' d' _ m ht' valuation_ring_result hD' hm τ n _).1, (bound_monotone_exponent n s).2]
      refine ((hG E K hK d t m ht d1 hd hm (τ.comp (algebraMap E L)) n s).1 _).trans_le ((h1 _).2 i _ ?_)
      rw [← hτ, InfinitePlace.comap_mk]⟩)
    (fun w => ⟨by rw [det_commutes_with_ring_hom_place_degree_determinant]; exact (_root_.map_ne_zero _).2 (h2 _).1, fun i => by
      simp only [Matrix.map_apply, map_is_span]
      exact nonvanishing_log_representation _ _ (hf w ▸ (h2 _).2 i)⟩) (by simpa only [det_commutes_with_ring_hom_place_degree_determinant] using hfin)
  simp only [det_commutes_with_ring_hom_place_degree_determinant] at key
  have e := main_approximation_theorem.extending_embeddings_to_complex E L fun v => Real.log (v (γ v).det)
  have : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite ℚ E L
  have hpos : (0 : ℝ) < finrank E L := by exact_mod_cast finrank_pos
  rw [hsum] at key
  refine le_of_mul_le_mul_left ?_ hpos
  rw [mul_add, ← e]
  exact key
end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
