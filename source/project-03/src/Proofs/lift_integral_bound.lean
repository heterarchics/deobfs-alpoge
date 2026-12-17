module
public import Proofs.ideal_span_generator_extension

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation.Order

theorem lift_preserves_integral_bound : lift_preserves_conditional := by
  intro hTR G G' hL hS hK E g z D O hz hD hD0 hO hint
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  have h_extra_28 := hS.1.1
  have hR := hS.1.2.1
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · obtain ⟨a, -, h1⟩ := (span_membership_characterization_order_integral_closure hO).mp O.one_mem
      simp at h1
    · exact h
  have norm_nonneg_z := hz.2.2 ⟨0, hg⟩
  have h_y_property_3 : ∀ i, bounded_dependence_with_constant (G g) E.y (E.y i) := (h_extra_28 E g _ _ norm_nonneg_z norm_nonneg_z).2.2.2.2.1
  have hle : ∀ i k, i ≤ k → G^[i] g ≤ G^[k] g := fun i k hik => hG.lift_iterate_monotone hik le_rfl
  obtain ⟨j, hjs, left_kernel_of_one_minus_eps⟩ := integral_span_characterization E hTR hG hS hK hz hD hD0 hO hint
  have moller_character_formula : aeval E.y D ≠ 0 := by
    intro h
    apply hD0
    have h' : aeval E.y (map (algebraMap ℤ ℚ) D) = 0 := by
      rw [aeval_map_algebraMap (R := ℤ) (A := ℚ)]; exact h
    have h0 := (algebraicIndependent_iff.mp E.indep) _ h'
    exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h0, map_zero])
  have h_derivation_vanishes : aeval E.y D ∈ O := by simpa using hint 1 (one_mem _) isIntegral_one
  have hds : bounded_dependence_with_constant (G^[13] g) E.y (aeval E.y D) :=
    approx_bound_monotone_degree (degree_bound_aeval_2 hR E h_y_property_3 (poly_degree_monotone_algebraic_independence_bounding hD (hle 0 1 (by norm_num)))) (hle 2 13 (by norm_num))
  obtain ⟨w, hws, valuation_bound_10⟩ := ideal_span_extension E hG hS hK (s := G^[13] g) hO moller_character_formula
    (J := {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = aeval E.y D * y}) left_kernel_of_one_minus_eps ⟨h_derivation_vanishes, 1, 1, O.one_mem, by simp⟩
    (fun x hx => hx.1) (hg.trans_le (hle 0 13 (by norm_num))) (hz.1.trans (hle 0 13 (by norm_num)))
    (hle 0 13 (by norm_num)) (hle 9 13 (by norm_num))
    (fun k => approx_bound_monotone_degree (hz.2.2 k) (hle 0 13 (by norm_num))) hjs hds
  have hn : G (G^[3] (G^[13] g)) ≤ G' g := hL.le (i := 17) (le_of_eq rfl) (by norm_num)
  have h0 : bounded_dependence_with_constant (G' g) E.y (0 : E.K) := by
    have h := (h_extra_28 E g _ _ norm_nonneg_z norm_nonneg_z).2.2.2.2.2 0 (by simp)
    simpa using approx_bound_monotone_degree h (hL.le (i := 1) le_rfl (by norm_num))
  refine ⟨fun r => if h : (r : ℕ) < G (G^[3] (G^[13] g)) then w ⟨r, h⟩ else 0, ⟨?_, by simp, ?_⟩, ?_⟩
  · exact hz.1.trans (hL.le (i := 0) le_rfl (by norm_num))
  · intro r
    dsimp only
    split_ifs with h
    · exact approx_bound_monotone_degree (hws _) (hL.le (i := 23) (le_of_eq rfl) (by norm_num))
    · exact h0
  · rw [← valuation_bound_10]
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      dsimp only
      split_ifs with h
      · exact Submodule.subset_span ⟨_, rfl⟩
      · exact zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      refine Submodule.subset_span ⟨⟨r, r.2.trans_le hn⟩, ?_⟩
      dsimp only
      split_ifs with h
      · rfl
      · exact absurd r.2 h

end bounded_height_framework.bounded_integral_presentation
