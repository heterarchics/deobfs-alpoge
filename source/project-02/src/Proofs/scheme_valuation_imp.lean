import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

theorem scheme_main_implication_scheme_theoretic_main_3 : scheme_data_implies_valuation_subring_element := by
  intro hk A B K _ _ _ _ δ φ hft h_formally_unramified hb hinj W hW
  obtain ⟨n, u, hu, h_deformation⟩ := hk.delta_image_ideal_2 A B δ hft h_formally_unramified
  have hex : ∃ l, φ (δ (u l)) ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨b, hb⟩ := hb
    have hm : δ b ∈ Ideal.span (Set.range fun l => δ (u l)) := by
      rw [h_deformation]; exact Ideal.subset_span ⟨b, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 hm
    apply hb
    rw [← hc, map_sum]
    simp [h]
  obtain ⟨relative_measure_of_cell_submodule, h_last_bound⟩ := hex
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ
    (fun j => W.valuation (φ (δ (u j)))) ⟨relative_measure_of_cell_submodule, Finset.mem_univ _⟩
  have kernel_nonzero : φ (δ (u l)) ≠ 0 := by
    intro h0
    have h1 := hl relative_measure_of_cell_submodule (Finset.mem_univ _)
    rw [h0, map_zero] at h1
    exact h_last_bound ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))
  have h_ratio_in_oval : ∀ j, φ (δ (u j)) / φ (δ (u l)) ∈ W := by
    intro j
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    have hpos : W.valuation (φ (δ (u l))) ≠ 0 := (Valuation.ne_zero_iff _).2 kernel_nonzero
    rw [div_le_one₀ (zero_lt_iff.2 hpos)]
    exact hl j (Finset.mem_univ _)
  refine ⟨u l, ?_, kernel_nonzero, ?_⟩
  · intro h0
    apply kernel_nonzero
    have h2 : u l = 0 := hinj (by rw [h0, map_zero])
    rw [h2, map_zero, map_zero]
  · have hmem : u l ∈ Ideal.span (Set.range fun j => δ (u j)) := by
      rw [h_deformation]; exact hu l
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 hmem
    have hsum : φ (u l) = ∑ j, φ (c j) * φ (δ (u j)) := by
      rw [← hc, map_sum]; simp only [smul_eq_mul, map_mul]
    rw [hsum, Finset.sum_div]
    refine sum_mem (fun j _ => ?_)
    rw [mul_div_assoc]
    exact W.mul_mem _ _ (hW _) (h_ratio_in_oval j)

end bounded_height_framework.scheme_height_bounds.Scheme
