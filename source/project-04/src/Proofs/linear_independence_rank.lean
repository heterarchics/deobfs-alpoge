module
public import Proofs.weierstrass_linear_independence

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain

open Module Matrix

namespace linear_independent_spanning_rank

theorem exists_linearly_independent_spanning_subset {ι X : Type} [Fintype ι] (F : ι → X → ℂ) :
    ∃ s : Finset ι, LinearIndepOn ℂ F (s : Set ι) ∧
      ∀ i, F i ∈ Submodule.span ℂ (F '' (s : Set ι)) := by
  classical
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun t : Finset ι => LinearIndepOn ℂ F (t : Set ι)) Finset.card
    ⟨∅, by simp⟩
  rw [Finset.mem_filter] at hs
  refine ⟨s, hs.2, fun i => ?_⟩
  by_cases hi : i ∈ s
  · exact Submodule.subset_span ⟨i, hi, rfl⟩
  · by_contra homogeneous_submodule_as_span
    have h_algebraic_indep : LinearIndepOn ℂ F ((insert i s : Finset ι) : Set ι) := by
      rw [Finset.coe_insert, linearIndepOn_insert (by simpa using hi)]
      exact ⟨hs.2, homogeneous_submodule_as_span⟩
    have hle := hmax (insert i s) (by simpa using h_algebraic_indep)
    rw [Finset.card_insert_of_notMem hi] at hle
    omega

theorem matrix_rank_bounded_by_span_card {ι X : Type} [Fintype ι] (F : ι → X → ℂ) (x : ι → X) (s : Finset ι)
    (h_deformation : ∀ i, F i ∈ Submodule.span ℂ (F '' (s : Set ι))) :
    (Matrix.of fun i j => F i (x j)).rank ≤ s.card := by
  classical
  let L : (X → ℂ) →ₗ[ℂ] (ι → ℂ) := LinearMap.funLeft ℂ ℂ x
  have height_bound_bilinear : ∀ i, L (F i) ∈ Submodule.span ℂ ((s.image fun k => L (F k) : Finset (ι → ℂ)) : Set (ι → ℂ)) := by
    intro i
    rw [Finset.coe_image, show (fun k => L (F k)) = ⇑L ∘ F from rfl, Set.image_comp,
      Submodule.span_image]
    exact Submodule.mem_map_of_mem (h_deformation i)
  rw [Matrix.rank_eq_finrank_span_row]
  calc finrank ℂ (Submodule.span ℂ (Set.range (Matrix.of fun i j => F i (x j)).row))
      ≤ finrank ℂ (Submodule.span ℂ ((s.image fun k => L (F k) : Finset (ι → ℂ)) : Set (ι → ℂ))) := by
        apply Submodule.finrank_mono
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact height_bound_bilinear i
    _ ≤ (s.image fun k => L (F k)).card := finrank_span_finset_le_card _
    _ ≤ s.card := Finset.card_image_le

end linear_independent_spanning_rank

open linear_independent_spanning_rank in
theorem cauchy_schwarz_from_determinant_vanishing : main_chain_cauchy_schwarz := by
  intro hR ι X _ F x
  obtain ⟨s, hind, h_deformation⟩ := exists_linearly_independent_spanning_subset F
  refine ⟨s, hind, ?_⟩
  have h := hR ι (Matrix.of fun i j => F i (x j))
  have hrank : ((Matrix.of fun i j => F i (x j)).rank : ℝ) ≤ s.card := by
    exact_mod_cast matrix_rank_bounded_by_span_card F x s h_deformation
  have pred_trace : (Matrix.of fun i j => F i (x j)).trace = ∑ i, F i (x i) := by
    simp [Matrix.trace]
  rw [pred_trace] at h
  simp only [Matrix.of_apply] at h
  calc ‖∑ i, F i (x i)‖ ^ 2 ≤ _ := h
    _ ≤ s.card * ∑ i, ∑ j, ‖F i (x j)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hrank (by positivity)

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain
