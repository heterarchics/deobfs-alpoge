module
public import Proofs.bivariate_poly_density
public import Proofs.weight_slice_inequalities

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial

namespace weight_slices_and_power_inequalities

theorem bounded_subset_monotone {f : lie_adjoint_and_bilinear_forms} {S S' : Set (ℚ × ℚ)} (h : S ⊆ S') (hS' : is_bounded_below f S') :
    is_bounded_below f S := by
  obtain ⟨c, hc, hc'⟩ := hS'
  exact ⟨c, hc, fun z hz => hc' z (h hz)⟩

theorem bounded_union {f : lie_adjoint_and_bilinear_forms} {S S' : Set (ℚ × ℚ)} (hS : is_bounded_below f S) (hS' : is_bounded_below f S') :
    is_bounded_below f (S ∪ S') := by
  obtain ⟨c, hc, h⟩ := hS
  obtain ⟨c', hc', h'⟩ := hS'
  refine ⟨min c c', lt_min hc hc', fun z hz m hm => ?_⟩
  have hmono : 0 ≤ |z.1| ^ m 0 * |z.2| ^ m 1 := by positivity
  rcases hz with hz | hz
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hmono).trans (h z hz m hm)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hmono).trans (h' z hz m hm)

end weight_slices_and_power_inequalities

open weight_slices_and_power_inequalities in
theorem bounded_algebra_decomposition_instance : bounded_below_implies_lambda_mu_decomposition := by
  intro h_r f lam μ htop is_homogeneous_2
  obtain ⟨m₀, hm₀, hw₀, ht₀, exists_orthogonal_nilpotent_element⟩ := slice_nat_trailing_degree_minimality htop
  have h_in_ideal_prod : ∀ m ∈ f.support, wt lam m ≤ wt lam m₀ := by
    intro m hm
    rw [hw₀]
    exact htop.1 m hm
  by_cases p_j_eq_two_false : ∃ m ∈ f.support, m 0 < m₀ 0 ∧ m₀ 1 < m 1
  · right
    obtain ⟨m₁, h_max_image, hmax⟩ := Finset.exists_max_image
      (f.support.filter fun m => m 0 < m₀ 0 ∧ m₀ 1 < m 1)
      (fun m => ((m 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m 0))
      (by
        obtain ⟨m, hm, h⟩ := p_j_eq_two_false
        exact ⟨m, Finset.mem_filter.2 ⟨hm, h⟩⟩)
    obtain ⟨hm₁, h_mul_le_max, h_first_component⟩ := Finset.mem_filter.1 h_max_image
    set h_poly_witness : ℚ := ((m₁ 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m₁ 0) with h_ratio_def
    have hd : (0 : ℚ) < (m₀ 0 : ℚ) - m₁ 0 := sub_pos.2 (by exact_mod_cast h_mul_le_max)
    have hn : (0 : ℚ) < (m₁ 1 : ℚ) - m₀ 1 := sub_pos.2 (by exact_mod_cast h_first_component)
    have hpos : 0 < h_poly_witness := div_pos hn hd
    have h_div_cancel_eq : h_poly_witness * ((m₀ 0 : ℚ) - m₁ 0) = (m₁ 1 : ℚ) - m₀ 1 := div_mul_cancel₀ _ hd.ne'
    have hlt : h_poly_witness < lam := by
      have hw1 : wt lam m₁ < wt lam m₀ := by
        refine lt_of_le_of_ne (h_in_ideal_prod m₁ hm₁) fun h => ?_
        have := exists_orthogonal_nilpotent_element m₁ hm₁ (h.trans hw₀)
        omega
      simp only [wt] at hw1
      rw [h_ratio_def, div_lt_iff₀ hd]
      linarith
    have hleft : ∀ m ∈ f.support, m 0 < m₀ 0 → (m 1 : ℚ) ≤ m₀ 1 + h_poly_witness * (m₀ 0 - m 0) := by
      intro m hm h0
      have hd' : (0 : ℚ) < (m₀ 0 : ℚ) - m 0 := sub_pos.2 (by exact_mod_cast h0)
      by_cases h1 : m₀ 1 < m 1
      · have hle : ((m 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m 0) ≤ h_poly_witness :=
          hmax m (Finset.mem_filter.2 ⟨hm, h0, h1⟩)
        rw [div_le_iff₀ hd'] at hle
        linarith
      · push Not at h1
        have h_coeff_eq_5 : (m 1 : ℚ) ≤ m₀ 1 := by exact_mod_cast h1
        linarith [mul_pos hpos hd']
    have hright : ∀ m ∈ f.support, m₀ 0 < m 0 → wt h_poly_witness m < wt h_poly_witness m₀ := by
      intro m hm h0
      have hw := h_in_ideal_prod m hm
      simp only [wt] at hw ⊢
      have hd' : (0 : ℚ) < (m 0 : ℚ) - m₀ 0 := sub_pos.2 (by exact_mod_cast h0)
      linarith [mul_pos (sub_pos.2 hlt) hd']
    have h_coupling_entropy_bounds : good_configuration_coupling_entropy_bounds f h_poly_witness (wt h_poly_witness m₀) := by
      refine ⟨fun m hm => ?_, m₀, hm₀, rfl⟩
      rcases lt_trichotomy (m 0) (m₀ 0) with h | h | h
      · have := hleft m hm h
        simp only [wt]
        linarith
      · have hw := h_in_ideal_prod m hm
        simp only [wt] at hw ⊢
        rw [h] at hw ⊢
        linarith
      · exact (hright m hm h).le
    have hw₁ : wt h_poly_witness m₁ = wt h_poly_witness m₀ := by
      simp only [wt]
      linarith
    refine ⟨h_poly_witness, wt h_poly_witness m₀, hpos, hlt, h_coupling_entropy_bounds, ?_, ?_, ?_⟩
    · rw [← ht₀]
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        by_contra kernel_nonzero
        obtain ⟨m, hm, hw, h0⟩ := slice_coeff_nonzero_exists_monomial kernel_nonzero
        have := hright m hm (by omega)
        linarith
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [coeff_of_weight_slice hm₀ rfl]
        exact mem_support_iff.1 hm₀
    · rw [← ht₀]
      calc _ ≤ m₁ 0 := by
            apply Polynomial.natTrailingDegree_le_of_ne_zero
            rw [coeff_of_weight_slice hm₁ hw₁]
            exact mem_support_iff.1 hm₁
        _ < m₀ 0 := h_mul_le_max
    · obtain ⟨κ, C, hκ, hC, hdom⟩ := convergence_from_dominant_monomial hm₀ h_in_ideal_prod hleft
      refine ⟨κ, hκ, fun κ' hκ' => ?_⟩
      obtain ⟨c₀, hc₀, hD⟩ := h_r f h_poly_witness (wt h_poly_witness m₀) κ' C h_coupling_entropy_bounds hpos hκ'
      refine ⟨max C c₀, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
      refine bounded_subset_monotone ?_ (bounded_union (hdom C (max C c₀) le_rfl (le_max_left _ _)) hD)
      intro z hz
      simp only [single_map_equivalence_data, critical_set_definition, approximate_power_region, newton_polygon_region, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨coordinate_satisfies_H, h_invertible_ext, coeff_complex_height_bound⟩, hnot⟩ := hz
      have c0_lt_z : c₀ < (z.2 : ℝ) := lt_of_le_of_lt (le_max_right _ _) coeff_complex_height_bound
      by_cases hA : C * (z.2 : ℝ) ^ (h_poly_witness : ℝ) ≤ z.1
      · exact Or.inl ⟨coordinate_satisfies_H, h_invertible_ext, coeff_complex_height_bound, hA⟩
      · refine Or.inr ⟨⟨coordinate_satisfies_H, (not_le.1 hA).le, c0_lt_z⟩, ?_⟩
        rintro (⟨-, h2, -⟩ | ⟨a, ha, hm, h1, -⟩)
        · exact hnot (Or.inl ⟨coordinate_satisfies_H, h2, coeff_complex_height_bound⟩)
        · exact hnot (Or.inr ⟨a, ha, hm, h1, coeff_complex_height_bound⟩)
  · left
    push Not at p_j_eq_two_false
    obtain ⟨κ, C, hκ, hC, hdom⟩ := convergence_from_dominant_monomial (h_poly_witness := 0) hm₀ h_in_ideal_prod fun m hm h0 => by
      have h1 : (m 1 : ℚ) ≤ m₀ 1 := by exact_mod_cast p_j_eq_two_false m hm h0
      linarith
    refine ⟨(⌈C⌉₊ : ℚ), κ, C, hκ, by linarith, ?_⟩
    change is_bounded_below f (single_map_equivalence_data lam κ C ∩ {z | ((⌈C⌉₊ : ℕ) : ℚ) < z.1})
    refine bounded_subset_monotone ?_ (hdom ((⌈C⌉₊ : ℕ) : ℚ) C ?_ le_rfl)
    · intro z hz
      simp only [single_map_equivalence_data, newton_polygon_region, Set.mem_inter_iff, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨coordinate_satisfies_H, h_invertible_ext, coeff_complex_height_bound⟩, h_z_in_analytic⟩ := hz
      refine ⟨coordinate_satisfies_H, h_invertible_ext, coeff_complex_height_bound, ?_⟩
      have hypothesis_copy : (((⌈C⌉₊ : ℕ) : ℚ) : ℝ) < (z.1 : ℝ) := by exact_mod_cast h_z_in_analytic
      simp only [Rat.cast_zero, Real.rpow_zero, mul_one]
      exact hypothesis_copy.le
    · simp only [Rat.cast_natCast]
      exact Nat.le_ceil C

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
