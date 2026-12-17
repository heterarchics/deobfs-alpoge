module
public import Proofs.graded_complex_coefficient_chain

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous

universe u

variable {ι B κ : Type*} [Fintype ι] [LinearOrder ι] [CommRing B]

private lemma vertex_map_zero_on_zero (vertex : (ι → ℤ) → ι) :
    boundary_operator vertex (0 : Finset ι → κ → add_monoid_algebra_int_indexed ι B) = 0 := by
  funext K l
  ext a
  simp [boundary_operator]

private lemma coeff_support_nonneg_index {n : ℕ} {μ : κ → ℤ}
    {c : Finset ι → κ → add_monoid_algebra_int_indexed ι B} (hc : uniform_card_and_degree n c) (hμ : degree_shifted_by_twist μ c)
    (htop : n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) (J : Finset ι) (l : κ)
    (a : ι → ℤ) (ha : a ∈ (c J l).coeff.support) : ∃ i, 0 ≤ a i := by
  by_cases left_kernel_of_one_minus_eps : ∃ i, i ∉ J
  · obtain ⟨i, hi⟩ := left_kernel_of_one_minus_eps
    exact ⟨i, hc.atom_in_empty_support J l a ha i hi⟩
  push Not at left_kernel_of_one_minus_eps
  have kernel_nonzero : c J ≠ 0 := fun h => by simp [h] at ha
  have hn : n = Fintype.card ι := by
    rw [← hc.card_eq J kernel_nonzero, Finset.eq_univ_iff_forall.2 left_kernel_of_one_minus_eps, Finset.card_univ]
  by_contra hneg
  push Not at hneg
  have hle : ∑ i, a i ≤ ∑ _i : ι, (-1 : ℤ) :=
    Finset.sum_le_sum fun i _ => by linarith [hneg i]
  have := htop hn l
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, mul_one] at hle
  linarith [hμ J l a ha]

theorem combined_coefficient_property_opaque : combined_coefficient_property.{u} := by
  intro hcone hcc ι B κ _ _ _ _ n μ c hc hμ hδ htop
  obtain ⟨hb, hb_exists⟩ := hcc ι B κ (Classical.arbitrary ι) n μ c hc hμ
    (coeff_support_nonneg_index hc hμ htop)
  refine ⟨_, hb, hb_exists, ?_⟩
  have h := hcone ι B κ (select_vertex (Classical.arbitrary ι)) c
  rwa [hδ, vertex_map_zero_on_zero, add_zero] at h

end bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous
