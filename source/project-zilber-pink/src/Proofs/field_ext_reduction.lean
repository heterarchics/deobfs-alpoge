module
public import Proofs.galois_ideal_short_vector
public import Proofs.ideal_house_bound
public import Proofs.house_bound_coefficients
public import Proofs.ideal_norm_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
open NumberField
namespace additive_combinatorics_sieve.Field

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem card_equals_finrank : (Fintype.card h.D : ℝ) = (Module.finrank ℚ L : ℝ) := by
  rw [Module.finrank_eq_card_basis h.b]

theorem eventually_property_field_ext_reduction_map_2 : ∃ c : ℝ, ∀ supported_by_K_only ≥ c, h.ideal_short_vector_existence supported_by_K_only := by
  classical
  choose C valuation_compat_2 hC using fun τ : L ≃ₐ[ℚ] L => basis_coord_ideal_house_bound L (h.ext_galois_basis τ)
  refine ⟨∑ τ, C τ, fun supported_by_K_only supported_by_k_3 τ 𝔞 depth_dist_bound x => ?_⟩
  obtain ⟨y, hy, hyb⟩ := hC τ 𝔞 depth_dist_bound x
  refine ⟨y, hy, fun j => (hyb j).trans ?_⟩
  rw [card_equals_finrank]
  gcongr
  exact (Finset.single_le_sum (fun τ _ => (valuation_compat_2 τ).le) (Finset.mem_univ τ)).trans supported_by_k_3

theorem eventually_property_field_ext_reduction_map_3 : ∃ c : ℝ, ∀ supported_by_K_only ≥ c, h.house_magnitude_equivalence supported_by_K_only := by
  classical
  choose c hc0 hc using fun τ : L ≃ₐ[ℚ] L => coefficients_bounded_by_house (L := L) (h.ext_galois_basis τ)
  set K : (L ≃ₐ[ℚ] L) → ℝ := fun τ => c τ + ∑ j, house ((h.ext_galois_basis τ j : 𝓞 L) : L) with hK
  have term_cwfroh : ∀ τ, 0 ≤ ∑ j, house ((h.ext_galois_basis τ j : 𝓞 L) : L) := fun τ =>
    Finset.sum_nonneg fun j _ => house_nonneg _
  have hK0 : ∀ τ, 0 ≤ K τ := fun τ => add_nonneg (hc0 τ) (term_cwfroh τ)
  refine ⟨∑ τ, K τ, fun supported_by_K_only supported_by_k_3 τ a => ⟨fun j => ?_, ?_⟩⟩
  · have hKc : K τ ≤ supported_by_K_only := (Finset.single_le_sum (fun τ _ => hK0 τ) (Finset.mem_univ τ)).trans supported_by_k_3
    have hcc : c τ ≤ supported_by_K_only := le_trans (by simp only [hK]; linarith [term_cwfroh τ]) hKc
    exact (hc τ a j).trans (mul_le_mul_of_nonneg_right hcc (house_nonneg _))
  · have hKc : K τ ≤ supported_by_K_only := (Finset.single_le_sum (fun τ _ => hK0 τ) (Finset.mem_univ τ)).trans supported_by_k_3
    have h_continuous_on_2 : ∑ j, house ((h.ext_galois_basis τ j : 𝓞 L) : L) ≤ supported_by_K_only :=
      le_trans (by simp only [hK]; linarith [hc0 τ]) hKc
    have ha : (h.ext_galois_basis τ).equivFun.symm (fun j => (h.ext_galois_basis τ).repr a j) = a :=
      (h.ext_galois_basis τ).equivFun.symm_apply_apply a
    have h1 := house_bound_by_basis_coefficients (L := L) (h.ext_galois_basis τ) (fun j => (h.ext_galois_basis τ).repr a j)
    rw [ha] at h1
    refine h1.trans ?_
    calc ∑ j, |((h.ext_galois_basis τ).repr a j : ℝ)| * house ((h.ext_galois_basis τ j : 𝓞 L) : L)
        ≤ ∑ j, |((h.ext_galois_basis τ).repr a j : ℝ)| * supported_by_K_only := by
          gcongr with j
          exact (Finset.single_le_sum (fun i _ => house_nonneg ((h.ext_galois_basis τ i : 𝓞 L) : L))
            (Finset.mem_univ j)).trans h_continuous_on_2
      _ = supported_by_K_only * ∑ j, (|(h.ext_galois_basis τ).repr a j| : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by push_cast; ring

theorem eventually_property_with_nat_param : ∃ (m0 : ℕ) (c : ℝ), 0 < m0 ∧ ∀ supported_by_K_only ≥ c, h.ideal_generator_norm_bound supported_by_K_only m0 := by
  obtain ⟨c, C, hc, hC, hS⟩ := ideal_generator_with_norm_bounds_and_factorization L
  refine ⟨Nat.factorial ⌈C⌉₊, C + c⁻¹, Nat.factorial_pos _, fun supported_by_K_only supported_by_k_3 𝔞 depth_dist_bound => ?_⟩
  obtain ⟨π, hπ, -, hb, 𝔪, h_deformation, -, hdvd⟩ := hS 𝔞 depth_dist_bound
  refine ⟨π, hπ, 𝔪, h_deformation, Ideal.le_of_dvd hdvd, fun φ => ?_⟩
  obtain ⟨h1, h2⟩ := hb φ
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  rw [card_equals_finrank]
  refine ⟨h2.trans ?_, ?_⟩
  · gcongr; linarith
  · have h3 : (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ c⁻¹ * ‖φ (π : L)‖ := by
      rw [le_inv_mul_iff₀ hc]; exact h1
    exact h3.trans (by gcongr; linarith)

end masking_structure

end additive_combinatorics_sieve.Field
