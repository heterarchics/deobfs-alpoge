import Proofs.minkowski_house_bound
import Proofs.minkowski_lattice_bound
import Proofs.minkowski_fundamental_domain
import Proofs.op_order_isomorphism_properties
import Proofs.operator_subobject_bounds
import Proofs.factorial_coefficient_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski
open InnerProductSpace Module Submodule

theorem lattice_reduction_implies_approximation_algebraic_number_theory_minkowski_4 : lattice_reduction_implies_approximation_algebraic_number_theory_minkowski_2 := by
  intro val_D_L upper lower _ E _ _ n b ρ ρ' hb exists_orthogonal_nilpotent_element h_matrix_identity_2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b, rfl, fun j => j.elim0, fun _ i => i.elim0⟩
  obtain ⟨b₁, hb₁, h_deformation, h_k_lt_z⟩ := val_D_L E n b hb
  have h_span_eq_2 : span ℝ (Set.range b₁) = span ℝ (Set.range b) := by
    rw [← span_span_of_tower ℤ ℝ (Set.range b₁), h_deformation, span_span_of_tower]
  have bound_monotone_exponent : ∀ k, ‖gramSchmidt ℝ b₁ k‖ ≤ n * ρ' :=
    upper E n b₁ ρ' hb₁ h_k_lt_z fun y hy hy0 hy' => h_matrix_identity_2 y (h_span_eq_2 ▸ hy) hy0 (h_deformation ▸ hy')
  set Λ := Real.exp (Real.log n * (1 + Real.log n / 2))
  have h_lambda_pos : 0 < Λ := Real.exp_pos _
  have h0 := gramSchmidt_def'' ℝ b₁ ⟨0, hn⟩
  rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi))
      (Nat.not_lt_zero _), add_zero] at h0
  have h1 : 1 ≤ ρ * ‖gramSchmidt ℝ b₁ ⟨0, hn⟩‖ := by
    rw [← h0]
    exact exists_orthogonal_nilpotent_element _ (h_deformation ▸ subset_span ⟨⟨0, hn⟩, rfl⟩) (hb₁.ne_zero _)
  have hρ : 0 < ρ := by
    by_contra h
    nlinarith [norm_nonneg (gramSchmidt ℝ b₁ ⟨0, hn⟩)]
  have ideal_restriction_norm_bound : ∀ k, 1 / (ρ * Λ) ≤ ‖gramSchmidt ℝ b₁ k‖ := by
    intro k
    have h2 := lower E n b₁ hb₁ h_k_lt_z ⟨0, hn⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le]
  obtain ⟨U, hU, height_bound_bilinear, hypothesis_name⟩ := gram_schmidt_integer_matrix_bound b₁ (by positivity) bound_monotone_exponent ideal_restriction_norm_bound
  set L := span ℤ (Set.range b₁)
  have morphism_evaluation_at_points : LinearIndependent ℤ b₁ := hb₁.restrict_scalars' ℤ
  obtain ⟨ω, hω⟩ := exists_basis_mapped_by_unimodular L.subtype.toAddMonoidHom Subtype.val_injective
    (Basis.span morphism_evaluation_at_points) b₁ hb₁ (by congr 2; funext i; exact (Basis.coe_span_apply morphism_evaluation_at_points i).symm) U hU
  have hrows : (fun i => ∑ j, (U i j : ℝ) • b₁ j) = L.subtype ∘ ω := funext fun i => (hω i).symm
  refine ⟨fun i => ∑ j, (U i j : ℝ) • b₁ j, ?_, fun j => ?_, fun c i => ?_⟩
  · rw [hrows, Set.range_comp, ← map_span, ω.span_eq, map_subtype_top, h_deformation]
  · calc ‖∑ k, (U j k : ℝ) • b₁ k‖ ≤ n * (n : ℝ) ^ Nat.clog 2 n * (n * ρ') := height_bound_bilinear j
      _ = (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ' := by ring
  · calc |c i| ≤ n * (n : ℝ) ^ Nat.clog 2 n * ‖∑ k, c k • ∑ j,
          (U k j : ℝ) • b₁ j‖ / (1 / (ρ * Λ)) := hypothesis_name c i
      _ = (n : ℝ) ^ (Nat.clog 2 n + 1) * Λ * ρ * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ := by
        field_simp
        ring

end bounded_height_framework.algebraic_number_theory_minkowski

section

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace bounded_height_framework.algebraic_number_theory_minkowski

variable {F : Type} [Field F] [NumberField F]

theorem mixed_space_not_in_exceptional_set {J : FractionalIdeal (𝓞 F)⁰ F} {x : mixedSpace F} {ε : ℝ}
    (hε : 0 < ε)
    (hD : √|(discr F : ℝ)| ≤ (6 / ε) ^ finrank ℚ F) (hx : x ∉ mixed_space_approximation_set J ε) :
        good_pair_condition_algebraic_number_theory_minkowski_2 x ε J := by
  intro a ha b hb hab
  by_cases ha0 : a = 0
  · subst ha0
    have corollary_Q : b ≠ 0 := hab.resolve_left (by simp)
    obtain ⟨w, hw⟩ := fractional_ideal_abs_norm_place_bound hb corollary_Q
    refine ⟨w, ?_⟩
    simp only [map_zero, mul_zero, add_zero, normAtPlace_apply]
    calc √|(discr F : ℝ)| * ((FractionalIdeal.absNorm J : ℚ) : ℝ) ≤
          (6 / ε) ^ finrank ℚ F * w b ^ finrank ℚ F :=
          mul_le_mul hD hw (by exact_mod_cast FractionalIdeal.absNorm_nonneg J) (by positivity)
      _ = (6 * (w b / ε)) ^ finrank ℚ F := by rw [← mul_pow]; ring_nf
      _ ≤ (6 * max 0 (w b / ε)) ^ finrank ℚ F := by gcongr; exact le_max_right _ _
  · by_contra h
    push Not at h
    exact hx ⟨a, ha, ha0, b, hb, h⟩

theorem simultaneous_approximation_conjecture_algebraic_number_theory_minkowski_3 : simultaneous_approximation_conjecture_algebraic_number_theory_minkowski_2 := by
  intro F _ _ I I' hI hI'
  obtain ⟨ε₁, hε₁, h₁⟩ := fundamental_domain_volume_bound_algebraic_number_theory_minkowski_3 hI
  obtain ⟨ε₂, hε₂, h₂⟩ := fundamental_domain_volume_bound_algebraic_number_theory_minkowski_3 hI'
  set s := √|(discr F : ℝ)|
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  set ε := min ε₁ (min ε₂ (6 / (s + 1)))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (by positivity))
  have hD : s ≤ (6 / ε) ^ finrank ℚ F := by
    have reduction_coordinate_height_dichotomy : s + 1 ≤ 6 / ε := by
      rw [le_div_iff₀ hε]
      calc (s + 1) * ε ≤ (s + 1) * (6 / (s + 1)) := by
            gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = 6 := by field_simp
    calc s ≤ 6 / ε := by linarith
      _ ≤ (6 / ε) ^ finrank ℚ F := le_self_pow₀ (by linarith) finrank_pos.ne'
  set D := fundamentalDomain (latticeBasis F)
  have hA := h₁ ε hε (min_le_left _ _)
  have hB := h₂ ε hε ((min_le_right _ _).trans (min_le_left _ _))
  have hlt : volume ((mixed_space_approximation_set I ε ∪ mixed_space_approximation_set I' ε) ∩ D) < volume D := by
    have hle : volume ((mixed_space_approximation_set I ε ∪ mixed_space_approximation_set I' ε) ∩ D) ≤
        volume (mixed_space_approximation_set I ε ∩ D) + volume (mixed_space_approximation_set I' ε ∩ D) := by
      rw [Set.union_inter_distrib_right]; exact measure_union_le _ _
    refine hle.trans_lt ?_
    have h_diff_det : volume D ≠ ⊤ := (fundamentalDomain_isBounded (latticeBasis F)).measure_lt_top.ne
    have hA' : volume (mixed_space_approximation_set I ε ∩ D) ≠ ⊤ :=
        ne_top_of_le_ne_top h_diff_det (measure_mono Set.inter_subset_right)
    have hB' : volume (mixed_space_approximation_set I' ε ∩ D) ≠ ⊤ :=
        ne_top_of_le_ne_top h_diff_det (measure_mono Set.inter_subset_right)
    rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.2 ⟨hA', hB'⟩) h_diff_det,
        ENNReal.toReal_add hA' hB']
    rw [← ENNReal.toReal_lt_toReal (by finiteness) h_diff_det, ENNReal.toReal_mul] at hA hB
    norm_num at hA hB
    linarith
  obtain ⟨x, hxD, hx⟩ : ∃ x ∈ D, x ∉ mixed_space_approximation_set I ε ∪ mixed_space_approximation_set I' ε := by
    by_contra h
    push Not at h
    exact (lt_irrefl _) (hlt.trans_le (measure_mono fun y hy => ⟨h y hy, hy⟩))
  rw [Set.mem_union, not_or] at hx
  exact ⟨x, ε, hε, mixed_space_not_in_exceptional_set hε hD hx.1,
      mixed_space_not_in_exceptional_set hε hD hx.2⟩

end bounded_height_framework.algebraic_number_theory_minkowski

end

namespace bounded_height_framework.algebraic_number_theory_minkowski

theorem degree_bound_implies_property_algebraic_number_theory_minkowski_3 : degree_bound_implies_property_algebraic_number_theory_minkowski_2 := fun _ _ _ _ _ _ h =>
  ⟨fun ℓ _ _ _ _ t X Y => h.op_relation_monotone ℓ t X Y, fun ℓ _ _ _ t t' S n h_norm_sq_nonneg hn =>
      h.evaluation_invariant_under_op ℓ t t' S n h_norm_sq_nonneg hn,
    fun ℓ y hy => h.prime_valuation_property ℓ y hy⟩

end bounded_height_framework.algebraic_number_theory_minkowski

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski

theorem degree_decomposition_exists_algebraic_number_theory_minkowski_3 : degree_decomposition_exists_algebraic_number_theory_minkowski_2 := fun _A d _F _ _ _ω e _B he power_2 =>
  ⟨number_field_moment_matrix.admissible_family_scaled power_2.tostructure_with_basis_and_compatibility e d he,
      number_field_moment_matrix.degree_bound_preservation_under_admissible_scaling d power_2 he⟩

end bounded_height_framework.algebraic_number_theory_minkowski

end
