module
public import Proofs.multi_level_vanishing_bounds

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.additive_pair_structure

open MvPolynomial

variable {g M : ℕ}

theorem bounded_height_number_field_conditions.mono {s s' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : s ≤ s') (hP : bounded_height_number_field_conditions s P) :
    bounded_height_number_field_conditions s' P := by
  exact ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem bounded_height_number_field_conditions.rename_equiv {s : ℕ} {σ τ : Type} (e : σ ≃ τ) {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions s P) :
    bounded_height_number_field_conditions s (rename e P) := by
  classical
  refine ⟨(totalDegree_rename_le _ _).trans hP.1, ?_⟩
  rw [support_rename_of_injective e.injective,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective e.injective hab]
  simp only [coeff_rename_mapDomain _ e.injective]
  exact hP.2

theorem bounded_height_number_field_conditions.weighted_homogeneous_component_frame_existence_vanishing_bounds {s : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions s P)
    (w : σ → ℕ) (j : ℕ) : bounded_height_number_field_conditions s (weightedHomogeneousComponent w j P) := by
  have hsub : (MvPolynomial.weightedHomogeneousComponent w j P).support ⊆ P.support := by
    intro d hd
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hd
    rw [mem_support_iff]
    split_ifs at hd
    · exact hd
    · exact absurd rfl hd
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hP.1, le_trans ?_ hP.2⟩
  refine (Finset.sum_le_sum_of_subset hsub).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

theorem simultaneous_vanishing_simultaneous_vanishing_lift.mono {s s' : ℕ} {ι D : Type} {H : Set D} {F : ι → D → ℂ} (h : s ≤ s') (hF : simultaneous_vanishing_simultaneous_vanishing_lift s H F) :
    simultaneous_vanishing_simultaneous_vanishing_lift s' H F := by
  obtain ⟨P, hP0, hPb, h_matrix_identity⟩ := hF
  exact ⟨P, hP0, hPb.mono h, h_matrix_identity⟩

theorem frame_dependent_vanishing.mono {s s' k : ℕ} {u : Matrix (Fin g) (Fin g) ℂ → ℂ} (h : s ≤ s') (hu : frame_dependent_vanishing s M k u) :
    frame_dependent_vanishing s' M k u := by
  exact fun f => (hu f).mono h

theorem vanishing_implies_zero_frame_existence_vanishing_bounds.mono {C C' : ℕ} (h : C ≤ C') (hC : vanishing_implies_zero_frame_existence_vanishing_bounds g M C) : vanishing_implies_zero_frame_existence_vanishing_bounds g M C' := by
  intro d F hF h_homogeneous_in_set
  refine hC d F hF fun Γ G hG hΓ m hm => h_homogeneous_in_set Γ G hG hΓ m (hm.trans ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

end bounded_height_framework_2.gaussian_theta_transformations.additive_pair_structure
