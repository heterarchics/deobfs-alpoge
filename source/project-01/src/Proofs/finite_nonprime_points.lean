import Proofs.homogeneous_poly_finiteness_2

open MvPolynomial bounded_height_framework_2.V.extended_scheme_height_properties

namespace bounded_height_framework_2.main_multivariable_approximation

def finite_nonprime_points : Prop := ∀ (F : Type) [Field F] [CharZero F] (X : projective_scheme_data F), (⊤ : IntermediateField ℚ F).FG →
  {x : Projectivization F (Fin (X.M + 1) → F) | X.frame_structure_ideal_saturation_main_theorems x.rep ∧ ¬ ∃ (I : Ideal (MvPolynomial (Fin (X.M + 1)) F))
    (_ : I.IsPrime) (hI : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I) (hr : ∃ b, MvPolynomial.X b ∉ I) (n : ℕ),
      X.ideal ≤ I ∧ (∀ p ∈ I, aeval x.rep p = 0) ∧ 0 < n ∧ has_transcendence_basis F (projective_scheme_data.mk X.M I hI hr).function_field_adjoin n ∧
        schneider_transcendence_height.no_valuation_bound_exists F (projective_scheme_data.mk X.M I hI hr).function_field_adjoin}.Finite

theorem finite_nonprime_points_proof (dense : schneider_transcendence_height.non_degeneracy_implies_property_schneider_transcendence_height_2) (component : infinite_set_ideal_approximation_main_multivariable_approximation_2) : finite_nonprime_points := by
  intro F _ _ X hF
  by_contra hinf
  obtain ⟨V, hM, n, Q, hn, pred_trace, hQ, hg⟩ := component F X.M _ hinf
  obtain ⟨M, I, hI, hr⟩ := V
  obtain rfl : M = X.M := hM
  have hiff : ∀ (g : MvPolynomial (Fin (X.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ I) := by
    intro g e he
    simpa using (hg g e he).1
  have existence_special_eigenvector : ∀ x ∈ Q, ∀ p ∈ I, aeval x.rep p = 0 := by
    intro x hx p hp
    rw [← sum_homogeneousComponent p, map_sum]
    exact Finset.sum_eq_zero fun d _ =>
      (hiff _ d (homogeneousComponent_isHomogeneous d p)).2 (hI p hp d) x hx
  have hle : X.ideal ≤ I := by
    intro p hp
    rw [← sum_homogeneousComponent p]
    exact Ideal.sum_mem _ fun d _ => (hiff _ d (homogeneousComponent_isHomogeneous d p)).1
      fun x hx => (hQ hx).1.2 _ (X.homogeneous p hp d)
  obtain ⟨x, hx⟩ := (hg 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  refine (hQ hx).2 ⟨I, inferInstance, hI, hr, n, hle, existence_special_eigenvector x hx, hn, pred_trace, dense F _ F hF ?_⟩
  rintro ⟨G, e, he, hG, hz⟩
  exact hG ((hiff G e he).1 fun y hy => hz y.rep ⟨y.rep_nonzero, existence_special_eigenvector y hy⟩)

end bounded_height_framework_2.main_multivariable_approximation
