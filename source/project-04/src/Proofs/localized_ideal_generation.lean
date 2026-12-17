import Proofs.ideal_sheaf_implication_chain

open bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation

namespace graded_ring_localization_2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem localized_ring_is_noetherian (Y : presentation_data_descent_data_frobenius_lifting k K) (b : Fin (Y.M + 1)) :
    IsNoetherianRing (Y.invert_coordinate b) := by
  classical
  refine isNoetherianRing_of_fg ⟨(Set.finite_range fun i => Y.x i / Y.x b).toFinset, ?_⟩
  simp [presentation_data_descent_data_frobenius_lifting.invert_coordinate]

theorem ideal_element_degree_extension (Y : presentation_data_descent_data_frobenius_lifting k K) (J : ∀ b, Ideal (Y.invert_coordinate b)) {b c : Fin (Y.M + 1)}
    {s : Y.invert_coordinate b} {e E : ℕ} (he : e ≤ E) {s' : Y.invert_coordinate c} (hs' : s' ∈ J c)
    (complex_sign_to_zmod2 : (s' : K) = s * (Y.x b / Y.x c) ^ e) :
    ∃ y : Y.invert_coordinate c, y ∈ J c ∧ (y : K) = s * Y.x b ^ E / Y.x c ^ E := by
  let u : Y.invert_coordinate c := ⟨Y.x b / Y.x c, Algebra.subset_adjoin ⟨b, rfl⟩⟩
  refine ⟨s' * u ^ (E - e), Ideal.mul_mem_right _ _ hs', ?_⟩
  have hu : (u : K) = Y.x b / Y.x c := rfl
  rw [mul_div_assoc, ← div_pow]
  push_cast
  rw [complex_sign_to_zmod2, hu, mul_assoc, ← pow_add, Nat.add_sub_cancel' he]

end graded_ring_localization_2

open graded_ring_localization_2 in
theorem ideal_generation_property_holds : ideal_generation_property_main_multivariable_approximation := by
  intro k K _ _ _ Y J left_kernel_of_one_minus_eps
  classical
  have hfg : ∀ b, (J b).FG := fun b =>
    haveI := localized_ring_is_noetherian Y b
    IsNoetherian.noetherian (J b)
  choose S hS using hfg
  let ι := Σ b : Fin (Y.M + 1), (S b : Set (Y.invert_coordinate b))
  have hmem : ∀ i : ι, (i.2 : Y.invert_coordinate i.1) ∈ J i.1 := fun i => hS i.1 ▸ Ideal.subset_span i.2.2
  choose e a' ha' complex_sign_to_zmod2 using fun (i : ι) c => left_kernel_of_one_minus_eps i.1 c i.2 (hmem i)
  let E := Finset.univ.sup fun p : ι × Fin (Y.M + 1) => e p.1 p.2
  have he : ∀ i c, e i c ≤ E := fun i c =>
    Finset.le_sup (f := fun p : ι × Fin (Y.M + 1) => e p.1 p.2) (Finset.mem_univ (i, c))
  let G : ι → K := fun i => ((i.2 : Y.invert_coordinate i.1) : K) * Y.x i.1 ^ E
  choose y hy hyv using fun (i : ι) c => ideal_element_degree_extension Y J (he i c) (ha' i c) (complex_sign_to_zmod2 i c)
  let eqv := Fintype.equivFin ι
  refine ⟨Fintype.card ι, E, fun l => G (eqv.symm l), fun c l => y (eqv.symm l) c,
    fun c => ⟨fun l => hyv _ _, le_antisymm ?_ ?_⟩⟩
  · rw [← hS c, Ideal.span_le]
    intro s hs
    have homogeneous_component_id : y ⟨c, ⟨s, hs⟩⟩ c = s := Subtype.ext <| by
      rw [hyv]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ (Y.x_ne c))
    refine Ideal.subset_span ⟨eqv ⟨c, ⟨s, hs⟩⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact homogeneous_component_id
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact hy _ _

end bounded_height_framework.main_multivariable_approximation
