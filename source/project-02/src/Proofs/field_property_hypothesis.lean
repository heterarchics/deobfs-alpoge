import Proofs.ultraproduct_valuation_torsion

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V Module Filter WithZero
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data ultraproduct_valuation_hierarchy
open scoped Classical
open ultraproduct_valuation_torsion

theorem field_property_from_hypothesis (h : prop_level_14) : valuation_approximation_hierarchy.valuation_transfer_main := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hc _ _ _ _ g hg M hM
  have := hM.fn
  choose π val using exists_valuation_strict_on_ideal h.construct_jacket_instance he hl hc hg hM
  have reg : ∀ P (z : M) w, z = ℓ w → ((π P).1 z ≤ 1 ↔ ∀ᶠ k in 𝒰, (P k).1 (w k) ≤ 1) := fun P z w => val P z w 0
  have surj : Function.Surjective π := fun Q => by
    obtain ⟨R, r1, r2⟩ := h.valuation_subring_limit_membership_2 𝒰 E L K Ω e ℓ he hl hc inferInstance inferInstance M hM.fn
      Q.1.valuationSubring fun a => valuation_unit_bound_valuation_derivation_degree Q a
    have ex : ∀ k, ∃ P : place_type_measure_minkowski_constructions (E k) (L k), R k ≠ ⊤ → ∀ f, f ∈ R k ↔ P.1 f ≤ 1 := fun k => by
      by_cases c : R k = ⊤
      · exact ⟨Classical.arbitrary _, fun a => (a c).elim⟩
      · exact (valuation_subring_gives_place (R k) c (r1 k)).imp fun _ a _ => a
    choose P hP using ex
    obtain ⟨u, hu⟩ := hl.1 (Q.u⁻¹ : M)
    have ne : ∀ᶠ k in 𝒰, u k ∉ R k := Ultrafilter.eventually_not.2 fun a => by
      have := r2 _ _ hu.symm a
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, valuation_unit_value, ← exp_neg, ← exp_zero, exp_le_exp] at this
      omega
    refine ⟨P, valuation_extensionality_valuation_derivation_degree_2 fun z a => ?_⟩
    obtain ⟨w, hw⟩ := hl.1 z
    exact r2 z w hw.symm ((ne.and ((reg P z w hw.symm).1 a)).mono fun k c =>
      (hP k (fun t => c.1 (t ▸ trivial)) _).2 c.2)
  have inj : ∀ P P', π P = π P' ↔ ∀ᶠ k in 𝒰, P k = P' k := fun P P' => by
    refine ⟨fun a => by_contra fun c => ?_, fun a => valuation_extensionality_valuation_derivation_degree_2 fun z b => ?_⟩
    · choose b exponential_size_bound product_le_exponential using fun k => torsion_point_exponential h.construct_jacket_instance (P k) (n := 2 * g + 1) (by rw [hg]; omega)
      have := (reg P' ⟨_, ultraproduct_integral_element_membership hM exponential_size_bound⟩ b rfl).2 ((Ultrafilter.eventually_not.2 c).mono fun k d => by
        simpa [Finsupp.single_eq_of_ne' d] using mem_bounded_iff_valuation_bound.1 (exponential_size_bound k) (P' k))
      obtain ⟨k, d⟩ := ((reg P _ b rfl).1 (a ▸ this)).exists
      rw [product_le_exponential, ← exp_zero, exp_le_exp] at d
      omega
    · obtain ⟨w, hw⟩ := hl.1 z
      exact (reg P' z w hw.symm).2 ((a.and ((reg P z w hw.symm).1 b)).mono fun k c => c.1 ▸ c.2)
  refine ⟨π, surj, inj, val, fun P z w hz => ?_, fun P z w n hz => ?_⟩
  · by_cases c : (π P).1 z ≤ 1
    · refine place_type_measure_minkowski_constructions.valuation_residue_unique _ (transcendental_valuation_approximation.uniformizer_valuation_lt_one.2 ((val P _ (w - fun k => algebraMap _ _ ((P k).ev (w k))) _ ?_).2
        (((reg P z w hz).1 c).mono fun k a => transcendental_valuation_approximation.uniformizer_valuation_lt_one.1 ((P k).valuation_sub_algebra_map_lt_one a))))
      rw [map_sub, ← hc, ← hz]
      rfl
    · rw [place_type_measure_minkowski_constructions.ev_eq_zero_of_val_gt_one _ (not_le.1 c), eq_comm, he.2]
      exact (Ultrafilter.eventually_not.2 fun a => c ((reg P z w hz).2 a)).mono fun k a => place_type_measure_minkowski_constructions.ev_eq_zero_of_val_gt_one _ (not_le.1 a)
  · have key : ∀ P', (π P').1 z ≤ exp ((n • scaled_y0 (π P)) (π P')) ↔
        ∀ᶠ k in 𝒰, (P' k).1 (w k) ≤ exp ((n • scaled_y0 (P k)) (P' k)) := fun P' => by
      refine (val P' z w _ hz).trans (eventually_congr ?_)
      by_cases c : π P = π P'
      · exact ((inj _ _).1 c).mono fun k a => by simp [c, a]
      · exact (Ultrafilter.eventually_not.2 fun a => c ((inj _ _).2 a)).mono fun k a => by
          simp [Finsupp.single_eq_of_ne' c, Finsupp.single_eq_of_ne' a]
    refine ⟨fun a => ?_, fun a => mem_bounded_iff_valuation_bound.2 fun Q => ?_⟩
    · have ex : ∀ k, ∃ P' : place_type_measure_minkowski_constructions (E k) (L k), P'.1 (w k) ≤ exp ((n • scaled_y0 (P k)) P') → w k ∈ bounded_element_submodule (n • scaled_y0 (P k)) :=
        fun k => by
          by_cases c : w k ∈ bounded_element_submodule (n • scaled_y0 (P k))
          · exact ⟨P k, fun _ => c⟩
          · exact (not_forall.1 (mt mem_bounded_iff_valuation_bound.2 c)).imp fun _ b d => (b d).elim
      choose P' hP' using ex
      exact ((key P').1 (mem_bounded_iff_valuation_bound.1 a _)).mono hP'
    · obtain ⟨P', rfl⟩ := surj Q
      exact (key P').2 (a.mono fun k b => mem_bounded_iff_valuation_bound.1 b _)

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
