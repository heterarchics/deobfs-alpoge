import Proofs.good_valuation_transfer
import Proofs.valuation_integral_closure

set_option autoImplicit false
noncomputable section

namespace ideal_saturation_main_theorems.B
theorem ambient_hypotheses_imply_transcendence_basis_valuation : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → transcendence_basis_valuation_condition := by
  intro o K Ω _ _ _ _ _ _ p τ E fg hτ hE σ _ _ O u i hu
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  rcases finite_orbit_finiteness.split o.implies_valuation_bound_transcendence_basis_replacement fg hτ hu with h | ⟨q, u₀, w, i₀, a, b⟩
  · exact Or.inl fun z hz => h z ((hE z).1 hz)
  have h_k_exists_2 := fun z => (hE z).trans (b z)
  obtain ⟨hw, G, al⟩ := finite_orbit_finiteness.log2_color_count E h_k_exists_2 o.valuation_extension_property_instance fg a
  obtain ⟨L, _, _, _, _, _, ρ, e, f2, e0, hρ, un, adjugate_times_eval, scalar_mul_filtration_step⟩ := finite_orbit_finiteness.iterate_next o.valuation_extension_property_instance o.eta fg a
  have : IsGalois K Ω := { }
  have : IsGalois L Ω := IsGalois.tower_top_of_isGalois K L Ω
  have iterated_power_tower_bounded_height_finiteness : ∀ s, algebraMap L Ω (algebraMap K L s) = algebraMap K Ω s := fun s => (IsScalarTower.algebraMap_apply K L Ω s).symm
  have sub_zero_one : ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range (algebraMap K Ω ∘ u₀))) (algebraMap K Ω (u₀ j)) := fun j =>
    isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range (algebraMap K Ω ∘ u₀)))
  have hL : ∀ z, z ∈ E ↔ IsAlgebraic (Algebra.adjoin ℚ (Set.range (algebraMap L Ω ∘ algebraMap K L ∘ u₀))) z := by
    rw [show algebraMap L Ω ∘ algebraMap K L ∘ u₀ = algebraMap K Ω ∘ u₀ from funext fun j => iterated_power_tower_bounded_height_finiteness _]
    exact h_k_exists_2
  obtain ⟨V, hV⟩ : ∃ V : Subring E, ∀ a, a ∈ V ↔ algebraMap E Ω a ∈ O ∧ algebraMap E Ω a ∈ (algebraMap L Ω).fieldRange :=
    ⟨(O.toSubring ⊓ (algebraMap L Ω).fieldRange.toSubring).comap (algebraMap E Ω), fun _ => Iff.rfl⟩
  have he : ∀ P, MvPolynomial.eval₂Hom ((E.val : E →+* Ω).comp V.subtype) (algebraMap K Ω ∘ w) P = MvPolynomial.aeval (algebraMap K Ω ∘ w) (MvPolynomial.map V.subtype P) := fun P =>
    (MvPolynomial.eval₂_map V.subtype (algebraMap K Ω ∘ w) (algebraMap E Ω) P).symm
  obtain ⟨θ, χ, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index⟩ := finite_orbit_finiteness.last_active_index E hL o.galois_fixed_matrix_entries f2 adjugate_times_eval (by rwa [Function.update_self]) (fun j => (h_k_exists_2 _).2 (by
    by_cases z : j = i₀
    · rw [z, Function.update_self]
      refine IsAlgebraic.of_pow e0 ?_
      rw [hρ]
      exact sub_zero_one i₀
    · rw [Function.update_of_ne fun y => z (Sum.inl_injective y), Function.comp_apply, iterated_power_tower_bounded_height_finiteness]
      exact sub_zero_one j)) (fun j => by
    rw [Function.update_of_ne Sum.inr_ne_inl, Function.comp_apply, iterated_power_tower_bounded_height_finiteness]
    rfl) hw G V hV _ he
  refine Or.inr ⟨q, algebraMap K Ω ∘ w, θ, V, χ, _, rfl, (finite_orbit_finiteness.is_unit_of_is_unit_submodule hw G).isTranscendenceBasis_iff_isAlgebraic.2 al, fun a => ((hV _).1 a.2).1,
    fun P => ⟨fun l α => ?_, finite_orbit_finiteness.bounded_cover_monotone ((E.val : E →+* Ω).comp V.subtype) hw P⟩, hw, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, fun s m => ?_, fun D h a => scalar_mul_filtration_step (D.restrictScalars ℤ) h _ ((hV _).1 a.2).2 ((hV _).1 a.2).1⟩
  · have := G (MvPolynomial.map V.subtype P) (fun β => by rw [MvPolynomial.coeff_map]; exact ((hV _).1 (P.coeff β).2).1) ((congrArg O.valuation (he P)).symm.trans_lt l) α
    rw [MvPolynomial.coeff_map] at this
    exact this
  · have := shifted_cl_index (algebraMap K L s) (by rwa [iterated_power_tower_bounded_height_finiteness])
    rw [iterated_power_tower_bounded_height_finiteness] at this
    exact this
end ideal_saturation_main_theorems.B
