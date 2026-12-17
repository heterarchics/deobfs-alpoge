import Proofs.holomorphic_local_sections

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.holomorphic_local_sections
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n}

omit [TopologicalSpace X] in
private theorem ncard_eq_card_of_bij_on_univ {ι : Type} {τ : ι → X} {F : Set X} (h : BijOn τ univ F) : F.ncard = Nat.card ι := by
  rw [← h.image_eq, h.injOn.ncard_image, ncard_univ]

theorem fiber_cardinality_on_discriminant_nonzero (hU : U.valid_branch_chart) (hc : IsPreconnected {ξ : complex_vector_main_multivariable_approximation n | MvPolynomial.eval ξ U.Δ ≠ 0}) {ξ : complex_vector_main_multivariable_approximation n}
    (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) : (U.fiber_of_p ξ).ncard = U.max_fiber_cardinality := by
  have hcont : ContinuousOn (fun ζ => (U.fiber_of_p ζ).ncard) {ζ : complex_vector_main_multivariable_approximation n | MvPolynomial.eval ζ U.Δ ≠ 0} := by
    intro ζ hζ
    obtain ⟨r, hr, σ, -, -, hσ⟩ := local_bijection_on_discriminant_nonzero_holomorphic_local_sections hU hζ
    refine (continuousAt_const.congr (f := fun _ => Nat.card (U.fiber_of_p ζ)) ?_).continuousWithinAt
    filter_upwards [ball_mem_nhds ζ hr] with η hη using (ncard_eq_card_of_bij_on_univ (hσ η hη)).symm
  refine le_antisymm (le_ciSup (f := fun ζ => (U.fiber_of_p ζ).ncard) ⟨(U.fiber_of_p ξ).ncard, ?_⟩ ξ) (ciSup_le ?_)
  all_goals
    have key : ∀ ζ, (U.fiber_of_p ζ).ncard ≤ (U.fiber_of_p ξ).ncard := fun ζ => by
      by_cases hζ : MvPolynomial.eval ζ U.Δ = 0
      · have : U.fiber_of_p ζ = ∅ := eq_empty_of_forall_notMem fun x hx => hU.2.1 x hx.1 (by rw [hx.2]; exact hζ)
        simp [this]
      · exact (hc.constant hcont hζ hξ).le
  · rintro _ ⟨ζ, rfl⟩
    exact key ζ
  · exact key

theorem local_section_uniqueness_on_convex_open (hU : U.valid_branch_chart) {O : Set (complex_vector_main_multivariable_approximation n)} (hO : IsOpen O) (hc : Convex ℝ O)
    (hΔ : ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) {x : X} (hx : x ∈ U.Ω) (hp : U.p x ∈ O) :
    ∃ σ, U.local_section O σ ∧ σ (U.p x) = x ∧ ∀ σ', U.local_section O σ' → σ' (U.p x) = x → EqOn σ' σ O := by
  classical
  have := hc.contractibleSpace ⟨_, hp⟩
  have := hO.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, hu⟩ := hU.2.2.1.existsUnique_continuousMap_lifts (A := O)
    ⟨Subtype.val, continuous_subtype_val⟩ (a₀ := ⟨_, hp⟩) (e₀ := ⟨x, hx⟩) rfl fun a => hΔ a a.2
  refine ⟨fun ξ => if h : ξ ∈ O then F ⟨ξ, h⟩ else x, ⟨hO, ?_, fun ξ hξ => ?_⟩, ?_, fun σ' h' e ξ hξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp F.continuous).congr fun a => ?_
    simp only [Function.comp_apply, domRestrict_apply, a.2, dite_true]
  · simp only [hξ, dite_true]
    exact ⟨(F _).2, congrFun hF ⟨ξ, hξ⟩⟩
  · simp only [hp, dite_true, hF0]
  · have := hu ⟨fun a => ⟨σ' a, (h'.2.2 a a.2).1⟩, (continuousOn_iff_continuous_domRestrict.1 h'.2.1).subtype_mk _⟩
      ⟨Subtype.ext e, funext fun a => (h'.2.2 a a.2).2⟩
    simp only [hξ, dite_true, ← this]
    rfl

theorem simultaneous_bijection_on_convex_open (hU : U.valid_branch_chart)
    (hd : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.fiber_of_p ξ).ncard = U.max_fiber_cardinality) {O : Set (complex_vector_main_multivariable_approximation n)} (hO : IsOpen O)
    (hc : Convex ℝ O) (hΔ : ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) : ∃ σ : Fin U.max_fiber_cardinality → complex_vector_main_multivariable_approximation n → X,
      (∀ i, U.local_section O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (U.fiber_of_p ξ) := by
  obtain ⟨poly_family, h_aeval_eq_4, h₀⟩ : ∃ poly_family, MvPolynomial.eval poly_family U.Δ ≠ 0 ∧ (O.Nonempty → poly_family ∈ O) := by
    rcases O.eq_empty_or_nonempty with rfl | ⟨ξ, hξ⟩
    · obtain ⟨ξ, hξ⟩ := nonzero_polynomial_has_nonzero_point hU.1
      exact ⟨ξ, hξ, fun h => absurd h not_nonempty_empty⟩
    · exact ⟨ξ, hΔ ξ hξ, fun _ => hξ⟩
  have := (hU.2.2.2 poly_family).to_subtype
  let e : Fin U.max_fiber_cardinality ≃ U.fiber_of_p poly_family := (Finite.equivFinOfCardEq (hd poly_family h_aeval_eq_4)).symm
  rcases O.eq_empty_or_nonempty with rfl | kernel_nonzero
  · exact ⟨fun i _ => e i, fun i => ⟨hO, continuousOn_empty _, fun _ h => h.elim⟩, fun _ h => h.elim⟩
  have hp : ∀ i, U.p (e i) = poly_family := fun i => (e i).2.2
  choose σ hσ h_sigma_exists_2 h_sigma_property_2 using fun i => local_section_uniqueness_on_convex_open hU hO hc hΔ (e i).2.1 (by rw [hp]; exact h₀ kernel_nonzero)
  simp only [hp] at h_sigma_exists_2 h_sigma_property_2
  refine ⟨σ, hσ, fun ξ hξ => ⟨fun i _ => (hσ i).2.2 ξ hξ, fun i _ j _ hij => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨hx, hq⟩ := (hσ i).2.2 ξ hξ
    obtain ⟨τ, -, -, hτ⟩ := local_section_uniqueness_on_convex_open hU hO hc hΔ hx (hq.symm ▸ hξ)
    rw [hq] at hτ
    have h1 := (hτ _ (hσ i) rfl (h₀ kernel_nonzero)).trans (hτ _ (hσ j) hij.symm (h₀ kernel_nonzero)).symm
    rw [h_sigma_exists_2, h_sigma_exists_2] at h1
    exact e.injective (Subtype.ext h1)
  · have hq : U.p x = ξ := hx.2
    obtain ⟨τ, hτ, h_sum_elim, -⟩ := local_section_uniqueness_on_convex_open hU hO hc hΔ hx.1 (hq.symm ▸ hξ)
    obtain ⟨i, hi⟩ := e.surjective ⟨τ poly_family, hτ.2.2 poly_family (h₀ kernel_nonzero)⟩
    refine ⟨i, mem_univ _, ?_⟩
    rw [hq] at h_sum_elim
    exact (h_sigma_property_2 i τ hτ (by rw [hi]) hξ).symm.trans h_sum_elim

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.holomorphic_local_sections
