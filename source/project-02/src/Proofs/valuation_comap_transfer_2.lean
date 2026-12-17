import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace valuation_pullback_unit

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem valuation_comap_unit_iff {E : Type} [Field E] (φ : E →+* K) (O : ValuationSubring K) (a : E) :
    (O.comap φ).valuation a = 1 ↔ O.valuation (φ a) = 1 := by
  have h1 := comap_valuation_order_comparison_height_valuation_transfer φ O a 1
  have h2 := comap_valuation_order_comparison_height_valuation_transfer φ O 1 a
  simp only [map_one] at h1 h2
  constructor
  · intro h
    exact le_antisymm (h1.1 h.le) (h2.1 h.ge)
  · intro h
    exact le_antisymm (h1.2 h.le) (h2.2 h.ge)

end valuation_pullback_unit

theorem valuation_pullback_unit : long_implication_chain_to_intermediate_field_transfer := by
  intro exists_smooth_refinement_2 trdeg centre combined_height_bound_conclusion_valuation_transcendence finiteSupport restriction refine main_implication_15 valuation_implies_embedding
  rintro L K _ _ _ _ X E hX ⟨Y₀⟩
  classical
  obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
  obtain ⟨p, hp⟩ := trdeg L E ⟨Y₀⟩
  obtain ⟨T, h_zero_mem_2, hT⟩ := valuation_implies_embedding L K X E Y₀ n p hn hp hX
  have hS : {O : ValuationSubring K | is_valuation_ring_of_chart X O ∧ ∃ a ∈ T, O.valuation a ≠ 1}.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion T.finite_toSet fun a ha =>
      finiteSupport L K X a fun h0 => h_zero_mem_2 (h0 ▸ ha)) ?_
    rintro O ⟨hO, a, ha, frame_derivative_formula⟩
    exact Set.mem_biUnion (x := a) ha ⟨hO, frame_derivative_formula⟩
  let generator_map_basis_enumeration_generator_decomposition : ValuationSubring K → Fin (p - 1) → E := fun O =>
    if h : n_residue_valuation_subring L p (O.comap (algebraMap E K)) then Classical.choose h.2.2 else 0
  have hzf : ∀ O, n_residue_valuation_subring L p (O.comap (algebraMap E K)) →
      admissible_data_condition_linear_recurrence_and_polynomial_bounds L (O.comap (algebraMap E K)) (generator_map_basis_enumeration_generator_decomposition O) := by
    intro O h
    have hs := (Classical.choose_spec h.2.2).2
    have he : generator_map_basis_enumeration_generator_decomposition O = Classical.choose h.2.2 := by simp only [generator_map_basis_enumeration_generator_decomposition, h, dite_true]
    rw [he]
    exact hs
  let matrix_entry_size_bound : Finset E := hS.toFinset.biUnion fun O => Finset.univ.image (generator_map_basis_enumeration_generator_decomposition O)
  obtain ⟨Y₁, h_y1_bound, pos_def_preserved⟩ := refine L E Y₀ matrix_entry_size_bound
  obtain ⟨Y, hY, exists_y⟩ := exists_smooth_refinement_2 L E Y₁
  refine ⟨Y, hY, fun O hO => ?_⟩
  by_cases htop : O.comap (algebraMap E K) = ⊤
  · exact Or.inl htop
  right
  have gauss_valuation_on_polynomials := combined_height_bound_conclusion_valuation_transcendence L K X n O hn hX hO
  have hL : ∀ a : L, algebraMap L E a ∈ O.comap (algebraMap E K) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact gauss_valuation_on_polynomials.1 a
  obtain ⟨b, q, -, hq⟩ := centre L E Y (O.comap (algebraMap E K)) hL
  have eventually_near_zero_2 : ∀ a ∈ Y.local_deriv_bound b, a ∈ O.comap (algebraMap E K) := fun a ha =>
    hq (element_in_localization_at_prime q ha)
  obtain ⟨b₁, hb₁⟩ := exists_y b
  by_cases hgen : ∀ a ∈ T, O.valuation a = 1
  ·
    obtain ⟨hx, σ, h_generic⟩ := hT O hO hgen
    obtain ⟨b₀, hb₀⟩ := h_y1_bound b₁
    have hunit : ∀ i, (O.comap (algebraMap E K)).valuation (Y₀.x i) = 1 := fun i =>
      (valuation_pullback_unit.valuation_comap_unit_iff (algebraMap E K) O (Y₀.x i)).2 (hx i)
    refine main_implication_15 L E Y p b _ (fun i => Y₀.x (σ i)) hp hY htop eventually_near_zero_2 ?_ ?_
    · intro P hP
      rw [valuation_pullback_unit.valuation_comap_unit_iff, ← MvPolynomial.aeval_algebraMap_apply]
      exact h_generic P hP
    · intro i
      refine ⟨Y₀.x (σ i) / Y₀.x b₀, hb₁ (hb₀ (ratio_in_localization Y₀ b₀ _)), Y₀.x 0 / Y₀.x b₀,
        hb₁ (hb₀ (ratio_in_localization Y₀ b₀ _)), ?_, ?_⟩
      · rw [map_div₀, hunit 0, hunit b₀, div_one]
      · have := Y₀.x_ne b₀
        rw [Y₀.x_zero]
        field_simp
  ·
    simp only [not_forall] at hgen
    obtain ⟨a, ha, hva⟩ := hgen
    have h_formally_smooth_8 : O ∈ {O : ValuationSubring K | is_valuation_ring_of_chart X O ∧ ∃ a ∈ T, O.valuation a ≠ 1} :=
      ⟨hO, a, ha, hva⟩
    have h_generic := hzf O (restriction L K E n p O hn hp gauss_valuation_on_polynomials htop)
    refine main_implication_15 L E Y p b _ (generator_map_basis_enumeration_generator_decomposition O) hp hY htop eventually_near_zero_2 h_generic fun i => ?_
    have hmem : generator_map_basis_enumeration_generator_decomposition O i ∈ matrix_entry_size_bound := Finset.mem_biUnion.2
      ⟨O, hS.mem_toFinset.2 h_formally_smooth_8, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hunit : (O.comap (algebraMap E K)).valuation (generator_map_basis_enumeration_generator_decomposition O i) = 1 := by
      have := h_generic (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
      rwa [MvPolynomial.aeval_X] at this
    rcases pos_def_preserved b₁ _ hmem with h | h
    · exact ⟨generator_map_basis_enumeration_generator_decomposition O i, hb₁ h, 1, one_mem _, map_one _, (div_one _).symm⟩
    · refine ⟨1, one_mem _, (generator_map_basis_enumeration_generator_decomposition O i)⁻¹, hb₁ h, ?_, ?_⟩
      · rw [map_inv₀, hunit, inv_one]
      · rw [one_div, inv_inv]

end bounded_height_framework.height_valuation_transfer
