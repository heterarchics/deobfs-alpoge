import Proofs.flat_derivation_extension
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.frame_rank_and_transcendence_degree

open bounded_height_framework.reduced_basis_valuation IntermediateField Module Cardinal

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]

omit [Algebra ℂ Ω] in
theorem existence_transcendental_element : ∃ x : F, Transcendental Ω x := by
  obtain ⟨x, hx, -⟩ := alg_closed_char_zero_with_transcendental_ext.finite_type_integral_finitely_generated (k := Ω) (F := F)
  exact ⟨x, hx⟩

omit [Algebra ℂ Ω] in
theorem ring_equiv_compatibility (i : Ω →+* Ω) (j : F ≃+* F)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (i c)) : compatible_field_extension i j.toRingHom := by
  obtain ⟨x, hx⟩ := existence_transcendental_element (Ω := Ω) (F := F)
  refine ⟨hj, ?_, ⟨j.symm x, by simpa using hx⟩⟩
  exact eq_top_iff.2 fun y _ => subset_adjoin _ _ ⟨j.symm y, by simp⟩

theorem field_automorphism_fixes_maximal_ideal {μ : Ω} (hμ : μ ∈ finite_set_of_pullbacks Ω F) (σ : Ω ≃ₐ[ℂ] Ω) (hσ : valuation_basis_data F (σ : Ω → Ω)) :
    σ μ = μ := by
  have := alg_closed_char_zero_with_transcendental_ext.h_alg_closed (k := Ω) (F := F)
  obtain ⟨j, hj⟩ := hσ
  exact (hμ Ω F (AlgHom.id ℂ Ω) σ.toAlgHom (RingEquiv.refl F).toRingHom j.toRingHom
    (ring_equiv_compatibility _ (RingEquiv.refl F) fun _ => rfl) (ring_equiv_compatibility _ j hj)).symm

theorem finite_support_of_section (h_hypothesis_2 : has_basis_decomposition) (hS : intermediate_field_finite_generation_and_fixed_point_property) :
    ∃ s : Finset Ω, finite_set_of_pullbacks Ω F ≤ adjoin ℂ (s : Set Ω) := by
  have := alg_closed_char_zero_with_transcendental_ext.h_alg_closed (k := Ω) (F := F)
  obtain ⟨s, hs⟩ := h_hypothesis_2 Ω F 0
  refine ⟨s, fun μ hμ => (hS ℂ Ω (finite_set_of_pullbacks Ω F) (adjoin ℂ (s : Set Ω))).2 inferInstance μ fun σ => ?_⟩
  obtain ⟨j, hj, -⟩ := hs σ.toRingEquiv fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩
  exact field_automorphism_fixes_maximal_ideal hμ (σ.restrictScalars ℂ) ⟨j, hj⟩

omit [Algebra ℂ Ω] in
theorem nonempty_frame (hL : conjecture_bundle_reduced_basis_valuation) : Nonempty (Frame Ω F) := by
  obtain ⟨x, hx⟩ := existence_transcendental_element (Ω := Ω) (F := F)
  obtain ⟨D, hD⟩ := hL.exists_derivation_unit Ω F x fun c hc => hx (hc ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

omit [Algebra ℂ Ω] in
theorem frame_rank_formula_transcendence_degree_frame_rank (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) (hg : 2 ≤ genus_2 Ω F) :
    FiniteDimensional Ω (X.R 2 0) ∧ finrank Ω (X.R 2 0) = 3 * genus_2 Ω F - 3 := by
  have total_coeff_degree : ((2 : ℤ) • X.K + 0 : divisor_data Ω F).degree_2 = 2 * (2 * (genus_2 Ω F : ℤ) - 2) := by
    rw [add_zero, divisor_data.divisor_smul_coeff, hL.rank_formula_3 Ω F X]
  refine ⟨hL.h_finite_dim_7 Ω F _, ?_⟩
  have h := hL.finrank_degree Ω F ((2 : ℤ) • X.K + 0) (by rw [total_coeff_degree]; omega)
  rw [total_coeff_degree] at h
  change finrank Ω (bounded_element_submodule Ω ((2 : ℤ) • X.K + 0)) = _
  omega

theorem exists_map_global (hD : derivation_nondegeneracy) {n : ℕ} (μ : Fin n → Ω) (hμ : AlgebraicIndependent ℂ μ) :
    ∃ d : Fin n → Derivation ℤ Ω Ω, (∀ i, linear_constraints (d i)) ∧
      ∀ i j, d i (μ j) = if j = i then 1 else 0 := by
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset (R := ℂ) hμ.to_subtype_range
  classical
  have key : ∀ i, ∃ d' : Derivation ℤ Ω Ω, linear_constraints d' ∧ ∀ j, d' (μ j) = if j = i then 1 else 0 := by
    intro i
    obtain ⟨d', ⟨h0, h1⟩, -⟩ := (hD ℂ Ω).1 t (↑) ht 0 fun b => if (b : Ω) = μ i then 1 else 0
    refine ⟨d', fun c => by simpa using h0 c, fun j => ?_⟩
    rw [show μ j = ((⟨μ j, hst ⟨j, rfl⟩⟩ : t) : Ω) from rfl, h1]
    simp [hμ.injective.eq_iff, eq_comm]
  choose d hd using key
  exact ⟨d, fun i => (hd i).1, fun i j => (hd i).2 j⟩

theorem char_poly_eval_bound (hL : conjecture_bundle_reduced_basis_valuation) (hP : derivation_extension_and_trace) (hD : derivation_nondegeneracy) (h_eval_property : row_op_closed_property) (hg : 2 ≤ genus_2 Ω F)
    {n : ℕ} (μ : Fin n → Ω) (hμ : AlgebraicIndependent ℂ μ) (hM : ∀ i, μ i ∈ finite_set_of_pullbacks Ω F) :
    n ≤ 3 * genus_2 Ω F - 3 := by
  obtain ⟨X⟩ := nonempty_frame (Ω := Ω) (F := F) hL
  obtain ⟨hfin, hrank⟩ := frame_rank_formula_transcendence_degree_frame_rank hL X hg
  obtain ⟨-, θ, -, hθ, -, -⟩ := hP Ω F X
  obtain ⟨d, h_linear_map_2, h_matrix_identity_2⟩ := exists_map_global hD μ hμ
  by_contra hn
  have hli : ¬ LinearIndependent Ω (fun i => θ (d i)) := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Module.finrank_linearMap, hrank, finrank_self] at this
    simp at this
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hli
  have homogeneous_lift_valuation_coefficient_matrix_encoding : Flat F (∑ j, c j • d j) := (hθ _).1 (by simpa [map_sum, map_smul] using hc)
  have h_sum_bound : linear_constraints (∑ j, c j • d j) := fun z => by
    simp [h_linear_map_2 _ z]
  have := h_eval_property Ω F hg _ h_sum_bound homogeneous_lift_valuation_coefficient_matrix_encoding (μ i) (hM i)
  simp [h_matrix_identity_2] at this
  exact hi this

theorem transcendence_degree_bound_frame_rank_and_transcendence_degree (hL : conjecture_bundle_reduced_basis_valuation) (hP : derivation_extension_and_trace) (hD : derivation_nondegeneracy) (h_eval_property : row_op_closed_property) (hg : 2 ≤ genus_2 Ω F) :
    Algebra.trdeg ℂ (finite_set_of_pullbacks Ω F) ≤ (3 * genus_2 Ω F - 3 : ℕ) := by
  have : FaithfulSMul ℂ (finite_set_of_pullbacks Ω F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap ℂ _).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℂ (finite_set_of_pullbacks Ω F)
  rw [← hs.cardinalMk_eq_trdeg]
  by_contra h
  have h' : #(Fin (3 * genus_2 Ω F - 3 + 1)) ≤ #s := by
    rw [mk_fin, Nat.cast_succ, ← succ_natCast]
    exact Order.succ_le_of_lt (not_le.1 h)
  obtain ⟨e⟩ := (le_def _ _).1 h'
  have hind := (hs.1.comp e e.injective).map' (f := (finite_set_of_pullbacks Ω F).val) Subtype.val_injective
  have := char_poly_eval_bound hL hP hD h_eval_property hg _ hind fun i => (e i : finite_set_of_pullbacks Ω F).2
  omega

end frame_rank_and_transcendence_degree

theorem main_result_placeholder_derivation_extension_lattice_reduction : prop_large_implication_b := by
  intro hL hP hD h_hypothesis_2 _ h_eval_property hS Ω F _ _ _ _ _ hg
  obtain ⟨s, hs⟩ := frame_rank_and_transcendence_degree.finite_support_of_section (Ω := Ω) (F := F) h_hypothesis_2 hS
  exact ⟨(hS ℂ Ω _ _).1 hs ⟨s, rfl⟩, frame_rank_and_transcendence_degree.transcendence_degree_bound_frame_rank_and_transcendence_degree hL hP hD h_eval_property hg⟩

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
