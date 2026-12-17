import Proofs.good_valuation_family
import Proofs.field_adjoin_valuation
set_option autoImplicit false

namespace transcendence_bounded_freeness.char_zero_reduction_valuation
open IntermediateField reduction_valuation_roth Submodule
section
variable (k : Type) {K σ : Type} [Field k] [Field K] [CharZero k] [CharZero K] [Algebra k K] [Algebra.IsAlgebraic ℚ k] [Fintype σ]
  [DecidableEq σ] {z : σ → K}
theorem derivation_extension_preserves_values {D : σ → Derivation ℚ K K} (f : dual_pair_separation.dual_pair_separation z D) : ∃ D' : σ → Derivation k K K, dual_pair_separation.dual_pair_separation z D' ∧ ∀ h, dual_pair_separation.witness_determinant D' h = dual_pair_separation.witness_determinant D h := by
  choose D' e using fun b => Q.derivation_extend_char_zero k (D b)
  have := f.fin
  have := Q.adjoin_finite_dimensional_of_subset (k₀ := ℚ) k (Set.range z)
  exact ⟨D', ⟨fun a b => (e _ _).trans (f.dual a b), f.ind.extendScalars k, this, inferInstance⟩,
    fun _ => congrArg Matrix.det (Matrix.ext fun _ _ => e _ _)⟩
theorem algebraic_elements_in_image {D : σ → Derivation k K K} (f : dual_pair_separation.dual_pair_separation z D) (h : ∀ a : K, IsAlgebraic ℚ a → ∃ c, algebraMap k K c = a) : good_ring k K :=
  have := f.fin
  { fg := Q.intermediate_field_fg_of_finite_set k (Set.finite_range z), reg := fun a m => IntermediateField.mem_bot.2 (h a (m.restrictScalars ℚ)) }
end
theorem algebraic_element.ex {Ω K : Type} [Field Ω] [Field K] [CharZero Ω] [CharZero K] [Algebra Ω K] (h : algebraic_element Ω K) (a : K) (m : IsAlgebraic ℚ a) :
    ∃ c : algebraicClosure ℚ Ω, algebraMap _ K c = a := by
  obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.1 (h a m)
  exact ⟨⟨b, mem_algebraicClosure_iff.2 ((isAlgebraic_algebraMap_iff (algebraMap Ω K).injective).1 m)⟩, rfl⟩
theorem char_zero_reduction_instance : char_zero_reduction := fun H ν a n e Ω Y R _ _ _ _ _ _ _ _ _ S discriminant_coeff nat_matrix_to_real h f L _ _ _ m ι l X s c l' b supported_by_K_only ⟨D₃, parametric_hypotheses_imply_cardinality_bound⟩ s0 h1 h2 h3 => by
  let k := algebraicClosure ℚ Ω
  have : Algebra.IsAlgebraic ℚ k := algebraicClosure.isAlgebraic ℚ Ω
  obtain ⟨⟨D₁, f1⟩, ⟨D₀, pair_zero_eq_encode_decode_state⟩, D, f2, ring_int_embedding, aeval_ring_hom_transcendence_composite_result⟩ := h.fr
  obtain ⟨_, f1, -⟩ := derivation_extension_preserves_values k f1
  obtain ⟨_, pair_zero_eq_encode_decode_state, -⟩ := derivation_extension_preserves_values k pair_zero_eq_encode_decode_state
  obtain ⟨_, f2, e2⟩ := derivation_extension_preserves_values k f2
  obtain ⟨_, parametric_hypotheses_imply_cardinality_bound, -⟩ := derivation_extension_preserves_values k parametric_hypotheses_imply_cardinality_bound
  have := algebraic_elements_in_image k f1 fun a m => ⟨⟨a, mem_algebraicClosure_iff.2 m⟩, rfl⟩
  have := algebraic_elements_in_image k pair_zero_eq_encode_decode_state discriminant_coeff.ex
  have := algebraic_elements_in_image k f2 nat_matrix_to_real.ex
  have := algebraic_elements_in_image k parametric_hypotheses_imply_cardinality_bound supported_by_K_only.ex
  have t := h.tow.1
  rw [← e2] at ring_int_embedding aeval_ring_hom_transcendence_composite_result
  obtain ⟨M, p, q⟩ := H k ν a n e Ω Y R S ⟨⟨t, .of_algebraMap_eq fun _ => rfl, .of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply Ω Y R x.1⟩, h.two, ⟨⟨_, f1⟩, ⟨_, pair_zero_eq_encode_decode_state⟩, _, f2, ring_int_embedding, aeval_ring_hom_transcendence_composite_result⟩, h.lin.trans (span_le_restrictScalars ℚ k _),
    h.top, h.bas, h.int, h.binomial_poly_def⟩ f L m ι l X s c l' b ⟨_, parametric_hypotheses_imply_cardinality_bound⟩ s0 h1 h2 fun O o => h3 O fun c =>
      (IsScalarTower.algebraMap_apply ℚ k R c).symm ▸ o _
  refine ⟨M, p, fun g m O u i D f d => ?_⟩
  obtain ⟨D', f, e⟩ := derivation_extension_preserves_values k f
  have o := Q.alg_map_k_mem_valuation_subring k d.1
  rw [← e]
  exact q g m O u i D' f ⟨o, d.2.1, Q.aeval_val_eq_one_for_k_polys k (fun c => (O.valuation_le_one_iff _).2 (o c)) d.2.2⟩
end transcendence_bounded_freeness.char_zero_reduction_valuation
