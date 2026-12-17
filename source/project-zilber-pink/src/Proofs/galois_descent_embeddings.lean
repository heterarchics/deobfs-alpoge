import Proofs.galois_valuation_approximation
import Proofs.padic_algcl_frobenius
import Proofs.countable_field_automorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open IntermediateField E.ultrametric_frobenius_embedding diophantine_valuation_approximation.ultrametric_frobenius_embedding

theorem ext {K : Type} [Field K] [NumberField K] (ι ρ : K →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ a, σ (ι a) = ρ a := by
  haveI : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  obtain ⟨s, hs⟩ := (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main ι.fieldRange ι.rangeRestrictFieldEquiv.surjective.countable).1
    (ρ.comp ι.rangeRestrictFieldEquiv.symm.toRingHom)
  exact ⟨s, fun a => (hs (ι.rangeRestrictFieldEquiv a)).trans (congrArg ρ (ι.rangeRestrictFieldEquiv.symm_apply_apply a))⟩

theorem galois_descent (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] {a : ℂ} (h : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k, σ b = b) → σ a = a) :
    a ∈ k := by
  have i : IsIntegral k a := IsAlgebraic.isIntegral ((matrix_quadratic_form_bounds.F.main_implication_4_2 matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main k.toSubfield
    (Module.finBasis ℚ k).equivFun.injective.countable).2.1 a ((Set.countable_singleton a).mono fun _ ⟨σ, f, e⟩ => e.trans (h σ f)))
  have := adjoin.finiteDimensional i
  have : NumberField k := {}
  have : NumberField k⟮a⟯ := .of_module_finite k _
  have u : ∀ ρ : k⟮a⟯ →ₐ[k] ℂ, ρ (AdjoinSimple.gen k a) = a := fun ρ => by
    obtain ⟨σ, e⟩ := ext (algebraMap k⟮a⟯ ℂ) ρ.toRingHom
    exact (e _).symm.trans (h σ fun b m => (e (algebraMap k _ ⟨b, m⟩)).trans (ρ.commutes _))
  have c : Module.finrank k k⟮a⟯ ≤ 1 := (AlgHom.card k k⟮a⟯ ℂ).symm.trans_le (Fintype.card_le_one_iff.2 fun ρ ρ' =>
    (adjoin.powerBasis i).algHom_ext ((u ρ).trans (u ρ').symm))
  obtain ⟨b, rfl⟩ := mem_bot.1 (finrank_adjoin_simple_eq_one_iff.1 (c.antisymm Module.finrank_pos))
  exact b.2

theorem primitive_root_relative_compactness {p : ℕ} (hp : p.Prime) : ∃ v : frobenius_lift_framework.rule_entry p, diophantine_valuation_approximation.has_relatively_compact_range v := by
  haveI := Fact.mk hp
  have h0 : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]
  obtain ⟨φ, hφ⟩ := arithmetic_frobenius_exists p
  obtain ⟨Φ, -, h_phi_in_subalg, h_factor_four⟩ := diophantine_valuation_approximation.ultrametric_frobenius_embedding.ext p φ hφ
  obtain ⟨j⟩ := lift_map_ring_equiv_compat p
  refine ⟨⟨(NormedField.toAbsoluteValue _).comp (f := j.toRingHom) j.injective, j.trans (Φ.trans j.symm),
    fun a b => ?_, ⟨hp, (congrArg norm ((map_natCast j p).trans (map_natCast (co p) p).symm)).trans ((padic_algcl_coe_norm_eq p _).trans h0)⟩,
    fun a => ⟨?_, fun h => ?_⟩⟩, ⟨inferInstance, j, fun _ => rfl⟩⟩
  · exact (congrArg norm (map_add j a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _)
  · exact (congrArg norm (j.apply_symm_apply _)).trans (h_phi_in_subalg _)
  · show ‖j (j.symm (Φ (j a)) - a ^ p)‖ < 1
    rw [map_sub, map_pow, j.apply_symm_apply]
    exact h_factor_four _ h

end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
