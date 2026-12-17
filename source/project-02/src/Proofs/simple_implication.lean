import Proofs.flat_derivation_extension
import Proofs.conjugated_derivation_nonvanishing
import Proofs.adjoin_transcendental_map_2

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

open bounded_height_framework.reduced_basis_valuation conjugated_derivations_and_germs IntermediateField

theorem prop_simple_implication_proof : prop_simple_implication := by
  intro L Ω F _ _ _ _ hC hg σ hσ
  choose τ hτ using hσ
  obtain ⟨x, hx, -⟩ := hC.finite_type_integral_finitely_generated
  have hnc : ∀ c : Ω, x ≠ algebraMap Ω F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := L.exists_derivation_unit Ω F x hnc
  let X : Frame Ω F := ⟨x, D, hD⟩
  have : FiniteDimensional Ω (X.R 3 0) := L.h_finite_dim_7 Ω F _
  let b := Module.finBasis Ω (X.R 3 0)
  have hrep : ∀ v ∈ X.R 3 0, ∃ c : Fin (Module.finrank Ω (X.R 3 0)) → Ω,
      v = ∑ k, algebraMap Ω F (c k) * (b k : F) := by
    intro v frame_derivative_formula
    refine ⟨b.repr ⟨v, frame_derivative_formula⟩, ?_⟩
    have := congrArg Subtype.val (b.sum_repr ⟨v, frame_derivative_formula⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Algebra.smul_def] at this
    exact this.symm
  have hτi : ∀ n c, (τ n).symm (algebraMap Ω F c) = algebraMap Ω F ((σ n).symm c) := fun n c => by
    apply (τ n).injective
    simp [hτ]
  have triangular_map := fun n => conjugated_derivation_nonvanishing L X (σ n).toRingEquiv (τ n) (hτ n)
  have trdeg_bound_by_generating_set_derivation_submodule_denominator_c := fun n => conjugated_derivation_nonvanishing L X (σ n).toRingEquiv.symm (τ n).symm (hτi n)
  have h_ratio_in_oval : ∀ (ρ : F ≃+* F) (d q q' : F), d ≠ 0 → q' ≠ 0 →
      ρ (q / q') = (ρ q * d ^ 3) / (ρ q' * d ^ 3) := fun ρ d q q' hd hq' => by
    rw [map_div₀, mul_div_mul_right _ _ (pow_ne_zero 3 hd)]
  have hT := L.frame_ratio_gen_field Ω F X 3 (Or.inr ⟨rfl, hg⟩)
  let ρ : germ_at_infinity_conjugated_derivations_and_germs Ω →+* germ_at_infinity_conjugated_derivations_and_germs F := germ_map_of_ring_hom_sequence fun _ => algebraMap Ω F
  let : Algebra (germ_at_infinity_conjugated_derivations_and_germs Ω) (AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs F)) :=
    ((algebraMap (germ_at_infinity_conjugated_derivations_and_germs F) (AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs F))).comp ρ).toAlgebra
  let lift : AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs Ω) →ₐ[germ_at_infinity_conjugated_derivations_and_germs Ω] AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs F) := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs Ω)) (AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs F)) := lift.toRingHom.toAlgebra
  have : IsScalarTower (germ_at_infinity_conjugated_derivations_and_germs Ω) (AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs Ω)) (AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs F)) :=
    IsScalarTower.of_algebraMap_eq fun a => (lift.commutes a).symm
  let κ : germ_at_infinity_conjugated_derivations_and_germs Ω →+* AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs Ω) := algebraMap _ _
  let G : germ_at_infinity_conjugated_derivations_and_germs F →+* AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs F) := algebraMap _ _
  have hG : ∀ w, G (germ_map_of_ring_hom_sequence (fun _ => algebraMap Ω F) w) =
      algebraMap (AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs Ω)) (AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs F)) (κ w) :=
    fun w => (lift.commutes w).symm
  let jacobian_radical_map_cast : F →+* AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs F) := G.comp (const_map_witt_vector_valuation_filtration_2 F)
  let ring_hom_comp_3 : F →+* AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs F) := G.comp ((germ_map_of_ring_hom_sequence fun n => (τ n).toRingHom).comp (const_map_witt_vector_valuation_filtration_2 F))
  have j_not_in_k : ∀ f, jacobian_radical_map_cast f = G ((fun _ => f : ℕ → F) : germ_at_infinity_conjugated_derivations_and_germs F) := fun f => rfl
  have eq_g_germ : ∀ f, ring_hom_comp_3 f = G ((fun n => τ n f : ℕ → F) : germ_at_infinity_conjugated_derivations_and_germs F) := fun f => rfl
  set S := adjoin (AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs Ω)) (Set.range jacobian_radical_map_cast) with hS
  set S' := adjoin (AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs Ω)) (Set.range ring_hom_comp_3) with hS'
  have h_mem_s : ∀ f, ring_hom_comp_3 f ∈ S := by
    refine ring_hom_mem_of_adjoin_eq_top _ hT ring_hom_comp_3 S (fun c => ?_) ?_
    · rw [eq_g_germ]
      have e1 : (fun n => τ n (algebraMap Ω F c) : ℕ → F) =
          fun n => algebraMap Ω F (σ n c) := funext fun n => hτ n c
      rw [e1, ← germ_map_of_ring_hom_sequence_apply, hG]
      exact S.algebraMap_mem _
    · rintro t ⟨q, hq, q', hq', q_ne_zero_3, rfl⟩
      have e1 : (fun n => τ n (q / q') : ℕ → F) = fun n =>
          (τ n q * X.D (τ n X.x) ^ 3) / (τ n q' * X.D (τ n X.x) ^ 3) :=
        funext fun n => h_ratio_in_oval (τ n) _ q q' (triangular_map n).1 q_ne_zero_3
      rw [eq_g_germ, e1, germ_div_eq_pointwise_div, map_div₀]
      have hb : ∀ k, G ((fun _ => RingHom.id F (b k : F)) : ℕ → F) ∈ S :=
        fun k => subset_adjoin _ _ ⟨(b k : F), rfl⟩
      exact S.div_mem
        (rho_maps_into_valuation_subring (fun k => (b k : F)) (fun _ => RingHom.id F) (fun _ => RingHom.id Ω)
          (fun _ _ => rfl) G κ hG S hb _ fun n => hrep _ ((triangular_map n).2 q hq))
        (rho_maps_into_valuation_subring (fun k => (b k : F)) (fun _ => RingHom.id F) (fun _ => RingHom.id Ω)
          (fun _ _ => rfl) G κ hG S hb _ fun n => hrep _ ((triangular_map n).2 q' hq'))
  have jacobian_in_s_prime : ∀ f, jacobian_radical_map_cast f ∈ S' := by
    refine ring_hom_mem_of_adjoin_eq_top _ hT jacobian_radical_map_cast S' (fun c => ?_) ?_
    · have h1 := hG ((fun _ => c : ℕ → Ω) : germ_at_infinity_conjugated_derivations_and_germs Ω)
      rw [germ_map_of_ring_hom_sequence_apply] at h1
      rw [j_not_in_k, h1]
      exact S'.algebraMap_mem _
    · rintro t ⟨q, hq, q', hq', q_ne_zero_3, rfl⟩
      have e1 : (fun _ => q / q' : ℕ → F) = fun n =>
          τ n ((τ n).symm q * X.D ((τ n).symm X.x) ^ 3) /
            τ n ((τ n).symm q' * X.D ((τ n).symm X.x) ^ 3) := by
        funext n
        rw [← map_div₀, ← h_ratio_in_oval (τ n).symm _ q q' (trdeg_bound_by_generating_set_derivation_submodule_denominator_c n).1 q_ne_zero_3, RingEquiv.apply_symm_apply]
      rw [j_not_in_k, e1, germ_div_eq_pointwise_div, map_div₀]
      have hb : ∀ k, G ((fun n => (τ n).toRingHom (b k : F)) : ℕ → F) ∈ S' :=
        fun k => subset_adjoin _ _ ⟨(b k : F), rfl⟩
      exact S'.div_mem
        (rho_maps_into_valuation_subring (fun k => (b k : F)) (fun n => (τ n).toRingHom)
          (fun n => (σ n).toRingEquiv.toRingHom) (fun n c => hτ n c) G κ hG S' hb _
          fun n => hrep _ ((trdeg_bound_by_generating_set_derivation_submodule_denominator_c n).2 q hq))
        (rho_maps_into_valuation_subring (fun k => (b k : F)) (fun n => (τ n).toRingHom)
          (fun n => (σ n).toRingEquiv.toRingHom) (fun n c => hτ n c) G κ hG S' hb _
          fun n => hrep _ ((trdeg_bound_by_generating_set_derivation_submodule_denominator_c n).2 q' hq'))
  have main_implication_20 : S' = S := le_antisymm
    (adjoin_le_iff.mpr (by rintro _ ⟨f, rfl⟩; exact h_mem_s f))
    (adjoin_le_iff.mpr (by rintro _ ⟨f, rfl⟩; exact jacobian_in_s_prime f))
  let j : F →+* S := jacobian_radical_map_cast.codRestrict S fun f => subset_adjoin _ _ ⟨f, rfl⟩
  let j' : F →+* S := ring_hom_comp_3.codRestrict S h_mem_s
  let constant_polynomial_maps_to_constant_ratfunc : Algebra ℂ (AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs Ω)) :=
    (κ.comp ((const_map_witt_vector_valuation_filtration_2 Ω).comp (algebraMap ℂ Ω))).toAlgebra
  let i : Ω →ₐ[ℂ] AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs Ω) :=
    { toRingHom := κ.comp (const_map_witt_vector_valuation_filtration_2 Ω), commutes' := fun c => rfl }
  let e : Ω →ₐ[ℂ] AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs Ω) :=
    { toRingHom := κ.comp ((germ_map_of_ring_hom_sequence fun n => (σ n).toRingEquiv.toRingHom).comp (const_map_witt_vector_valuation_filtration_2 Ω))
      commutes' := fun c => by
        show κ ((fun n => σ n (algebraMap ℂ Ω c) : ℕ → Ω) : germ_at_infinity_conjugated_derivations_and_germs Ω) =
          κ ((fun _ => algebraMap ℂ Ω c : ℕ → Ω) : germ_at_infinity_conjugated_derivations_and_germs Ω)
        simp only [AlgEquiv.commutes] }
  have pred_trace : ∀ t : ℕ → F, (∀ n, Transcendental Ω (t n)) →
      Transcendental (AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs Ω)) (G (t : germ_at_infinity_conjugated_derivations_and_germs F)) := fun t ht =>
    (Algebra.IsAlgebraic.transcendental_iff (germ_at_infinity_conjugated_derivations_and_germs Ω) (AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs Ω))).mp
      (transcendental_poly_seq_map G rfl t ht)
  refine ⟨AlgebraicClosure (germ_at_infinity_conjugated_derivations_and_germs Ω), S, inferInstance, inferInstance, constant_polynomial_maps_to_constant_ratfunc, inferInstance,
    inferInstance, i, e, j, j', ⟨fun a => Subtype.ext (hG (const_map_witt_vector_valuation_filtration_2 Ω a)), adjoin_range_eq_top_of_adjoin_eq S j rfl,
      ⟨x, (transcendental_algebraMap_iff (algebraMap S _).injective).mp (pred_trace _ fun _ => hx)⟩⟩,
    ⟨fun a => Subtype.ext ?_, adjoin_range_eq_top_of_adjoin_eq S j' main_implication_20,
      ⟨x, (transcendental_algebraMap_iff (algebraMap S _).injective).mp
        (pred_trace _ fun n => transcendental_map_equiv (σ n).toRingEquiv (τ n) (hτ n) hx)⟩⟩, ?_⟩
  · show ring_hom_comp_3 (algebraMap Ω F a) = _
    rw [eq_g_germ, show (fun n => τ n (algebraMap Ω F a) : ℕ → F) = fun n => algebraMap Ω F (σ n a)
      from funext fun n => hτ n a]
    exact hG ((fun n => σ n a : ℕ → Ω) : germ_at_infinity_conjugated_derivations_and_germs Ω)
  · intro μ μ' h
    exact germ_eq_implies_infinite_agreement (a := fun n => σ n μ) (b := fun _ => μ') (κ.injective h)

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
