import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

namespace scalar_tower_finrank

theorem map_smul' {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F dual_algebraic_closure_Q]
    [Algebra K₀ K] [Algebra dual_algebraic_closure_Q K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F dual_algebraic_closure_Q K]
    (c : F) (x : K₀) : algebraMap K₀ K (c • x) = algebraMap F dual_algebraic_closure_Q c • algebraMap K₀ K x := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply F K₀ K,
    ← IsScalarTower.algebraMap_apply F dual_algebraic_closure_Q K]

theorem finrank_preserved_under_linear_indep_map {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀]
    [Algebra F dual_algebraic_closure_Q] [Algebra K₀ K] [Algebra dual_algebraic_closure_Q K] [Algebra F K] [IsScalarTower F K₀ K]
    [IsScalarTower F dual_algebraic_closure_Q K]
    (hind : ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e →
      LinearIndependent dual_algebraic_closure_Q (algebraMap K₀ K ∘ e))
    (S : Submodule F K₀) :
    finrank dual_algebraic_closure_Q (Submodule.span dual_algebraic_closure_Q (algebraMap K₀ K '' (S : Set K₀))) = finrank F S := by
  by_cases hfin : FiniteDimensional F S
  · let b := Module.finBasis F S
    have hli : LinearIndependent F (S.subtype ∘ b) :=
      b.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
    have hQ := hind _ _ hli
    have heq : Submodule.span dual_algebraic_closure_Q (algebraMap K₀ K '' (S : Set K₀)) =
        Submodule.span dual_algebraic_closure_Q (Set.range (algebraMap K₀ K ∘ S.subtype ∘ b)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        have hsum := b.sum_repr ⟨x, hx⟩
        have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : K₀) := by
          conv_lhs => rw [show x = ((⟨x, hx⟩ : S) : K₀) from rfl, ← hsum]
          simp only [Submodule.coe_sum, Submodule.coe_smul]
        rw [hx', map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_smul']
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · apply Submodule.span_mono
        rintro _ ⟨i, rfl⟩
        exact ⟨(b i : K₀), (b i).2, rfl⟩
    rw [heq, finrank_span_eq_card hQ, Fintype.card_fin]
  · rw [Module.finrank_of_not_finite hfin]
    by_contra kernel_nonzero
    set T := Submodule.span dual_algebraic_closure_Q (algebraMap K₀ K '' (S : Set K₀))
    have : FiniteDimensional dual_algebraic_closure_Q T := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero kernel_nonzero)
    let B := Basis.ofVectorSpace F S
    have : Infinite (Basis.ofVectorSpaceIndex F S) := by
      by_contra hI
      rw [not_infinite_iff_finite] at hI
      exact hfin (Module.Finite.of_basis B)
    let m := finrank dual_algebraic_closure_Q T
    let emb : Fin (m + 1) → Basis.ofVectorSpaceIndex F S :=
      fun i => Infinite.natEmbedding _ i
    have h_next_component : Function.Injective emb := fun i j h =>
      Fin.ext ((Infinite.natEmbedding _).injective h)
    have hli : LinearIndependent F (S.subtype ∘ B ∘ emb) :=
      (B.linearIndependent.comp emb h_next_component).map' S.subtype (Submodule.ker_subtype S)
    have hQ := hind _ _ hli
    have hmem : ∀ i, (algebraMap K₀ K ∘ S.subtype ∘ B ∘ emb) i ∈ T := fun i =>
      Submodule.subset_span ⟨_, (B (emb i)).2, rfl⟩
    let g : Fin (m + 1) → T := fun i => ⟨_, hmem i⟩
    have hg : LinearIndependent dual_algebraic_closure_Q g := by
      apply LinearIndependent.of_comp T.subtype
      exact hQ
    have := hg.fintype_card_le_finrank
    simp [m] at this

end scalar_tower_finrank

theorem scalar_tower_finrank : tower_bound_monotonicity := by
  intro extended_scheme_structure_instance trans_derivation is_galois_extension_galois_ring_of_integers frame_span_basis frame_height_bound_3 sub_fin_succ F _ _ C n z G hG
  obtain ⟨hff, h_bound_97, -, -⟩ := extended_scheme_structure_instance.feasible_set_def F C
  obtain ⟨-, ⟨t, ht⟩, hbij⟩ := extended_scheme_structure_instance.separating_polynomial_def F C.field hff.1
  obtain ⟨d, hdt, -, -, h_valuation_conditions, -⟩ := trans_derivation F C t ht.1
  obtain ⟨K, iK, h_field_bound_2, h_split_2, h_entry_bounds, lattice_bound_2, h_bound_113, h_obtain_component_3, h_lie_lattice_bound, t0, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, h_separation_3, X, bound_monotone_exponent, hi, hadj, hx,
    hD0, hD1⟩ := sub_fin_succ F F C.field C.field (RingHom.id _) t d d hff hff (fun a => rfl)
      (by rw [RingHom.coe_id, Set.range_id, IntermediateField.adjoin_univ]) hdt hdt
  clear hD1 hi bound_monotone_exponent t2 bound_on_bind_one_pow_lie_lattice_entry_bounds
  clear h_lie_lattice_bound h_bound_113 h_split_2
  have hxr : X.x ∈ Set.range (algebraMap C.field K) := ⟨t, hx.symm⟩
  obtain ⟨P, hH, h_alg_indep_apply, log_height_rational_bound, -⟩ := frame_height_bound_3 F C.field hff K X d hadj hxr hD0 n z G hG
  obtain ⟨-, -, hind⟩ := is_galois_extension_galois_ring_of_integers F C.field hff K X d hadj hxr hD0
  obtain ⟨hR, hgen, -⟩ := frame_span_basis F C.field hff K X d hadj hxr hD0 1
  refine ⟨K, iK, h_field_bound_2, h_entry_bounds, h_separation_3, algebraMap C.field K, P, ⟨fun a => ?_, hadj⟩, ?_, hH, h_alg_indep_apply, log_height_rational_bound⟩
  · rw [← IsScalarTower.algebraMap_apply F C.field K, IsScalarTower.algebraMap_apply F dual_algebraic_closure_Q K]
  · let L : C.field →ₗ[F] Ω[C.field⁄F] :=
      (LinearMap.toSpanSingleton C.field _ (KaehlerDifferential.D F C.field t)).restrictScalars F
    have hL : Function.Bijective L := hbij t ht
    have hS : {φ | Scheme.is_wth_power_form d 1 φ} = ((C.triple_from_pair.comap L : Submodule F C.field) : Set C.field) := by
      ext φ
      simp [L, h_valuation_conditions]
    rw [← hgen]
    simp only [Nat.cast_one] at hR
    rw [hR, hS, scalar_tower_finrank.finrank_preserved_under_linear_indep_map hind,
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective L hL.1 _),
      Submodule.map_comap_eq_of_surjective hL.2]
    rfl

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
