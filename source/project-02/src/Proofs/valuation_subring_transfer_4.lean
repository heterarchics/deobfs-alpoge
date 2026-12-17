import Proofs.valuation_subring_transfer_5

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_subring_transfer
open IntermediateField TensorProduct smooth_proper_integral_curve valuation_derivation_degree.V

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Δ : geometric_setup_linear_recurrence_and_polynomial_bounds K L m} {Q : Fin m → place_type_measure_minkowski_constructions K L}
  {k M : Type} [Field k] [Field M] [Algebra k M] {P : Set (ValuationSubring M)}

theorem valuation_subring_transfer_across_algebraic_extension {R : Subring K} {E N : Type} [Field E] [PerfectField E] [Field N] [Algebra E N] [Algebra E k]
    [Algebra N M] [Algebra E M] [IsScalarTower E N M] [IsScalarTower E k M] [ha : Algebra.IsAlgebraic E k]
    (hN : purely_transcendental E N) (ht : adjoin k (Set.range (algebraMap N M)) = ⊤) (Φ : pullback_context Δ R Q k P)
    (hψ : ∀ a, Φ.ψ a ∈ (algebraMap E k).range) (hχ : ∀ b y, Φ.χ b y ∈ (algebraMap N M).range)
    (hx : Φ.x ∈ (algebraMap N M).range) {P' : Set (ValuationSubring N)} (hP : ∀ O O', Over E O → Over k O' →
      (∀ f, algebraMap N M f ∈ O' ↔ f ∈ O) → (O' ∈ P ↔ O ∈ P')) : Nonempty (pullback_context Δ R Q E P') := by
  obtain ⟨ψ, hψ⟩ := local_ring_lift _ _ hψ
  choose χ hχ using fun b => local_ring_lift _ _ (hχ b)
  obtain ⟨x, hx⟩ := hx
  have := (main_construction.preserves_trans_degree E N k M hN ha ht).1
  have tr : Transcendental E x := fun c => Φ.tr (hx ▸ (c.algebraMap (A := M)).tower_top k)
  have hi : ∀ b : Bool, algebraMap N M (if b then x⁻¹ else x) = if b then Φ.x⁻¹ else Φ.x := fun b => by
    cases b <;> simp [hx]
  have r_component : ∀ b : Bool, Transcendental E (if b then x⁻¹ else x) := fun b => by
    cases b
    · exact tr
    · exact fun c => tr (IsAlgebraic.inv_iff.1 c)
  have hc : ∀ b a, χ b (algebraMap R _ a) = algebraMap E N (ψ a) := fun b a => (algebraMap N M).injective (by
    rw [hχ, Φ.const, ← hψ, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply])
  refine ⟨ψ, χ, x, tr, hc, fun y y' n h => (algebraMap N M).injective ?_, fun b => ?_, fun b => ?_,
    fun b c hc h a O h1 h2 h3 h4 h5 => ?_⟩
  · rw [map_mul, map_pow, hχ, hχ, hx, Φ.overlap y y' n h]
  · have r := Φ.range b
    rw [gen_top_eq_adjoin_toSubring, gen_top_singleton_eq_adjoin_toSubring] at r ⊢
    refine congrArg _ (pushout_adjoin_injective (k := k) (M := M) ?_)
    rw [pushout_adjoin_composition, ← pushout_adjoin_membership_2 opaque_instance_construction E N k M hN ha ht _ (r_component b), hi, ← Set.range_comp,
      ← Subalgebra.toSubring_injective r]
    exact congrArg _ (congrArg _ (funext (hχ b)))
  · let _ := ψ.toAlgebra
    let _ := Φ.ψ.toAlgebra
    have : IsScalarTower R E k := .of_algebraMap_eq fun a => (hψ a).symm
    exact tensor_injectivity_from_larger_base (k := k) (M := M) (χ b) (hc b) fun Λ h => Φ.inj b Λ fun a y => by rw [h, hχ]
  · obtain ⟨O', hO⟩ := symplectic_basis_extend (algebraMap N M) O
    have o : Over k O' := over_descends_along_scalar_tower (E := E) fun a => by rw [IsScalarTower.algebraMap_apply E N M, hO]; exact h3 a
    rw [← hP O O' h3 o hO, ← valuation_lt_one_preserved_valuation_subring_transfer_2 hO, hχ]
    exact Φ.marks b c hc h a O' h1 h2 o (hi b ▸ (hO _).2 h4) (hχ b h ▸ eq_map_of_span hO h5)

theorem fiber_set_finite [CharZero K] [CharZero k] {n : ℕ} {ρ : Fin n → K} {j : Fin n} (Φ : pullback_context Δ (witt_bilinear_form ρ j) Q k P)
    {T : Set M} (hT : adjoin k T = ⊤) : ∃ s : Set k, s.Finite ∧ ∀ (S₀ : Subfield k) (S : Subfield M), s ⊆ S₀ → T ⊆ S →
      (∀ a ∈ S₀, algebraMap k M a ∈ S) → (∀ a, Φ.ψ a ∈ S₀) ∧ (∀ b y, Φ.χ b y ∈ S) ∧ Φ.x ∈ S := by
  choose s hs hs' using fun z : M => adjoin_finite_subset_characterization (k := k) (T := T) (z := z) (by rw [hT]; trivial)
  let c : Fin n → k := fun i => Φ.ψ ⟨ρ i / ρ j, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩
  let z : Bool × Fin Δ.n → M := fun a => Φ.χ a.1 ⟨Δ.e a.2 / Δ.u a.1, mem_gen_of_mem_set ⟨a.2, rfl⟩⟩
  refine ⟨Set.range c ∪ (s Φ.x ∪ ⋃ a, s (z a)), (Set.finite_range c).union ((hs _).union
    (Set.finite_iUnion fun a => hs _)), fun S₀ S h0 h1 h2 => ?_⟩
  have a : ∀ a, Φ.ψ a ∈ S₀ := alg_hom_maps_into_submodule Φ.ψ S₀.toSubring (by
    rintro _ (⟨q, rfl⟩ | ⟨i, rfl⟩)
    · have := eq_ratCast (Φ.ψ.comp ((Rat.castHom K).codRestrict (witt_bilinear_form ρ j)
        fun q => Subring.subset_closure (.inl ⟨q, rfl⟩))) q
      exact this.symm ▸ SubfieldClass.ratCast_mem S₀ q
    · exact h0 (.inl ⟨i, rfl⟩))
  refine ⟨a, fun b => alg_hom_maps_into_submodule (Φ.χ b) S.toSubring ?_, hs' _ S h1 fun d hd => h2 d (h0 (.inr (.inl hd)))⟩
  rintro _ (⟨r, hr, rfl⟩ | ⟨i, rfl⟩)
  · exact (Φ.const b ⟨r, hr⟩).symm ▸ h2 _ (a _)
  · exact hs' (z (b, i)) S h1 fun d hd => h2 d (h0 (.inr (.inr (Set.mem_iUnion.2 ⟨_, hd⟩))))

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_subring_transfer
