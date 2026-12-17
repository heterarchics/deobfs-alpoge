import Proofs.valuation_ring_axiom_levels

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_subring_transfer
open IntermediateField TensorProduct smooth_proper_integral_curve

theorem symplectic_basis_extend {N M : Type} [Field N] [Field M] (θ : N →+* M) (O : ValuationSubring N) :
    ∃ O' : ValuationSubring M, ∀ f, θ f ∈ O' ↔ f ∈ O := by
  obtain ⟨A, h, hl⟩ := IsLocalRing.exists_factor_valuationRing (θ.comp O.subtype)
  refine ⟨A, fun f => ⟨fun hf => ?_, fun hf => h ⟨f, hf⟩⟩⟩
  by_contra hn
  have pair_zero_eq_encode_decode_state : f ≠ 0 := fun e => hn (e ▸ zero_mem _)
  have hi : f⁻¹ ∈ O := (O.mem_or_inv_mem f).resolve_left hn
  have hu : IsUnit (⟨f⁻¹, hi⟩ : O) := hl.1 _ (.of_mul_eq_one ⟨θ f, hf⟩ (Subtype.ext (by
    change θ f⁻¹ * θ f = 1
    rw [← map_mul, inv_mul_cancel₀ pair_zero_eq_encode_decode_state, map_one])))
  obtain ⟨u, hu⟩ := hu.exists_right_inv
  have e : f⁻¹ * u = 1 := congrArg Subtype.val hu
  have : f = u := by simpa using (eq_inv_of_mul_eq_one_right e).symm
  exact hn (this ▸ u.2)

theorem valuation_lt_one_iff_in_span_of_pi {N : Type} [Field N] (O : ValuationSubring N) (f : N) : O.valuation f < 1 ↔ f = 0 ∨ f⁻¹ ∉ O := by
  by_cases h : f = 0
  · simp [h]
  · rw [← O.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv₀ (zero_lt_iff.2 (by simpa using h))]
    simp [h]

section
variable {N M : Type} [Field N] [Field M] {θ : N →+* M} {O : ValuationSubring N} {O' : ValuationSubring M}

theorem valuation_lt_one_preserved_valuation_subring_transfer_2 (h : ∀ f, θ f ∈ O' ↔ f ∈ O) (f : N) : O'.valuation (θ f) < 1 ↔ O.valuation f < 1 := by
  rw [valuation_lt_one_iff_in_span_of_pi, valuation_lt_one_iff_in_span_of_pi, ← map_inv₀, h, map_eq_zero]

theorem eq_map_of_span (h : ∀ f, θ f ∈ O' ↔ f ∈ O) {f : N} (hf : O.valuation f = 1) : O'.valuation (θ f) = 1 :=
  le_antisymm ((O'.valuation_le_one_iff _).2 ((h f).2 ((O.valuation_le_one_iff _).1 hf.le)))
    (not_lt.1 fun c => ((valuation_lt_one_preserved_valuation_subring_transfer_2 h f).1 c).ne hf)

end

theorem over_descends_along_scalar_tower {E k M : Type} [Field E] [Field k] [Field M] [Algebra E k] [Algebra k M] [Algebra E M]
    [IsScalarTower E k M] [Algebra.IsAlgebraic E k] {O : ValuationSubring M} (h : Over E O) : Over k O := fun c => by
  let _ : Algebra E O := ((algebraMap E M).codRestrict O h).toAlgebra
  have : IsScalarTower E O M := .of_algebraMap_eq fun _ => rfl
  have h1 : IsIntegral E (algebraMap k M c) := (Algebra.IsAlgebraic.isAlgebraic (R := E) c).isIntegral.algebraMap
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (h1.tower_top (A := O))
  exact hy ▸ y.2

theorem alg_hom_maps_into_submodule {L M : Type} [Field L] [Field M] {s : Set L} (χ : Subring.closure s →+* M) (S : Subring M)
    (h : ∀ x (hx : x ∈ s), χ ⟨x, Subring.subset_closure hx⟩ ∈ S) (y : Subring.closure s) : χ y ∈ S := by
  obtain ⟨y, hy⟩ := y
  induction hy using Subring.closure_induction with
  | mem x hx => exact h x hx
  | zero => exact (map_zero χ).symm ▸ zero_mem S
  | one => exact (map_one χ).symm ▸ one_mem S
  | add x y hx hy a b => exact (map_add χ ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ add_mem a b
  | neg x hx a => exact (map_neg χ ⟨x, hx⟩).symm ▸ neg_mem a
  | mul x y hx hy a b => exact (map_mul χ ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ mul_mem a b

theorem local_ring_lift {A N M : Type} [CommRing A] [Field N] [Field M] (θ : N →+* M) (χ : A →+* M)
    (h : ∀ y, χ y ∈ θ.range) : ∃ χ' : A →+* N, ∀ y, θ (χ' y) = χ y := by
  let e := RingEquiv.ofBijective θ.rangeRestrict
    ⟨fun a b c => θ.injective (congrArg Subtype.val c), θ.rangeRestrict_surjective⟩
  exact ⟨e.symm.toRingHom.comp (χ.codRestrict _ h), fun y => congrArg Subtype.val (e.apply_symm_apply ⟨χ y, h y⟩)⟩

theorem adjoin_finite_subset_characterization {k M : Type} [Field k] [Field M] [Algebra k M] {T : Set M} {z : M} (hz : z ∈ adjoin k T) :
    ∃ s : Set k, s.Finite ∧ ∀ S : Subfield M, T ⊆ S → (∀ a ∈ s, algebraMap k M a ∈ S) → z ∈ S := by
  induction hz using adjoin_induction with
  | mem x hx => exact ⟨∅, Set.finite_empty, fun S h _ => h hx⟩
  | algebraMap x => exact ⟨{x}, Set.finite_singleton x, fun S _ h => h x rfl⟩
  | add x y _ _ a b =>
    obtain ⟨s, hs, a⟩ := a
    obtain ⟨t, ht, b⟩ := b
    exact ⟨s ∪ t, hs.union ht, fun S h h' => add_mem (a S h fun c d => h' c (.inl d)) (b S h fun c d => h' c (.inr d))⟩
  | inv x _ a =>
    obtain ⟨s, hs, a⟩ := a
    exact ⟨s, hs, fun S h h' => inv_mem (a S h h')⟩
  | mul x y _ _ a b =>
    obtain ⟨s, hs, a⟩ := a
    obtain ⟨t, ht, b⟩ := b
    exact ⟨s ∪ t, hs.union ht, fun S h h' => mul_mem (a S h fun c d => h' c (.inl d)) (b S h fun c d => h' c (.inr d))⟩

theorem gen_top_eq_adjoin_toSubring {k M : Type} [Field k] [Field M] [Algebra k M] (s : Set M) :
    gen (⊤ : Subring k) s = (Algebra.adjoin k s).toSubring := by
  rw [Algebra.adjoin_eq_ring_closure, gen, Subring.coe_top, Set.image_univ]

theorem gen_top_singleton_eq_adjoin_toSubring {k M : Type} [Field k] [Field M] [Algebra k M] (φ : M) :
    integral_closure_gen_valuation_ring_axioms (⊤ : Subring k) φ = (convex_closure k φ).toSubring := by
  ext x
  rw [mem_adjoin_iff_isIntegral_valuation_ring_axioms, gen_top_eq_adjoin_toSubring]
  exact Iff.rfl

theorem exists_linear_left_inverse_algebra_map (E k : Type) [Field E] [Field k] [Algebra E k] :
    ∃ l : k →ₗ[E] E, ∀ a, l (algebraMap E k a) = a := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap E k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap E k).injective)
  exact ⟨l, fun a => LinearMap.congr_fun hl a⟩

variable {E N k M : Type} [Field E] [Field N] [Field k] [Field M] [Algebra E N] [Algebra E k] [Algebra N M]
  [Algebra k M] [Algebra E M] [IsScalarTower E N M] [IsScalarTower E k M]

theorem ring_hom_image_in_subfield [Algebra.IsPushout E N k M] (A : Subalgebra E N) {z : N}
    (h : algebraMap N M z ∈ Algebra.adjoin k (algebraMap N M '' A)) : z ∈ A := by
  obtain ⟨l, hl⟩ := exists_linear_left_inverse_algebra_map E k
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : M →+ N, ∀ (c : k) (y : N), Λ (c • algebraMap N M y) = l c • y := by
    refine ⟨((TensorProduct.rid E N).toLinearMap.comp (l.lTensor N)).toAddMonoidHom.comp
      (Algebra.IsPushout.equiv E N k M).symm.toRingEquiv.toRingHom.toAddMonoidHom, fun c y => ?_⟩
    rw [Algebra.smul_def, mul_comm, ← Algebra.IsPushout.equiv_tmul E N k M]
    change TensorProduct.rid E N (l.lTensor N ((Algebra.IsPushout.equiv E N k M).symm _)) = _
    rw [AlgEquiv.symm_apply_apply]
    simp
  have key : ∀ w ∈ Submodule.span k (algebraMap N M '' A), ∀ c : k, Λ (c • w) ∈ A := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      exact fun c => hΛ c y ▸ A.smul_mem hy _
    | zero => simp
    | add x y _ _ a b => exact fun c => by rw [smul_add, map_add]; exact add_mem (a c) (b c)
    | smul d x _ a => exact fun c => by rw [smul_smul]; exact a _
  have e : (Submonoid.closure (algebraMap N M '' A) : Set M) = algebraMap N M '' A :=
    congrArg SetLike.coe (Submonoid.closure_eq (A.toSubmonoid.map (algebraMap N M)))
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, e] at h
  have := key _ h 1
  rwa [hΛ, ← map_one (algebraMap E k), hl, one_smul] at this

theorem pushout_adjoin_injective [Algebra.IsPushout E N k M] {A B : Subalgebra E N}
    (h : Algebra.adjoin k (algebraMap N M '' A) = Algebra.adjoin k (algebraMap N M '' B)) : A = B :=
  le_antisymm (fun z hz => ring_hom_image_in_subfield (k := k) (M := M) B (h ▸ Algebra.subset_adjoin ⟨z, hz, rfl⟩))
    fun z hz => ring_hom_image_in_subfield (k := k) (M := M) A (h ▸ Algebra.subset_adjoin ⟨z, hz, rfl⟩)

theorem pushout_adjoin_composition (s : Set N) :
    Algebra.adjoin k (algebraMap N M '' Algebra.adjoin E s) = Algebra.adjoin k (algebraMap N M '' s) := by
  rw [← Algebra.adjoin_adjoin_of_tower E (algebraMap N M '' s)]
  congr 1
  exact congrArg SetLike.coe (Algebra.adjoin_image E (IsScalarTower.toAlgHom E N M) s).symm

theorem tensor_injectivity_from_larger_base {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [Algebra R E] [Algebra R k]
    [IsScalarTower R E k] (χ : A →+* N) (hc : ∀ a, χ (algebraMap R A a) = algebraMap E N (algebraMap R E a))
    (h : ∀ Λ : k ⊗[R] A →+* M, (∀ a y, Λ (a ⊗ₜ y) = algebraMap k M a * algebraMap N M (χ y)) → Function.Injective Λ)
    (Λ : E ⊗[R] A →+* N) (hΛ : ∀ a y, Λ (a ⊗ₜ y) = algebraMap E N a * χ y) : Function.Injective Λ := by
  let _ : Algebra R M := ((algebraMap k M).comp (algebraMap R k)).toAlgebra
  have : IsScalarTower R k M := .of_algebraMap_eq fun _ => rfl
  let g : A →ₐ[R] M := { (algebraMap N M).comp χ with
    commutes' := fun a => by
      change algebraMap N M (χ _) = algebraMap k M (algebraMap R k a)
      rw [hc, IsScalarTower.algebraMap_apply R E k, ← IsScalarTower.algebraMap_apply E N M,
        ← IsScalarTower.algebraMap_apply E k M] }
  let Γ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R k M) g
  have h1 : Function.Injective Γ := h Γ.toRingHom fun a y => rfl
  obtain ⟨l, hl⟩ := exists_linear_left_inverse_algebra_map E k
  let j := (IsScalarTower.toAlgHom R E k).toLinearMap.rTensor A
  have h2 : ∀ w, (l.restrictScalars R).rTensor A (j w) = w := fun w => by
    induction w with
    | tmul a y => simp [j, hl]
    | add x y a b => rw [map_add, map_add, a, b]
  have h3 : ∀ w, Γ (j w) = algebraMap N M (Λ w) := fun w => by
    induction w with
    | tmul a y =>
      rw [hΛ, map_mul, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply E k M]
      rfl
    | add x y a b => rw [map_add, map_add, a, b, map_add, map_add]
  intro x y e
  rw [← h2 x, ← h2 y, h1 (a₁ := j x) (a₂ := j y) (by rw [h3, h3, e])]

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_subring_transfer
