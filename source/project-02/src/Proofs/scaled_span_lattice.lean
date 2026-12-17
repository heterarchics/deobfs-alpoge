import Proofs.integral_section_lift

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

section

variable {F F' W W' : Type} [Field F] [Field F'] [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F' W']
  {V : ValuationSubring F} {V' : ValuationSubring F'} {S S' : Set W} {a a' c : F} {s w : W}

theorem smul_mem_scaled_span (a : F) (h : s ∈ S) : a • s ∈ span_scaled_image V a S := Submodule.subset_span ⟨s, h, rfl⟩

theorem scaled_span_membership_integral_section_main {U : Submodule V W} (ha : a ≠ 0) (hc : c / a ∈ V) (h : a • s ∈ U) : c • s ∈ U := by
  have := valuation_ring_smul_mem hc h
  rwa [smul_smul, div_mul_cancel₀ _ ha] at this

theorem scaled_span_contains_rescaled (ha : a ≠ 0) (hc : c / a ∈ V) (h : s ∈ S) : c • s ∈ span_scaled_image V a S := scaled_span_membership_integral_section_main ha hc (smul_mem_scaled_span a h)

theorem scaled_span_le_of_membership {U : Submodule V W} (h : ∀ s ∈ S, a • s ∈ U) : span_scaled_image V a S ≤ U :=
  Submodule.span_le.2 <| by
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs

theorem scaled_span_monotone_set (h : S ⊆ S') : span_scaled_image V a S ≤ span_scaled_image V a S' := scaled_span_le_of_membership fun _ hs => smul_mem_scaled_span a (h hs)

theorem scaled_span_antitone_scalar (ha : a' ≠ 0) (hc : a / a' ∈ V) : span_scaled_image V a S ≤ span_scaled_image V a' S := scaled_span_le_of_membership fun _ hs => scaled_span_contains_rescaled ha hc hs

theorem span_eq_smul_span_one : span_scaled_image V 1 S = .span V S := by simp [span_scaled_image]

theorem smul_span_insert_decompose : span_scaled_image V a (insert s S) = span_scaled_image V a {s} ⊔ span_scaled_image V a S := by
  rw [span_scaled_image, span_scaled_image, span_scaled_image, ← Submodule.span_union, ← Set.image_union, Set.singleton_union]

theorem alg_hom_maps_into_submodule (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : W →+ W') (hT : ∀ (a : F) w, T (a • w) = σ a • T w)
    {U : Submodule V' W'} (h : ∀ s ∈ S, T s ∈ U) (hw : w ∈ Submodule.span V S) : T w ∈ U := by
  induction hw using Submodule.span_induction with
  | mem s hs => exact h s hs
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
  | smul e x _ hx => exact (hT e x).symm ▸ valuation_ring_smul_mem (hV e e.2) hx

theorem component_in_admissible_set [Module F W'] (T : W →ₗ[F] W') {U : Submodule V W'} (h : ∀ s ∈ S, T s ∈ U)
    (hw : w ∈ Submodule.span V S) : T w ∈ U :=
  alg_hom_maps_into_submodule (RingHom.id F) (fun _ h => h) T.toAddMonoidHom T.map_smul h hw

theorem linear_map_smul_span_membership [Module F W'] (T : W →ₗ[F] W') {U : Submodule V W'} (h : ∀ s ∈ S, a • T s ∈ U)
    (hw : w ∈ span_scaled_image V a S) : T w ∈ U :=
  component_in_admissible_set T (by rintro _ ⟨s, hs, rfl⟩; exact (T.map_smul a s).symm ▸ h s hs) hw

theorem smul_span_membership {U : Submodule V W} (c : F) (h : ∀ s ∈ S, c • s ∈ U) (hw : w ∈ Submodule.span V S) : c • w ∈ U :=
  component_in_admissible_set (c • (LinearMap.id : W →ₗ[F] W)) h hw

theorem smul_weighted_span_membership {U : Submodule V W} (c : F) (h : ∀ s ∈ S, (c * a) • s ∈ U) (hw : w ∈ span_scaled_image V a S) : c • w ∈ U :=
  smul_span_membership c (by rintro _ ⟨s, hs, rfl⟩; exact (smul_smul c a s).symm ▸ h s hs) hw

theorem semilinear_map_smul_weighted_span (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : W →+ W') (hT : ∀ (a : F) w, T (a • w) = σ a • T w)
    (c : F') {S' : Set W'} (h : ∀ s ∈ S, T s ∈ S') (hw : w ∈ span_scaled_image V a S) : c • T w ∈ span_scaled_image V' (c * σ a) S' :=
  smul_weighted_span_membership c (a := σ a) (fun _ hs => smul_mem_scaled_span _ hs) <| alg_hom_maps_into_submodule σ hV T hT
    (by rintro _ ⟨s, hs, rfl⟩; exact (hT a s).symm ▸ smul_mem_scaled_span _ (h s hs)) hw

end

theorem Loc.map {Ω F F' : Type} [Field Ω] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F'] {ρ ρ' N : ℕ}
    {V : ValuationSubring F} {V' : ValuationSubring F'} {κ : Fin ρ → Ω} {κ' : Fin ρ' → Ω} {E G G' : Set (multiplicative_submultiplicative F ρ)}
    {E₁ H H' : Set (multiplicative_submultiplicative F' ρ')} {Λ : Set (F × F)} {Λ' : Set (F' × F')} {p l : multiplicative_submultiplicative F ρ} {u ξ z m : F}
    (h : Loc V N κ E G G' Λ p l u ξ z m) (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : multiplicative_submultiplicative F ρ →+ multiplicative_submultiplicative F' ρ')
    (hT : ∀ (a : F) w, T (a • w) = σ a • T w) (h2 : ∀ g, (T g).2 = σ g.2)
    (hκ : ∀ g, valuation_subring_ring_hom_quadratic_adjoin_valuation κ' (T g) = Prod.map σ σ (valuation_subring_ring_hom_quadratic_adjoin_valuation κ g)) (c : F') (hE : ∀ e ∈ E, T e ∈ E₁)
    (hΛ : ∀ ω ∈ Λ, Prod.map σ σ ω ∈ Λ') (hG : ∀ g ∈ H, g ∈ span_scaled_image V' c (T '' G))
    (hG' : Submodule.span V' H' = span_scaled_image V' c (T '' G')) :
    Loc V' N κ' E₁ H H' Λ' (T p) (T l) (c * σ u) (σ ξ) (σ z) (σ m) := by
  have pr : ∀ (c : F') (a : F) ω, ω ∈ span_scaled_image V a Λ → c • Prod.map σ σ ω ∈ span_scaled_image V' (c * σ a) Λ' := fun c a ω hω =>
    semilinear_map_smul_weighted_span σ hV (σ.toAddMonoidHom.prodMap σ.toAddMonoidHom) (fun a w => by ext <;> simp) c hΛ hω
  have e : c * σ u * σ ξ = c * σ (u * ξ) := by rw [map_mul, mul_assoc]
  refine ⟨hV _ h.frobenius_twist_def, by simpa using hV _ h.off_diagonal_block, by simpa using hV _ h.mm, by rw [h2, h.one, map_one],
    fun g hg => ?_, fun g hg => ?_, by simpa [hκ] using pr 1 _ _ h.loc_membership, fun v frame_derivative_formula => ?_, ?_⟩
  · refine linear_map_smul_span_membership (LinearMap.id - (LinearMap.snd F' _ _).smulRight (T l)) ?_ (hG g hg)
    rintro _ ⟨g, hg, rfl⟩
    have := semilinear_map_smul_weighted_span σ hV T hT c (S' := insert (σ z • T p) E₁) ?_ (h.sec g hg)
    · simpa [e, hT, h2] using this
    · rintro _ (rfl | hs)
      · exact Or.inl (hT _ _)
      · exact Or.inr (hE _ hs)
  · refine linear_map_smul_span_membership (linear_map_from_kappa κ') ?_ (hG g hg)
    rintro _ ⟨g, hg, rfl⟩
    rw [linear_map_from_kappa_apply, hκ, e]
    exact pr _ _ _ (h.log g hg)
  · refine scaled_span_le_of_membership ?_ (hG' ▸ Submodule.subset_span frame_derivative_formula)
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (h.sub g hg)
    rw [map_add, smul_add, e]
    exact Submodule.add_mem_sup (semilinear_map_smul_weighted_span σ hV T hT c (by simp) hy) (semilinear_map_smul_weighted_span σ hV T hT c hE hy')
  · obtain ⟨y, hy, y', hy', hp⟩ := Submodule.mem_sup.1 h.gen
    rw [mul_smul, ← hT, ← hp, map_add, smul_add, e, hG']
    refine Submodule.add_mem_sup ?_ (semilinear_map_smul_weighted_span σ hV T hT c hE hy')
    simpa using semilinear_map_smul_weighted_span σ hV T hT c (a := 1) (fun s hs => Set.mem_image_of_mem T hs) (span_eq_smul_span_one.ge hy)

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup
