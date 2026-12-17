import Proofs.automorphic_forms_symplectic

set_option autoImplicit false
noncomputable section
namespace automorphic_forms.weight_inclusion
open Matrix matrix_quadratic_form_bounds
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem affine_set (l1 : inverse_sq_list) : automorphic_forms.weight_inclusion := by
  intro g 𝔥 G _ a j w D γ 𝔨 le
  obtain ⟨φ, ψ, h1, h2⟩ := D.rat γ
  have mp : ∀ U V : Set (matrix_over g ℚ), U ⊆ 𝔥 → (∀ B, B ∈ V ↔ ∃ A : 𝔥, A.1 ∈ U ∧ (φ A).1 = B) →
      (real_span_of_rational_set U).map ψ = real_span_of_rational_set V := fun U V s h => by
    rw [real_span_of_rational_set, real_span_of_rational_set, Submodule.map_span]; congr 1; ext Y
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨_, (h _).2 ⟨⟨A, s hA⟩, hA, rfl⟩, (h1 ⟨A, s hA⟩).symm⟩
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨A, hA, rfl⟩ := (h B).1 hB
      exact ⟨_, ⟨A, hA, rfl⟩, h1 A⟩
  have mono : ∀ 𝔩 : Lie g, 𝔩 ≤ 𝔥 → real_span_of_rational_set (𝔩 : Set (matrix_over g ℚ)) ≤ real_span_of_rational_set 𝔥 := fun 𝔩 h =>
    Submodule.span_mono (Set.image_mono h)
  let h_finite_sub : Lie g := ((𝔨.comap 𝔥.incl).map φ.toLieHom).map 𝔥.incl
  have le' : h_finite_sub ≤ 𝔥 := by rintro _ ⟨A, -, rfl⟩; exact A.2
  have m1 := mp 𝔨 h_finite_sub le fun B => ⟨by rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact ⟨A, hA, rfl⟩,
    by rintro ⟨A, hA, rfl⟩; exact ⟨_, ⟨A, hA, rfl⟩, rfl⟩⟩
  have double_poly_map := mp 𝔥 𝔥 subset_rfl fun B => ⟨fun h => ⟨φ.symm ⟨B, h⟩, (φ.symm ⟨B, h⟩).2, by simp⟩,
    by rintro ⟨A, -, rfl⟩; exact (φ A).2⟩
  have inj : Function.Injective (ψ.restrict (p := real_span_of_rational_set 𝔥) (q := real_span_of_rational_set 𝔥) fun Y h => double_poly_map.le ⟨Y, h, rfl⟩) :=
    LinearMap.injective_iff_surjective.2 fun Y => by
      obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, e⟩ := double_poly_map.ge Y.2
      exact ⟨⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩, Subtype.ext e⟩
  refine ⟨h_finite_sub, le', Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨τ, ⟨hτ, Y, hY, c⟩, rfl⟩
    have m : τ ∈ h_omega_set 𝔥 := ⟨hτ, Y, mono _ le hY, c⟩
    exact ⟨((D.mul τ m).2 γ).1.1, ψ Y, m1.le ⟨Y, hY, rfl⟩, h2 τ m Y c⟩
  · rintro τ ⟨hτ, Y, hY, c⟩
    obtain ⟨e1, e2⟩ := D.mul τ ⟨hτ, Y, mono _ le' hY, c⟩
    obtain ⟨m, g_inverse_lipschitz⟩ := e2 γ⁻¹
    have e : a γ (a γ⁻¹ τ) = τ := by rw [← (g_inverse_lipschitz γ).1, mul_inv_cancel, e1]
    obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, rfl⟩ := m1.ge hY
    obtain ⟨Z', hZ', c'⟩ := m.2
    have c2 := h2 _ m Z' c'
    rw [e] at c2
    have u := ((l1 g).1 τ hτ).2.2.2.2
    have : (⟨Z', hZ'⟩ : real_span_of_rational_set (𝔥 : Set (matrix_over g ℚ))) = ⟨Z, mono _ le one_point_weighted_sum_probabilistic_independence_bounds⟩ :=
      inj (Subtype.ext (((u _).1 c2).trans ((u _).1 c).symm))
    obtain rfl : Z' = Z := congrArg Subtype.val this
    exact ⟨_, ⟨m.1, Z', one_point_weighted_sum_probabilistic_independence_bounds, c'⟩, e⟩

end automorphic_forms.weight_inclusion
