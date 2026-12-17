import Proofs.irreducibility_framework

set_option autoImplicit false

open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems
namespace reindex_commutes
variable {σ : monomial_kind} {A A' K : Type} [CommRing A] [CommRing A'] [Field K] (j : A →+* A') (φ : A' →+* K) (P : algebraic_patch_data σ A)

theorem place_product_bound (β : Fin σ.q) (x : Fin σ.N' → K) : eval₂ φ x ((P.span_2 j).h β) = eval₂ (φ.comp j) x (P.h β) := eval₂_map _ _ _ _

theorem scaled_y0 (β : Fin σ.q) (x : Fin σ.N' → K) (i : Fin σ.r) : (P.span_2 j).scaled_y0 φ β x i = P.scaled_y0 (φ.comp j) β x i :=
  _root_.funext fun _ => congrArg₂ (· / ·) (eval₂_map _ _ _ _) (eval₂_map _ _ _ _)

theorem eval_2 (β : Fin σ.q) (x : Fin σ.N' → K) (w) : (P.span_2 j).eval_2 φ β x w = P.eval_2 (φ.comp j) β x w := by
  simp only [algebraic_patch_data.eval_2, algebraic_patch_data.span_2, pderiv_map, ← map_mul, ← map_sub, eval₂_map]

theorem on (o : auxiliary_data_spectral_sl2_analytic) {N : ℕ} {J : Type} [Fintype J] (G : J → exponential_map_posdef N A) (x : Fin N → K) :
    (is_pull_family (gen (span_2 j G)) φ x ↔ is_pull_family (gen G) (φ.comp j) x) ∧
      (is_pull_family (gen G) (φ.comp j) x → base_to_add_hom (gen (span_2 j G)) φ x = base_to_add_hom (gen G) (φ.comp j) x) := by
  rw [((o.gen N A J G).2.2.2 A' j).1]
  exact ((o.sat N A (gen G)).2.2.2.2.2.2 A' j).2.1 K φ x

end reindex_commutes
open reindex_commutes

theorem auxiliary_data_implies_order_iso_to_witt : auxiliary_data_spectral_sl2_analytic → proliferation_functoriality := by
  intro o k k' A A' J J' _ _ _ _ _ _ _ _ _ _ σ p u u' θ ϑ ν j δ δ' G G' P res hres hδ hs
  have e : ∀ φ, (res φ : A →+* ℂ) = (φ : A' →+* ℂ).comp j := fun φ => RingHom.ext (hres φ)
  have e1 : ∀ (φ : A' →ₐ[k'] ℂ) (H : J' → exponential_map_posdef σ.N' A), span_2 (φ : A' →+* ℂ) (span_2 j H) = span_2 (res φ : A →+* ℂ) H := fun φ H =>
    _root_.funext fun i => by rw [e]; exact map_map _ _ _
  have e2 : ∀ φ : A' →ₐ[k'] ℂ, (P.span_2 j).span_2 (φ : A' →+* ℂ) = P.span_2 (res φ : A →+* ℂ) := fun φ => by
    rw [e]
    simp only [algebraic_patch_data.span_2, map_map]
  have phi_preserves_sum_condition : ∀ a, (fun i => extend_derivation_to_poly (δ' a) (span_2 j G' i)) = span_2 j fun i => extend_derivation_to_poly (δ a) (G' i) := fun a => _root_.funext fun i =>
    MvPolynomial.ext _ _ fun α => by
      rw [((o.subst _ A' _).2.2.2.2.2.2.2.2.2 k' (δ' a)).1, span_2, span_2, coeff_map, coeff_map, hδ,
        ((o.subst _ A _).2.2.2.2.2.2.2.2.2 k (δ a)).1]
  have bounded_rational_projection_from_linear_map : ∀ φ (i : ℕ) (v : Fin i → Fin p → ℂ), iterate_bounded_function_transfer ϑ δ' (span_2 j G') (P.span_2 j) φ v = iterate_bounded_function_transfer ϑ δ G' P (res φ) v := fun φ i v => by
    simp only [iterate_bounded_function_transfer, one_point_from_gamma, e1, e2, phi_preserves_sum_condition]
  refine ⟨⟨hs.iter, ((o.gen _ A J G).2.2.2 A' j).2.2.2 _ _ _ _ hs.base, ((o.gen _ A J' G').2.2.2 A' j).2.2.2 _ _ _ _ hs.top,
    ⟨fun β => ⟨(hs.patch.hom β).1.map j, (hs.patch.hom β).2.1.map j, fun i => ⟨congrArg (map j) ((hs.patch.hom β).2.2 i).1,
      fun l => (((hs.patch.hom β).2.2 i).2 l).map j⟩⟩, fun K _ φ x hx => ?_⟩, fun φ => ?_⟩, bounded_rational_projection_from_linear_map,
    fun κ _ M a b ⟨B, h⟩ => ⟨B, fun φ i I => ?_⟩⟩
  · have hx' := (on j φ o G' x).1.1 hx
    simp only [place_product_bound, scaled_y0, eval_2, fun x => (on j φ o G x).1, (on j φ o G' x).2 hx']
    exact hs.patch.matrix_factorization_consequence K _ x hx'
  · obtain ⟨x, β, w, h1, h2, h3⟩ := hs.ne (res φ)
    rw [e] at h1 h2 h3
    exact ⟨x, β, w, (on j _ o G' x).1.2 h1, by rw [(on j _ o G' x).2 h1]; exact h2, by rw [eval_2]; exact h3⟩
  · have := h (res φ) i I
    simp only [hres] at this
    rw [bounded_rational_projection_from_linear_map, bounded_rational_projection_from_linear_map, e1, e2]
    exact this

end ideal_saturation_main_theorems
