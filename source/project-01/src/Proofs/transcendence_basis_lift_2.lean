import Proofs.ideal_saturation_main_2

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ideal_saturation_main_theorems.C.floor_interval_norm_bounds

theorem transcendence_basis_from_generic {k R : Type} [Field k] [Field R] [Algebra k R] {n : ℕ} (h : Algebra.trdeg k R = n) :
    ∃ z : Fin n → R, IsTranscendenceBasis k z := by
  obtain ⟨ι, z, b⟩ := exists_isTranscendenceBasis' k R
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (b.cardinalMk_eq_trdeg.trans h)
  exact ⟨z ∘ e.symm, b.comp_equiv e.symm⟩

variable {N d : ℕ} {K L J : Type} [Field K] [Field L]

theorem alg_indep_elim (φ : K →+* L) (G : J → exponential_map_posdef N L) (h : ∀ j α, (G j).coeff α ∈ Set.range φ) (hG : ∀ j, (G j).IsHomogeneous d) :
    ∃ G₀ : J → exponential_map_posdef N K, span_2 φ G₀ = G ∧ ∀ j, (G₀ j).IsHomogeneous d := by
  have : ∀ j, G j ∈ Set.range (map φ) := fun j => mem_range_map_iff_coeffs_subset.2 fun c m => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 m
    exact h j α
  choose G₀ e using this
  exact ⟨G₀, _root_.funext e, fun j => IsHomogeneous.of_map φ.injective (e j ▸ hG j)⟩

theorem probability_x [Fintype J] (fb : field_extension_ideal_axioms) (gb : graded_system_axioms) (φ : K →+* L) (G : J → exponential_map_posdef N K) (h : (saturation_2 (gen (span_2 φ G))).IsPrime) :
    (saturation_2 (gen G)).IsPrime := by
  let _ := φ.toAlgebra
  rw [((gb N K J G).2.2.2 L φ).1] at h
  have h1 : ((saturation_2 (gen G)).map (map (algebraMap K L))).IsPrime := (fb N K L _).2.1 ▸ h
  rw [← (fb N K L (saturation_2 (gen G))).1]
  exact Ideal.comap_isPrime _ _

theorem local_pairing_log {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] (f : A →+* B) (g : B →+* B') (G : J → exponential_map_posdef N A) :
    span_2 g (span_2 f G) = span_2 (g.comp f) G := _root_.funext fun j => map_map f g (G j)

theorem fg_implies_finite_span [CharZero K] [Fintype J] (product_at_index_definition : property_base_change_ideal_saturation_main_theorems_2) {n a b : ℕ} (φ : K →+* L) (G : J → exponential_map_posdef N K)
    (hG : ∀ j, (G j).IsHomogeneous d) (h : homogeneous_effective_property n d a b (span_2 φ G)) : homogeneous_effective_property n d a b G := by
  obtain ⟨u, u0, hu⟩ := product_at_index_definition N n d a b K K J G hG
  have h1 := hu L φ ((map_ne_zero φ).2 u0) h
  rwa [show span_2 (algebraMap K K) G = G from _root_.funext fun j => map_id (G j)] at h1

theorem lift [Algebra K ℂ] : ∃ φ : AlgebraicClosure K →+* ℂ, φ.comp (algebraMap K _) = algebraMap K ℂ :=
  ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ), (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).comp_algebraMap⟩

end ideal_saturation_main_theorems.C.floor_interval_norm_bounds
