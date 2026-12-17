module
public import Proofs.ratio_subalgebra_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open MvPolynomial bounded_height_framework.graded_localization_algebra TensorProduct descent_data_frobenius_lifting

def minor_determinant_identities : Prop :=
  ∀ (B K ι ν : Type) [CommRing B] [Field K] [Algebra B K] (g : ℕ) (y : ι → K)
    (P : structure_data_graded_localization_algebra B ν g y), Function.Injective (algebraMap B K) →
    (∀ E E' j f, algebraMap B K (P.minor E) * P.field E' j f =
      ∑ i, algebraMap B K (P.minor (Function.update E' j (E i))) * P.field E i f) ∧
    (∀ E E' j e, P.minor E * P.minor (Function.update E' j e) =
      ∑ i, P.minor (Function.update E' j (E i)) * P.minor (Function.update E i e)) ∧
    (∀ E i j, P.minor (Function.update E j (E i)) = if i = j then P.minor E else 0) ∧
    ∀ E E', (Matrix.of fun b i => P.minor (Function.update E' b (E i))).det * P.minor E' =
      P.minor E' ^ g * P.minor E

def adjoin_smooth_formally_smooth_transfer_valuation_ring_division_transfer_2 : Prop :=
  ∀ (B K ι : Type) [CommRing B] [Field K] [Algebra B K] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι),
    (∀ c (v : normalized_weyl_element B y), v ∈ ratio_subalgebra_descent_data_frobenius_lifting B (ratio_is_unit B hy o) c ↔ (v : K) ∈ adjoin_subalgebra B y c) ∧
    Algebra.adjoin B (Set.range (fun a => (ratio_is_unit B hy o a : normalized_weyl_element B y)) ∪
      Set.range fun a => (((ratio_is_unit B hy o a)⁻¹ : (normalized_weyl_element B y)ˣ) : normalized_weyl_element B y)) = ⊤ ∧
    ∀ c, Algebra.Smooth B (adjoin_subalgebra B y c) →
      Algebra.FormallySmooth B (ratio_subalgebra_descent_data_frobenius_lifting B (ratio_is_unit B hy o) c)

def kaehler_differential_vanishing {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}
    (P : structure_data_graded_localization_algebra B ν g y) : Prop :=
  ∀ (m : ℕ) (u v : Fin m → normalized_weyl_element B y), (∀ j, ∑ i, (u i : K) * P.deriv j (v i) = 0) →
    ∑ i, u i • KaehlerDifferential.D B (normalized_weyl_element B y) (v i) = 0

def nonzero_y_implies_kahler_vanishing : Prop :=
  ∀ (B K ι ν : Type) [CommRing B] [Field K] [Algebra B K] (g : ℕ) (y : ι → K)
    (P : structure_data_graded_localization_algebra B ν g y) (c : ι), (∀ a, y a ≠ 0) → P.kaehler_condition c → kaehler_differential_vanishing P

def basis_of_kahler_differentials_from_minor : Prop :=
  ∀ (B K ι ν : Type) [CommRing B] [Field K] [Algebra B K] [Nonempty ι] (g : ℕ) (y : ι → K)
    (P : structure_data_graded_localization_algebra B ν g y) (E : Fin g → ν), (∀ a, y a ≠ 0) → IsUnit (P.minor E) →
    kaehler_differential_vanishing P → ∃ e : Module.Basis (Fin g) (normalized_weyl_element B y) Ω[normalized_weyl_element B y⁄B],
      (∀ (v : normalized_weyl_element B y) i, algebraMap B K (first_entry_indicator (P.minor E) i) *
        (e.repr (KaehlerDifferential.D B (normalized_weyl_element B y) v) i : K) = P.field E i v) ∧
      ∀ c a, ∃ (m : ℕ) (u v : Fin m → normalized_weyl_element B y),
        (∀ i, (u i : K) ∈ adjoin_subalgebra B y c ∧ (v i : K) ∈ adjoin_subalgebra B y c) ∧
          e a = ∑ i, u i • KaehlerDifferential.D B (normalized_weyl_element B y) (v i)

def geometric_data : Prop :=
  ∀ (A K : Type) [CommRing A] [Field K] [CharZero K] (i : A →+* K) (σ : K →+* K),
    Function.Injective i →
    AddSubgroup.closure (⋃ d : ℤ, {v : A | σ (i v) = 2 ^ d * i v}) = ⊤ →
    ∀ (V : Type) [CommRing V] (ξ : A →+* V) (τ : Vˣ), ∃ index_map_x : A →+* V,
      ∀ (d : ℤ) (v : A), σ (i v) = 2 ^ d * i v → index_map_x v = (τ ^ d : Vˣ) * ξ v

def graded_scaling_automorphism_extension : Prop :=
  ∀ (k A L : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Field L] [Algebra A L]
    [IsFractionRing A L] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (t : kˣ),
    ∃ (s : A →ₐ[k] A) (σ : L →+* L), (∀ d, ∀ a ∈ 𝒜 d, s a = (t : k) ^ d • a) ∧
      ∀ a, σ (algebraMap A L a) = algebraMap A L (s a)

def tensor_universal_property : Prop :=
  ∀ (B T S V : Type) [CommRing B] [CommRing T] [CommRing S] [CommRing V] [Algebra B T]
    [Algebra B S] (α : T →+* V) (γ : S →+* V),
    (∀ b, α (algebraMap B T b) = γ (algebraMap B S b)) →
      ∃ ψ : T ⊗[B] S →+* V, ∀ t s, ψ (t ⊗ₜ s) = α t * γ s

theorem tensor_universal_property_holds : tensor_universal_property := fun B T S V _ _ _ _ _ _ α γ h => by
  let := (α.comp (algebraMap B T)).toAlgebra
  exact ⟨(Algebra.TensorProduct.lift (R := B) (S := B) ⟨α, fun _ => rfl⟩ ⟨γ, fun b => (h b).symm⟩
    fun _ _ => .all _ _).toRingHom, fun _ _ => rfl⟩

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
