module
public import Proofs.ratio_subalgebra_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open MvPolynomial bounded_height_framework.graded_localization_algebra TensorProduct descent_data_frobenius_lifting

def away_localization_property : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K], Function.Injective (algebraMap R K) →
    ∀ h : R, h ≠ 0 → IsLocalization.Away h (adjoin_inverse_eval K h) ∧ ∀ h', h' ∣ h → adjoin_inverse_eval K h' ≤ adjoin_inverse_eval K h

def tensor_product_algebra_equiv_property : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (c : ι),
    ∃ e : B ⊗[A] adjoin_subalgebra A y c ≃ₐ[B] adjoin_subalgebra B y c, ∀ t : adjoin_subalgebra A y c, (e ((1 : B) ⊗ₜ[A] t) : K) = t

def smooth_and_lifting_property : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K),
    (∀ c, Algebra.Smooth A (adjoin_subalgebra A y c) → Algebra.Smooth B (adjoin_subalgebra B y c)) ∧
    (∀ (L : Type) [CommRing L] [Algebra A L] [Algebra B L] [IsScalarTower A B L],
      nonzero_divisor_tensor_condition A L y → nonzero_divisor_tensor_condition B L y) ∧
    ∀ (L : Type) [CommRing L] (c : ι) (x : B →+* L) (e : adjoin_subalgebra A y c →+* L),
      (∀ a, e (algebraMap A _ a) = x (algebraMap A B a)) →
        ∃ e' : adjoin_subalgebra B y c →+* L, ∀ b, e' (algebraMap B _ b) = x b

def tensor_equiv_implies_smooth_lifting_valuation_ring_division_transfer_2 : Prop := tensor_product_algebra_equiv_property → smooth_and_lifting_property

def derivative_and_volume_preservation_property : Prop :=
  ∀ (A B K ι ν : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (g : ℕ) (y : ι → K)
    (P : structure_data_graded_localization_algebra A ν g y), ∃ P' : structure_data_graded_localization_algebra B ν g y,
      (∀ j f, P'.deriv j f = P.deriv j f) ∧ P'.grading_map = P.grading_map ∧ P'.volume = P.volume ∧
      (∀ E, P'.minor E = algebraMap A B (P.minor E)) ∧ ∀ c, P.kaehler_condition c → P'.kaehler_condition c

def localization_preserves_span_and_independence_valuation_ring_division_transfer_2 : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K),
    kernel_eval_hom B y = mapped_ideal_mv_poly A B y ∧ (algebraically_independent_graded_localization_algebra A y → algebraically_independent_graded_localization_algebra B y)

def localization_preserves_module_decomposition_valuation_ring_division_transfer_2 : Prop :=
  ∀ (A B K ι J : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] [Fintype J] (M : Submonoid A) [IsLocalization M B]
    (y : ι → K) (m : ℕ) (l : J → span_power A y m →ₗ[A] A),
    (∃ s : J → span_power A y m, ∀ t, t = ∑ j, l j t • s j) →
      ∃ l' : J → span_power B y m →ₗ[B] B,
        (∀ j (t : K) (ht : t ∈ span_power A y m), ∃ ht' : t ∈ span_power B y m,
          l' j ⟨t, ht'⟩ = algebraMap A B (l j ⟨t, ht⟩)) ∧
        ∃ s : J → span_power B y m, ∀ t, t = ∑ j, l' j t • s j

def localization_module_rank_bound_valuation_ring_division_transfer_2 : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [Finite ι] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (m r : ℕ),
    Function.Injective (algebraMap A K) → Function.Injective (algebraMap B K) →
    Module.finrank A (span_power A y m) = r → Module.rank B (span_power B y m) ≤ r

def localization_preserves_witness_property : Prop :=
  ∀ (A B σ : Type) [CommRing A] [CommRing B] [Algebra A B] [Fintype σ] [DecidableEq σ]
    (M : Submonoid A) [IsLocalization M B] (f : σ → A) (W : A), kaehler_derivation_splitting ℤ f W →
      Nonempty (kaehler_derivation_splitting ℤ (fun i => algebraMap A B (f i)) (algebraMap A B W))

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
