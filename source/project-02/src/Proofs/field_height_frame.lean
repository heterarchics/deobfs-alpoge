import Proofs.galois_frame_involution
import Proofs.valuation_height_axioms
import Proofs.valuation_reduced_basis
import Proofs.shimura_variety_field_data

noncomputable section

namespace bounded_height_framework.definable_field_height_frame

open reduced_basis_valuation IntermediateField
open scoped NNReal

def size {K : Type} (v : K → ℝ≥0) (A : Finset K) : ℝ≥0 := 1 ⊔ A.sup v

def ht (L : Type) {Ω K : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (i : K → Ω) (A : Finset K) : ℝ :=
  step_mean fun b : ring_hom_data L t => Real.log (size (fun a => b.1 (i a)) A)

def sigma_function {K : Type} (v : K → ℝ≥0) (P N : Finset K) (c : K) : ℝ :=
  Real.log (size v P) - Real.log (size v N) + neg_log (v c)

def frame_height_property_holds {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (X : Frame Ω F)
    (p : ∀ (L Ω' F' : Type) [Field L] [Field Ω'] [Field F'] [Algebra L Ω'] [Algebra Ω' F'] [alg_closed_char_zero_with_transcendental_ext Ω' F'] (_ : Ω')
      (_ : Frame Ω' F') (_ : Ω →+* Ω'), (F →+* F') → Prop) : Prop :=
  ∀ (L Ω' F' : Type) [Field L] [Field Ω'] [Field F'] [Algebra L Ω'] [Algebra Ω' F'] [alg_closed_char_zero_with_transcendental_ext Ω' F'] (t : Ω'),
    transcendental_extension_setup L t → ∀ (X' : Frame Ω' F') (i : Ω →+* Ω') (j : F →+* F'), compatible_field_extension i j → X'.x = j X.x →
      p L Ω' F' t X' i j

def Dual : Prop := ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [CharZero k] [IsAlgClosed Ω]
  (P N H Z : Finset Ω) (ε : ℝ), 0 < ε → Algebra.IsAlgebraic (adjoin k (H : Set Ω)) Ω →
  (∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra L Ω'] (t : Ω'), transcendental_extension_setup L t → ∀ i : Ω →+* Ω',
    (∀ c, ∃ l, i (algebraMap k Ω c) = algebraMap L Ω' l) → ε * ht L t i H ≤ ht L t i P - ht L t i N) →
  ∃ (n : ℕ) (f : Ω), f ≠ 0 ∧ ∀ v : Valuation Ω ℝ≥0, (∀ c, c ≠ 0 → v (algebraMap k Ω c) = 1) →
    v f * size v N ^ n * size v Z ≤ size v P ^ n

def regularity_lift_condition : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (X : Frame Ω F),
  2 ≤ genus_2 Ω F → ∀ n ≥ (2 : ℤ), ∃ (s : ℕ) (l : Fin s → F → Ω) (ψ : Finset Ω),
    frame_height_property_holds X fun L Ω' _ _ _ _ _ _ _ t X' i j => ∀ (b : ring_hom_data L t) (r : ℕ) (e : Fin r → F) (a : Fin r → Ω'),
      (∀ u, e u ∈ X.R n 0) → frame_sup_norm_reduced_basis_valuation X' n b.1 (∑ u, a u • j (e u)) * size (fun c => b.1 (i c)) ψ =
        Finset.univ.sup fun τ => b.1 (∑ u, a u * i (l τ (e u)))

end bounded_height_framework.definable_field_height_frame
