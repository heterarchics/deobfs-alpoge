module
public import Proofs.valuation_comap_extension
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.residue_map_valuation_subring
open Dual IsLocalRing
open scoped NNReal

variable {Φ : Type} [Field Φ]

def residue_map_dual_number_valuation (w : Valuation Φ ℝ≥0) (x : Φ) : ResidueField w.valuationSubring :=
  if h : w x ≤ 1 then residue w.valuationSubring ⟨x, (Valuation.mem_valuationSubring_iff w x).2 h⟩ else 0

def residue_subfield_closure (w : Valuation Φ ℝ≥0) (S : Set Φ) : Subfield (ResidueField w.valuationSubring) :=
  Subfield.closure (residue_map_dual_number_valuation w '' {x ∈ S | w x ≤ 1})

def transcendental_embedding_extension : Prop := ∀ (κ Λ : Type) [Field κ] [Field Λ] [IsAlgClosed Λ] (κ' : Subfield κ) (t : κ)
  (θ : κ →+* Λ) (s : Λ), Transcendental κ' t → Transcendental θ.fieldRange s →
    ∃ ι : κ →+* Λ, (∀ x ∈ κ', ι x = θ x) ∧ ι t = s

def algebraic_independence_residue_equiv : Prop := ∀ (E Φ : Type) [Field E] [Field Φ] (b : E →+* Φ) (w : Valuation Φ ℝ≥0) (g : ℕ)
  (t : Fin g → Φ), (∀ j, w (t j) ≤ 1) → ((letI := b.toAlgebra; valuation_subring_condition_Frame (w.comap b) w t) ↔
    AlgebraicIndependent (residue_subfield_closure w (Set.range b)) (residue_map_dual_number_valuation w ∘ t))

def residue_lift_subfield_preimage : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q Φ]
  (c : F →ₐ[dual_algebraic_closure_Q] Φ) (s : ultrametric_data) (w : Valuation Φ ℝ≥0) (g : ℕ) (T : Fin g → F), dual_structure_full s (edge_point w c) T →
    ∀ f, w (c f) ≤ 1 → IsAlgebraic (Subfield.closure (Set.range (residue_map_dual_number_valuation w ∘ c ∘ T))) (residue_map_dual_number_valuation w (c f))

def valuation_extension_to_alg_closed : Prop := valuation_extension_algebraic → gauss_norm_2 → ∀ (Φ : Type) [Field Φ] [Algebra dual_algebraic_closure_Q Φ] (s : ultrametric_data)
  (w : Valuation Φ ℝ≥0), valuation_extends_value_group s w → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra dual_algebraic_closure_Q Ω) (_ : IsAlgClosed Ω)
    (w₀ : Valuation Ω ℝ≥0) (l : Φ →ₐ[dual_algebraic_closure_Q] Ω) (S : Ω), valuation_extends_value_group s w₀ ∧ edge_point w₀ l = w ∧
      IsAlgClosed (ResidueField w₀.valuationSubring) ∧ approximation_property_comap l w₀ ![S]

def dependent_family_subfield_existence_residue_map_valuation_subring_2_2 : Prop := ∀ (κ : Type) [Field κ] (K : Subfield κ) (g : ℕ) (T U : Fin g → κ),
  AlgebraicIndependent K T → ¬AlgebraicIndependent K U → ∃ (κ' : Subfield κ) (i : Fin g), K ≤ κ' ∧
    Set.range U ⊆ κ' ∧ (∀ x, IsAlgebraic κ' x → x ∈ κ') ∧ Transcendental κ' (T i)

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.residue_map_valuation_subring
