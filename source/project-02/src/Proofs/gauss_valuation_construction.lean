import Proofs.uniform_boundedness_valuation

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def adjoin_simple_condition (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) : Prop := ∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V

def valuation_subring_from_p_and_b (P : valuation_subring_data_reduced_basis_valuation Ω F) (b : Valuation Ω ℝ≥0) : ValuationSubring F :=
  Classical.epsilon fun V => ∀ f, f ∈ V ↔ P.upper_tail_sup 0 f ∧ b (P.val f) ≤ 1

section Model

variable {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (G : S.dependent_pair_type → F)

def valuation_subring_from_beta (β : S.dependent_pair_type) : ValuationSubring F :=
  Classical.epsilon fun V => ∀ f, f ∈ V ↔ M.v β.1 f ≤ 1 ∧ β.2.upper_tail_sup 0 (M.red β.1 f)

structure gauss_valuation_nondegeneracy : Prop where
  ne : ∀ β, G β ≠ 0
  H_dominates_image : ∀ β, G (S.H_dominates_image β) / G β ∈ M.computable_with_exp_bound β
  size : ∀ i P P', M.v i (G ⟨i, P⟩) = M.v i (G ⟨i, P'⟩)
  fin : {x : valuation_subring_data_reduced_basis_valuation Ω F | x.to_fin_conversion (G (M.sp x)) ≠ 0}.Finite

def gauss_valuation_on_polynomials : divisor_data Ω F := .witt_vector_curry fun x => -x.to_fin_conversion (G (M.sp x))

def gauss_valuation_on_field_extension (i : S.ι) : divisor_data L (S.K i) := .witt_vector_curry fun P => -M.lift_to_pair_construction Ω ⟨i, P⟩ (G ⟨i, P⟩)

def gauss_valuation_exponent (i : S.ι) : ℤ := (gauss_valuation_on_field_extension M G i).degree_2

def gauss_valuation_supremum (i : S.ι) : ℝ≥0 := ⨆ P, M.v i (G ⟨i, P⟩)

def max_normalized_valuation_ratio (φ : F) : ℝ≥0 := Finset.univ.sup fun i => M.v i φ / gauss_valuation_supremum M G i

def phi_set_membership : Set F := {φ | ∀ β, φ / G β ∈ M.computable_with_exp_bound β}

def tree_data_validity (T : Set S.ι) : Prop :=
  S.eventually_proj_converges T ∧ (∀ i ∈ T, 2 * (genus_2 L (S.K i) : ℤ) - 2 < gauss_valuation_exponent M G i) ∧ ∀ i ∉ T, S.d i < gauss_valuation_exponent M G i

def tendsto_cubic_bound (Φ : Finset F) : Prop := ∀ u ∈ Φ, ∀ β, u ∈ M.computable_with_exp_bound β ∨ u⁻¹ ∈ M.computable_with_exp_bound β

end Model

structure extended_polynomial_valuation_conditions (L F : Type) {Ω : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω) where
  S : ring_hom_data L t → galois_frame_structure L
  M : ∀ b, reduction_problem_data Ω F (S b)

structure atlas_condition {t : Ω} (𝒜 : extended_polynomial_valuation_conditions L F t) (X : Frame Ω F) (Φ : Finset F) : Prop where
  model : ∀ b, good_model b.1 (𝒜.M b)
  structure_property_gamma : ∀ b, tendsto_cubic_bound (𝒜.M b) Φ
  flat : generic_valuation_property fun b => Subsingleton (𝒜.S b).ι ∧ ∀ i, valuation_subring_condition_Frame b.1 ((𝒜.M b).v i) X.x
  type : ∃ Z : Finset (F → L), ∀ b, Subsingleton (𝒜.S b).ι ∨ ∃ R : Set (𝒜.S b).dependent_pair_type,
    (∀ i, ∃ β ∈ R, β.1 = i) ∧ (∀ β ∈ (𝒜.S b).count_in_N, β ∈ R) ∧
      ∀ β ∈ R, ∃ ζ ∈ Z, ∀ u ∈ Φ, (𝒜.M b).ev β u = ζ u

end bounded_height_framework.scheme_height_bounds
