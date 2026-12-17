import Proofs.valuation_log_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def has_integral_value (φ : ring_hom_data L t → ℝ) (r : ℝ) : Prop := finite_dg_structure φ ∧ step_mean φ = r

namespace has_integral_value

variable (h : integral_valuation_structure L t) {φ ψ : ring_hom_data L t → ℝ} {r r' : ℝ}
include h

theorem zero_2 : has_integral_value (fun _ : ring_hom_data L t => 0) 0 := ⟨zero_satisfies_reduced_basis_valuation, h.integral_axioms_2.zero_2⟩

theorem add (a : has_integral_value φ r) (a' : has_integral_value ψ r') : has_integral_value (fun b => φ b + ψ b) (r + r') :=
  ⟨h.map₂ (· + ·) _ _ (by simp) a.1 a'.1, (h.integral_axioms_2.add _ _ a.1 a'.1).trans (by rw [a.2, a'.2])⟩

theorem has_integral_value_smul (c : ℝ) (a : has_integral_value φ r) : has_integral_value (fun b => c * φ b) (c * r) :=
  ⟨h.map₂ (fun x _ => c * x) _ _ (by simp) a.1 a.1, (h.integral_axioms_2.smul c _ a.1).trans (by rw [a.2])⟩

theorem lift_right_mul_const (c : ℝ) (a : has_integral_value φ r) : has_integral_value (fun b => φ b * c) (r * c) := by
  simpa only [mul_comm] using a.has_integral_value_smul h c

theorem neg_mem_2 (a : has_integral_value φ r) : has_integral_value (fun b => -φ b) (-r) := by simpa using a.has_integral_value_smul h (-1)

theorem sub_2 (a : has_integral_value φ r) (a' : has_integral_value ψ r') : has_integral_value (fun b => φ b - ψ b) (r - r') := by
  simpa only [sub_eq_add_neg] using a.add h (a'.neg_mem_2 h)

theorem growth_bound_finset_sum {J : Type} (s : Finset J) {φ : J → ring_hom_data L t → ℝ} {r : J → ℝ} (a : ∀ j ∈ s, has_integral_value (φ j) (r j)) :
    has_integral_value (fun b => ∑ j ∈ s, φ j b) (∑ j ∈ s, r j) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero_2 h
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (a j (Finset.mem_insert_self _ _)).add h (ih fun i hi => a i (Finset.mem_insert_of_mem hi))

theorem le (a : has_integral_value φ r) (a' : has_integral_value ψ r') (hle : ∀ b, φ b ≤ ψ b) : r ≤ r' :=
  a.2 ▸ a'.2 ▸ h.integral_axioms_2.mono h.both a.1 a'.1 hle

end has_integral_value

variable {F ι : Type} [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] [Fintype ι] {s : ι → F}

theorem integral_of_log_derivative_bound (hF : good_tuple_structure_truncated_gauge_approximation) (ht : transcendental_extension_setup L t) (hs : s ≠ 0) (x : valuation_subring_data_reduced_basis_valuation Ω F) :
    has_integral_value (fun b : ring_hom_data L t => neg_log (center_subring s x b.1)) (-weighted_sum_sieve_parameters_and_approximation L s t x) :=
  ⟨((hF L Ω F t ht ι s hs).1 x).2.2.2.2.1, by simp [weighted_sum_sieve_parameters_and_approximation]⟩

theorem integral_of_sigma_evaluation (k : main_prop_structure) (hN : witt_vector_poly_eval) (ht : transcendental_extension_setup L t) (hs : s ≠ 0) {σ : F} (h0 : σ ≠ 0)
    (hσ : σ ∈ bounded_element_submodule Ω (neg_low_s Ω s)) :
    has_integral_value (fun b : ring_hom_data L t => neg_log (inf_coefficient_bound s 1 b.1 σ)) (norm_of_vector (fun b : ring_hom_data L t => inf_coefficient_bound s 1 b.1) σ) :=
  ⟨((k.combined_axioms.degree L Ω t ht F F F).line _ _ σ (hN L Ω F t ht ι s hs 1) (by simpa using hσ) h0).1, rfl⟩

end bounded_height_framework.scheme_height_bounds.Inter
