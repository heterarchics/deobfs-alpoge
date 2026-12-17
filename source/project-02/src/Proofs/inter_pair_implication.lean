import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem main_prop_o : single_hypothesis_implies_b := by
  intro hA Ω V V' _ _ _ _ _ L _ _ t ht τ ν S f p w α n hτ hS h_decomp_12 hp reduce_polynomial_identity_to_S
  have diophantine_approximation_property_matrix_quadratic_form_bounds := hA.mean L Ω t ht
  have def_weighted_class := hA.degree L Ω t ht V V' V'
  have hle : ∀ i, S i ≤ S 0 := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [hS i]; exact inf_le_left.trans ih
  have admissible_ring_exists : ∀ i, admissible_norm τ (S i) := fun i => def_weighted_class.sub τ (S 0) (S i) hτ (hle i)
  have key : ∀ i < n, step_mean p * w i ≤
      volume_of_submodule (ν i) ((S i).map (f i)) + (volume_of_submodule τ (S (i + 1)) - volume_of_submodule τ (S i)) := by
    intro i hi
    have q := def_weighted_class.derivation_quotient_well_defined_derivation_quotient_extension τ (f i) (S i) (admissible_ring_exists i)
    rw [← hS i] at q
    have d := (hA.degree L Ω t ht V' V' V').drop_eq (ν i) (fun b => derivation_quotient_rule_derivation_quotient_extension (τ b) (f i) (S i)) ((S i).map (f i)) (reduce_polynomial_identity_to_S i hi).1 q.1
    have hs : finite_dg_structure (w i • p) := finite_dg_structure.map₂ diophantine_approximation_property_matrix_quadratic_form_bounds.both (fun x _ => w i * x) (by simp) hp hp
    have hm := diophantine_approximation_property_matrix_quadratic_form_bounds.integral_axioms_2.mono diophantine_approximation_property_matrix_quadratic_form_bounds.both hs d.1 fun b => by
      have := (reduce_polynomial_identity_to_S i hi).2 b
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith [mul_comm (p b) (w i)]
    rw [diophantine_approximation_property_matrix_quadratic_form_bounds.integral_axioms_2.smul _ _ hp, ← d.2, q.2] at hm
    linarith [mul_comm (step_mean p) (w i)]
  have hsum : step_mean p * ∑ i ∈ Finset.range n, w i ≤
      ∑ i ∈ Finset.range n, volume_of_submodule (ν i) ((S i).map (f i)) + (volume_of_submodule τ (S n) - volume_of_submodule τ (S 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_range_sub (fun i => volume_of_submodule τ (S i)) n, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => key i (Finset.mem_range.1 hi)
  obtain ⟨N, r, e, he, -⟩ := hτ.2
  have : FiniteDimensional Ω (S 0) := he ▸ FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have hr : finrank Ω (S n) ≤ finrank Ω (S 0) := Submodule.finrank_mono (hle n)
  have hr' : (finrank Ω (S n) : ℝ) ≤ finrank Ω (S 0) := by exact_mod_cast hr
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ finrank Ω (S n) := Nat.cast_nonneg _
  have h0 := h_decomp_12 (S n) (hle n)
  have h1 : α * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) ≤ |α| * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) :=
    mul_le_mul_of_nonneg_right (le_abs_self α) (by linarith)
  have h2 : |α| * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) ≤ |α| * finrank Ω (S 0) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg α)
  linarith

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
