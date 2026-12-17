module
public import Proofs.polynomial_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem valuation_ring_homomorphism_properties (hV : ultrafilter_limit_field_axioms) (O : upper_range_set F K) :
    (∀ x ∈ O.1, ∀ y ∈ O.1, valuation_apply_x O (x + y) = valuation_apply_x O x + valuation_apply_x O y) ∧
    (∀ x ∈ O.1, ∀ y ∈ O.1, valuation_apply_x O (x * y) = valuation_apply_x O x * valuation_apply_x O y) ∧
    ∀ c : F, valuation_apply_x O (algebraMap F K c) = c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, hc⟩
  · rw [← hφ ⟨x + y, add_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_add]
    rfl
  · rw [← hφ ⟨x * y, mul_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_mul]
    rfl

private theorem valuation_aeval_preservation_heights_valuations_kahler (hV : ultrafilter_limit_field_axioms) (O : upper_range_set F K) {t : K} (ht : t ∈ O.1) (p : F[X]) :
    aeval t p ∈ O.1 ∧ valuation_apply_x O (aeval t p) = p.eval (valuation_apply_x O t) := by
  obtain ⟨bound_add_diophantine_approximation_bounds_7, hmul, hc⟩ := valuation_ring_homomorphism_properties hV O
  have house_pow_le_pow_house : ∀ n : ℕ, t ^ n ∈ O.1 ∧ valuation_apply_x O (t ^ n) = valuation_apply_x O t ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by rw [pow_zero]; exact O.1.one_mem, by simpa using hc 1⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ]; exact mul_mem ih.1 ht, ?_⟩
      rw [pow_succ, hmul _ ih.1 _ ht, ih.2, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    rw [map_add, bound_add_diophantine_approximation_bounds_7 _ hp.1 _ hq.1, hp.2, hq.2, eval_add]
  | monomial n a =>
    have ha : algebraMap F K a ∈ O.1 := O.2.1 a
    rw [aeval_monomial, eval_monomial]
    exact ⟨mul_mem ha (house_pow_le_pow_house n).1, by rw [hmul _ ha _ (house_pow_le_pow_house n).1, hc, (house_pow_le_pow_house n).2]⟩

private theorem valuation_finset_sum_preservation_heights_valuations_kahler (hV : ultrafilter_limit_field_axioms) (O : upper_range_set F K) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ valuation_apply_x O (∑ i ∈ s, f i) = ∑ i ∈ s, valuation_apply_x O (f i) := by
  classical
  obtain ⟨bound_add_diophantine_approximation_bounds_7, -, hc⟩ := valuation_ring_homomorphism_properties hV O
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; exact O.1.zero_mem, by simpa using hc 0⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [bound_add_diophantine_approximation_bounds_7 _ (hf a) _ ih.1, ih.2]⟩

private theorem valuation_iterated_derivative_formula (hV : ultrafilter_limit_field_axioms) (𝓑 : witt_polynomial_data F K) (O : upper_range_set F K)
    (hD : ∀ f ∈ O.1, 𝓑.D f ∈ O.1) (ht : 𝓑.t ∈ O.1) (hω : ∀ a, 𝓑.ω a ∈ O.1)
    (h_matrix_identity_2 : ∀ a, 𝓑.dual a ∈ O.1)
    (hΔ : (determinant_of_matrix_form 𝓑.m 𝓑.table).eval (valuation_apply_x O 𝓑.t) ≠ 0) (l : Fin (𝓑.m + 1)) (k : ℕ) :
    valuation_apply_x O (𝓑.D^[k] (𝓑.dual l)) =
      (∑ a, (iterated_derivative_coefficient 𝓑.m 𝓑.table l k a).eval (valuation_apply_x O 𝓑.t) * valuation_apply_x O (𝓑.ω a)) /
        (determinant_of_matrix_form 𝓑.m 𝓑.table).eval (valuation_apply_x O 𝓑.t) ^ (k + 1) := by
  obtain ⟨-, hmul, -⟩ := valuation_ring_homomorphism_properties hV O
  have tower_growth_result : ∀ j, 𝓑.D^[j] (𝓑.dual l) ∈ O.1 := by
    intro j
    induction j with
    | zero => exact h_matrix_identity_2 l
    | succ j ih => rw [Function.iterate_succ_apply']; exact hD _ ih
  obtain ⟨hδ, h_delta_v_le⟩ := valuation_aeval_preservation_heights_valuations_kahler hV O ht (determinant_of_matrix_form 𝓑.m 𝓑.table)
  have h_delta_in_p : ∀ n : ℕ, aeval 𝓑.t (determinant_of_matrix_form 𝓑.m 𝓑.table) ^ n ∈ O.1 ∧
      valuation_apply_x O (aeval 𝓑.t (determinant_of_matrix_form 𝓑.m 𝓑.table) ^ n) =
        (determinant_of_matrix_form 𝓑.m 𝓑.table).eval (valuation_apply_x O 𝓑.t) ^ n := by
    intro n
    rw [← map_pow]
    obtain ⟨h1, h2⟩ := valuation_aeval_preservation_heights_valuations_kahler hV O ht (determinant_of_matrix_form 𝓑.m 𝓑.table ^ n)
    exact ⟨h1, by rw [h2, eval_pow]⟩
  have log_height_bound_2 : ∀ a, aeval 𝓑.t (iterated_derivative_coefficient 𝓑.m 𝓑.table l k a) * 𝓑.ω a ∈ O.1 := fun a =>
    mul_mem (valuation_aeval_preservation_heights_valuations_kahler hV O ht _).1 (hω a)
  have h := congrArg (valuation_apply_x O) (aeval_table_power_iterated_dual_expansion 𝓑 l k)
  rw [hmul _ (h_delta_in_p (k + 1)).1 _ (tower_growth_result k), (h_delta_in_p (k + 1)).2,
    (valuation_finset_sum_preservation_heights_valuations_kahler hV O Finset.univ _ log_height_bound_2).2] at h
  rw [eq_div_iff (pow_ne_zero _ hΔ), mul_comm, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hmul _ (valuation_aeval_preservation_heights_valuations_kahler hV O ht _).1 _ (hω a), (valuation_aeval_preservation_heights_valuations_kahler hV O ht _).2]

end Values

theorem main_theorem_lift_preserves_growth_bound : lift_preserves_growth_bound_heights_valuations_kahler := by
  intro hV G G' hL hR F K _ _ _ _ 𝓑 P₀ y g H O hS hP l k
  obtain ⟨closed_under_d, hdisc, h_intro_var_20⟩ := hP
  obtain ⟨t_in_o, w_height_bound⟩ := h_intro_var_20 𝓑.t (Or.inl rfl)
  have hω : ∀ a, 𝓑.ω a ∈ O.1 ∧ ht (valuation_apply_x O (𝓑.ω a)) ≤ H := fun a =>
    h_intro_var_20 (𝓑.ω a) (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))
  have h_matrix_identity_2 : ∀ a, 𝓑.dual a ∈ O.1 := fun a =>
    (h_intro_var_20 (𝓑.dual a) (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))).1
  have hH : 0 ≤ H := (height_nonneg_height_reduction_main_theorem _).trans w_height_bound
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.degree.1
    rw [hS.model.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    exact h1
  have hd : ∀ l l' a, (𝓑.table l l' a).natDegree ≤ 2 * g := by
    intro l l' a
    by_cases h : 𝓑.table l l' a = 0
    · simp [h]
    · have := 𝓑.hermite_degree_bound l l' a h
      have := hS.degree_index_bound l
      have := hS.degree_index_bound l'
      omega
  rw [valuation_iterated_derivative_formula hV 𝓑 O closed_under_d t_in_o (fun a => (hω a).1) h_matrix_identity_2 hdisc l k]
  refine (taylor_coefficient_bound_heights_valuations_kahler hL.1 𝓑.m 𝓑.table g H (valuation_apply_x O 𝓑.t)
    (fun a => valuation_apply_x O (𝓑.ω a)) hm hd hS.table w_height_bound (fun a => (hω a).2) l k).trans ?_
  gcongr
  exact_mod_cast hL.2 (g + k)

end valuation_height_bounds_4.heights_valuations_kahler
