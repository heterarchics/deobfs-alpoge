import Proofs.witt_vector_p_adic_approx

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace p_adic_approximation_base

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def bool_matrix_from_int (r : ℤ) : Matrix Bool Bool ℤ :=
  Matrix.of fun α β => if α then (if β then 1 else 0) else (if β then r else 1)

omit [Fact p.Prime] in
theorem evaluation_decomposition_bool_matrix (Z X : product_finite_type → ZMod (p ^ n)) (z : ZMod (p ^ n)) :
    bool_indexed_family_zmod Z X z = fun α ω => ∑ β, ((bool_matrix_from_int (z.val : ℤ) α β : ℤ) : ZMod (p ^ n)) * bool_indexed_family_zmod Z X 0 β ω := by
  funext α ω
  cases α <;> simp [bool_indexed_family_zmod, bool_matrix_from_int]
  ring

omit [Fact p.Prime] in
theorem private_embedding_property {Z X : product_finite_type → ZMod (p ^ n)} (h : uniform_random_variable fun ω b => bool_indexed_family_zmod Z X 0 b ω) (z : ZMod (p ^ n)) :
    uniform_random_variable fun ω b => bool_indexed_family_zmod Z X z b ω :=
  h.property_preserved_under_equivalence_probabilistic_independence_bounds fun ω ω' => by
    simp only [funext_iff, Bool.forall_bool, bool_indexed_family_zmod, zero_mul, add_zero, Bool.false_eq_true, ite_false, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2] at h1; exact add_right_cancel h1, h2⟩

omit [NeZero p] in
theorem identity_matrix_has_unit_determinant {w : Matrix Unit Bool (witt_vector_over_Zp p)} (h : (w () false).coeff 0 ≠ 0) : matrix_submodule_retraction w := by
  refine linearIndependent_unique_iff.2 fun h0 => h ?_
  simpa using congrFun h0 false

omit [NeZero p] in
theorem of_witt_vector_fundamentals_2 (y : witt_vector_over_Zp p) : matrix_submodule_retraction (embedding_matrix y) :=
  identity_matrix_has_unit_determinant (by simp [embedding_matrix])

omit [NeZero p] in
theorem scalar_times_bool_matrix_identity (r : ℤ) (s : witt_vector_over_Zp p) :
    embedding_matrix s * (bool_matrix_from_int r).map (Int.cast : ℤ → witt_vector_over_Zp p) = embedding_matrix ((r : witt_vector_over_Zp p) + s) := by
  refine Matrix.ext fun α β => ?_
  cases β <;> simp [Matrix.mul_apply, embedding_matrix, bool_matrix_from_int]
  ring

end p_adic_approximation_base

open p_adic_approximation_base in
theorem restates_bool_matrix_section : p_adic_approximation_base := by
  intro p _ _ W n ζ ξ κ Z X L hF _ hU hL z t y a
  have h_mem_nhds_2 := private_embedding_property hU z
  have pull : ∀ s, ξ (bool_indexed_family_zmod Z X z) (embedding_matrix s) a = ξ (bool_indexed_family_zmod Z X 0) (embedding_matrix ((z.val : witt_vector_over_Zp p) + s)) a := by
    intro s
    have e := hF.pull (bool_indexed_family_zmod Z X 0) (bool_matrix_from_int (z.val : ℤ)) (embedding_matrix s) a hU
      (by rw [evaluation_decomposition_bool_matrix Z X z] at h_mem_nhds_2; exact h_mem_nhds_2) (of_witt_vector_fundamentals_2 s)
    rw [← evaluation_decomposition_bool_matrix, scalar_times_bool_matrix_identity] at e
    simpa using e
  have hframe : matrix_submodule_retraction (teichmuller_column_update_algebraic_number_theory_minkowski_2 false t (embedding_matrix (y - (z.val : witt_vector_over_Zp p)))) :=
    identity_matrix_has_unit_determinant (by simp [teichmuller_column_update_algebraic_number_theory_minkowski_2, embedding_matrix])
  have e1 : ξ (bool_indexed_family_zmod Z X 0) (embedding_matrix y) a = ξ (bool_indexed_family_zmod Z X z) (embedding_matrix (y - (z.val : witt_vector_over_Zp p))) a := by
    rw [pull, add_sub_cancel]
  have e2 : ξ (bool_indexed_family_zmod Z X 0) (embedding_matrix ((z.val : witt_vector_over_Zp p) + WittVector.teichmuller p ((t⁻¹ : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) *
      (y - (z.val : witt_vector_over_Zp p)))) a = ξ (bool_indexed_family_zmod Z X z) (teichmuller_column_update_algebraic_number_theory_minkowski_2 false t (embedding_matrix (y - (z.val : witt_vector_over_Zp p)))) a := by
    rw [← pull, ← hF.unit (bool_indexed_family_zmod Z X z) _ a (fun _ => WittVector.teichmuller p ((t⁻¹ : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) h_mem_nhds_2 hframe
      fun _ => (Units.isUnit _).map (WittVector.teichmuller p)]
    congr 1
    ext α β
    cases β
    · simp [teichmuller_column_update_algebraic_number_theory_minkowski_2, embedding_matrix, ← mul_assoc, ← map_mul]
    · simp [teichmuller_column_update_algebraic_number_theory_minkowski_2, embedding_matrix]
  have h := (hL z).2 _ a t (of_witt_vector_fundamentals_2 (y - (z.val : witt_vector_over_Zp p)))
  beta_reduce at h ⊢
  rw [← e1, ← e2] at h
  exact h

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
