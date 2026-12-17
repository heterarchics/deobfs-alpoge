import Proofs.local_height_subadditivity_2

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

namespace sum_log_pointwise_comparison

theorem sum_log_leq_pointwise (s : Finset Nat.Primes) {f g : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ g ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * g ℓ :=
  Finset.sum_le_sum fun ℓ _ =>
    mul_le_mul_of_nonneg_left (h ℓ) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))

end sum_log_pointwise_comparison

open sum_log_pointwise_comparison in
theorem sum_log_leq_instance : sum_log_pointwise_comparison := by
  intro sup inf lower wronskian_to_basis_cond h_intro_var_26 A q a U U' V ha hU hU'
  classical
  set s := (measure_minkowski_constructions.ramification_data_hahn_series_order_ramification.support_function_set (Algebra.norm ℤ a).natAbs).erase q with hs
  have hq : q ∉ s := Finset.notMem_erase q _
  have hidx := h_intro_var_26 A q U U' s hU hU' hq
  have hlen : ∀ W W', A.B.prime_sum_log_relation q a W W' = ∑ ℓ ∈ s, Real.log ℓ * A.B.submodule_rel_value ℓ a W W' := fun W W' => by
    simp only [structure_tate_data.prime_sum_log_relation, hs]
  refine ⟨?_, ?_, ?_⟩
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.submodule_rel_value ℓ a (U ⊔ U') V ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.submodule_rel_value ℓ a U V + ∑ ℓ ∈ s, Real.log ℓ * A.B.submodule_rel_value ℓ a U' V +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_join_defect ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact sum_log_leq_pointwise s fun ℓ => sup A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.submodule_rel_value ℓ a V (U ⊓ U') ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.submodule_rel_value ℓ a V U + ∑ ℓ ∈ s, Real.log ℓ * A.B.submodule_rel_value ℓ a V U' +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_join_defect ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact sum_log_leq_pointwise s fun ℓ => inf A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have h_key := (wronskian_to_basis_cond A.F q a ha).2
    have key : adjusted_log_norm q a * valued_lattice.rel U U' ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.submodule_rel_value ℓ a U U' + ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_join_defect ℓ U U' := by
      rw [h_key, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (lower A ℓ a U U' ha hU hU')
        (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    rw [hlen]
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
