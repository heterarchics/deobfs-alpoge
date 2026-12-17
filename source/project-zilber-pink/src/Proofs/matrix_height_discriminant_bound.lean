module
public import Proofs.vojta_integral_functional

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay.reduction_valuation_and_height_bounds.discriminant_product_coefficient_bounds
open entropy_decomposition_determinant

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem prime_sum_upper_bound {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) (hS : h.W.sub_module_closure_inductive S) :
    (∀ q : transcendental_witness L, (h.fromBlocks_2 q).delta_i t S ≠ ∞) ∧ ∀ s : Finset (transcendental_witness L),
      ∑ q ∈ s, ((h.fromBlocks_2 q).delta_i t S).toReal * h.normalized_log_norm_field_ext_galois_submodule q ≤ h.A.delta_i (at_4 h.ω t) (h.e κ S) / Fintype.card h.D := by
  classical
  have hW : h.A.sub_module_closure_inductive (h.e κ S) := h.free_implies_ext_free S hS
  have h_claim_4 : h.A.global_relation_ennreal (at_4 h.ω t) (h.e κ S) ≠ ∞ := h.deg.summable _ _ hW
  have h_finite_set : ∀ P : Nat.Primes, h.A.local_relation_at_prime P (at_4 h.ω t) (h.e κ S) ≠ ∞ := fun P =>
    matroid_structure_entropy_decomposition_determinant_3.bilinear_pairing_finite P h_claim_4
  have kernel_nonzero : ∀ q : transcendental_witness L, (h.fromBlocks_2 q).delta_i t S ≠ ∞ := by
    intro q
    have hs := h.quadratic_form_expansion_commutator_idempotent_and_matrix_bounds q.1.P {q} (by simp) t S
    rw [Finset.sum_singleton] at hs
    exact ne_top_of_le_ne_top (h_finite_set _) hs
  refine ⟨kernel_nonzero, fun s => ?_⟩
  set T := s.image fun p : transcendental_witness L => p.1.P with hT
  have hP : ∀ P : Nat.Primes, ∑ q ∈ s with q.1.P = P, ((h.fromBlocks_2 q).delta_i t S).toReal ≤
      h.A.local_relative_measure P (at_4 h.ω t) (h.e κ S) := by
    intro P
    have hs := h.quadratic_form_expansion_commutator_idempotent_and_matrix_bounds P (s.filter fun q => q.1.P = P) (fun q hq => (Finset.mem_filter.1 hq).2) t S
    rw [matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal, ← ENNReal.toReal_sum (fun q _ => kernel_nonzero q)]
    exact ENNReal.toReal_mono (h_finite_set P) hs
  have nonvanishing_log_representation : ∀ P : Nat.Primes, 0 ≤ Real.log (P : ℕ) := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have last_component_5 : ∑ q ∈ s, ((h.fromBlocks_2 q).delta_i t S).toReal * h.normalized_log_norm_field_ext_galois_submodule q =
      (∑ P ∈ T, Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, ((h.fromBlocks_2 q).delta_i t S).toReal) /
        (Fintype.card h.D : ℝ) := by
    rw [Finset.sum_div]
    conv_lhs => rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : transcendental_witness L => p.1.P) (t := T)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q hq => ?_
    have neg_j_tau_product := (Finset.mem_filter.1 hq).2
    simp only [Ext.normalized_log_norm_field_ext_galois_submodule, neg_j_tau_product]
    ring
  rw [last_component_5]
  gcongr
  calc ∑ P ∈ T, Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, ((h.fromBlocks_2 q).delta_i t S).toReal
      ≤ ∑ P ∈ T, Real.log (P : ℕ) * h.A.local_relative_measure P (at_4 h.ω t) (h.e κ S) :=
        Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (hP P) (nonvanishing_log_representation P)
    _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * h.A.local_relative_measure P (at_4 h.ω t) (h.e κ S) :=
        Summable.sum_le_tsum T (fun P _ => mul_nonneg (nonvanishing_log_representation P)
          (by rw [matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal]; exact ENNReal.toReal_nonneg)) (matroid_structure_entropy_decomposition_determinant_3.summable_log_primes_times h_claim_4)
    _ = h.A.delta_i (at_4 h.ω t) (h.e κ S) := rfl

end additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay.reduction_valuation_and_height_bounds.discriminant_product_coefficient_bounds
