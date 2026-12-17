import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val.polynomial_eval_and_trace_coeff

open Module reduced_basis_valuation IntermediateField Polynomial
open scoped Classical

theorem valuation_commutes_with_aeval_algebraic_independence_derivations_2 {k L : Type} [Field k] [Field L] [Algebra k L] [alg_closed_char_zero_with_transcendental_ext k L] (hC : conjecture_bundle_reduced_basis_valuation)
    (P : valuation_subring_data_reduced_basis_valuation k L) {t : L} {c : k} (ht : P.upper_tail_sup 1 (t - algebraMap k L c)) (p : k[X]) :
    P.val (aeval t p) = p.eval c := by
  have height_of_finite_family_nonneg : P.upper_tail_sup 0 t := by
    have h2 : t = (t - algebraMap k L c) + algebraMap k L c := by ring
    rw [h2]
    exact hC.multiplicative_to_additive_valuation k L P 0 _ _ (P.val_mono_valuation_algebraic_properties_3 (by norm_num) ht) (P.zero_algebraMap hC.trivial_on_base c)
  have hq : ∀ q : k[X], P.upper_tail_sup 0 (aeval t q) := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => simpa using P.zero_algebraMap hC.trivial_on_base a
    | add p q hp hq => simpa using hC.multiplicative_to_additive_valuation k L P 0 _ _ hp hq
    | monomial n a h =>
      have := P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio h height_of_finite_family_nonneg
      simpa [pow_succ, mul_assoc] using this
  apply P.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
  have hp : p = C (p.eval c) + (X - C c) * (p /ₘ (X - C c)) := by
    conv_lhs => rw [← modByMonic_add_div p (X - C c), modByMonic_X_sub_C_eq_C_eval]
  have he : aeval t p - algebraMap k L (p.eval c) =
      (t - algebraMap k L c) * aeval t (p /ₘ (X - C c)) := by
    conv_lhs => rw [hp]
    simp
  rw [he]
  simpa using P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio ht (hq _)

end bounded_height_framework.scheme_height_bounds.Val.polynomial_eval_and_trace_coeff
