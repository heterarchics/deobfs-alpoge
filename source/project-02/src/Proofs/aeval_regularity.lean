import Proofs.flat_derivation_extension
import Proofs.laurent_series_valuation_3

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.valuation_lattice_point_counting

open bounded_height_framework.reduced_basis_valuation

theorem aeval_eval_difference_regularity {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    (hL : conjecture_bundle_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation k F) (v : Fin 2 → F) (p : Fin 2 → k) {m : ℤ}
    (hreg : ∀ i, Q.upper_tail_sup 0 (v i)) (frame_derivative_formula : ∀ i, Q.upper_tail_sup m (v i - algebraMap k F (p i)))
    (g : MvPolynomial (Fin 2) k) :
    Q.upper_tail_sup m (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) := by
  induction g using MvPolynomial.induction_on with
  | C c => exact Or.inl (by simp)
  | add g h hg hh =>
    have e : MvPolynomial.aeval v (g + h) - algebraMap k F (MvPolynomial.eval p (g + h)) =
        (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) +
          (MvPolynomial.aeval v h - algebraMap k F (MvPolynomial.eval p h)) := by
      simp only [map_add]; ring
    rw [e]
    exact hL.multiplicative_to_additive_valuation k F Q m _ _ hg hh
  | mul_X g i hg =>
    have e : MvPolynomial.aeval v (g * MvPolynomial.X i) -
        algebraMap k F (MvPolynomial.eval p (g * MvPolynomial.X i)) =
        (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) * v i +
          algebraMap k F (MvPolynomial.eval p g) * (v i - algebraMap k F (p i)) := by
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]; ring
    rw [e]
    refine hL.multiplicative_to_additive_valuation k F Q m _ _ ?_ ?_
    · simpa using Q.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio hg (hreg i)
    · simpa using Q.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (Q.zero_algebraMap hL.trivial_on_base _) (frame_derivative_formula i)

theorem valuation_aeval_nonneg {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    (hL : conjecture_bundle_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation k F) (v : Fin 2 → F) (hreg : ∀ i, Q.upper_tail_sup 0 (v i))
    (g : MvPolynomial (Fin 2) k) : Q.upper_tail_sup 0 (MvPolynomial.aeval v g) := by
  have h := aeval_eval_difference_regularity hL Q v (fun _ => 0) hreg (fun i => by simpa using hreg i) g
  have e : MvPolynomial.aeval v g = (MvPolynomial.aeval v g -
      algebraMap k F (MvPolynomial.eval (fun _ => 0) g)) +
      algebraMap k F (MvPolynomial.eval (fun _ => 0) g) := by ring
  rw [e]
  exact hL.multiplicative_to_additive_valuation k F Q 0 _ _ h (Q.zero_algebraMap hL.trivial_on_base _)

noncomputable def partial_aeval_to_polynomial {k : Type} [Field k] (l : Fin 2) (g : MvPolynomial (Fin 2) k) :
    Polynomial (Polynomial k) :=
  MvPolynomial.aeval (fun i => if i = l then Polynomial.X else Polynomial.C Polynomial.X) g

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.valuation_lattice_point_counting
