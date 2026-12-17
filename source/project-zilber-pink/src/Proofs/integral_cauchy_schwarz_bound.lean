import Proofs.bounded_complex_properties
import Proofs.matrix_rank_degree_bound
import Proofs.integral_element_degree_bound

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.K.seminorm_structure
open MvPolynomial
theorem integral_cauchy_schwarz_bound_ackermann_iterated (k : Type) [Field k] : bounded_kernel_degree_bound k 16 (ack 4)^[3] := fun _ _ _ _ _ _ M l h1 h2 h3 x z => Submodule.span_mono
  (fun _ y => And.intro y.1 fun j => (y.2 j).trans ((hermite_polynomial_family.hb_upper_bound_by_iterated_power _ _ _ le_rfl l).trans (iterated_bound_succ h1))) ((hermite_polynomial_family.kernel_span_and_degree_reduction h1 (hermite_polynomial_family.matrix_rank_bound_by_cols h2 M) h3).1 x z)
theorem integral_element_degree_bound_integral_element_scaling_ackermann_3 {k σ L : Type} [Field k] [CharZero k] [Fintype σ] {R b : ℕ} [Field L] [Algebra (MvPolynomial σ k) L] (η : L)
    (q : Polynomial (MvPolynomial σ k)) (r1 : 16 ≤ R) (r2 : Fintype.card σ ≤ R) (i : Function.Injective (algebraMap (MvPolynomial σ k) L))
    (m : q.Monic) (ir : Irreducible q) (minimum_exponential_sum_implies_zero_derivative : q.natDegree ≤ R) (fin24_to_fin4_integer_table : ∀ i, (q.coeff i).totalDegree ≤ R) (z : q.aeval η = 0)
    (e : (ack 5)^[7] R ≤ b) (g : Fin q.natDegree → MvPolynomial σ k)
    (hg : IsIntegral (MvPolynomial σ k) ((∑ i, g i • η ^ (i : ℕ)) / q.derivative.aeval η)) :
    g ∈ Submodule.span (MvPolynomial σ k) {g | IsIntegral (MvPolynomial σ k) ((∑ i : Fin q.natDegree, g i • η ^ (i : ℕ)) /
      q.derivative.aeval η) ∧ ∀ i, (g i).totalDegree ≤ b} := Submodule.span_mono
  (fun _ y => And.intro y.1 fun j => (y.2 j).trans ((exp_poly_monotone (m := 1) (c := 3) (fun _ => le_rfl) (by omega)).trans e))
  (integral_coefficient_degree_bound (integral_cauchy_schwarz_bound_ackermann_iterated k) η q r1 r2 i m ir minimum_exponential_sum_implies_zero_derivative fin24_to_fin4_integer_table z g hg)
theorem norm : finite_index_zero_locus_transfer := fun _ _ _ _ _ R η q b r2 i m ir minimum_exponential_sum_implies_zero_derivative fin24_to_fin4_integer_table z => integral_element_degree_bound_integral_element_scaling_ackermann_3 η q (le_trans (by norm_num) b) r2 i m ir minimum_exponential_sum_implies_zero_derivative fin24_to_fin4_integer_table z
  (((ack_mono_right 6).le_iterate_of_le (fun y => ack_mono_left y (by omega : 5 ≤ 6)) 7 R).trans
    (Function.monotone_iterate_of_id_le (f := ack 6) (fun n => (lt_ack_right 6 n).le) (by omega : 7 ≤ 9) R))

end fast_growing_bounds_algebraic.K.seminorm_structure
