import Proofs.homogenize_swap_monic
import Proofs.homogeneous_poly_univariate

namespace multivariate_polynomial_homogeneous.counting_degree_bounds
open bounded_height_framework
open Polynomial D

section Helpers
variable {F : Type} [Field F]

private theorem partial_deriv_coeff (i : Fin 2) (G : (analytic_growth_bounds F)[X]) (k : ℕ) :
    (monomial_weight i G).coeff k = MvPolynomial.pderiv i (G.coeff k) := by
  classical
  rw [monomial_weight, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hk
  · rfl
  · rw [not_not.mp hk, map_zero]

private theorem pderiv_of_truncated_series (f : F[X]) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (i : Fin 2) :
    monomial_weight i (monic_poly_from_homogenize f n N) = C (-MvPolynomial.pderiv i (homogenize_swap f n)) := by
  ext k : 1
  rw [partial_deriv_coeff, monic_poly_from_homogenize, coeff_sub, coeff_X_pow, coeff_C, coeff_C]
  by_cases hk : k = 0
  · subst hk
    simp [show (0 : ℕ) ≠ N by omega]
  · by_cases transition_bound : k = N <;> simp [hk, transition_bound, show N ≠ 0 by omega]

private theorem pderiv_univariate_derivative_compat (P : analytic_growth_bounds F) :
    alg_hom_option_elim (MvPolynomial.pderiv 1 P) = derivative (alg_hom_option_elim P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [alg_hom_option_elim]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, hp, derivative_mul]
    fin_cases i <;> simp [alg_hom_option_elim, MvPolynomial.pderiv_X]

private theorem homog_involution {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    alg_hom_option_elim (homogenize_swap f n) = f := by
  have h := Polynomial.aeval_homogenize_of_eq_one (A := F[X]) hn
      (![Polynomial.X, 1] : Fin 2 → F[X]) rfl
  rw [homogenize_swap, alg_hom_option_elim, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
  have hc : ((![1, Polynomial.X] : Fin 2 → F[X]) ∘ Equiv.swap (0 : Fin 2) 1) =
      ![Polynomial.X, 1] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [hc]
  simpa [MvPolynomial.aeval_def] using h

private theorem homogenization_degree_n_factorization {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    homogenize_swap f n = MvPolynomial.X 0 ^ (n - f.natDegree) * homogenize_swap f f.natDegree := by
  refine univariate_injective_on_homogeneous (homogenize_swap_is_homogeneous f n) ?_ ?_
  · have := (MvPolynomial.isHomogeneous_X_pow (R := F) (0 : Fin 2) (n - f.natDegree)).mul
      (homogenize_swap_is_homogeneous f f.natDegree)
    rwa [Nat.sub_add_cancel hn] at this
  · rw [map_mul, map_pow, homog_involution hn, homog_involution le_rfl]
    simp [alg_hom_option_elim]

private theorem homogenization_top_eval_nonzero {f : F[X]} (hf : f ≠ 0) :
    MvPolynomial.eval ![0, 1] (homogenize_swap f f.natDegree) ≠ 0 := by
  rw [eval_at_zero_one_equals_leading_coeff (homogenize_swap_is_homogeneous f _), homog_involution le_rfl]
  exact leadingCoeff_ne_zero.mpr hf

private theorem total_degree_zero_is_unit_counting_degree_bounds {p : analytic_growth_bounds F} (hp : p ≠ 0) (h : p.totalDegree = 0) :
    IsUnit p := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
  rw [h] at hp ⊢
  exact (isUnit_iff_ne_zero.mpr fun e => hp (by rw [e, map_zero])).map MvPolynomial.C

private theorem no_common_prime_factor [CharZero F] {f : F[X]} (hf : Squarefree f) {n : ℕ}
    (hn : f.natDegree = n ∨ f.natDegree + 1 = n) {β : F} (hβ : f.eval β ≠ 0) {π : analytic_growth_bounds F}
    (hπ : Prime π)
    (hg : π ∣ homogenize_swap f n)
    (hw : π ∣ MvPolynomial.pderiv 0 (homogenize_swap f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (homogenize_swap f n)) : False := by
  have hdn : f.natDegree ≤ n := by omega
  have rational_in_zmultiples_implies_zero : f ≠ 0 := hf.ne_zero
  have map_seq_eq_g : alg_hom_option_elim (homogenize_swap f n) = f := homog_involution hdn
  have h_sum_x_mul_pderiv := congrArg alg_hom_option_elim (homogenize_swap_is_homogeneous f n).sum_X_mul_pderiv
  have h_log_height_nonneg_3 : alg_hom_option_elim (MvPolynomial.X 0 : analytic_growth_bounds F) = 1 := by simp [alg_hom_option_elim]
  have hX1 : alg_hom_option_elim (MvPolynomial.X 1 : analytic_growth_bounds F) = Polynomial.X := by simp [alg_hom_option_elim]
  have h_const_map : alg_hom_option_elim (MvPolynomial.C β : analytic_growth_bounds F) = Polynomial.C β := by simp [alg_hom_option_elim]
  simp only [Fin.sum_univ_two, map_add, map_mul, map_nsmul, pderiv_univariate_derivative_compat, map_seq_eq_g, h_log_height_nonneg_3, hX1,
    one_mul] at h_sum_x_mul_pderiv
  have h_psi_orthogonality : alg_hom_option_elim (MvPolynomial.pderiv 0 (homogenize_swap f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (homogenize_swap f n)) =
          n • f + (C β - X) * derivative f := by
    rw [map_add, map_mul, pderiv_univariate_derivative_compat, map_seq_eq_g, h_const_map, ← h_sum_x_mul_pderiv]
    ring
  have hunit : IsUnit (alg_hom_option_elim π) := by
    have hsep : IsCoprime f (derivative f) := PerfectField.separable_iff_squarefree.mpr hf
    have h_linear_map_2 : IsCoprime f (C β - X) := by
      have h1 : IsCoprime (X - C β) f := by
        refine (irreducible_X_sub_C β).coprime_iff_not_dvd.mpr ?_
        rw [dvd_iff_isRoot]
        exact hβ
      have h2 : (C β - X : F[X]) = -(X - C β) := by ring
      rw [h2]
      exact h1.symm.neg_right
    have h1 : alg_hom_option_elim π ∣ f := map_seq_eq_g ▸ map_dvd alg_hom_option_elim hg
    have h2 : alg_hom_option_elim π ∣ n • f + (C β - X) * derivative f := h_psi_orthogonality ▸ map_dvd alg_hom_option_elim hw
    have h3 : alg_hom_option_elim π ∣ (C β - X) * derivative f := by
      refine (dvd_add_right ?_).mp h2
      rw [nsmul_eq_mul]
      exact dvd_mul_of_dvd_right h1 _
    exact (h_linear_map_2.mul_right hsep).isUnit_of_dvd' h1 h3
  have pi_ne_zero_2 : π ≠ 0 := hπ.ne_zero
  have hg0 : MvPolynomial.eval ![0, 1] (homogenize_swap f f.natDegree) ≠ 0 := homogenization_top_eval_nonzero rational_in_zmultiples_implies_zero
  have hsplit : homogenize_swap f n = MvPolynomial.X 0 ^ (n - f.natDegree) * homogenize_swap f f.natDegree :=
    homogenization_degree_n_factorization hdn
  have evals_vanish_2 : MvPolynomial.X 0 ∣ π := by
    have hg' := hg
    rw [hsplit] at hg'
    rcases hπ.dvd_or_dvd hg' with h | h
    · obtain ⟨q, hq⟩ := hπ.dvd_of_dvd_pow h
      have zero_character_bounded_denominator : q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq
        exact MvPolynomial.X_ne_zero _ hq
      have htd := congrArg MvPolynomial.totalDegree hq
      rw [MvPolynomial.totalDegree_mul_of_isDomain pi_ne_zero_2 zero_character_bounded_denominator, MvPolynomial.totalDegree_X] at htd
      have total_coeff_degree : π.totalDegree ≠ 0 := fun h0 =>
          hπ.not_isUnit (total_degree_zero_is_unit_counting_degree_bounds pi_ne_zero_2 h0)
      have q_le_u : IsUnit q := total_degree_zero_is_unit_counting_degree_bounds zero_character_bounded_denominator (by omega)
      exact q_le_u.dvd_mul_right.mp (dvd_of_eq hq)
    · exfalso
      have := divisor_degree_bound_via_univariate (homogenize_swap_is_homogeneous f _) hg0 h
      rw [natDegree_eq_zero_of_isUnit hunit] at this
      exact hπ.not_isUnit (total_degree_zero_is_unit_counting_degree_bounds pi_ne_zero_2 (by omega))
  have heval : ∀ P : analytic_growth_bounds F, MvPolynomial.X 0 ∣ P → MvPolynomial.eval ![0, 1] P = 0 := by
    rintro P ⟨q, rfl⟩
    simp
  rcases hn with hn | hn
  · have h := heval _ (evals_vanish_2.trans hg)
    rw [hsplit, show n - f.natDegree = 0 by omega, pow_zero, one_mul] at h
    exact hg0 h
  · have h := heval _ (evals_vanish_2.trans hw)
    rw [hsplit, show n - f.natDegree = 1 by omega, pow_one] at h
    apply hg0
    simpa [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply] using h

end Helpers

theorem gcd_is_constant {F : Type} [Field F] [CharZero F] {f : F[X]}
    (hf : Squarefree f)
    {n N : ℕ} (hN : 1 ≤ N) (hn : f.natDegree = n ∨ f.natDegree + 1 = n) {β : F} (hβ : f.eval β ≠ 0)
    {h : analytic_growth_bounds F}
    (h1 : h ∣ project_x (monic_poly_from_homogenize f n N) (derivative (monic_poly_from_homogenize f n N)))
    (h2 : h ∣ project_x (monic_poly_from_homogenize f n N) (linear_combination_derivatives_root_height_bounds_3 (monic_poly_from_homogenize f n N) 1 β 0)) : h.totalDegree = 0 := by
  have h_nat_degree_bound : (monic_poly_from_homogenize f n N).Monic := monic_poly_is_monic_diophantine_height_bounds_3 f n hN
  have hdim : (AdjoinRoot.powerBasis' h_nat_degree_bound).dim = N := monic_poly_nat_degree_diophantine_height_bounds_3 f n N
  have hnorm : ∀ u : analytic_growth_bounds F, Algebra.norm (analytic_growth_bounds F) (AdjoinRoot.of (monic_poly_from_homogenize f n N) u) = u ^ N := by
    intro u
    rw [← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap_of_basis
        (AdjoinRoot.powerBasis' h_nat_degree_bound).basis,
      Fintype.card_fin, hdim]
  have bounded_integral_power_and_root : AdjoinRoot.root (monic_poly_from_homogenize f n N) ^ N =
      AdjoinRoot.of (monic_poly_from_homogenize f n N) (homogenize_swap f n) := by
    have h0 : AdjoinRoot.mk (monic_poly_from_homogenize f n N) (X ^ N - C (homogenize_swap f n)) = 0 := AdjoinRoot.mk_self
    rwa [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
  have hrN : Algebra.norm (analytic_growth_bounds F) (AdjoinRoot.root (monic_poly_from_homogenize f n N)) ^ N = homogenize_swap f n ^ N := by
    rw [← map_pow, bounded_integral_power_and_root, hnorm]
  have homogeneous_poly_deriv_at_zero : derivative (monic_poly_from_homogenize f n N) = C (N : analytic_growth_bounds F) * X ^ (N - 1) := by
    simp [monic_poly_from_homogenize, derivative_X_pow]
  have h_ring_map_eval : project_x (monic_poly_from_homogenize f n N) (derivative (monic_poly_from_homogenize f n N)) =
      (N : analytic_growth_bounds F) ^ N * Algebra.norm (analytic_growth_bounds F) (AdjoinRoot.root (monic_poly_from_homogenize f n N)) ^ (N - 1) := by
    rw [project_x, homogeneous_poly_deriv_at_zero, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X, map_mul, map_pow, hnorm]
  have nat_degree_eq_d : linear_combination_derivatives_root_height_bounds_3 (monic_poly_from_homogenize f n N) 1 β 0 = C (-(MvPolynomial.pderiv 0 (homogenize_swap f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (homogenize_swap f n))) := by
    rw [linear_combination_derivatives_root_height_bounds_3, pderiv_of_truncated_series f n hN, pderiv_of_truncated_series f n hN]
    simp only [map_one, map_zero, zero_mul, add_zero, one_mul, ← Polynomial.C_mul,
        ← Polynomial.C_add]
    congr 1
    ring
  have h_forall_ideal_sheaf : project_x (monic_poly_from_homogenize f n N) (linear_combination_derivatives_root_height_bounds_3 (monic_poly_from_homogenize f n N) 1 β 0) =
      (-(MvPolynomial.pderiv 0 (homogenize_swap f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (homogenize_swap f n))) ^ N := by
    rw [project_x, nat_degree_eq_d, AdjoinRoot.mk_C, hnorm]
  rw [h_ring_map_eval] at h1
  rw [h_forall_ideal_sheaf] at h2
  have rational_in_zmultiples_implies_zero : f ≠ 0 := hf.ne_zero
  have hg0 : homogenize_swap f n ≠ 0 := leading_coeff_nonzero_counting_degree_bounds rational_in_zmultiples_implies_zero (by omega)
  have hr0 : Algebra.norm (analytic_growth_bounds F) (AdjoinRoot.root (monic_poly_from_homogenize f n N)) ≠ 0 := by
    intro h0
    apply pow_ne_zero N hg0
    rw [← hrN, h0, zero_pow (by omega)]
  have h_nu_in_lattice : IsUnit ((N : analytic_growth_bounds F) ^ N) := by
    refine IsUnit.pow _ ?_
    rw [← map_natCast (MvPolynomial.C (σ := Fin 2) (R := F)) N]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))).map _
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by
    rintro rfl
    exact mul_ne_zero h_nu_in_lattice.ne_zero (pow_ne_zero _ hr0) (zero_dvd_iff.mp h1)
  suffices hu : IsUnit h by
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have corollary_Q : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hb
      exact zero_ne_one hb
    have := congrArg MvPolynomial.totalDegree hb
    rw [MvPolynomial.totalDegree_mul_of_isDomain height_bound_with_discriminant_height_and_lattice_definitions corollary_Q, MvPolynomial.totalDegree_one] at this
    omega
  by_contra hu
  obtain ⟨π, hπi, h_irred_factor⟩ := WfDvdMonoid.exists_irreducible_factor hu height_bound_with_discriminant_height_and_lattice_definitions
  have hπ : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπi
  have h_graded_reduction_3 : π ∣ Algebra.norm (analytic_growth_bounds F) (AdjoinRoot.root (monic_poly_from_homogenize f n N)) := by
    rcases hπ.dvd_or_dvd (h_irred_factor.trans h1) with h | h
    · exact absurd (isUnit_of_dvd_unit h h_nu_in_lattice) hπ.not_isUnit
    · exact hπ.dvd_of_dvd_pow h
  have h_graded_reduction_2 : π ∣ homogenize_swap f n := by
    refine hπ.dvd_of_dvd_pow (n := N) ?_
    rw [← hrN]
    exact dvd_pow h_graded_reduction_3 (by omega)
  have h_val_lt_one_5 := dvd_neg.mp (hπ.dvd_of_dvd_pow (h_irred_factor.trans h2))
  exact no_common_prime_factor hf hn hβ hπ h_graded_reduction_2 h_val_lt_one_5

end multivariate_polynomial_homogeneous.counting_degree_bounds
