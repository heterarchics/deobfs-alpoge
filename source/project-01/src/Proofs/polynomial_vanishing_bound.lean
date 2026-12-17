import Proofs.diophantine_quadratic_forms
import Proofs.theta_weighted_homogeneity

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions MvPolynomial

variable {g N k n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F G : V (Fin g) → ℂ}

theorem periodic_eigenform_structure.shifted_product_valuation_bound (h : symmetric_positive_definite_imaginary Ω) (hF : periodic_eigenform_structure N Ω k F) (hG : periodic_eigenform_structure N Ω k G) (a : V (Fin g)) :
    periodic_eigenform_structure N Ω (k + k) fun x => F (x + a) * G (x - a) := by
  have e (x) : F (x + a) * G (x - a) = sqrt_eight_lambda_eta k a F x * sqrt_eight_lambda_eta k (-a) G x := by
    rw [sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, mul_mul_mul_comm, ← ex_additive_law, ← neg_one_smul ℝ a, sym_smul_left_theta_exponential_symmetry, neg_one_smul, ← sub_eq_add_neg]
    simp [ex_zero]
  refine ⟨?_, fun l => _root_.funext fun x => ?_⟩
  · obtain ⟨p, hp, poly_range_in_domain⟩ := hF.c_prime_is_valid.sqrt_eight_lambda_eta h a
    obtain ⟨q, hq, eq⟩ := hG.c_prime_is_valid.sqrt_eight_lambda_eta h (-a)
    refine ⟨p * q, hp.mul hq, fun x => (e x).trans ?_⟩
    rw [poly_range_in_domain, eq, mul_mul_mul_comm, ← ex_additive_law]
    push_cast
    rw [add_mul, Pi.mul_apply]
  · rw [← congrFun (hF.period l) (x + a), ← congrFun (hG.period l) (x - a), sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, mul_mul_mul_comm, ← ex_additive_law,
      add_right_comm, add_sub_right_comm, sub_eq_add_neg x a, ← neg_one_smul ℝ a, sym_add_right_theta_exponential_symmetry, sym_add_right_theta_exponential_symmetry,
      sym_smul_right_theta_exponential_symmetry]
    congr 2
    push_cast
    ring

theorem periodic_eigenform_structure.vanishing_extension_from_finite_range (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) (N₀ : N ≠ 0) (hF : periodic_eigenform_structure N Ω k F) (k₀ : k ≠ 0)
    {a : V (Fin g)} (z : ∀ j < ((k + k) * N ^ 2) ^ g, F (j • a) = 0) (j : ℕ) : F (j • a) = 0 := by
  induction j using Nat.strong_induction_on with
  | _ J ih =>
  by_contra ne
  choose b hb using fun s : Fin (J + 1) =>
    Function.ne_iff.1 (nonvanishing_of_nonzero_coefficients h hN N₀ ((J - s.1) • a - s.1 • a))
  have := periodic_eigenform_structure.nat_exp_growth_bound h hN N₀ (k := k + k) (by omega) (α := Fin (J + 1)) (fun s =>
    hF.shifted_product_valuation_bound h (mul_one k ▸ (theta_weighted_homogeneous h hN (b s)).pow k) (s.1 • a))
    (Fintype.linearIndependent_iff.2 fun c hc s => by
      induction s using WellFoundedGT.induction with
      | ind s up =>
      have e := congrFun hc ((J - s.1) • a)
      rw [Finset.sum_apply, Finset.sum_eq_single s (fun u _ us => by
        rcases us.lt_or_gt with lt | gt
        · have : u.1 < s.1 := lt
          simp only [Pi.smul_apply, ← add_smul, ih (J - s + u) (by omega), zero_mul, smul_zero]
        · rw [up u gt, zero_smul, Pi.zero_apply]) (by simp)] at e
      simp only [Pi.smul_apply, ← add_smul, Nat.sub_add_cancel s.is_le] at e
      exact (mul_eq_zero.1 e).resolve_right (mul_ne_zero ne (pow_ne_zero k (hb s))))
  simp only [Fintype.card_fin] at this
  exact ne (z J this)

def vanishing_bound_threshold (g N k : ℕ) : ℕ := ((k + k) * N ^ 2) ^ g + 1

theorem diophantine_approximation_data_matrix_quadratic_forms.eval_zero_iff_homogeneous {L : Type} [Field L] (o : diophantine_approximation_data_matrix_quadratic_forms g N L) (hN : Even N) (N₀ : N ≠ 0)
    {Q : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) ℂ} (hQ : Q.IsHomogeneous n) (hn : n ≤ k)
    (z : ∀ j < vanishing_bound_threshold g N k, eval (evaluation_2 N o.Ω (j • o.a)) Q = 0) (x) : eval (evaluation_2 N o.Ω x) Q = 0 := by
  rcases eq_or_ne n 0 with rfl | n₀
  · have := z 0 (Nat.succ_pos _)
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hQ.totalDegree_le), eval_C] at this ⊢
    exact this
  · exact o.dense Q n hQ ((homogeneous_poly_theta_eval_weighted o.symm_implies hN id hQ).vanishing_extension_from_finite_range o.symm_implies hN N₀ n₀ fun j hj =>
      z j (hj.trans_le (le_add_right (by gcongr)))) x

end matrix_quadratic_forms_2
