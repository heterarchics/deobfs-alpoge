import Proofs.harmonic_transfer_structure
import Proofs.gaussian_theta_summability_5

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data

open MvPolynomial

namespace theta_shifted_eval

variable {g M : ℕ}

def theta_shifted_eval_product (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M)
    (P : MvPolynomial (Fin g) ℂ) (n : (Fin g → ℤ) × (Fin g → ℤ)) : ℂ :=
  eval (fun j => ((n.1 j + ((c.1.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) + Complex.I * ((n.2 j + ((c.2.1 j : ℕ) : ℝ) / M : ℝ) : ℂ))
      P *
    theta_function_kernel τ (fun j => ((c.1.2 j : ℕ) : ℂ) / M) (fun j => n.1 j + ((c.1.1 j : ℕ) : ℝ) / M) *
    theta_function_kernel τ (fun j => ((c.2.2 j : ℕ) : ℂ) / M) (fun j => n.2 j + ((c.2.1 j : ℕ) : ℝ) / M)

theorem theta_shifted_eval_summable_decomposition (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M)
    (P : MvPolynomial (Fin g) ℂ) : shifted_eval_sum τ c P = ∑' n, theta_shifted_eval_product τ c P n := rfl

def single_theta_shifted_eval (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (e : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) : ℂ :=
  multiset_product_of_reals s (fun j => n j + ((e.1 j : ℕ) : ℝ) / M) *
    theta_function_kernel τ (fun j => ((e.2 j : ℕ) : ℂ) / M) (fun j => n j + ((e.1 j : ℕ) : ℝ) / M)

theorem single_theta_summable_decomposition (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (e : derivation_rank_kernel_structure g M) :
    rational_point_lattice_term s M τ 0 e = ∑' n, single_theta_shifted_eval s τ e n := by
  unfold rational_point_lattice_term shifted_lattice_sum single_theta_shifted_eval
  simp only [Pi.zero_apply, zero_add]

theorem single_theta_summable_norm (s : Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    (e : derivation_rank_kernel_structure g M) : Summable fun n => ‖single_theta_shifted_eval s τ e n‖ :=
  summable_product_norm_unit_shift s hτ _ _

theorem monomial_product_expansion {ι : Type} [DecidableEq ι] (s : Finset ι) (l : ι → Fin g)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M) (n : (Fin g → ℤ) × (Fin g → ℤ)) :
    theta_shifted_eval_product τ c (∏ i ∈ s, X (l i)) n = ∑ t ∈ s.powerset, Complex.I ^ (s \ t).card *
      (single_theta_shifted_eval (t.val.map l) τ c.1 n.1 * single_theta_shifted_eval ((s \ t).val.map l) τ c.2 n.2) := by
  simp only [theta_shifted_eval_product, single_theta_shifted_eval, map_prod, eval_X]
  rw [Finset.prod_add, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp only [multiset_product_of_reals, Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod]
  ring

theorem monomial_theta_summable {ι : Type} [DecidableEq ι] (s : Finset ι) (l : ι → Fin g)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (c : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M) :
    Summable (theta_shifted_eval_product τ c (∏ i ∈ s, X (l i))) := by
  rw [funext (monomial_product_expansion s l τ c)]
  exact summable_sum fun t _ => (summable_mul_of_summable_norm (single_theta_summable_norm _ hτ _)
    (single_theta_summable_norm _ hτ _)).mul_left _

theorem theta_shifted_eval_additive (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M)
    (P Q : MvPolynomial (Fin g) ℂ) : theta_shifted_eval_product τ c (P + Q) = theta_shifted_eval_product τ c P + theta_shifted_eval_product τ c Q := by
  funext n
  simp only [theta_shifted_eval_product, map_add, Pi.add_apply]
  ring

theorem theta_shifted_eval_scalar_mul (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M)
    (a : ℂ) (P : MvPolynomial (Fin g) ℂ) : theta_shifted_eval_product τ c (C a * P) = fun n => a * theta_shifted_eval_product τ c P n := by
  funext n
  simp only [theta_shifted_eval_product, map_mul, eval_C]
  ring

theorem monomial_as_product_of_variables_theta_shifted_eval (m : Fin g →₀ ℕ) (a : ℂ) :
    monomial m a = C a * ∏ i ∈ Finset.univ.sigma fun j => Finset.range (m j), X (R := ℂ) i.1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finset.prod_sigma]
  simp only [Finset.prod_const, Finset.card_range]

theorem theta_shifted_eval_polynomial_summable {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    (c : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M) (P : MvPolynomial (Fin g) ℂ) :
    Summable (theta_shifted_eval_product τ c P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [monomial_as_product_of_variables_theta_shifted_eval, theta_shifted_eval_scalar_mul]
    exact (monomial_theta_summable _ _ hτ c).mul_left a
  | add P Q hP hQ =>
    rw [theta_shifted_eval_additive]
    exact hP.add hQ

end theta_shifted_eval

open theta_shifted_eval in
theorem module_assembly_admissible_structure_main_existence : theta_shifted_eval := by
  intro g M τ c hτ
  refine ⟨⟨fun P Q => ?_, fun a P => ?_⟩, fun ι _ s l => ?_⟩
  · rw [theta_shifted_eval_summable_decomposition, theta_shifted_eval_summable_decomposition, theta_shifted_eval_summable_decomposition, theta_shifted_eval_additive]
    exact (theta_shifted_eval_polynomial_summable hτ c P).tsum_add (theta_shifted_eval_polynomial_summable hτ c Q)
  · rw [theta_shifted_eval_summable_decomposition, theta_shifted_eval_summable_decomposition, smul_eq_C_mul, theta_shifted_eval_scalar_mul, smul_eq_mul]
    exact tsum_mul_left
  · rw [theta_shifted_eval_summable_decomposition, funext (monomial_product_expansion s l τ c)]
    rw [Summable.tsum_finsetSum fun t _ => (summable_mul_of_summable_norm (single_theta_summable_norm _ hτ _)
      (single_theta_summable_norm _ hτ _)).mul_left _]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [tsum_mul_left, single_theta_summable_decomposition, single_theta_summable_decomposition,
      tsum_mul_tsum_of_summable_norm (single_theta_summable_norm _ hτ _) (single_theta_summable_norm _ hτ _)]

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
