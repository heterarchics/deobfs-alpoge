import Proofs.partial_deriv_coeff_bound
import Proofs.automorphic_equivariance

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.strong_group_action_data.H
export almost_complex_lattice_automorphic.conjecture_hypothesis_coercions (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar null_space_span_bound_patching_and_fixed_points structure_ambient_group_axioms theta_function_properties_trace_identities_and_valuation_bounds definable_lattice_transfer quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation submodule_membership_bound_matrix_determinant_diophantine_approximation def_conjecture_hypothesis_coercions_4 bounded_skew_adjoint_approximation height_bound_sum_elim embedding_data_multivariate_system_framework analytic_set_structure nonvanishing_scalar_existence homogeneous_polynomial_division inductive_span_step uniform_span_bound compatible_family_truncated_gauge_approximation linear_independent_span_extension galois_conjugate_height_transfer existence_of_galois_span_family linear_independence_span_bound)
open MvPolynomial Matrix W W.weighted_homogeneous_constructions smoothness_elimination_density.A matrix_determinant_diophantine_approximation.algebraic_dependence_evaluation
variable {A κ ι : Type} {β β' : ℝ} {d d' : ℕ}
theorem sum_bounded_by_exp (s : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ s, bounded_integral_element_conjecture_hypothesis_coercions β (f i)) (c : s.card ≤ Real.exp β') : bounded_integral_element_conjecture_hypothesis_coercions (β' + β) (∑ i ∈ s, f i) := by
  simpa using conjecture_hypothesis_coercions.P.linear_combination_of_evaluations s 1 f h (by simpa using c)
theorem difference_bound_homogeneous_bound_inequalities {x y : ℂ} (a : bounded_integral_element_conjecture_hypothesis_coercions β x) (b : bounded_integral_element_conjecture_hypothesis_coercions β y) : bounded_integral_element_conjecture_hypothesis_coercions (2 + β) (x - y) := by
  have := sum_bounded_by_exp (β := β) (β' := 2) Finset.univ (f := fun c : Bool => cond c x ((-1) ^ 1 * y))
    (fun i _ => by cases i; exacts [conjecture_hypothesis_coercions.P.prop_to_sign b 1, a]) (by simpa using ex 2)
  simpa [sub_eq_add_neg] using this
theorem sum_elim_bound_homogeneous_bound_inequalities {σ τ : Type} [Fintype ι] [Nonempty ι] {t : σ → ℂ} (t0 : t ≠ 0) {u : ι → τ → ℂ} (h : ∀ q, nonvanishing_up_to_scalar β (Sum.elim t (u q))) :
    nonvanishing_up_to_scalar (Fintype.card ι + Fintype.card ι * β) (Sum.elim t (∑ q, u q)) := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 t0
  replace hi : t i ≠ 0 := hi
  choose s s0 s1 using fun q => (h q).2
  have k : ∀ q x, bounded_integral_element_conjecture_hypothesis_coercions β (s q * x) → bounded_integral_element_conjecture_hypothesis_coercions (Fintype.card ι * β) ((∏ q, s q * t i) / t i * x) := fun q x hx => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), mul_right_comm, mul_div_cancel_right₀ _ hi, mul_right_comm]
    refine conjecture_hypothesis_coercions.P.mono (conjecture_hypothesis_coercions.P.mul hx (conjecture_hypothesis_coercions.P.height_prod_le _ _ (fun _ => β) fun q _ => s1 q (.inl i))) (le_of_eq ?_)
    rw [Finset.add_sum_erase _ (fun _ => β) (Finset.mem_univ q)]
    simp
  refine ⟨fun e => hi (congrFun e (.inl i)), _, div_ne_zero ((Finset.prod_ne_zero_iff (s := .univ)).2 fun q _ => mul_ne_zero (s0 q) hi) hi, ?_⟩
  rintro (j | j)
  · exact conjecture_hypothesis_coercions.P.mono (k (Classical.arbitrary ι) _ (s1 _ (.inl j))) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [Sum.elim_inr, Finset.sum_apply, Finset.mul_sum]
    exact sum_bounded_by_exp _ (fun q _ => k q _ (s1 q (.inr j))) (ex _)
theorem power_scaling_bound {σ τ : Type} {t t' : σ → ℂ} (t0 : t ≠ 0) (t1 : t' ≠ 0) {u : τ → ℂ} {J : ℂ} (eisenstein_lambert_series : J ≠ 0) (k : ℕ)
    (h : nonvanishing_up_to_scalar β (Sum.elim (fun i => t' i ^ k) u)) (h' : nonvanishing_up_to_scalar β' (Sum.elim t' (J • t))) :
    nonvanishing_up_to_scalar (β + k * β') (Sum.elim (fun i => t i ^ k) fun j => u j / J ^ k) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 t0
  obtain ⟨i', hi'⟩ := Function.ne_iff.1 t1
  obtain ⟨-, s, s0, s1⟩ := h
  obtain ⟨-, r, height_zero_real, r1⟩ := h'
  refine ⟨fun e => pow_ne_zero k hi (congrFun e (.inl i)), s * (t' i' * r * J) ^ k,
    mul_ne_zero s0 (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hi' height_zero_real) eisenstein_lambert_series)), ?_⟩
  rintro (j | j)
  · convert conjecture_hypothesis_coercions.P.mul (s1 (.inl i')) (conjecture_hypothesis_coercions.P.pow (r1 (.inr j)) k) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    ring
  · convert conjecture_hypothesis_coercions.P.mul (s1 (.inr j)) (conjecture_hypothesis_coercions.P.pow (r1 (.inl i')) k) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, mul_pow]
    field_simp

def vector_weight_support (β : ℝ) (d : ℕ) (P : MvPolynomial κ ℂ) : Prop := P.IsHomogeneous d ∧ ∀ (b : ℝ) x, (∀ i, bounded_integral_element_conjecture_hypothesis_coercions b (x i)) → bounded_integral_element_conjecture_hypothesis_coercions (β + d * b) (eval x P)
variable {P P' : MvPolynomial κ ℂ}
theorem vector_weight_support.mono (h : vector_weight_support β d P) (l : β ≤ β') : vector_weight_support β' d P := by
  exact ⟨h.1, fun b x hx => conjecture_hypothesis_coercions.P.mono (h.2 b x hx) (by linarith)⟩
theorem vector_weight_support.pow (h : vector_weight_support β d P) (n : ℕ) : vector_weight_support (n * β) (n * d) (P ^ n) := by
  refine ⟨mul_comm d n ▸ h.1.pow n, fun b x hx => ?_⟩
  rw [map_pow]
  exact conjecture_hypothesis_coercions.P.mono (conjecture_hypothesis_coercions.P.pow (h.2 b x hx) n) (le_of_eq (by push_cast; ring))
theorem bound_linear_combination [Fintype ι] {u : ι → MvPolynomial κ ℂ} (h : ∀ i, vector_weight_support 0 d (u i)) {c : ι → ℂ} (hc : ∀ i, bounded_integral_element_conjecture_hypothesis_coercions β (c i))
    (l : Fintype.card ι ≤ Real.exp β') : vector_weight_support (β' + β) d (∑ i, c i • u i) := by
  refine ⟨(homogeneousSubmodule κ ℂ d).sum_mem fun i _ => Submodule.smul_mem _ _ (h i).1, fun b x hx => ?_⟩
  simp only [map_sum, smul_eval]
  exact conjecture_hypothesis_coercions.P.mono (sum_bounded_by_exp _ (fun i _ => conjecture_hypothesis_coercions.P.mul (hc i) ((h i).2 b x hx)) l) (le_of_eq (by ring))
variable [Fintype κ]
theorem monomial_homogeneous_bound [DecidableEq κ] (μ : decision_tree_structure κ d) : vector_weight_support 0 d (monomial_to_poly μ) := by
  refine ⟨monomial_poly_is_homogeneous μ, fun b x hx => ?_⟩
  rw [monomial_to_poly, eval_monomial, one_mul, Finsupp.prod_pow]
  refine conjecture_hypothesis_coercions.P.mono (conjecture_hypothesis_coercions.P.height_prod_le _ _ (fun o => μ.1 o * b) fun o _ => conjecture_hypothesis_coercions.P.pow (hx o) _) ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, monomial_sum_finsupp_to_prod, zero_add]
theorem coeff_bound_implies_poly_bound_homogeneous_bound_inequalities (h : P.IsHomogeneous d) (c : ∀ μ, bounded_integral_element_conjecture_hypothesis_coercions β (P.coeff μ)) : vector_weight_support (Fintype.card κ * d + β) d P := by
  classical
  obtain ⟨v, rfl⟩ := homogeneous_poly_is_linear_combination h
  refine bound_linear_combination monomial_homogeneous_bound (fun μ => ?_) ?_
  · convert c μ.1
    rw [G, coeff_sum, Finset.sum_eq_single μ (fun ν _ hν => ?_) (by simp)]
    · simp [monomial_to_poly]
    · rw [monomial_to_poly, coeff_smul, coeff_monomial, ite_eq_right fun e => hν (Subtype.ext e), smul_zero]
  · rw [Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast card_degree_d_monomials_le κ d) (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp d) _)

theorem schwarz_lemma_for_polynomials {Y : Set A} {z : A → κ → ℂ} {e Δ Q m ρ : ℕ} {B : ℝ} (h : theta_function_properties_trace_identities_and_valuation_bounds Y 1 z e Δ Q B) (e_base_sequence : 0 ≤ B) (index_three : 0 ≤ β) (hQ : d' + d ≤ Q)
    {E : Fin m → MvPolynomial κ ℂ} (hE : ∀ j, vector_weight_support β d (E j)) (hρ : (m + 1) * (Δ * (d' + 1) ^ e) ≤ ρ) :
    ∃ N ≤ ρ, ∃ R : Fin N → Fin m → MvPolynomial κ ℂ, (∀ t j, vector_weight_support (ρ + ρ * (2 + (β + Q * B) + ρ)) d' (R t j)) ∧
      (∀ t i j, ∀ y ∈ Y, eval (z y) (R t i * E j - R t j * E i) = 0) ∧ ∀ R' : Fin m → MvPolynomial κ ℂ,
        (∀ j, (R' j).IsHomogeneous d') → (∀ i j, ∀ y ∈ Y, eval (z y) (R' i * E j - R' j * E i) = 0) →
          ∃ c : Fin N → ℂ, ∀ j, ∀ y ∈ Y, eval (z y) (R' j) = ∑ t, c t * eval (z y) (R t j) := by
  classical
  obtain ⟨S, sY, s1, s2⟩ := h.special_mu_set
  choose! l p_adic_prime_nonzero l1 using s1
  obtain ⟨r, r1, I, ⟨J, delta_x_expansion_sum⟩, delta_eq_difference⟩ := bounded_independent_columns_decomposition (fun (y : Y) (μ : decision_tree_structure κ d') => eval (z y) (monomial_to_poly μ)) (Δ * (d' + 1) ^ e) fun r J left_kernel_of_one_minus_eps =>
    h.deg d' r (fun i => monomial_to_poly (J i)) (fun i => monomial_poly_is_homogeneous _) left_kernel_of_one_minus_eps
  choose w hw using delta_eq_difference J delta_x_expansion_sum
  let R : (Fin m × Fin r → ℂ) → Fin m → MvPolynomial κ ℂ := fun x j => ∑ a, x (j, a) • monomial_to_poly (J a)
  have basis_matrices : ∀ x j, (R x j).IsHomogeneous d' := fun x j =>
    (homogeneousSubmodule κ ℂ d').sum_mem fun i _ => Submodule.smul_mem _ _ (monomial_poly_is_homogeneous _)
  have re : ∀ x j p, eval p (R x j) = ∑ a, x (j, a) * eval p (monomial_to_poly (J a)) := fun x j p => by simp only [R, map_sum, smul_eval]
  have r2 : ∀ x i j, (R x i * E j - R x j * E i).IsHomogeneous (d' + d) := fun x i j =>
    ((basis_matrices x i).mul (hE j).1).sub ((basis_matrices x j).mul (hE i).1)
  let a : S × Fin m × Fin m → Fin m × Fin r → ℂ := fun p q =>
    (if q.1 = p.2.1 then eval (l p.1 • z p.1) (monomial_to_poly (J q.2)) * eval (l p.1 • z p.1) (E p.2.2) else 0) -
      if q.1 = p.2.2 then eval (l p.1 • z p.1) (monomial_to_poly (J q.2)) * eval (l p.1 • z p.1) (E p.2.1) else 0
  have a1 : ∀ p x, a p ⬝ᵥ x = l p.1 ^ (d' + d) * eval (z p.1) (R x p.2.1 * E p.2.2 - R x p.2.2 * E p.2.1) := fun p x => by
    rw [← homogeneous_eval_scalar_mul (r2 x _ _), map_sub, map_mul, map_mul, re, re]
    simp only [a, dotProduct, Fintype.sum_prod_type_right, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have a2 : ∀ (y : S) μ j (c : Prop) [Decidable c], bounded_integral_element_conjecture_hypothesis_coercions (β + Q * B)
      (if c then eval (l y • z y) (monomial_to_poly (d := d') μ) * eval (l y • z y) (E j) else 0) := fun y μ j c _ => by
    have k : ∀ i, bounded_integral_element_conjecture_hypothesis_coercions B ((l y • z y) i) := fun i => by simpa using l1 y y.2 i
    split_ifs
    · refine conjecture_hypothesis_coercions.P.mono (conjecture_hypothesis_coercions.P.mul ((monomial_homogeneous_bound μ).2 B _ k) ((hE j).2 B _ k)) ?_
      have : ((d' + d : ℕ) : ℝ) * B ≤ Q * B := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) e_base_sequence
      push_cast at this
      linarith
    · exact conjecture_hypothesis_coercions.P.integrable_zero_2
  have c1 : Fintype.card (Fin m × Fin r) ≤ ρ := by
    simpa using (Nat.mul_le_mul m.le_succ r1).trans hρ
  have fr : ∀ V : Submodule ℂ (Fin m × Fin r → ℂ), Module.finrank ℂ V ≤ ρ := fun V =>
    (Submodule.finrank_le _).trans ((Module.finrank_fintype_fun_eq_card ℂ).le.trans c1)
  have sp := conjecture_hypothesis_coercions.P.null_space_span_bound_bounded_integral_element _ _ a _ ρ (by positivity) (fun p q => difference_bound_homogeneous_bound_inequalities (a2 _ _ _ _) (a2 _ _ _ _)) (fr _)
  obtain ⟨v, v1, v2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ
    {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, bounded_integral_element_conjecture_hypothesis_coercions (ρ * (2 + (β + Q * B) + ρ)) (v j)}
  refine ⟨_, fr _, fun t => R (v t), fun t j => bound_linear_combination (fun _ => monomial_homogeneous_bound _) (fun _ => (v1 t).2 _) (le_trans ?_ (ex _)),
    fun t i j => s2 _ hQ _ (r2 _ i j) fun y hy => ?_, fun R' h1 h2 => ?_⟩
  · rw [Fintype.card_fin]
    exact Nat.cast_le.2 (r1.trans ((Nat.le_mul_of_pos_left _ m.succ_pos).trans hρ))
  · exact (mul_eq_zero.1 ((a1 (⟨y, hy⟩, i, j) _).symm.trans ((v1 t).1 _))).resolve_left (pow_ne_zero _ (p_adic_prime_nonzero y hy))
  · choose u hu using fun j => homogeneous_poly_is_linear_combination (h1 j)
    let x : Fin m × Fin r → ℂ := fun q => ∑ μ, u q.1 μ * w μ q.2
    have x1 : ∀ j, ∀ y ∈ Y, eval (z y) (R' j) = eval (z y) (R x j) := fun j y hy => by
      rw [← hu, eval_applied_to_homogeneous_combination, re]
      simp only [x, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      beta_reduce
      rw [hw μ ⟨y, hy⟩, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (v2.ge (sp x fun p => by
      have := h2 p.2.1 p.2.2 _ (sY p.1.2)
      rw [a1]
      simp only [map_sub, map_mul, x1 _ _ (sY p.1.2)] at this ⊢
      rw [this, mul_zero]))
    refine ⟨c, fun j y hy => ?_⟩
    rw [x1 j y hy, ← hc]
    simp only [re, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.strong_group_action_data.H
