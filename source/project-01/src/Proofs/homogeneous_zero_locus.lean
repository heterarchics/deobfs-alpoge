import Mathlib
import Proofs.diophantine_lie_approximation
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false

open Matrix Complex MvPolynomial

namespace matrix_quadratic_form_bounds.group_action_height_bounds

private theorem eval_homogeneous_scalar_mul_gaussian_theta_transformations {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : σ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : d.degree = k := by
    by_contra h
    exact (mem_support_iff.1 hd) (hP.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, total_coeff_degree]
  ring

private theorem homogeneous_component_vanishes_on_cone {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ}
    {x : σ → ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = 0) (k : ℕ) :
    eval x (homogeneousComponent k P) = 0 := by
  classical
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent j P)) * Polynomial.X ^ j
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun s hs => ?_
    have hs0 := h s (Set.mem_compl_singleton_iff.1 hs)
    rw [← sum_homogeneousComponent P, map_sum] at hs0
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Q, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← hs0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_homogeneous_scalar_mul_gaussian_theta_transformations (homogeneousComponent_isHomogeneous j P), mul_comm]
  by_cases hk : k ∈ Finset.range (P.totalDegree + 1)
  · have hc := congrArg (fun p : Polynomial ℂ => p.coeff k) hQ
    simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hk] using hc
  · rw [homogeneousComponent_eq_zero k P (by simpa [Nat.lt_succ_iff] using hk), map_zero]

end matrix_quadratic_form_bounds.group_action_height_bounds

theorem matrix_quadratic_form_bounds.group_action_height_bounds.zero_locus_analyticity_implication_chain : matrix_quadratic_form_bounds.inverse_sq_list → matrix_quadratic_form_bounds.axiom_dimension_formula → matrix_quadratic_form_bounds.index_type_option → matrix_quadratic_form_bounds.master_hypothesis → matrix_quadratic_form_bounds.zero_locus_analyticity := by
  intro _ lie_decomp _ h_intro_117 g M 𝒯 h_intro_var_4 b u hu
  have h_exists_base : ∃ c', Base g M c' 𝒯 := by
    obtain ⟨-, -, -, c', -, -, -, -, -, -, hB⟩ := h_intro_var_4
    exact ⟨c', hB⟩
  obtain ⟨c', hB⟩ := h_exists_base
  refine ⟨{f | f ∈ unrestricted_homogeneous_eval_set M ∧ ∀ τ ∈ symm_implies g, u τ = 0 → f τ = 0}, fun f hf => hf.1, ?_⟩
  ext τ
  constructor
  · rintro ⟨hτ, hu0⟩
    exact ⟨hτ, fun f hf => hf.2 τ hτ hu0⟩
  rintro ⟨hτ, hf⟩
  refine ⟨hτ, ?_⟩
  obtain ⟨-, -, 𝔰, h_sieve_bound_4, hdom, -⟩ := (lie_decomp g τ).2.2.2 hτ
  obtain ⟨h_ws_obtained, hws, -⟩ := (lie_decomp g τ).2.1 𝔰 h_sieve_bound_4
  have h_coset_eq : shifted_set 𝔰 τ = symm_implies g := hws.symm.trans hdom
  have key := h_intro_117 g M 𝒯 h_intro_var_4 𝔰 τ h_ws_obtained Unit (fun _ => b) (fun _ => u) (fun _ => hu)
  simp only [h_coset_eq] at key
  set A := span_set (Sum.elim (fun _ => 1) fun _ : Unit => b)
    (Sum.elim (fun i τ => rational_theta_series M τ i) fun _ : Unit => u) (symm_implies g)
  let cut : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ Unit) ℂ → MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ :=
    fun R => aeval (Sum.elim X fun _ => 0) R
  have h_k_g_snd : ∀ R (y : extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ), eval y (cut R) = aeval (Sum.elim y fun _ => 0) R := by
    intro R y
    induction R using MvPolynomial.induction_on with
    | C a => simp [cut]
    | add p q hp hq => simp_all [cut]
    | mul_X p i hp => cases i <;> simp_all [cut]
  have house_zero_eq_zero_house_function_and_theta_polynomials : Sum.elim (rational_theta_series M τ) (fun _ => (0 : ℂ)) ∈ zeroLocus ℂ (vanishingIdeal ℂ A) := by
    rw [mem_zeroLocus_iff]
    intro R hR
    rw [← h_k_g_snd, ← sum_homogeneousComponent (cut R), map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    refine hf (fun τ' => eval (rational_theta_series M τ') (homogeneousComponent k (cut R)))
      ⟨⟨k, _, homogeneousComponent_isHomogeneous k _, fun _ => trivial, rfl⟩, ?_⟩
    intro τ' hτ' hu'
    refine homogeneous_component_vanishes_on_cone (fun s hs => ?_) k
    rw [h_k_g_snd]
    refine (mem_vanishingIdeal_iff.1 hR) _ ⟨s, hs, τ', hτ', fun i => ?_⟩
    cases i <;> simp [hu']
  obtain ⟨T, hT, valuation_subring_integral⟩ := hB.chi_extended τ hτ
  obtain ⟨s, hs, τ', hτ', hx⟩ := key _ house_zero_eq_zero_house_function_and_theta_polynomials ⟨T, hT, by simpa using valuation_subring_integral⟩
  have hθ : rational_theta_series M τ = s • rational_theta_series M τ' := by
    funext i
    simpa using hx (.inl i)
  have hu' : u τ' = 0 := by
    have h0 := hx (.inr ())
    simp only [Sum.elim_inr] at h0
    exact (mul_eq_zero.1 h0.symm).resolve_left (pow_ne_zero _ hs)
  rw [hu.inv τ' hτ' τ hτ s hθ, hu', mul_zero]
