module
public import Proofs.witt_vector_polynomials_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.witt_vector_teichmuller_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.all_naturals_are_units bounded_height_framework.V.number_field_p_adic_transfer

namespace witt_coeff_zero_evaluation_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

omit [Fact p.Prime] in
theorem witt_eval_coeff_zero (hn : 0 < n) (x : valuation_ring_structure p ι K) (l : ι) :
    ev K (fun _ : ι => n) x ((teichm_ller_lift p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [teichm_ller_lift, WittVector.coeff_mk]
  simp only [hn, ↓reduceDIte]
  exact aeval_X _ _

omit [Fact p.Prime] in
theorem ev_coeff_zero_pow (hn : 0 < n) (x : valuation_ring_structure p ι K) (f : MvPolynomial ι K) :
    ev K (fun _ : ι => n) x (map_stab p (fun _ : ι => n) K f) = aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) f := by
  have hc : (ev K (fun _ : ι => n) x).comp (map_stab p (fun _ : ι => n) K) =
      aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, map_stab, aeval_X, map_pow, aeval_X, witt_eval_coeff_zero hn]
  exact DFunLike.congr_fun hc f

theorem witt_vector_eval2_coeff_zero_witt_coeff_zero_evaluation (hn : 0 < n) (x : valuation_ring_structure p ι K) {α : Type} (g : α → ι) (P : MvPolynomial α (WittVector p K)) :
    ev K (fun _ : ι => n) x ((eval₂ (WittVector.map C) (fun l => teichm_ller_lift p (fun _ : ι => n) K (g l)) P).coeff 0) =
      (eval (fun l => x (g l)) P).coeff 0 := by
  have hl := eval₂_comp_left ((ev K (fun _ : ι => n) x : computable_with_exp_bound K (fun _ : ι => n) →+* K).comp WittVector.constantCoeff)
    (WittVector.map C) (fun l => teichm_ller_lift p (fun _ : ι => n) K (g l)) P
  have hr := eval₂_comp_left (WittVector.constantCoeff (p := p) (R := K)) (RingHom.id _) (fun l => x (g l)) P
  simp only [RingHom.comp_apply, WittVector.constantCoeff_apply] at hl hr
  refine hl.trans (Eq.trans ?_ hr.symm)
  congr 1
  · ext a
    simp [WittVector.map_coeff, ev]
  · funext l
    exact witt_eval_coeff_zero hn x (g l)

theorem homogeneous_coeff_surjective_nonzero {σ μ : Type} {mon : μ → σ →₀ ℕ} {κ : ℕ}
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f ≠ 0)
    (hh : f.IsHomogeneous κ) : (fun j => f.coeff (mon j)) ≠ 0 := by
  obtain ⟨s, hs⟩ := ne_zero_iff.1 hf
  have hd : Finsupp.degree s = κ := by
    by_contra kernel_nonzero
    exact hs (hh.coeff_eq_zero kernel_nonzero)
  obtain ⟨j, rfl⟩ := hsurj s hd
  exact fun hc => hs (congrFun hc j)

theorem nonsingular_matrix_nonvanishing [CharP K p] {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (Y : Matrix μ μ K)
    (hY : Y.det ≠ 0) {c : μ → K} (hc : c ≠ 0) : ∃ b, ∑ j, c j * Y b j ^ p ^ m ≠ 0 := by
  have : ExpChar K p := ExpChar.prime (Fact.out)
  set frobenius_map_matrix := (iterateFrobenius K p m).mapMatrix Y
  have det_bound_divisibility : frobenius_map_matrix.det ≠ 0 := by
    rw [← RingHom.map_det, iterateFrobenius_def]
    exact pow_ne_zero _ hY
  by_contra cubic_diophantine_bound_for_helper_fn
  push Not at cubic_diophantine_bound_for_helper_fn
  refine det_bound_divisibility (Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hc, funext fun b => ?_⟩)
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← cubic_diophantine_bound_for_helper_fn b]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  simp [frobenius_map_matrix, iterateFrobenius_def]

end witt_coeff_zero_evaluation_2

open witt_coeff_zero_evaluation_2 in
theorem witt_vector_nonvanishing_evaluation : witt_coeff_zero_evaluation_2 := by
  intro p _ K α β σ μ _ _ _ _ n d κ a' E den mon h G x hn h_nat_degree_bound_2 hsurj hh hx
  have scaled_eval_bound : ∀ f, ev K _ x (map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => n) K f) =
      aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) f := ev_coeff_zero_pow hn x
  have hx' : ∀ i, (x (.inr (.inl 1), i)).coeff 0 ≠ 0 ∧ (eval (fun l => x (.inl (.inl l), i)) (den i)).coeff 0 ≠ 0 ∧
      (x (.inr (.inl 3), i)).coeff 0 ≠ 0 ∧
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ≠ 0 := by
    intro i
    have hi := hx i
    rw [← WittVector.constantCoeff_apply, map_mul, map_mul, map_mul, RingHom.map_det] at hi
    simp only [mul_ne_zero_iff, WittVector.constantCoeff_apply] at hi
    refine ⟨hi.1.1.1, hi.1.1.2, hi.1.2, ?_⟩
    convert hi.2 using 2
    ext b j
    rfl
  have height_bound_bilinear : ∀ i, ∃ b, ∑ j, (h i).coeff (mon j) * (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ (n - 1) ≠ 0 :=
    fun i => nonsingular_matrix_nonvanishing (n - 1) _ (hx' i).2.2.2 (homogeneous_coeff_surjective_nonzero hsurj (hh i).1 (hh i).2)
  choose b hb using height_bound_bilinear
  refine ⟨b, ?_⟩
  simp only [main_test_polynomial, denominator_product_power, witt_vector_coefficient_power, denominator_coefficient_power, monomial_expansion_element, map_mul, map_prod, map_pow, map_sum, map_smul,
    scaled_eval_bound, aeval_X, smul_eq_mul, witt_vector_eval2_coeff_zero_witt_coeff_zero_evaluation hn x]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (mul_ne_zero ?_ ?_))
    (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (pow_ne_zero _ (hb i))
      (Finset.prod_ne_zero_iff.2 fun i' _ => pow_ne_zero _ (pow_ne_zero _ (hx' i').2.2.1)))
  · exact pow_ne_zero _ (hx' i).1
  · exact pow_ne_zero _ (hx' i).2.1

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.witt_vector_teichmuller_main
