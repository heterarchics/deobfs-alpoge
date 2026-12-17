module
public import Proofs.valuation_separation_approx

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.parameter_uniqueness_mod_sq
open Dual
open scoped NNReal

variable {Ω : Type} [Field Ω]

private theorem product_difference_valuation_bound_separation_property_valuation_approximation {ι : Type} (v : Valuation Ω ℝ≥0) (ρ : ℝ≥0) (X Y : ι → Ω) (s : Finset ι)
    (h : ∀ k ∈ s, v (X k) ≤ 1 ∧ v (Y k) ≤ 1 ∧ v (X k - Y k) ≤ ρ) : v (∏ k ∈ s, X k - ∏ k ∈ s, Y k) ≤ ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hs : ∀ j ∈ s, v (X j) ≤ 1 ∧ v (Y j) ≤ 1 ∧ v (X j - Y j) ≤ ρ := fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨hX, -, hXY⟩ := h k (Finset.mem_insert_self k s)
    rw [Finset.prod_insert hk, Finset.prod_insert hk]
    have e : X k * ∏ j ∈ s, X j - Y k * ∏ j ∈ s, Y j =
        X k * (∏ j ∈ s, X j - ∏ j ∈ s, Y j) + (X k - Y k) * ∏ j ∈ s, Y j := by ring
    have hY : v (∏ j ∈ s, Y j) ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one' fun j hj => (hs j hj).2.1
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      calc v (X k) * v (∏ j ∈ s, X j - ∏ j ∈ s, Y j) ≤ 1 * ρ := mul_le_mul' hX (ih hs)
        _ = ρ := one_mul ρ
    · rw [map_mul]
      calc v (X k - Y k) * v (∏ j ∈ s, Y j) ≤ ρ * 1 := mul_le_mul' hXY hY
        _ = ρ := mul_one ρ

private theorem mv_polynomial_aeval_valuation_bound {g : ℕ} [Algebra dual_algebraic_closure_Q Ω] (v : Valuation Ω ℝ≥0) (u : Valuation dual_algebraic_closure_Q ℝ≥0)
    (hc : ∀ c, v (algebraMap dual_algebraic_closure_Q Ω c) = u c) (ρ : ℝ≥0) (x y : Fin g → Ω) (hx : ∀ i, v (x i) ≤ 1)
    (hy : ∀ i, v (y i) ≤ 1) (hxy : ∀ i, v (x i - y i) ≤ ρ) (R : MvPolynomial (Fin g) dual_algebraic_closure_Q) :
    v (MvPolynomial.aeval x R - MvPolynomial.aeval y R) ≤ ρ * R.support.sup fun d => u (R.coeff d) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
    ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [← mul_sub, map_mul, hc, mul_comm ρ]
  refine mul_le_mul' (Finset.le_sup (f := fun d => u (R.coeff d)) hd) ?_
  refine product_difference_valuation_bound_separation_property_valuation_approximation v ρ _ _ _ fun i _ => ⟨?_, ?_, ?_⟩
  · rw [map_pow]
    exact pow_le_one' (hx i) _
  · rw [map_pow]
    exact pow_le_one' (hy i) _
  · have := product_difference_valuation_bound_separation_property_valuation_approximation v ρ (fun _ => x i) (fun _ => y i) (Finset.range (d i)) fun _ _ => ⟨hx i, hy i, hxy i⟩
    simpa [Finset.prod_const, Finset.card_range] using this

public theorem public_main_result_separation_property : separation_property_def := by
  intro F Ω _ _ _ _ s η w₀ a a' g t hB hG hη hlt f hf
  classical
  have hw : ∀ x, w₀ (a x) = η x := fun x => by rw [← hη]; rfl
  have hconst : ∀ c : dual_algebraic_closure_Q, η (algebraMap dual_algebraic_closure_Q F c) = s.v c := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    have h := hG (MvPolynomial.monomial 0 c)
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_zero_index, mul_one, MvPolynomial.support_monomial, if_neg hc,
      Finset.sup_singleton, MvPolynomial.coeff_monomial, if_pos rfl] at h
    exact h
  have house_one_le_one_house_function_and_theta_polynomials : ∀ i, η (t i) = 1 := by
    intro i
    have h := hG (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton] at h
    simpa using h
  set ρ : ℝ≥0 := Finset.univ.sup fun i => w₀ (a (t i) - a' (t i))
  have hρ : ρ < 1 := (Finset.sup_lt_iff zero_lt_one).2 fun i _ => hlt i
  have hxy : ∀ i, w₀ (a (t i) - a' (t i)) ≤ ρ := fun i =>
    Finset.le_sup (f := fun i => w₀ (a (t i) - a' (t i))) (Finset.mem_univ i)
  have hx : ∀ i, w₀ (a (t i)) ≤ 1 := fun i => ((hw _).trans (house_one_le_one_house_function_and_theta_polynomials i)).le
  have hy : ∀ i, w₀ (a' (t i)) ≤ 1 := by
    intro i
    have e : a' (t i) = a (t i) - (a (t i) - a' (t i)) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le (hx i) ((hxy i).trans hρ.le))
  let A := Algebra.adjoin dual_algebraic_closure_Q (Set.range t)
  have hA : ∀ c ∈ A, w₀ (a c - a' c) ≤ ρ * η c := by
    intro c hc
    have hc' : c ∈ (MvPolynomial.aeval (R := dual_algebraic_closure_Q) t).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact hc
    obtain ⟨R, rfl⟩ := hc'
    show w₀ (a (MvPolynomial.aeval t R) - a' (MvPolynomial.aeval t R)) ≤ ρ * η (MvPolynomial.aeval t R)
    rw [hG R]
    have idempotent_commutes_with_a : ∀ b : F →ₐ[dual_algebraic_closure_Q] Ω, b (MvPolynomial.aeval t R) = MvPolynomial.aeval (fun i => b (t i)) R := by
      intro b
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rw [idempotent_commutes_with_a a, idempotent_commutes_with_a a']
    refine mv_polynomial_aeval_valuation_bound w₀ s.v (fun c => ?_) ρ _ _ hx hy hxy R
    rw [← a.commutes, hw, hconst]
  have halg : IsAlgebraic A f := by
    haveI := hB.2
    exact IntermediateField.isAlgebraic_adjoin_iff.1 (Algebra.IsIntegral.isIntegral f).isAlgebraic
  obtain ⟨p, hp0, hpf⟩ := halg
  let P : MvPolynomial (Fin 1) F := MvPolynomial.map (algebraMap A F) (Polynomial.toMvPolynomial (0 : Fin 1) p)
  have hP0 : P ≠ 0 := fun h => hp0 (Polynomial.toMvPolynomial_injective (0 : Fin 1)
    (MvPolynomial.map_injective _ Subtype.val_injective (h.trans (map_zero _).symm) |>.trans (map_zero _).symm))
  have hPf : MvPolynomial.aeval ![f] P = 0 := by
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_toMvPolynomial]
    exact hpf
  have shift_span_pair_third : ∀ d, P.coeff d ∈ A := fun d => by
    rw [MvPolynomial.coeff_map]
    exact ((Polynomial.toMvPolynomial (0 : Fin 1) p).coeff d).2
  letI : Algebra F Ω := (a : F →+* Ω).toAlgebra
  have hyv : w₀ (a' f) = 1 := by
    have h := hf (MvPolynomial.X 0)
    rw [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton] at h
    simpa using h
  set M : ℝ≥0 := P.support.sup fun d => η (P.coeff d)
  have hfP : w₀ (MvPolynomial.aeval ![a' f] P) = M := (hf P).trans (Finset.sup_congr rfl fun d _ => hw _)
  have key : MvPolynomial.aeval ![a' f] P - a' (MvPolynomial.aeval ![f] P) =
      ∑ d ∈ P.support, (a (P.coeff d) - a' (P.coeff d)) * ∏ i ∈ d.support, (a' f) ^ d i := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, map_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, map_prod, sub_mul]
    simp only [map_pow, Matrix.cons_val_fin_one, Algebra.algebraMap_self_apply]
    rfl
  rw [hPf, map_zero, sub_zero] at key
  have hle : w₀ (MvPolynomial.aeval ![a' f] P) ≤ ρ * M := by
    rw [key]
    refine Valuation.map_sum_le _ fun d hd => ?_
    rw [map_mul, map_prod]
    simp only [map_pow, hyv, one_pow, Finset.prod_const_one, mul_one]
    exact (hA _ (shift_span_pair_third d)).trans (mul_le_mul' le_rfl (Finset.le_sup (f := fun d => η (P.coeff d)) hd))
  have hM : 0 < M := by
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hP0
    exact lt_of_lt_of_le ((Valuation.pos_iff η).2 hd)
      (Finset.le_sup (f := fun d => η (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd))
  rw [hfP] at hle
  exact absurd hle (not_le.2 (mul_lt_of_lt_one_left hM hρ))

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.parameter_uniqueness_mod_sq
