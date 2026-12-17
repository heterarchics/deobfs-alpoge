import Proofs.vanishing_order_bump_functions

namespace bounded_height_framework.height_bound_conjectures_2.Core

section
variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma holomorphic_add {U : structure_with_polynomial_data X n} {f g : X → ℂ} (hf : U.monodromy_around_circle f) (hg : U.monodromy_around_circle g) :
    U.monodromy_around_circle fun z => f z + g z :=
  fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

private lemma analytic_on_mul {U : structure_with_polynomial_data X n} {f g : X → ℂ} (hf : U.monodromy_around_circle f) (hg : U.monodromy_around_circle g) :
    U.monodromy_around_circle fun z => f z * g z :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma zero_meromorphic_at (U : structure_with_polynomial_data X n) : U.monodromy_around_circle fun _ => (0 : ℂ) :=
  fun _ _ _ => differentiableOn_const 0

private def vanishing_ideal_analytic_approximation_and_vanishing (U : structure_with_polynomial_data X n) {r : ℕ} (g : Fin r → X → ℂ)
    (hP : ∀ c : MvPolynomial (Fin n) ℂ, U.monodromy_around_circle fun z => MvPolynomial.eval (U.p z) c) :
    Ideal (MvPolynomial (Fin n) ℂ) where
  carrier := {Q | ∃ a : Fin r → X → ℂ, (∀ i, U.monodromy_around_circle (a i)) ∧
    ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) Q = ∑ i, a i z * g i z}
  add_mem' := by
    rintro Q₁ Q₂ ⟨a, ha, hQa⟩ ⟨b, hb, hQb⟩
    refine ⟨fun i z => a i z + b i z, fun i => holomorphic_add (ha i) (hb i), fun z hz => ?_⟩
    simp only [map_add, hQa z hz, hQb z hz, add_mul, Finset.sum_add_distrib]
  zero_mem' := ⟨fun _ _ => 0, fun _ => zero_meromorphic_at U, fun z _ => by simp⟩
  smul_mem' := by
    rintro c Q ⟨a, ha, hQa⟩
    refine ⟨fun i z => MvPolynomial.eval (U.p z) c * a i z, fun i => analytic_on_mul (hP c) (ha i), fun z hz => ?_⟩
    simp only [smul_eq_mul, map_mul, hQa z hz, Finset.mul_sum, mul_assoc]

private lemma regular_constant_function (hM : covering_algebraic_closure_properties) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) (c : ℂ) :
    U.polynomial_growth_holomorphic fun _ => c :=
  (hM n X U hU).2.2.1 _ _ ((hM n X U hU).1 (MvPolynomial.C c)) fun x _ => by simp

private lemma regular_add (hM : covering_algebraic_closure_properties) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {f g : X → ℂ}
    (hf : U.polynomial_growth_holomorphic f) (hg : U.polynomial_growth_holomorphic g) : U.polynomial_growth_holomorphic fun z => f z + g z :=
  ((hM n X U hU).2.1 f g hf hg).1

private lemma bounded_product_v2 (hM : covering_algebraic_closure_properties) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {f g : X → ℂ}
    (hf : U.polynomial_growth_holomorphic f) (hg : U.polynomial_growth_holomorphic g) : U.polynomial_growth_holomorphic fun z => f z * g z :=
  ((hM n X U hU).2.1 f g hf hg).2

private lemma power_of_bounded_function_is_bounded (hM : covering_algebraic_closure_properties) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {f : X → ℂ}
    (hf : U.polynomial_growth_holomorphic f) (k : ℕ) : U.polynomial_growth_holomorphic fun z => f z ^ k := by
  induction k with
  | zero => simpa using regular_constant_function hM hU 1
  | succ k ih => simpa only [pow_succ] using bounded_product_v2 hM hU ih hf

private lemma bounded_polynomial_eval (hM : covering_algebraic_closure_properties) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {s : X → ℂ}
    (hs : U.polynomial_growth_holomorphic s) (R : Polynomial (MvPolynomial (Fin n) ℂ)) :
    U.polynomial_growth_holomorphic fun z => R.eval₂ (MvPolynomial.eval (U.p z)) (s z) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval₂_add] using regular_add hM hU hp hq
  | monomial k a =>
    simpa only [Polynomial.eval₂_monomial] using
      bounded_product_v2 hM hU ((hM n X U hU).1 a) (power_of_bounded_function_is_bounded hM hU hs k)

private lemma regular_finset_sum (hM : covering_algebraic_closure_properties) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {r : ℕ}
    (f : Fin r → X → ℂ) (hf : ∀ i, U.polynomial_growth_holomorphic (f i)) : U.polynomial_growth_holomorphic fun z => ∑ i, f i z := by
  have h := Finset.sum_induction (fun i => f i) U.polynomial_growth_holomorphic (fun a b ha hb => regular_add hM hU ha hb)
    ((hM n X U hU).2.2.1 _ _ (regular_constant_function hM hU 0) fun x _ => rfl) (s := Finset.univ) fun i _ => hf i
  exact (hM n X U hU).2.2.1 _ _ h fun x _ => by simp

end

private lemma exists_nonvanishing_linear_combination_nevanlinna_degree_and_log_bounds {X : Type} {r : ℕ} (g : Fin r → X → ℂ) (F : Set X) (hF : F.Finite)
    (h : ∀ x ∈ F, ∃ i, g i x ≠ 0) : ∃ c : Fin r → ℂ, ∀ x ∈ F, ∑ i, c i * g i x ≠ 0 := by
  let q : X → Polynomial ℂ := fun x => ∑ i : Fin r, Polynomial.C (g i x) * Polynomial.X ^ (i : ℕ)
  have hq : ∀ x ∈ F, q x ≠ 0 := by
    intro x hx h0
    obtain ⟨i, hi⟩ := h x hx
    have := congrArg (fun p => Polynomial.coeff p i) h0
    simp [q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj] at this
    exact hi this
  obtain ⟨t, ht⟩ := (hF.biUnion fun x hx => Polynomial.finite_setOfPred_isRoot (hq x hx)).exists_notMem
  refine ⟨fun i => t ^ (i : ℕ), fun x hx h0 => ht (Set.mem_biUnion hx ?_)⟩
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← h0]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem core_hypothesis_to_intermediate_2 : core_hypothesis_to_intermediate := by
  intro hL n r X _ U g hU hg
  have hM : covering_algebraic_closure_properties := hL.weakly_differentiable_of_norm_bounded
  have hP : ∀ c : MvPolynomial (Fin n) ℂ, U.monodromy_around_circle fun z => MvPolynomial.eval (U.p z) c :=
    fun c => ((hM n X U hU).1 c).1
  refine ⟨vanishing_ideal_analytic_approximation_and_vanishing U g hP, ?_, fun Q hQ => hQ⟩
  ext ξ
  constructor
  · rintro ⟨z, ⟨hz, h_cond⟩, rfl⟩
    refine ⟨hU.2.1 z hz, ?_⟩
    rintro Q ⟨a, -, hQa⟩
    rw [hQa z hz]
    simp [h_cond]
  · rintro ⟨hΔ, hI⟩
    by_contra kernel_nonzero
    have last_component_3 : ∀ x ∈ U.fiber_of_p ξ, ∃ i, g i x ≠ 0 := by
      intro x hx
      by_contra h
      push Not at h
      exact kernel_nonzero ⟨x, ⟨hx.1, h⟩, hx.2⟩
    obtain ⟨c, hc⟩ := exists_nonvanishing_linear_combination_nevanlinna_degree_and_log_bounds g (U.fiber_of_p ξ) (hU.2.2.2 ξ) last_component_3
    set h : X → ℂ := fun x => ∑ i, c i * g i x with h_def
    have hh : U.polynomial_growth_holomorphic h :=
      regular_finset_sum hM hU _ fun i => bounded_product_v2 hM hU (regular_constant_function hM hU (c i)) (hg i)
    obtain ⟨a, P, hPa⟩ := (hM n X U hU).2.2.2.1 h hh
    set s : X → ℂ := fun z => MvPolynomial.eval (U.p z) U.Δ ^ a * h z with s_eq_t_pow
    have hs : U.polynomial_growth_holomorphic s := bounded_product_v2 hM hU (power_of_bounded_function_is_bounded hM hU ((hM n X U hU).1 U.Δ) a) hh
    set D : X → ℂ := fun z => P.divX.eval₂ (MvPolynomial.eval (U.p z)) (s z) with h_def_d
    have hD : U.polynomial_growth_holomorphic D := bounded_polynomial_eval hM hU hs P.divX
    have hmem : P.coeff 0 ∈ vanishing_ideal_analytic_approximation_and_vanishing U g hP := by
      refine ⟨fun i z => -(c i * (MvPolynomial.eval (U.p z) U.Δ ^ a * D z)), fun i => ?_, fun z hz => ?_⟩
      · have := bounded_product_v2 hM hU (regular_constant_function hM hU (-c i))
          (bounded_product_v2 hM hU (power_of_bounded_function_is_bounded hM hU ((hM n X U hU).1 U.Δ) a) hD)
        exact fun O σ hσ => (this.1 O σ hσ).congr fun ξ _ => by simp
      · have house_zero_eq_zero_house_function_and_theta_polynomials : P.eval₂ (MvPolynomial.eval (U.p z)) (s z) = 0 := by
          rw [hPa (U.p z) (hU.2.1 z hz), finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 (U.p z))]
          exact Finset.prod_eq_zero (i := z) ((Set.Finite.mem_toFinset _).2 ⟨hz, rfl⟩) (by simp [s])
        have hsplit := congrArg (fun R => R.eval₂ (MvPolynomial.eval (U.p z)) (s z)) (Polynomial.X_mul_divX_add P)
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] at hsplit
        rw [house_zero_eq_zero_house_function_and_theta_polynomials] at hsplit
        have hcoeff : MvPolynomial.eval (U.p z) (P.coeff 0) = -(s z * D z) := by
          rw [h_def_d]; linear_combination hsplit
        rw [hcoeff, s_eq_t_pow, h_def]
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    refine absurd (hI _ hmem) ?_
    rw [← Polynomial.eval₂_at_zero, hPa ξ hΔ, finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 ξ)]
    refine Finset.prod_ne_zero_iff.2 fun x hx => ?_
    rw [Set.Finite.mem_toFinset] at hx
    simpa [hΔ] using hc x hx

end bounded_height_framework.height_bound_conjectures_2.Core
