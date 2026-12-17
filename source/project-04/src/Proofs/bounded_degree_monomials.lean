import Proofs.multiplicity_chart_invariance

noncomputable section

open Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds.bounded_degree_monomials_and_linear_independence
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

def bounded_degree_finsupp_set_bounded_degree_monomials_and_linear_independence (d N : ℕ) : Finset (Fin d →₀ ℕ) :=
  (Finset.range N).biUnion fun t => Finset.univ.finsuppAntidiag t

theorem mem_bounded_degree_iff_bounded_degree_monomials_and_linear_independence {d N : ℕ} (α : Fin d →₀ ℕ) : α ∈ bounded_degree_finsupp_set_bounded_degree_monomials_and_linear_independence d N ↔ ∑ i, α i < N := by
  simp [bounded_degree_finsupp_set_bounded_degree_monomials_and_linear_independence, Finset.mem_finsuppAntidiag]

theorem bounded_degree_card_eq_multichoose (d N : ℕ) :
    (bounded_degree_finsupp_set_bounded_degree_monomials_and_linear_independence d N).card = ∑ t ∈ Finset.range N, d.multichoose t := by
  unfold bounded_degree_finsupp_set_bounded_degree_monomials_and_linear_independence
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin]
  · intro t _ t' _ htt'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro α h h'
    rw [Finset.mem_finsuppAntidiag] at h h'
    exact htt' (h.1.symm.trans h'.1)

theorem power_bound_by_multichoose (d N : ℕ) (hd : 0 < d) :
    N ^ d ≤ d.factorial * (bounded_degree_finsupp_set_bounded_degree_monomials_and_linear_independence d N).card := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rcases N with _ | M
  · simp
  rw [bounded_degree_card_eq_multichoose]
  have hsum : ∑ t ∈ Finset.range (M + 1), (k + 1).multichoose t = (M + k + 1).choose (k + 1) := by
    rw [← Nat.sum_range_add_choose]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.multichoose_eq, show k + 1 + t - 1 = t + k by omega, Nat.choose_symm_add]
  rw [hsum, show M + k + 1 = M + (k + 1) by omega, ← Nat.ascFactorial_eq_factorial_mul_choose]
  exact Nat.pow_succ_le_ascFactorial (M + 1) (k + 1)

def monomial_eval_bounded_degree_monomials_and_linear_independence {d : ℕ} (α : Fin d →₀ ℕ) (z : complex_vector_main_multivariable_approximation d) : ℂ := ∏ i, z i ^ α i

theorem monomial_homogeneity {d : ℕ} (α : Fin d →₀ ℕ) (t : ℂ) (v : complex_vector_main_multivariable_approximation d) :
    monomial_eval_bounded_degree_monomials_and_linear_independence α (t • v) = t ^ (∑ i, α i) * monomial_eval_bounded_degree_monomials_and_linear_independence α v := by
  simp only [monomial_eval_bounded_degree_monomials_and_linear_independence, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem monomial_linear_independence_bounded_degree_monomials_and_linear_independence {d N : ℕ} (c : (Fin d →₀ ℕ) → ℂ)
    (hc : ∀ z : complex_vector_main_multivariable_approximation d, ∑ α ∈ bounded_degree_finsupp_set_bounded_degree_monomials_and_linear_independence d N, c α * monomial_eval_bounded_degree_monomials_and_linear_independence α z = 0) :
    ∀ α ∈ bounded_degree_finsupp_set_bounded_degree_monomials_and_linear_independence d N, c α = 0 := by
  classical
  set P : MvPolynomial (Fin d) ℂ := ∑ α ∈ bounded_degree_finsupp_set_bounded_degree_monomials_and_linear_independence d N, MvPolynomial.monomial α (c α) with hP
  have aeval_height_bound_height_valuation_bounds : ∀ z : complex_vector_main_multivariable_approximation d, MvPolynomial.eval z P = ∑ α ∈ bounded_degree_finsupp_set_bounded_degree_monomials_and_linear_independence d N, c α * monomial_eval_bounded_degree_monomials_and_linear_independence α z := by
    intro z
    rw [hP, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    rfl
  have hP0 : P = 0 := MvPolynomial.funext fun z => by rw [aeval_height_bound_height_valuation_bounds, hc, map_zero]
  intro α hα
  have h1 : P.coeff α = c α := by
    rw [hP, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    simp [hα]
  rw [← h1, hP0]
  simp

theorem vanishing_polynomial_system {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) (q : ι → Polynomial ℂ)
    (hq : ∀ a d, N ≤ d → (q a).coeff d = 0) (h : ι → ℂ → ℂ) (E : ι → ι → ℂ → ℂ)
    (hh : ∀ b, ContinuousAt (h b) 0) (height_bound_with_discriminant_height_and_lattice_definitions : ∀ b, h b 0 ≠ 0) (hE : ∀ a b, ContinuousAt (E a b) 0)
    (h_e_eq_zero : ∀ a b, E a b 0 = if a = b then 1 else 0)
    (hb : ∀ b, ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℂ), ‖h b t * ∑ a, E a b t * (q a).eval t‖ ≤ C * ‖t‖ ^ N) :
    ∀ a, q a = 0 := by
  have key : ∀ d, ∀ a, (q a).coeff d = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    by_cases term_rhlwzk : N ≤ d
    · exact fun a => hq a d term_rhlwzk
    push Not at term_rhlwzk
    have hdvd : ∀ a, Polynomial.X ^ d ∣ q a := fun a =>
      Polynomial.X_pow_dvd_iff.mpr fun d' hd' => ih d' hd' a
    choose r hr using hdvd
    have hcoeff : ∀ a, (q a).coeff d = (r a).eval 0 := by
      intro a
      rw [hr a, Polynomial.coeff_X_pow_mul']
      simp [Polynomial.coeff_zero_eq_eval_zero]
    intro b
    rw [hcoeff b]
    obtain ⟨C, hC⟩ := hb b
    set S : ℂ → ℂ := fun t => ∑ a, E a b t * (r a).eval t with hS
    have h_tendsto_12 : Tendsto S (𝓝 0) (𝓝 (S 0)) :=
      tendsto_finsetSum _ fun a _ => (hE a b).tendsto.mul ((r a).continuous.tendsto 0)
    have hS0 : S 0 = (r b).eval 0 := by
      simp only [hS, h_e_eq_zero]
      simp
    have h_deriv_tendsto : Tendsto (fun t => h b t * S t) (𝓝[≠] (0 : ℂ)) (𝓝 (h b 0 * S 0)) :=
      ((hh b).tendsto.mul h_tendsto_12).mono_left nhdsWithin_le_nhds
    have hpos : 0 < N - d := Nat.sub_pos_of_lt term_rhlwzk
    have tendsto_hs : Tendsto (fun t => h b t * S t) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℂ => C * ‖t‖ ^ (N - d)) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with t ht height_of_finite_family_nonneg
        have t_ne_zero : (t : ℂ) ≠ 0 := height_of_finite_family_nonneg
        have hnt : 0 < ‖t‖ ^ d := pow_pos (norm_pos_iff.mpr t_ne_zero) d
        have heq : h b t * ∑ a, E a b t * (q a).eval t = (h b t * S t) * t ^ d := by
          simp only [hS, hr, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
        rw [heq, norm_mul, norm_pow] at ht
        have hsplit : C * ‖t‖ ^ N = (C * ‖t‖ ^ (N - d)) * ‖t‖ ^ d := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel term_rhlwzk.le]
        rw [hsplit] at ht
        exact le_of_mul_le_mul_right ht hnt
      · have : Tendsto (fun t : ℂ => C * ‖t‖ ^ (N - d)) (𝓝 0) (𝓝 (C * ‖(0 : ℂ)‖ ^ (N - d))) :=
          ((continuous_norm.pow _).const_mul C).tendsto 0 |>.mono_right le_rfl
        rw [norm_zero, zero_pow hpos.ne', mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
    have huniq := tendsto_nhds_unique h_deriv_tendsto tendsto_hs
    rw [← hS0]
    exact (mul_eq_zero.mp huniq).resolve_left (height_bound_with_discriminant_height_and_lattice_definitions b)
  intro a
  ext d
  rw [key d a, Polynomial.coeff_zero]

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds.bounded_degree_monomials_and_linear_independence
