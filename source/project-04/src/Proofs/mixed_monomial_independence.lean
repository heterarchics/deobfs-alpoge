import Proofs.mobius_height_dynamics

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.M
open Polynomial Height Module

section Indep
variable {L : Type} [Field L]

theorem coprime_polynomial_linear_independence (P Q : L[X]) (hP : P ≠ 0) (hcop : IsCoprime P Q) :
    ∀ (k : ℕ) (B : Fin (k + 1) → L[X]), (∀ a, (B a).degree < P.degree) →
      ∑ a : Fin (k + 1), B a * P ^ (a : ℕ) * Q ^ (k - a) = 0 → ∀ a, B a = 0 := by
  intro k
  induction k with
  | zero =>
    intro B _ h a
    fin_cases a
    simpa using h
  | succ k ih =>
    intro B total_coeff_degree h
    have h_prod_bound : ∀ j : Fin (k + 1), B j.succ * P ^ ((j.succ : ℕ)) * Q ^ (k + 1 - (j.succ : ℕ))
        = P * (B j.succ * P ^ (j : ℕ) * Q ^ (k - j)) := by
      intro j
      rw [Fin.val_succ, Nat.add_sub_add_right, pow_succ]
      ring
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl (fun j _ => h_prod_bound j), ← Finset.mul_sum] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Nat.sub_zero] at h
    have hdvd : P ∣ B 0 * Q ^ (k + 1) := by
      have e : B 0 * Q ^ (k + 1) = -(P * ∑ j : Fin (k + 1), B j.succ * P ^ (j : ℕ) * Q ^ (k - j)) :=
        eq_neg_of_add_eq_zero_left h
      rw [e]
      exact (dvd_mul_right _ _).neg_right
    have h0 : B 0 = 0 :=
      Polynomial.eq_zero_of_dvd_of_degree_lt (hcop.pow_right.dvd_of_dvd_mul_right hdvd) (total_coeff_degree 0)
    have hs : ∑ j : Fin (k + 1), B j.succ * P ^ (j : ℕ) * Q ^ (k - j) = 0 := by
      rw [h0, zero_mul, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left hP
    have hsucc := ih (fun j => B j.succ) (fun j => total_coeff_degree _) hs
    intro a
    exact Fin.cases h0 (fun j => hsucc j) a

def fg_implies_finite_span (P Q : L[X]) (n : ℕ) (index_map_fin2_to_fin7 : Fin n × Fin n) : L[X] :=
  P ^ (index_map_fin2_to_fin7.1 : ℕ) * Q ^ (n - 1 - index_map_fin2_to_fin7.1) * X ^ (index_map_fin2_to_fin7.2 : ℕ)

theorem mixed_monomials_linearly_independent (P Q : L[X]) (n : ℕ) (hn : 1 ≤ n) (hcop : IsCoprime P Q)
    (h_divides : P.natDegree ≤ n) (hq_exists : Q.natDegree ≤ n) (htop : P.coeff n ≠ 0 ∨ Q.coeff n ≠ 0) :
    LinearIndependent L (fg_implies_finite_span P Q n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h_choice_4 : ∀ a : Fin (k + 1),
      (∑ b : Fin (k + 1), C (c (a, b)) * X ^ (b : ℕ)).degree < ((k + 1 : ℕ) : WithBot ℕ) := by
    intro a
    rw [← mem_degreeLT]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [mem_degreeLT]
    refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact_mod_cast b.isLt
  have hsum : ∑ a : Fin (k + 1), (∑ b : Fin (k + 1), C (c (a, b)) * X ^ (b : ℕ)) * P ^ (a : ℕ) *
      Q ^ (k - a) = 0 := by
    rw [← hc, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [fg_implies_finite_span, smul_eq_C_mul, Nat.add_sub_cancel]
    ring
  have hB0 : ∀ a : Fin (k + 1), ∑ b : Fin (k + 1), C (c (a, b)) * X ^ (b : ℕ) = 0 := by
    rcases htop with h | h
    · have h_find_spec_3 : P.natDegree = k + 1 := le_antisymm h_divides (le_natDegree_of_ne_zero h)
      have hP : P ≠ 0 := fun h' => h (by simp [h'])
      have hPdeg : P.degree = ((k + 1 : ℕ) : WithBot ℕ) := by rw [degree_eq_natDegree hP, h_find_spec_3]
      exact coprime_polynomial_linear_independence P Q hP hcop k _ (fun a => hPdeg ▸ h_choice_4 a) hsum
    · have h_intro_42 : Q.natDegree = k + 1 := le_antisymm hq_exists (le_natDegree_of_ne_zero h)
      have hQ : Q ≠ 0 := fun h' => h (by simp [h'])
      have h_aeval_bound : Q.degree = ((k + 1 : ℕ) : WithBot ℕ) := by rw [degree_eq_natDegree hQ, h_intro_42]
      have hsum' : ∑ a : Fin (k + 1), (∑ b : Fin (k + 1), C (c (Fin.rev a, b)) * X ^ (b : ℕ)) *
          Q ^ (a : ℕ) * P ^ (k - a) = 0 := by
        have e := (Equiv.sum_comp Fin.revPerm (fun a : Fin (k + 1) =>
          (∑ b : Fin (k + 1), C (c (a, b)) * X ^ (b : ℕ)) * P ^ (a : ℕ) * Q ^ (k - a))).trans hsum
        refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) e
        have ha : (a : ℕ) ≤ k := Nat.lt_succ_iff.mp a.isLt
        simp only [Fin.revPerm_apply, Fin.val_rev]
        rw [show k + 1 - ((a : ℕ) + 1) = k - a by omega, show k - (k - (a : ℕ)) = a by omega]
        ring
      intro a
      have := coprime_polynomial_linear_independence Q P hQ hcop.symm k _ (fun a => h_aeval_bound ▸ h_choice_4 _) hsum' (Fin.rev a)
      simpa using this
  intro index_map_fin2_to_fin7
  obtain ⟨a, b⟩ := index_map_fin2_to_fin7
  have h1 := congrArg (fun p => p.coeff (b : ℕ)) (hB0 a)
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero, Fin.val_inj] at h1
  simpa using h1

theorem mixed_monomial_degree_bound (P Q : L[X]) (n : ℕ) (h_divides : P.natDegree ≤ n) (hq_exists : Q.natDegree ≤ n)
    (index_map_fin2_to_fin7 : Fin n × Fin n) : fg_implies_finite_span P Q n index_map_fin2_to_fin7 ∈ degreeLT L (n ^ 2) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := index_map_fin2_to_fin7
  rw [mem_degreeLT]
  refine degree_le_natDegree.trans_lt ?_
  have h1 : (fg_implies_finite_span P Q n (⟨a, ha⟩, ⟨b, hb⟩)).natDegree ≤ a * n + (n - 1 - a) * n + b := by
    unfold fg_implies_finite_span
    refine natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add ?_ ?_)) ?_)
    · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ h_divides)
    · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ hq_exists)
    · exact natDegree_X_pow_le _
  have h2 : a * n + (n - 1 - a) * n + b < n ^ 2 := by
    have e : a * n + (n - 1 - a) * n = (n - 1) * n := by rw [← add_mul]; congr 1; omega
    rw [e]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  exact_mod_cast h1.trans_lt h2

theorem prod_split_eq_pow_mul_pow (A B : L) (N a : ℕ) (ha : a ≤ N) :
    ∏ j : Fin N, (if (j : ℕ) < a then A else B) = A ^ a * B ^ (N - a) := by
  refine (Fin.prod_univ_eq_prod_range (fun j => if j < a then A else B) N).trans ?_
  have h1 : (Finset.range N).filter (fun j => j < a) = Finset.range a := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have h2 : (Finset.range N).filter (fun j => ¬ j < a) = Finset.Ico a N := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, h1, h2, Finset.card_range, Nat.card_Ico]

end Indep

section measure_minkowski_constructions
variable {L : Type} [Field L] [NumberField L]

theorem logHeight_bound_bivariate_eval (P Q : L[X]) (n : ℕ) (x : L) (hV : (![P.eval x, Q.eval x] : Fin 2 → L) ≠ 0) :
    logHeight (fun index_map_fin2_to_fin7 : Fin n × Fin n => (fg_implies_finite_span P Q n index_map_fin2_to_fin7).eval x) ≤
      ((n - 1 : ℕ) : ℝ) * (logHeight ![P.eval x, Q.eval x] + logHeight ![x, 1]) := by
  have hY : (![x, 1] : Fin 2 → L) ≠ 0 := fun h => by simpa using congrFun h 1
  let xs : Fin (n - 1) ⊕ Fin (n - 1) → Fin 2 → L :=
    Sum.elim (fun _ => ![P.eval x, Q.eval x]) (fun _ => ![x, 1])
  have hxs : ∀ a, xs a ≠ 0 := by
    rintro (a | a)
    · exact hV
    · exact hY
  have h_log_height_4 := logHeight_fun_prod_eq (ι := fun _ => Fin 2) hxs
  let if_then_pick : Fin n × Fin n → (Fin (n - 1) ⊕ Fin (n - 1) → Fin 2) := fun index_map_fin2_to_fin7 =>
    Sum.elim (fun j => if (j : ℕ) < index_map_fin2_to_fin7.1 then 0 else 1) (fun j => if (j : ℕ) < index_map_fin2_to_fin7.2 then 0 else 1)
  have hcomp : (fun index_map_fin2_to_fin7 : Fin n × Fin n => (fg_implies_finite_span P Q n index_map_fin2_to_fin7).eval x) =
      (fun I : Fin (n - 1) ⊕ Fin (n - 1) → Fin 2 => ∏ a, xs a (I a)) ∘ if_then_pick := by
    funext index_map_fin2_to_fin7
    have ha : (index_map_fin2_to_fin7.1 : ℕ) ≤ n - 1 := by have := index_map_fin2_to_fin7.1.isLt; omega
    have hb : (index_map_fin2_to_fin7.2 : ℕ) ≤ n - 1 := by have := index_map_fin2_to_fin7.2.isLt; omega
    have e1 : ∏ j : Fin (n - 1), (![P.eval x, Q.eval x] : Fin 2 → L) (if (j : ℕ) < index_map_fin2_to_fin7.1 then 0 else 1) =
        P.eval x ^ (index_map_fin2_to_fin7.1 : ℕ) * Q.eval x ^ (n - 1 - index_map_fin2_to_fin7.1) := by
      rw [← prod_split_eq_pow_mul_pow _ _ _ _ ha]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp
    have e2 : ∏ j : Fin (n - 1), (![x, 1] : Fin 2 → L) (if (j : ℕ) < index_map_fin2_to_fin7.2 then 0 else 1) =
        x ^ (index_map_fin2_to_fin7.2 : ℕ) := by
      have := prod_split_eq_pow_mul_pow x 1 (n - 1) _ hb
      rw [one_pow, mul_one] at this
      rw [← this]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp
    simp only [Function.comp, Fintype.prod_sum_type, xs, if_then_pick, Sum.elim_inl, Sum.elim_inr]
    rw [e1, e2]
    simp [fg_implies_finite_span, eval_mul, eval_pow, eval_X]
  calc _ = logHeight ((fun I : Fin (n - 1) ⊕ Fin (n - 1) → Fin 2 => ∏ a, xs a (I a)) ∘ if_then_pick) := by
        rw [hcomp]
    _ ≤ logHeight (fun I : Fin (n - 1) ⊕ Fin (n - 1) → Fin 2 => ∏ a, xs a (I a)) :=
        logHeight_comp_le _ _
    _ = ∑ a, logHeight (xs a) := h_log_height_4
    _ = _ := by
        rw [Fintype.sum_sum_type]
        simp [xs]
        ring

end measure_minkowski_constructions

theorem opaque_element_satisfies_opaque_property (m0 : compatible_valuation_family_structure.galois_analytic_division_framework) : compatible_valuation_family_structure.teichmuller_lifting_and_ramification := by
  intro L _ _ n g U A hn hA
  obtain ⟨h_divides, hq_exists, hcop, htop, -, -, m0_last_cond, kernel_nonzero, -⟩ := m0 L n g
  let e : Fin (n ^ 2) ≃ Fin n × Fin n := (finCongr (sq n)).trans finProdFinEquiv.symm
  refine ⟨fun i => fg_implies_finite_span (compatible_valuation_family_structure.regular_add_scalar g.F) (compatible_valuation_family_structure.regular_add_scalar g.G) n (e i), ?_, ?_⟩
  · have hli : LinearIndependent L (fun i => fg_implies_finite_span (compatible_valuation_family_structure.regular_add_scalar g.F) (compatible_valuation_family_structure.regular_add_scalar g.G) n (e i)) :=
      (mixed_monomials_linearly_independent _ _ n hn hcop h_divides hq_exists htop).comp e e.injective
    have hle : Submodule.span L (Set.range fun i => fg_implies_finite_span (compatible_valuation_family_structure.regular_add_scalar g.F) (compatible_valuation_family_structure.regular_add_scalar g.G) n (e i)) ≤
        degreeLT L (n ^ 2) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact mixed_monomial_degree_bound _ _ n h_divides hq_exists (e i)
    have : FiniteDimensional L (degreeLT L (n ^ 2)) :=
      LinearEquiv.finiteDimensional (degreeLTEquiv L (n ^ 2)).symm
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [finrank_span_eq_card hli, Fintype.card_fin, (degreeLTEquiv L (n ^ 2)).finrank_eq,
      Module.finrank_fin_fun]
  · intro x hx
    have hv1 : (![x, 1] : Fin 2 → L) ≠ 0 := fun h => by simpa using congrFun h 1
    have hV : (![(compatible_valuation_family_structure.regular_add_scalar g.F).eval x, (compatible_valuation_family_structure.regular_add_scalar g.G).eval x] : Fin 2 → L) ≠ 0 := by
      rw [← m0_last_cond x]; exact kernel_nonzero _ hv1
    have h1 := logHeight_bound_bivariate_eval (compatible_valuation_family_structure.regular_add_scalar g.F) (compatible_valuation_family_structure.regular_add_scalar g.G) n x hV
    have h2 : logHeight (fun i => (fg_implies_finite_span (compatible_valuation_family_structure.regular_add_scalar g.F) (compatible_valuation_family_structure.regular_add_scalar g.G) n (e i)).eval x) ≤
        logHeight (fun index_map_fin2_to_fin7 => (fg_implies_finite_span (compatible_valuation_family_structure.regular_add_scalar g.F) (compatible_valuation_family_structure.regular_add_scalar g.G) n index_map_fin2_to_fin7).eval x) :=
      logHeight_comp_le (⇑e) (fun index_map_fin2_to_fin7 => (fg_implies_finite_span (compatible_valuation_family_structure.regular_add_scalar g.F) (compatible_valuation_family_structure.regular_add_scalar g.G) n index_map_fin2_to_fin7).eval x)
    have h3 := hA x hx
    rw [m0_last_cond x, logHeight₁_eq_logHeight] at h3
    have hS0 : 0 ≤ logHeight (![(compatible_valuation_family_structure.regular_add_scalar g.F).eval x, (compatible_valuation_family_structure.regular_add_scalar g.G).eval x] : Fin 2 → L) +
        logHeight (![x, 1] : Fin 2 → L) := add_nonneg (logHeight_nonneg _) (logHeight_nonneg _)
    have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hc] at h1
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1)]

end height_comparison_framework.M
