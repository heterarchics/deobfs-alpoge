module
public import Auxiliary.variable_substitution_eval

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace derivation_variable_substitution

theorem derivation_power_membership {σ : Type*} {δ : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)}
    {s : Set σ} (h : ∀ u ∈ s, δ (X u) ∈ supported k s) {f : MvPolynomial σ k}
    (hf : f ∈ supported k s) : δ f ∈ supported k s := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact h u hu
  | algebraMap r => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
def tag_of (i : Fin n) (j : ℕ) : Set (V n) := {v | v.1 ≠ i ∨ v.2 < j}

def independent_of_variable_i (i : Fin n) (f : MvPolynomial (V n) k) : Prop := ∀ l, pderiv (i, l) f = 0

theorem subset_of_null_is_null {i : Fin n} {j j' : ℕ} (h : j ≤ j') :
    supported k (tag_of i j) ≤ supported k (tag_of i j') := by
  exact supported_mono fun v (boolean_component_weight : v.1 ≠ i ∨ v.2 < j) =>
    (boolean_component_weight.imp id fun h' => lt_of_lt_of_le h' h : v.1 ≠ i ∨ v.2 < j')
theorem variable_in_supported {i : Fin n} {l j : ℕ} (h : l < j) :
    (X (i, l) : MvPolynomial (V n) k) ∈ supported k (tag_of i j) := by
  exact X_mem_supported.mpr (Or.inr h)
theorem pderiv_high_index_is_zero {i : Fin n} {j l : ℕ} {f : MvPolynomial (V n) k} (hf : f ∈ supported k (tag_of i j))
    (hl : j ≤ l) : pderiv (i, l) f = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun boolean_component_weight => ?_
  rcases (mem_supported.mp hf) (Finset.mem_coe.mpr boolean_component_weight) with h1 | h1
  · exact h1 rfl
  · exact absurd h1 (not_lt.mpr hl)
theorem det_ratio_in_next_stage {i : Fin n} {j : ℕ} (l : ℕ) {f : MvPolynomial (V n) k}
    (hf : f ∈ supported k (tag_of i j)) : pderiv (i, l) f ∈ supported k (tag_of i j) := by
  refine derivation_power_membership (fun u _ => ?_) hf
  rcases eq_or_ne u (i, l) with rfl | hu
  · rw [pderiv_X_self]; exact one_mem _
  · rw [pderiv_X_of_ne hu]; exact zero_mem _

private theorem support_succ_eq_remove_singleton (i : Fin n) (j : ℕ) : tag_of i (j + 1) \ {(i, j)} = tag_of i j := by
  ext ⟨a, b⟩
  simp only [tag_of, Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  by_cases ha : a = i <;> simp [ha] <;> omega

private theorem derivation_poly_coeff_zero_implies_poly_zero (δ : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))
    (P : (MvPolynomial (V n) k)[X]) (h : ∀ r, δ (P.coeff r) = 0) : col_dot_symm δ P = 0 :=
  Polynomial.ext fun r => by rw [derivation_coefficient_formula_derivation_variable_substitution, h, Polynomial.coeff_zero]

section Main
variable (i : Fin n) (D : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))

theorem ad_mulvec_z_pair (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) (hj : 1 ≤ j) : D (X (i, j)) =
      -∑ l ∈ Finset.range j,
        (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) := by
  have h := hrec j hj
  simp only [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul] at h
  exact eq_neg_of_add_eq_zero_right h
theorem coeq_mem_span (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) : D (X (i, j)) ∈ supported k (tag_of i j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [h0]; exact one_mem _
    · rw [ad_mulvec_z_pair i D hrec j hj]
      refine neg_mem (sum_mem fun l hl => mul_mem (pow_mem (variable_in_supported
        (Finset.mem_range.mp hl)) _) ?_)
      exact subset_of_null_is_null (Finset.mem_range.mp hl).le (ih l (Finset.mem_range.mp hl))
theorem c_prime_step_bound (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    (j : ℕ) : ∃ height_zero_real ∈ supported k (tag_of i j),
      D (X (i, j + 1)) = -((X (i, j) : MvPolynomial (V n) k) ^ (p - 1) * D (X (i, j))) + height_zero_real := by
  refine ⟨-∑ l ∈ Finset.range j,
    (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j + 1 - l) - 1) * D (X (i, l)), ?_, ?_⟩
  · refine neg_mem (sum_mem fun l hl => mul_mem (pow_mem (variable_in_supported
      (Finset.mem_range.mp hl)) _) ?_)
    exact subset_of_null_is_null (Finset.mem_range.mp hl).le (coeq_mem_span i D h0 hrec l)
  · rw [ad_mulvec_z_pair i D hrec (j + 1) (by omega), Finset.sum_range_succ, Nat.add_sub_cancel_left,
      pow_one]
    ring
theorem D_in (kernel_nonzero : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    {j : ℕ} {f : MvPolynomial (V n) k} (hf : f ∈ supported k (tag_of i j)) :
    D f ∈ supported k (tag_of i j) := by
  refine derivation_power_membership (fun u hu => ?_) hf
  obtain ⟨a, b⟩ := u
  by_cases ha : a = i
  · rcases (hu : a ≠ i ∨ b < j) with hu | hu
    · exact absurd ha hu
    · rw [ha]; exact subset_of_null_is_null hu.le (coeq_mem_span i D h0 hrec b)
  · rw [kernel_nonzero _ ha]; exact zero_mem _
theorem no_torsion_by_coprime_natural {x : MvPolynomial (V n) k} {m : ℕ} (hm : ¬ p ∣ m)
    (h : x * (m : MvPolynomial (V n) k) = 0) : x = 0 := by
  rcases mul_eq_zero.mp h with h | h
  · exact h
  · exact absurd ((CharP.cast_eq_zero_iff (MvPolynomial (V n) k) p m).mp h) hm
theorem derivative_support_uniqueness (kernel_nonzero : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0) :
    ∀ j, ∀ f b : MvPolynomial (V n) k, f ∈ supported k (tag_of i j) → b ∈ supported k (tag_of i j) →
      independent_of_variable_i i b → D f = b * D (X (i, j)) → b = 0 ∧ independent_of_variable_i i f := by
  intro j
  induction j with
  | zero =>
    intro f b hf _ _ hfb
    have h1 : Set.EqOn D (0 : Derivation k _ _) (X '' tag_of i 0) := by
      rintro _ ⟨u, hu, rfl⟩
      rcases (hu : u.1 ≠ i ∨ u.2 < 0) with hu | hu
      · simpa using kernel_nonzero u hu
      · exact absurd hu (Nat.not_lt_zero _)
    have hD : D f = 0 := by simpa using Derivation.eqOn_adjoin h1 hf
    rw [h0, mul_one] at hfb
    exact ⟨hfb.symm.trans hD, fun l => pderiv_high_index_is_zero hf (Nat.zero_le l)⟩
  | succ j ih =>
    have boolean_component_weight : ((i, j) : V n) ∉ tag_of i j := fun h => h.elim (fun h => h rfl) (lt_irrefl j)
    have h_deg : ∀ g ∈ supported k (tag_of i (j + 1)),
        poly_coefficients_in_subalgebra (supported k (tag_of i j)) (scaled_length (i, j) g) := by
      intro g hg
      have := variable_substitution_preserves_support (v := ((i, j) : V n)) hg
      rwa [support_succ_eq_remove_singleton] at this
    have hpd : ∀ g : MvPolynomial (V n) k, ∀ l, pderiv (i, l) g =
        (col_dot_symm (pderiv (i, l)) (scaled_length (i, j) g)).eval (X (i, j)) +
          (Polynomial.derivative (scaled_length (i, j) g)).eval (X (i, j)) * pderiv (i, l) (X (i, j)) := by
      intro g l
      conv_lhs => rw [← eval_var_eval_at_X ((i, j) : V n) g]
      exact derivation_evaluation_rule _ _ _
    have hE : ∀ g ∈ supported k (tag_of i (j + 1)), independent_of_variable_i i g → ∀ r,
        independent_of_variable_i i ((scaled_length (i, j) g).coeff r) ∧
          (scaled_length (i, j) g).coeff (r + 1) * ((r + 1 : ℕ) : MvPolynomial (V n) k) = 0 := by
      intro g hg hc
      have hG := h_deg g hg
      have homogeneous_poly_deriv_at_zero : Polynomial.derivative (scaled_length (i, j) g) = 0 := by
        apply eval_zero_implies_zero_derivation_variable_substitution boolean_component_weight hG.bounded_complexity_derivative
        have h1 := hpd g j
        rw [hc j, derivation_poly_coeff_zero_implies_poly_zero _ _ (fun r => pderiv_high_index_is_zero (hG r) le_rfl), pderiv_X_self,
          Polynomial.eval_zero, zero_add, mul_one] at h1
        exact h1.symm
      intro r
      refine ⟨fun l => ?_, ?_⟩
      · rcases lt_or_ge l j with hl | hl
        · have h1 := hpd g l
          rw [hc l, pderiv_X_of_ne (by simp; omega), mul_zero, add_zero] at h1
          have h2 := eval_zero_implies_zero_derivation_variable_substitution boolean_component_weight (fun r => by rw [derivation_coefficient_formula_derivation_variable_substitution]; exact det_ratio_in_next_stage l (hG r))
            h1.symm
          simpa [derivation_coefficient_formula_derivation_variable_substitution] using congrArg (Polynomial.coeff · r) h2
        · exact pderiv_high_index_is_zero (hG r) hl
      · simpa [Polynomial.coeff_derivative] using congrArg (Polynomial.coeff · r) homogeneous_poly_deriv_at_zero
    have hF : ∀ g : MvPolynomial (V n) k, (∀ r, independent_of_variable_i i ((scaled_length (i, j) g).coeff r)) →
        Polynomial.derivative (scaled_length (i, j) g) = 0 → independent_of_variable_i i g := by
      intro g hc hd l
      rw [hpd g l, derivation_poly_coeff_zero_implies_poly_zero _ _ (fun r => hc r l), hd]
      simp
    intro f b hf hb hbc hfb
    have hS := h_deg f hf
    have hB := h_deg b hb
    have hc : D (X (i, j)) ∈ supported k (tag_of i j) := coeq_mem_span i D h0 hrec j
    obtain ⟨height_zero_real, hr0, hc1⟩ := c_prime_step_bound i D h0 hrec j
    have h_divisor : poly_coefficients_in_subalgebra (supported k (tag_of i j)) (col_dot_symm D (scaled_length (i, j) f)) := fun r => by
      rw [derivation_coefficient_formula_derivation_variable_substitution]; exact D_in i D kernel_nonzero h0 hrec (hS r)
    have eval_shifted := derivation_evaluation_rule D (scaled_length (i, j) f) (X (i, j))
    rw [eval_var_eval_at_X] at eval_shifted
    have h_b_le_e := hE b hb hbc
    have hp2 := (Fact.out : p.Prime).two_le
    have corollary_Q : b = 0 := by
      have hQ := eval_zero_implies_zero_derivation_variable_substitution boolean_component_weight (((h_divisor.add (hS.bounded_complexity_derivative.mul (poly_coefficients_in_subalgebra.C hc))).sub_2
        (hB.mul (poly_coefficients_in_subalgebra.C hr0))).add ((hB.mul (poly_coefficients_in_subalgebra.graded_poly_condition_X_pow (p - 1))).mul (poly_coefficients_in_subalgebra.C hc))) (by
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, eval_var_eval_at_X]
          rw [hfb, hc1] at eval_shifted
          linear_combination -eval_shifted)
      have h_fiber_eq : scaled_length (i, j) b = 0 := by
        refine Polynomial.ext fun r => ?_
        rw [Polynomial.coeff_zero]
        by_cases hr : p ∣ r
        · have hm : ¬ p ∣ r + (p - 1) := fun h => by
            have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right hr).mp h)
            omega
          have b_le_approximation : (scaled_length (i, j) b).coeff (r + (p - 1)) = 0 := by
            obtain ⟨m', hm'⟩ : ∃ m', r + (p - 1) = m' + 1 := ⟨r + (p - 2), by omega⟩
            have := (h_b_le_e m').2
            rw [← hm'] at this
            exact no_torsion_by_coprime_natural hm this
          have hcast : ((r + (p - 1) + 1 : ℕ) : MvPolynomial (V n) k) = 0 := by
            rw [CharP.cast_eq_zero_iff _ p, add_assoc, Nat.sub_add_cancel (by omega)]
            exact dvd_add hr dvd_rfl
          have h1 := congrArg (Polynomial.coeff · (r + (p - 1))) hQ
          simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_mul_C, derivation_coefficient_formula_derivation_variable_substitution,
            Polynomial.coeff_derivative, Polynomial.coeff_mul_X_pow, Polynomial.coeff_zero,
            b_le_approximation] at h1
          rw [← Nat.cast_succ, hcast] at h1
          have := ih _ _ (hS _) (neg_mem (hB r))
            (fun l => by rw [map_neg, (h_b_le_e r).1 l, neg_zero]) (by linear_combination h1)
          exact neg_eq_zero.mp this.1
        · obtain ⟨m', rfl⟩ : ∃ m', r = m' + 1 :=
            ⟨r - 1, by have : r ≠ 0 := fun h => hr (h ▸ dvd_zero p); omega⟩
          exact no_torsion_by_coprime_natural hr (h_b_le_e m').2
      rw [← eval_var_eval_at_X ((i, j) : V n) b, h_fiber_eq, Polynomial.eval_zero]
    subst corollary_Q
    rw [zero_mul] at hfb
    rw [hfb] at eval_shifted
    have card_lower_bound_3 := eval_zero_implies_zero_derivation_variable_substitution boolean_component_weight (h_divisor.add (hS.bounded_complexity_derivative.mul (poly_coefficients_in_subalgebra.C hc))) (by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      exact eval_shifted.symm)
    have key : ∀ m, independent_of_variable_i i ((scaled_length (i, j) f).coeff (m + 1)) →
        independent_of_variable_i i ((scaled_length (i, j) f).coeff m) ∧
          (scaled_length (i, j) f).coeff (m + 1) * ((m + 1 : ℕ) : MvPolynomial (V n) k) = 0 := by
      intro m hm
      have h1 := congrArg (Polynomial.coeff · m) card_lower_bound_3
      simp only [Polynomial.coeff_add, Polynomial.coeff_mul_C, derivation_coefficient_formula_derivation_variable_substitution,
        Polynomial.coeff_derivative, Polynomial.coeff_zero] at h1
      rw [← Nat.cast_succ] at h1
      have := ih _ (-((scaled_length (i, j) f).coeff (m + 1) * ((m + 1 : ℕ) : MvPolynomial (V n) k)))
        (hS m) (neg_mem (mul_mem (hS _) (natCast_mem _ _)))
        (fun l => by rw [map_neg, Derivation.leibniz, Derivation.map_natCast, hm l]; simp)
        (by linear_combination h1)
      exact ⟨this.2, neg_eq_zero.mp this.1⟩
    have cubic_diophantine_bound_for_helper_fn : ∀ t m, (scaled_length (i, j) f).natDegree < m + t →
        independent_of_variable_i i ((scaled_length (i, j) f).coeff m) := by
      intro t
      induction t with
      | zero =>
        intro m hm
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        exact fun l => map_zero _
      | succ t transitivity_chain => intro m hm; exact (key m (transitivity_chain (m + 1) (by omega))).1
    have h_recursive_cond : ∀ m, independent_of_variable_i i ((scaled_length (i, j) f).coeff m) := fun m =>
      cubic_diophantine_bound_for_helper_fn ((scaled_length (i, j) f).natDegree + 1) m (by omega)
    refine ⟨rfl, hF f h_recursive_cond ?_⟩
    refine Polynomial.ext fun m => ?_
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, ← Nat.cast_succ]
    exact (key m (h_recursive_cond (m + 1))).2
end Main
end derivation_variable_substitution

open derivation_variable_substitution in
theorem derivation_zero_implies_pderiv_zero (i : Fin n)
    (D : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))
    (kernel_nonzero : ∀ v : V n, v.1 ≠ i → D (X v) = 0) (h0 : D (X (i, 0)) = 1)
    (hrec : ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j + 1),
      (X (i, l) : MvPolynomial (V n) k) ^ (p ^ (j - l) - 1) * D (X (i, l)) = 0)
    {F : MvPolynomial (V n) k} (hF : D F = 0) (j : ℕ) : pderiv (i, j) F = 0 := by
  have hmem : F ∈ supported k (tag_of i (F.vars.sup (fun v => v.2) + 1)) := by
    rw [mem_supported]
    intro v boolean_component_weight
    show v.1 ≠ i ∨ v.2 < _
    exact Or.inr (Nat.lt_succ_of_le (Finset.le_sup (f := fun v : V n => v.2)
      (Finset.mem_coe.mp boolean_component_weight)))
  exact (derivative_support_uniqueness i D kernel_nonzero h0 hrec _ F 0 hmem (zero_mem _) (fun l => map_zero _)
    (by rw [hF, zero_mul])).2 j
theorem all_pderivs_zero_not_irreducible {σ : Type*} [PerfectRing k p] {F : MvPolynomial σ k}
    (h : ∀ v, pderiv v F = 0) : ¬ Irreducible F := by
  classical
  have hdvd : ∀ m ∈ F.support, ∀ v, p ∣ m v := by
    intro m hm v
    rcases Nat.eq_zero_or_pos (m v) with h0 | hpos
    · rw [h0]; exact dvd_zero p
    · have h1 := coeff_pderiv (i := v) F (m - Finsupp.single v 1)
      rw [h v, poly_radius_coeff_zero, Finsupp.sub_add_single_one_cancel hpos.ne', Finsupp.tsub_apply,
        Finsupp.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel hpos] at h1
      exact (CharP.cast_eq_zero_iff k p _).mp
        ((mul_eq_zero.mp h1.symm).resolve_left (mem_support_iff.mp hm))
  have hG : (∑ m ∈ F.support, monomial (Finsupp.mapRange (· / p) (Nat.zero_div p) m)
      ((frobeniusEquiv k p).symm (F.coeff m))) ^ p = F := by
    rw [sum_pow_char]
    conv_rhs => rw [F.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hs : p • Finsupp.mapRange (· / p) (Nat.zero_div p) m = m :=
      Finsupp.ext fun v => by simp [Nat.mul_div_cancel' (hdvd m hm v)]
    rw [monomial_pow, frobeniusEquiv_symm_pow_p, hs]
  rw [← hG]
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne'
end valuation_weight_filtration
