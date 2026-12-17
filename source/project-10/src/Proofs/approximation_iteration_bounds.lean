module
public import Proofs.algebraic_independence_bounding

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

variable {E : alg_indep_data_algebraic_independence_bounding} {G : ℕ → ℕ}

private theorem monotone_in_degree_parameter_height_bound_implication_chain {g g' : ℕ} {x : E.K} (h : g ≤ g') (hx : bounded_dependence_with_constant g E.y x) :
    bounded_dependence_with_constant g' E.y x := by
  obtain ⟨H, hH, hb, hx⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hx⟩

private theorem integer_approximation {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) :
    bounded_dependence_with_constant (g + 1) E.y (m : E.K) := by
  classical
  set H : MvPolynomial (Option E.τ) ℤ := X none - C m
  refine ⟨H, fun h => ?_, ⟨?_, ?_⟩, by simp [H]⟩
  · have := congrArg (fun p => p.coeff (Finsupp.single none 1)) h
    rw [coeff_sub, coeff_X, coeff_C] at this
    simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm] at this
  · exact (totalDegree_sub _ _).trans (by rw [totalDegree_X, totalDegree_C]; omega)
  · calc ∑ a ∈ H.support, (H.coeff a).natAbs
        ≤ ∑ a ∈ {Finsupp.single none 1, 0}, (H.coeff a).natAbs := by
          refine Finset.sum_le_sum_of_subset ((support_sub _ _ _).trans ?_)
          rw [support_X, C_apply]
          exact Finset.union_subset (by simp) (support_monomial_subset.trans (by simp))
      _ = 1 + m.natAbs := by
          rw [Finset.sum_pair (Finsupp.single_ne_zero.mpr one_ne_zero)]
          rw [coeff_sub, coeff_sub, coeff_X, coeff_X, coeff_C, coeff_C]
          simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm]
      _ ≤ 2 ^ (g + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := g); omega

section step_function_submodule_bounds

variable (hG : ∀ b, b ≤ G b) (hA : inverse_and_integer_relation_preservation G) (h : ℕ)
include hG

private theorem approximation_monotone_in_iteration {n m : ℕ} {x : E.K} (hnm : n ≤ m)
    (hx : bounded_dependence_with_constant (G^[n] h) E.y x) : bounded_dependence_with_constant (G^[m] h) E.y x :=
  monotone_in_degree_parameter_height_bound_implication_chain (Function.monotone_iterate_of_id_le hG hnm h) hx

include hA

private theorem approximation_closed_under_add_mul_bounded_complexity_framework {n n' m : ℕ} {a b : E.K} (hn : n ≤ m) (hn' : n' ≤ m)
    (ha : bounded_dependence_with_constant (G^[n] h) E.y a) (hb : bounded_dependence_with_constant (G^[n'] h) E.y b) :
    bounded_dependence_with_constant (G^[m + 1] h) E.y (a + b) ∧ bounded_dependence_with_constant (G^[m + 1] h) E.y (a * b) := by
  have := hA E _ a b (approximation_monotone_in_iteration hG h hn ha) (approximation_monotone_in_iteration hG h hn' hb)
  rw [Function.iterate_succ_apply']
  exact ⟨this.1, this.2.1⟩

private theorem approximation_finite_sum {ι : Type} (s : Finset ι) (f : ι → E.K) {k : ℕ}
    (h0 : bounded_dependence_with_constant h E.y 0) (hf : ∀ i ∈ s, bounded_dependence_with_constant (G^[k] h) E.y (f i)) :
    bounded_dependence_with_constant (G^[k + s.card] h) E.y (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact approximation_monotone_in_iteration hG h (Nat.zero_le _) h0
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.card_cons, ← add_assoc]
    exact (approximation_closed_under_add_mul_bounded_complexity_framework hG hA h (Nat.le_add_right _ _) le_rfl (hf a (by simp))
      (ih fun i hi => hf i (by simp [hi]))).1

private theorem iterated_map_product_bound {ι : Type} (s : Finset ι) (f : ι → E.K) {k : ℕ}
    (h1 : bounded_dependence_with_constant h E.y 1) (hf : ∀ i ∈ s, bounded_dependence_with_constant (G^[k] h) E.y (f i)) :
    bounded_dependence_with_constant (G^[k + s.card] h) E.y (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact approximation_monotone_in_iteration hG h (Nat.zero_le _) h1
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons, ← add_assoc]
    exact (approximation_closed_under_add_mul_bounded_complexity_framework hG hA h (Nat.le_add_right _ _) le_rfl (hf a (by simp))
      (ih fun i hi => hf i (by simp [hi]))).2

private theorem degree_bound_aeval_2 {ι : Type} {g : ℕ} (w : ι → E.K) {P : MvPolynomial ι ℤ}
    (hP : main_estimates_and_descent g P) (hw : ∀ l, bounded_dependence_with_constant h E.y (w l))
    (hc : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → bounded_dependence_with_constant h E.y (m : E.K)) :
    bounded_dependence_with_constant (G^[2 * g + 1 + 2 ^ g] h) E.y (aeval w P) := by
  have h1 : bounded_dependence_with_constant h E.y 1 := by exact_mod_cast hc 1 (by simp [Nat.one_le_two_pow])
  have hcard : P.support.card ≤ 2 ^ g := by
    refine le_trans ?_ hP.2
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun d hd => Int.natAbs_pos.mpr (mem_support_iff.mp hd)
  rw [aeval_def, eval₂_eq]
  refine approximation_monotone_in_iteration hG h (n := 2 * g + 1 + P.support.card) (by omega)
    (approximation_finite_sum hG hA h _ _ (by exact_mod_cast hc 0 (by simp)) fun d hd => ?_)
  have total_coeff_degree : (d.sum fun _ e => e) ≤ g := (le_totalDegree hd).trans hP.1
  have hsupp : d.support.card ≤ g := by
    refine le_trans ?_ total_coeff_degree
    rw [Finset.card_eq_sum_ones, Finsupp.sum]
    exact Finset.sum_le_sum fun l hl => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hl)
  have house_pow_le_pow_house : ∀ l ∈ d.support, bounded_dependence_with_constant (G^[g] h) E.y (w l ^ d l) := fun l hl => by
    have hl : d l ≤ g := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hl).trans total_coeff_degree
    simpa using approximation_monotone_in_iteration hG h (by simpa using hl)
      (iterated_map_product_bound hG hA h (Finset.range (d l)) (fun _ => w l) (k := 0) h1
        fun _ _ => by simpa using hw l)
  have hcoeff : bounded_dependence_with_constant (G^[0] h) E.y (algebraMap ℤ E.K (P.coeff d)) := by
    simpa using hc _
      ((Finset.single_le_sum (fun a _ => Nat.zero_le (P.coeff a).natAbs) hd).trans hP.2)
  exact (approximation_closed_under_add_mul_bounded_complexity_framework hG hA h (m := 2 * g) (Nat.zero_le _) (by omega) hcoeff
    (iterated_map_product_bound hG hA h _ _ h1 house_pow_le_pow_house)).2

end step_function_submodule_bounds

private theorem iterate_le_approximation {G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') {g n : ℕ}
    (hn : n ≤ (g + 2) ^ (g + 2) + 1) : G^[n] g ≤ G' g := by
  have hlt : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (left_kernel_of_one_minus_eps.1.2 b)
  have hG : id ≤ G := fun b => by have := hlt b; simp only [id]; omega
  have h_iterate_bound_8 : n ≤ G^[99] g := calc
    n ≤ G g + 1 := hn.trans (by have := left_kernel_of_one_minus_eps.1.2 g; omega)
    _ ≤ G^[2] g := by have := hlt (G g); simp only [Function.iterate_succ_apply',
        Function.iterate_zero_apply]; omega
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le hG (by norm_num) g
  exact (Function.monotone_iterate_of_id_le hG h_iterate_bound_8 g).trans (left_kernel_of_one_minus_eps.2 g)

private theorem linear_vs_exponential_bound_bounded_complexity_framework {g n : ℕ} (hn : n ≤ (g + 2) ^ g) :
    2 * g + 3 + n ≤ (g + 2) ^ (g + 2) := by
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  have h2 : (g + 2) ^ g * (2 * g + 4) ≤ (g + 2) ^ g * (g + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (by nlinarith)
  rw [pow_add]
  nlinarith

theorem base_case_preserves_bounded_determinant_number_field_p_adic_transfer : base_case_preserves_bounded_complexity_framework := by
  intro G G' left_kernel_of_one_minus_eps hA E g ι
  have hlt : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (left_kernel_of_one_minus_eps.1.2 b)
  have hG : ∀ b, b ≤ G b := fun b => by have := hlt b; omega
  have hc : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → bounded_dependence_with_constant (G g) E.y (m : E.K) := fun m hm =>
    monotone_in_degree_parameter_height_bound_implication_chain (by have := hlt g; omega) (integer_approximation hm)
  have hlift : ∀ x : E.K, bounded_dependence_with_constant g E.y x → bounded_dependence_with_constant (G^[0] (G g)) E.y x :=
    fun x hx => monotone_in_degree_parameter_height_bound_implication_chain (hG g) hx
  have hfin : ∀ (n : ℕ) (x : E.K), n + 1 ≤ (g + 2) ^ (g + 2) + 1 →
      bounded_dependence_with_constant (G^[n] (G g)) E.y x → bounded_dependence_with_constant (G' g) E.y x := fun n x hn hx =>
    monotone_in_degree_parameter_height_bound_implication_chain (by rw [← Function.iterate_succ_apply]; exact iterate_le_approximation left_kernel_of_one_minus_eps hn) hx
  have hp : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  refine ⟨fun w x hw ⟨a, b, ha, hb, corollary_Q, hx⟩ => ?_, fun M hcard hM => ?_⟩
  · have hva := degree_bound_aeval_2 hG hA (G g) w ha (fun l => hlift _ (hw l)) hc
    have hvb := degree_bound_aeval_2 hG hA (G g) w hb (fun l => hlift _ (hw l)) hc
    have hinv : bounded_dependence_with_constant (G^[2 * g + 1 + 2 ^ g + 1] (G g)) E.y (aeval w b)⁻¹ := by
      rw [Function.iterate_succ_apply']
      exact (hA E _ _ _ hvb hvb).2.2.2.1
    have hx' : x = aeval w a * (aeval w b)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact eq_div_of_mul_eq corollary_Q (by rw [mul_comm, hx])
    rw [hx']
    refine hfin _ _ ?_ (approximation_closed_under_add_mul_bounded_complexity_framework hG hA (G g) (Nat.le_succ _) le_rfl hva hinv).2
    have := linear_vs_exponential_bound_bounded_complexity_framework (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) g)
    omega
  · have H_product_rule : ∀ σ : Equiv.Perm ι, bounded_dependence_with_constant (G^[g] (G g)) E.y (∏ i, M (σ i) i) := fun σ =>
      approximation_monotone_in_iteration hG (G g) (by simpa using hcard)
        (iterated_map_product_bound hG hA (G g) _ _ (k := 0) (by exact_mod_cast hc 1 (by simp [hp]))
          fun i _ => hlift _ (hM _ _))
    have bounded_dep_constant : ∀ σ : Equiv.Perm ι, bounded_dependence_with_constant (G^[0] (G g)) E.y ((σ.sign : ℤ) : E.K) :=
      fun σ => hc _ (by simp [hp])
    rw [Matrix.det_apply']
    have hfac : (Fintype.card ι).factorial ≤ (g + 2) ^ g :=
      (Nat.factorial_le hcard).trans
        ((Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left (by omega) g))
    refine hfin (g + 1 + (Fintype.card ι).factorial) _ ?_ ?_
    · have := linear_vs_exponential_bound_bounded_complexity_framework hfac
      omega
    · simpa [Fintype.card_perm] using approximation_finite_sum hG hA (G g) Finset.univ _
        (by exact_mod_cast hc 0 (by simp)) fun σ _ =>
          (approximation_closed_under_add_mul_bounded_complexity_framework hG hA (G g) (Nat.zero_le g) le_rfl (bounded_dep_constant σ) (H_product_rule σ)).2

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
