import Proofs.witt_vector_filtration_13
import Proofs.wit_vector_lifting
import Proofs.bounded_degree_submodule
import Proofs.witt_polynomial_degree
import Proofs.witt_vector_valuation_2

namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.height_bound_implications.bounded_pole_structure valuation_weight_filtration
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open Fintype (card)

private lemma det_total_degree_bound_witt_vector_valuation_filtration_3 {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have H_product_rule : (∏ i, M (π i) i).totalDegree ≤ n * d :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => hM (π i) i).trans (by simp))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]

private lemma pderiv_total_degree_bound_witt_vector_valuation_filtration_3_3 {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) R) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  have h1 : ((s - Finsupp.single i 1).sum fun _ => id) ≤ s.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum fun k _ => by simp
  exact (totalDegree_monomial_le _ _).trans (h1.trans (le_totalDegree hs))

private lemma map_totalDegree_le_number_field_main_result {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial ι R) : (map f P).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f P)

private lemma witt_vector_total_degree_bound {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n d : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) (hf : ∀ i, (f i).totalDegree ≤ d) :
    (witt_jacobian_determinant_constant_coeff (p := p) f).totalDegree ≤ n * d := by
  unfold witt_jacobian_determinant_constant_coeff
  exact (map_totalDegree_le_number_field_main_result _ _).trans
    (det_total_degree_bound_witt_vector_valuation_filtration_3 _ _ fun i j => (pderiv_total_degree_bound_witt_vector_valuation_filtration_3_3 _ _).trans (hf i))

private lemma witt_component_total_degree_bound {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n δ : ℕ}
    (e : σ ⊕ ν ≃ Fin n) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (hρ : ∀ i, (ρ i).totalDegree ≤ 2 ^ δ) (i : Fin n) : (witt_vector_variable_substitution e ρ i).totalDegree ≤ 2 ^ δ := by
  unfold witt_vector_variable_substitution
  rcases e.symm i with s | k
  · simp only [Sum.elim_inl, totalDegree_X]
    exact Nat.one_le_two_pow
  · simp only [Sum.elim_inr]
    exact (totalDegree_rename_le _ _).trans (hρ k)

private lemma frobenius_lift_total_degree_le_one {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (hn : 0 < n) (a : Fin n → ℕ) (i : Fin n) :
    (witt_vector_polynomial_def (p := p) (K := K) hn a i).totalDegree ≤ 1 := by
  unfold witt_vector_polynomial_def
  split_ifs
  · exact (totalDegree_X _).le
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

private noncomputable def wittpoly_option_case {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n B : ℕ}
    (hn : 0 < n) (e : σ ⊕ ν ≃ Fin n) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    Option (Fin n → Fin B) → Fin n → MvPolynomial (Fin n) (WittVector p K)
  | none => witt_vector_variable_substitution e ρ
  | some a => witt_vector_polynomial_def hn fun i => (a i : ℕ) + 1

private lemma arithmetic_inequality_genus {n g l y : ℕ} (hn : 0 < n) (hg : n ≤ g) (opaque_theorem_in_namespace_Y : y + 4 ≤ l) :
    n * (l + 10 * g + 10 + 1) ≤ (l + g * (10 * g + 15 + y)) + (n - 1) * (l - y - 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨t, ht⟩ : ∃ t, l = t + y + 4 := ⟨l - y - 4, by omega⟩
  subst ht
  rw [show t + y + 4 - y - 4 = t by omega]
  nlinarith

theorem main_theorem_chain_one_witt_vector_valuation_filtration_3_3 : main_theorem_hypotheses_witt_verschiebung_filtration := by
  intro h_analyticity_3 hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y B hν hg hρ hp hB opaque_theorem_in_namespace_Y hy
  set n := card (σ ⊕ ν) with n_def
  set e := Fintype.equivFin (σ ⊕ ν)
  have hn : 0 < n := by
    rw [n_def, Fintype.card_sum]
    omega
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  let sys : Option (Fin n → Fin B) → Fin n → MvPolynomial (Fin n) (WittVector p K) :=
    wittpoly_option_case hn e ρ
  have h_aeval_eq_zero : ∀ o i, (sys o i).totalDegree ≤ 2 ^ δ := by
    rintro (_ | a) i
    · exact witt_component_total_degree_bound e ρ hρ i
    · exact (frobenius_lift_total_degree_le_one (p := p) (K := K) hn (fun i => (a i : ℕ) + 1) i).trans
        Nat.one_le_two_pow
  choose η hη using fun o => hinv p K n (2 ^ l) (2 ^ δ) (sys o) (h_aeval_eq_zero o)
  have hΔ : ∀ o, (witt_jacobian_determinant_constant_coeff (p := p) (sys o)).totalDegree ≤ n * 2 ^ δ :=
    fun o => witt_vector_total_degree_bound _ (h_aeval_eq_zero o)
  have sieve_card_bound := doubly_exponential_bound g δ l y n B hg hB (by nlinarith)
  have n_d1_card_le_g2 : Fintype.card (Option (Fin n → Fin B)) = B ^ n + 1 := by
    simp [Fintype.card_option]
  obtain ⟨q, zero_character_bounded_denominator, hc, ht, hw, h_analytic_factor, hk⟩ := main_existence_theorem_witt_vector_valuation_filtration_3 p K h_analyticity_3 n l y g (2 ^ δ)
    (Option (Fin n → Fin B)) (fun o => witt_jacobian_determinant_constant_coeff (p := p) (sys o)) η
    (fun o v => (hη o).1 v) hΔ hn hg hp (by rw [n_d1_card_le_g2]; exact sieve_card_bound)
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (weight_exponent p i) b ≤ D * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨frobenius_lift_polynomial p K e (2 ^ l) D q, ⟨main_theorem_number_field_approximation_and_witt_vectors_2 p K _ _ e _ _ q ht' zero_character_bounded_denominator,
    coefficient_degree_bound_theorem p K _ _ e _ _ q hc ht',
    evaluation_vanishing_implies_resultant_bound_main p K σ ν ρ l y _ _ e (η none) (hη none).2 q ht' hw (hk none), ?_⟩,
    ?_, ?_⟩
  · exact trivial_base_case_concludes_iterative_bound p K ⟨bounded_height_framework_2.height_bound_implications.subalgebra_extension_existence.main_result_prime_field_3 p K bounded_height_framework_2.height_bound_implications.subalgebra_extension_existence.homogenized_polynomial_value,
      bounded_height_framework_2.height_bound_implications.subalgebra_extension_existence.main_result_char_p p K (bounded_height_framework_2.height_bound_implications.subalgebra_extension_existence.witt_vector_teichmuller_identity_for_all_primes p) bounded_height_framework_2.height_bound_implications.subalgebra_extension_existence.homogenized_polynomial_value,
      bounded_height_framework_2.height_bound_implications.subalgebra_extension_existence.main_result_char_p_field p K (bounded_height_framework_2.height_bound_implications.subalgebra_extension_existence.witt_vector_teichmuller_identity_for_all_primes p) bounded_height_framework_2.height_bound_implications.subalgebra_extension_existence.homogenized_polynomial_value⟩
      _ e l g _ _ _ q hg (by omega)
      (le_trans hg (by rw [hW, mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
      hc ht' hw h_analytic_factor
  · exact main_witt_vector_approximation p K σ ν ρ g δ l y e (η none) (hη none).2
      (fun v => (hη none).1 v) hg hρ q hc hw (hk none)
  · intro a ha
    have hpos : ∀ i, 0 < a (e.symm i) := fun i => (ha _).1
    let a' : Fin n → Fin B := fun i => ⟨a (e.symm i) - 1, by have := ha (e.symm i); omega⟩
    have ha' : (fun i => ((a' i : ℕ) + 1)) = a ∘ e.symm := by
      funext i
      simp only [a', Function.comp_apply]
      have := hpos i
      omega
    have aeval_vanishes : sys (some a') = witt_vector_polynomial_def hn (a ∘ e.symm) := by
      simp only [sys, wittpoly_option_case]
      rw [ha']
    have hp2 : 2 ^ l < p := by have := Nat.one_le_two_pow (n := l); omega
    have ha0 : (a (e.symm ⟨0, hn⟩) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hdvd
      have h1 := (ha (e.symm ⟨0, hn⟩)).1
      have h2 := (ha (e.symm ⟨0, hn⟩)).2
      have := Nat.le_of_dvd h1 hdvd
      omega
    intro I hI
    have key := p_adic_coefficient_support_bound p K (σ ⊕ ν) hn e (2 ^ l) D
      (W * p ^ 2 ^ l) (l - y - 4) a ha0 (η (some a'))
      (by intro A _ _ x v; have := (hη (some a')).2 A x v; rwa [aeval_vanishes] at this) q hc ht' hw
      (by
        intro b hb
        have := hk (some a') b
        rw [aeval_vanishes] at this
        refine this ?_
        obtain ⟨i, hi⟩ := hb
        refine ⟨i, ?_⟩
        have : (l - y - 4) * p ^ 2 ^ l + (y + 4) * p ^ 2 ^ l = l * p ^ 2 ^ l := by
          rw [← add_mul]; congr 1; omega
        omega) I hI
    have hnum := arithmetic_inequality_genus hn hg opaque_theorem_in_namespace_Y
    have h2 := Nat.mul_le_mul_right (p ^ 2 ^ l) hnum
    calc iterated_power_tower_bounded_height_finiteness p I () ≤ n * ((D + 1) * p ^ 2 ^ l) - (n - 1) * ((l - y - 4) * p ^ 2 ^ l) := by omega
      _ ≤ (l + g * (10 * g + 15 + y)) * p ^ 2 ^ l := by
        rw [← mul_assoc, ← mul_assoc, Nat.sub_le_iff_le_add]
        rw [add_mul] at h2
        simpa [hD, mul_comm, mul_assoc, mul_left_comm] using h2

end bounded_height_framework_2.witt_vector_valuation_filtration
