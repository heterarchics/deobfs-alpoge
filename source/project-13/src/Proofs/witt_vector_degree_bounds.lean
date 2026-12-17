import Proofs.bounded_degree_submodule_filtration
import Proofs.witt_polynomial_jacobian
import Proofs.witt_vector_weight_valuation
import Proofs.witt_vector_filtration_12
import Proofs.witt_vector_filtration_15

namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V.four_distinct_indices bounded_height_framework.height_bound_implications.bounded_pole_structure valuation_weight_filtration
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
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

private lemma total_degree_bound_under_equiv {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n δ : ℕ}
    (e : σ ⊕ ν ≃ Fin n) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (hρ : ∀ i, (ρ i).totalDegree ≤ 2 ^ δ) (i : Fin n) : (variable_substitution_map_witt_vector_approximation_2 e ρ i).totalDegree ≤
        2 ^ δ := by
  unfold variable_substitution_map_witt_vector_approximation_2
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
  | none => variable_substitution_map_witt_vector_approximation_2 e ρ
  | some a => witt_vector_polynomial_def hn fun i => (a i : ℕ) + 1

private lemma arithmetic_inequality_genus {n g l y : ℕ} (hn : 0 < n) (hg : n ≤ g) (opaque_theorem_in_namespace_Y : y + 4 ≤ l) :
    n * (l + 10 * g + 10 + 1) ≤ (l + g * (10 * g + 15 + y)) + (n - 1) * (l - y - 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨t, ht⟩ : ∃ t, l = t + y + 4 := ⟨l - y - 4, by omega⟩
  subst ht
  rw [show t + y + 4 - y - 4 = t by omega]
  nlinarith

theorem main_theorem_chain_one_witt_vector_valuation_filtration_3_3 : main_theorem_chain_one_witt_vector_valuation_filtration_3_2 := by
  intro h_analyticity hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y B hν hg hρ hp hB opaque_theorem_in_namespace_Y hy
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
    · exact total_degree_bound_under_equiv e ρ hρ i
    · exact (frobenius_lift_total_degree_le_one (p := p) (K := K) hn (fun i => (a i : ℕ) + 1) i).trans
        Nat.one_le_two_pow
  choose η hη using fun o => hinv p K n (2 ^ l) (2 ^ δ) (sys o) (h_aeval_eq_zero o)
  have hΔ : ∀ o, (witt_jacobian_determinant_constant_coeff (p := p) (sys o)).totalDegree ≤ n * 2 ^ δ :=
    fun o => witt_vector_total_degree_bound _ (h_aeval_eq_zero o)
  have sieve_card_bound := doubly_exponential_bound g δ l y n B hg hB (by nlinarith)
  have n_d1_card_le_g2 : Fintype.card (Option (Fin n → Fin B)) = B ^ n + 1 := by
    simp [Fintype.card_option]
  obtain ⟨q, zero_character_bounded_denominator, hc, ht, hw, h_analytic_factor, hk⟩ := main_existence_theorem_witt_vector_valuation_filtration_3 p K h_analyticity n l y g (2 ^ δ)
    (Option (Fin n → Fin B)) (fun o => witt_jacobian_determinant_constant_coeff (p := p) (sys o)) η
    (fun o v => (hη o).1 v) hΔ hn hg hp (by rw [n_d1_card_le_g2]; exact sieve_card_bound)
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (weight_exponent p i) b ≤ D * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨frobenius_lift_polynomial p K e (2 ^ l) D q, ⟨main_theorem_number_field_approximation_and_witt_vectors_2 p K _ _ e _ _ q ht' zero_character_bounded_denominator,
    coefficient_degree_bound_theorem p K _ _ e _ _ q hc ht',
    vanishing_implies_rank_bound_number_field_approximation_and_witt_vectors_3 p K σ ν ρ l y _ _ e (η none) (hη none).2 q ht' hw (hk none), ?_⟩,
    ?_, ?_⟩
  · exact trivial_base_case_concludes_iterative_bound p K ⟨bounded_height_framework.height_bound_implications.subalgebra_extension_existence.base_case_from_eval_identity_for_fields p K bounded_height_framework.height_bound_implications.subalgebra_extension_existence.weighted_polynomial_evaluation_identity_holds,
      bounded_height_framework.height_bound_implications.subalgebra_extension_existence.inductive_step_from_witt_and_eval p K (bounded_height_framework.height_bound_implications.subalgebra_extension_existence.teichmuller_coefficient_identity_for_primes p) bounded_height_framework.height_bound_implications.subalgebra_extension_existence.weighted_polynomial_evaluation_identity_holds,
      bounded_height_framework.height_bound_implications.subalgebra_extension_existence.main_theorem_char_p_3 p K (bounded_height_framework.height_bound_implications.subalgebra_extension_existence.teichmuller_coefficient_identity_for_primes p) bounded_height_framework.height_bound_implications.subalgebra_extension_existence.weighted_polynomial_evaluation_identity_holds⟩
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
    calc level_weight p I () ≤ n * ((D + 1) * p ^ 2 ^ l) - (n - 1) * ((l - y - 4) * p ^ 2 ^ l) := by omega
      _ ≤ (l + g * (10 * g + 15 + y)) * p ^ 2 ^ l := by
        rw [← mul_assoc, ← mul_assoc, Nat.sub_le_iff_le_add]
        rw [add_mul] at h2
        simpa [hD, mul_comm, mul_assoc, mul_left_comm] using h2

end bounded_height_framework.witt_vector_valuation_filtration

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

namespace matrix_proportionality

variable {K S σ : Type} [Field K] [CommRing S] [Algebra K S]

private def valuation_ideal_filter (Φ : ℤ → Submodule K S) (ω : σ → ℤ) (h1 : (1 : S) ∈ Φ 0)
    (hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (MvPolynomial σ S) where
  F d :=
    { carrier := {f | ∀ I, f.coeff I ∈ Φ (Finsupp.weight ω I + d)}
      add_mem' := fun {a b} ha hb I => by
        have e : (a + b).coeff I = a.coeff I + b.coeff I := by simp
        rw [e]
        exact add_mem (ha I) (hb I)
      zero_mem' := fun I => by simp
      neg_mem' := fun ha I => by rw [coeff_neg]; exact neg_mem (ha I) }
  one I := by
    classical
    rw [coeff_one]
    split_ifs with h
    · subst h
      simpa using h1
    · exact zero_mem _
  mul {x y a b} ha hb I := by
    classical
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    have hq' : q.1 + q.2 = I := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    have h := hmul _ _ (Submodule.mul_mem_mul (ha q.1) (hb q.2))
    rw [← hq', map_add]
    convert h using 2
    ring

private theorem filtered_submodule_mem_iff_witt_filtered_submodule {Φ : ℤ → Submodule K S} {ω : σ → ℤ} {h1 : (1 : S) ∈ Φ 0}
    {hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)} {d : ℤ} {f : MvPolynomial σ S} :
    f ∈ (valuation_ideal_filter Φ ω h1 hmul).F d ↔ ∀ I, f.coeff I ∈ Φ (Finsupp.weight ω I + d) :=
  Iff.rfl

private theorem filtered_submodule_monotone_witt_filtered_submodule {Φ : ℤ → Submodule K S} (hΦ : Monotone Φ) (ω : σ → ℤ)
    (h1 : (1 : S) ∈ Φ 0) (hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)) :
    Monotone (valuation_ideal_filter Φ ω h1 hmul).F := fun d e hde f hf I =>
  hΦ (by linarith) (filtered_submodule_mem_iff_witt_filtered_submodule.mp hf I)

private theorem filtered_submodule_prod_mem {R ι : Type} [CommRing R] (Ψ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant R) (t : Finset ι) (f : ι → R)
    (d : ι → ℤ) (h : ∀ i ∈ t, f i ∈ Ψ.F (d i)) : ∏ i ∈ t, f i ∈ Ψ.F (∑ i ∈ t, d i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Ψ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Ψ.mul (h i (Finset.mem_insert_self _ _))
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

private theorem witt_vector_filtration_coeff_iff {p : ℕ} {Φ : ℤ → Submodule K S} {ω : σ → ℤ} {h1 : (1 : S) ∈ Φ 0}
    {hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)} {m : ℕ} {γ : ℤ} {a : WittVector p (MvPolynomial σ S)} :
    bounded_height_framework.height_bound_implications.bounded_pole_structure.witt_vector_coefficient_in_filter p (valuation_ideal_filter Φ ω h1 hmul) 2 (-γ) m a ↔
      ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j)) := by
  refine forall₂_congr fun j _ => ?_
  rw [filtered_submodule_mem_iff_witt_filtered_submodule]
  refine forall_congr' fun I => ?_
  rw [show Finsupp.weight ω I + (-γ + ((2 : ℕ) : ℤ) * j) * (p : ℤ) ^ j
      = Finsupp.weight ω I - p ^ j * (γ - 2 * j) by push_cast; ring]

end matrix_proportionality

open matrix_proportionality in
theorem mvpolynomial_variable_map : matrix_proportionality := by
  intro p _ m K S κ _ _ _ _ Φ ω hΦ h1 hmul N
  rcases subsingleton_or_nontrivial S with hS | hS
  · have cubic_diophantine_bound_for_helper_fn : ∀ (x : S) d, x ∈ Φ d := fun x d => by
      rw [Subsingleton.elim x 0]
      exact zero_mem _
    exact ⟨fun _ _ _ _ _ => ⟨fun _ _ _ => cubic_diophantine_bound_for_helper_fn _ _, fun _ _ _ => cubic_diophantine_bound_for_helper_fn _ _⟩,
      fun _ _ _ _ _ _ => fun _ _ _ => cubic_diophantine_bound_for_helper_fn _ _, fun _ _ _ _ _ _ => cubic_diophantine_bound_for_helper_fn _ _⟩
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  set weighted_degree_bound := valuation_ideal_filter Φ ω h1 hmul
  obtain ⟨Ψ, -, hΨ⟩ := (bounded_height_framework.height_bound_implications.bounded_pole_structure.witt_vector_main_result_3 p (computable_with_exp_bound S fun _ : κ => m + 1) weighted_degree_bound 2 m
    (filtered_submodule_monotone_witt_filtered_submodule hΦ ω h1 hmul)).1
  have hN : ∀ γ a, N γ a ↔ a ∈ Ψ.F (-γ) := fun γ a => by
    rw [hΨ, witt_vector_filtration_coeff_iff]
  refine ⟨fun γ a b ha hb => ⟨?_, ?_⟩, fun γ γ' a b ha hb => ?_, fun ι γ η hη I' I => ?_⟩
  · rw [hN] at ha hb ⊢
    exact add_mem ha hb
  · rw [hN] at ha ⊢
    exact neg_mem ha
  · rw [hN] at ha hb ⊢
    rw [neg_add]
    exact Ψ.mul ha hb
  · have hmem : ∀ v ∈ I'.support, ((η v.1.1).coeff v.1.2) ^ I' v ∈
        weighted_degree_bound.F (I' v * -((p : ℤ) ^ v.1.2 * (γ v.1.1 - 2 * v.1.2))) := by
      intro v _
      refine weighted_degree_bound.pow ?_ _
      rw [filtered_submodule_mem_iff_witt_filtered_submodule]
      intro J
      have := hη v.1.1 v.1.2 (Nat.lt_succ_iff.mp v.2) J
      convert this using 2
      ring
    have h := filtered_submodule_mem_iff_witt_filtered_submodule.mp (filtered_submodule_prod_mem weighted_degree_bound I'.support _ _ hmem) I
    have e : ev K (fun _ : ι => m + 1) η (monomial I' (1 : K))
        = ∏ v ∈ I'.support, ((η v.1.1).coeff v.1.2) ^ I' v := by
      simp [ev, aeval_monomial, Finsupp.prod]
    rw [e]
    convert h using 2
    rw [sub_eq_add_neg]
    congr 1
    rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [nsmul_eq_mul]
    ring

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial

variable {K : Type} [Field K]

private abbrev aeval_shift {σ : Type} (a : σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun l => C (a l) + X l

private def extract_monomial_coeff {n : ℕ} (β : Fin n →₀ ℕ) (q : Polynomial (MvPolynomial (Fin n) K)) :
    Polynomial K :=
  ∑ j ∈ q.support, Polynomial.monomial j ((q.coeff j).coeff β)

private theorem extract_coeff_spec {n : ℕ} (β : Fin n →₀ ℕ)
    (q : Polynomial (MvPolynomial (Fin n) K)) (j : ℕ) :
    (extract_monomial_coeff β q).coeff j = (q.coeff j).coeff β := by
  classical
  simp only [extract_monomial_coeff, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.mem_support_iff, not_not] at h
    rw [h]
    rfl

private theorem extract_additive {n : ℕ} (β : Fin n →₀ ℕ)
    (p q : Polynomial (MvPolynomial (Fin n) K)) :
    extract_monomial_coeff β (p + q) = extract_monomial_coeff β p + extract_monomial_coeff β q := by
  ext j
  simp [extract_coeff_spec]

private theorem extract_monomial {n : ℕ} (β : Fin n →₀ ℕ) (j : ℕ) (r : MvPolynomial (Fin n) K) :
    extract_monomial_coeff β (Polynomial.monomial j r) = Polynomial.monomial j (r.coeff β) := by
  ext k
  rw [extract_coeff_spec, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
  split_ifs <;> simp

private theorem extract_taylor_commute {n : ℕ} (β : Fin n →₀ ℕ) (c : K)
    (q : Polynomial (MvPolynomial (Fin n) K)) :
    extract_monomial_coeff β (Polynomial.taylor (C c) q) = Polynomial.taylor c (extract_monomial_coeff β q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, extract_additive, extract_additive, hp, hq, map_add]
  | monomial j r =>
    rw [extract_monomial, Polynomial.taylor_monomial, Polynomial.taylor_monomial]
    ext k
    have house_pow_le_pow_house : (Polynomial.X + Polynomial.C (C c) : Polynomial (MvPolynomial (Fin n) K)) ^ j =
        ((Polynomial.X + Polynomial.C c) ^ j).map (C : K →+* MvPolynomial (Fin n) K) := by
      simp [Polynomial.map_pow]
    rw [extract_coeff_spec, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, house_pow_le_pow_house,
      Polynomial.coeff_map, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

private theorem fin_succ_equiv_aeval_compat {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K) (c : K)
    (a : Fin n → K) :
    finSuccEquiv K n (aeval_shift (Fin.cons c a : Fin (n + 1) → K) f) =
      Polynomial.taylor (C c) ((finSuccEquiv K n f).map (aeval_shift a).toRingHom) := by
  induction f using MvPolynomial.induction_on with
  | C x => simp [finSuccEquiv_apply, Polynomial.taylor_C, algebraMap_eq]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.taylor_mul, hp]
    refine congrArg (HMul.hMul _) ?_
    induction i using Fin.cases with
    | zero => simp [Polynomial.taylor_X, add_comm, finSuccEquiv_apply]
    | succ j => simp [Polynomial.taylor_C, finSuccEquiv_apply]

private theorem finsupp_cons_degree_witt_vector_valuation_filtration_3 {n : ℕ} (k : ℕ) (β : Fin n →₀ ℕ) :
    (Finsupp.cons k β).degree = k + β.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  simp

private theorem schwartz_zippel_vanishes (A : Finset K) (n : ℕ) : ∀ (d t : ℕ) (f : MvPolynomial (Fin n) K),
    f.totalDegree ≤ d → n * d < A.card * t →
    (∀ a : Fin n → K, (∀ l, a l ∈ A) → ∀ b ∈ (aeval_shift a f).support, t ≤ b.degree) → f = 0 := by
  induction n with
  | zero =>
    intro d t f _ hdt add_order_eq_n
    have ht : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · simp [h] at hdt
      · exact h
    by_contra hf
    have hx : f.coeff 0 ≠ 0 := by
      intro h0
      apply hf
      rw [eq_C_of_isEmpty f, h0, map_zero]
    have h0 : (0 : Fin 0 →₀ ℕ) ∈ (aeval_shift (fun l => l.elim0) f).support := by
      rw [eq_C_of_isEmpty f]
      simpa [aeval_shift] using hx
    have := add_order_eq_n (fun l => l.elim0) (fun l => l.elim0) 0 h0
    simp at this
    omega
  | succ n ih =>
    intro d t f total_coeff_degree hdt add_order_eq_n
    by_contra hf
    set P := finSuccEquiv K n f with h_p_def
    have hP : P ≠ 0 := fun h => hf ((finSuccEquiv K n).injective (by rw [map_zero]; exact h))
    set e := P.natDegree with he
    have hg : P.coeff e ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have independent_on_Z : (P.coeff e).totalDegree + e ≤ f.totalDegree :=
      totalDegree_coeff_finSuccEquiv_add_le f e hg
    have h_num_ne_zero : 0 < A.card := by
      rcases Nat.eq_zero_or_pos A.card with h | h
      · simp [h] at hdt
      · exact h
    set q := e / A.card with hq
    apply hg
    refine ih (d - e) (t - q) (P.coeff e) (by omega) ?_ ?_
    · have h1 : A.card * q ≤ e := Nat.mul_div_le e A.card
      have h2 : n * (d - e) ≤ n * d := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : A.card * (t - q) = A.card * t - A.card * q := mul_tsub _ _ _
      have h4 : (n + 1) * d = n * d + d := by ring
      omega
    · intro a ha β hβ
      by_contra hlt
      rw [not_le] at hlt
      set s := β.degree with hs
      set Q := P.map (aeval_shift a).toRingHom with hQ
      set h := extract_monomial_coeff β Q with hh
      have hcoeff : ∀ j, h.coeff j = (aeval_shift a (P.coeff j)).coeff β := by
        intro j
        rw [hh, extract_coeff_spec, hQ, Polynomial.coeff_map]
        rfl
      have kernel_nonzero : h ≠ 0 := by
        intro h0
        have := hcoeff e
        rw [h0, Polynomial.coeff_zero] at this
        exact (mem_support_iff.mp hβ) this.symm
      have h_deriv_degree_le : h.natDegree ≤ e := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hN), map_zero]
        rfl
      have h_nonzero_conductor : ∀ c ∈ A, t - s ≤ h.rootMultiplicity c := by
        intro c hc
        rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
        refine Polynomial.le_natTrailingDegree ((Polynomial.taylor_eq_zero _ _).not.mpr kernel_nonzero) ?_
        intro k hk
        rw [hh, ← extract_taylor_commute, extract_coeff_spec, hQ, ← fin_succ_equiv_aeval_compat,
          finSuccEquiv_coeff_coeff]
        by_contra transition_matrix_existence
        have existence_special_eigenvector : ∀ l, (Fin.cons c a : Fin (n + 1) → K) l ∈ A := by
          intro l
          induction l using Fin.cases with
          | zero => simpa using hc
          | succ j => simpa using ha j
        have := add_order_eq_n _ existence_special_eigenvector (Finsupp.cons k β) (mem_support_iff.mpr transition_matrix_existence)
        rw [finsupp_cons_degree_witt_vector_valuation_filtration_3] at this
        omega
      have hroots : (t - s) • A.val ≤ h.roots := by
        classical
        rw [Multiset.le_iff_count]
        intro c
        rw [Multiset.count_nsmul, Polynomial.count_roots]
        by_cases hc : c ∈ A
        · rw [Multiset.count_eq_one_of_mem A.nodup hc, mul_one]
          exact h_nonzero_conductor c hc
        · rw [Multiset.count_eq_zero.mpr hc, mul_zero]
          exact Nat.zero_le _
      have hcard := (Multiset.card_le_card hroots).trans (Polynomial.card_roots' h)
      rw [Multiset.card_nsmul, Finset.card_val] at hcard
      have hle : t - s ≤ q := (Nat.le_div_iff_mul_le h_num_ne_zero).mpr (by omega)
      omega

theorem schwarz_lemma_type_result : polynomial_vanishing_criterion_witt_vector_valuation_filtration_3_3 := by
  intro K ι _ _ A d t f total_coeff_degree hdt add_order_eq_n
  classical
  let σ := Fintype.equivFin ι
  have key := schwartz_zippel_vanishes A (Fintype.card ι) d t (rename σ f)
    ((totalDegree_rename_le _ _).trans total_coeff_degree) hdt ?_
  · exact rename_injective σ σ.injective (by rw [key, map_zero])
  · intro a ha b hb
    have hshift : aeval_shift a (rename σ f) = rename σ (aeval_shift (fun l => a (σ l)) f) := by
      simp only [aeval_shift, aeval_rename]
      rw [← AlgHom.comp_apply, comp_aeval]
      exact congrArg (fun g => aeval g f) (funext fun l => by simp [rename_X])
    rw [hshift, support_rename_of_injective σ.injective] at hb
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    rw [Finsupp.degree_mapDomain]
    exact add_order_eq_n _ (fun l => ha _) b' hb'

end bounded_height_framework.witt_vector_valuation_filtration

end
