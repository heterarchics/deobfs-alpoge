module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem map_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation_3 {a b d : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) Φ d) :
    (reduce_phi_mod_p p Φ).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) d := by
  intro m hm
  apply hΦ
  intro h0
  apply hm
  rw [reduce_phi_mod_p, coeff_map, h0, map_zero]

theorem specific_poly_weighted_homogeneous (a b : ℕ) (x : Fin 2 → ℤ) :
    IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (binomial_gap_polynomial a b x) (a * b) := by
  have h1 : IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (C (x 1 ^ a) * X 0 ^ b : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (x 1 ^ a)).mul
      ((isWeightedHomogeneous_X ℤ (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (0 : Fin 2)).pow b)
    convert this using 1
    simp [bounded_height_framework.diophantine_approximation_bounds_2.wt, mul_comm]
  have h2 : IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (C (x 0 ^ b) * X 1 ^ a : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (x 0 ^ b)).mul
      ((isWeightedHomogeneous_X ℤ (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (1 : Fin 2)).pow a)
    convert this using 1
    simp [bounded_height_framework.diophantine_approximation_bounds_2.wt]
  rw [binomial_gap_polynomial, ← mem_weightedHomogeneousSubmodule] at *
  exact Submodule.sub_mem _ h1 h2

theorem const_mul_preserves_weighted_bound {a b E w : ℕ} {g : mv_poly_ring_weighted_homogeneity_frobenius_approximation p} {f : poly_over_mv_poly p}
    (hg : g.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) w) (hf : weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b E f) :
    weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b (E + w) (Polynomial.C g * f) := by
  intro j
  rw [Polynomial.coeff_C_mul]
  obtain ⟨h1, h2⟩ := hf j
  by_cases hj : E < p * (a + b) * j
  · rw [h2 hj, mul_zero]
    exact ⟨fun d hd => (hd (by simp)).elim, fun _ => rfl⟩
  · refine ⟨?_, fun h => by omega⟩
    have := hg.mul h1
    convert this using 1
    omega

theorem below_degree_implies_vanishing {a b E : ℕ} (ha : 0 < a) {f : poly_over_mv_poly p} (hf : weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b E f) (hE : E < a) :
    twisted_derivative_operator p b f = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hc : ∀ j, j ≠ 0 → f.coeff j = 0 := by
    intro j hj
    apply (hf j).2
    have h1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have h2 : a + b ≤ p * (a + b) := Nat.le_mul_of_pos_left _ hp
    have h3 : p * (a + b) ≤ p * (a + b) * j := Nat.le_mul_of_pos_right _ h1
    omega
  have hfC : f = Polynomial.C (f.coeff 0) := by
    ext j : 1
    rw [Polynomial.coeff_C]
    split_ifs with h
    · subst h; rfl
    · exact hc j h
  have hq := (hf 0).1
  have hd : pderiv 0 (f.coeff 0) = 0 := by
    rw [(f.coeff 0).as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [pderiv_monomial]
    have hw := hq (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
    simp only [bounded_height_framework.diophantine_approximation_bounds_2.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul,
      mul_zero, Nat.sub_zero] at hw
    have h0 : m 0 = 0 := by
      rcases Nat.eq_zero_or_pos (m 0) with h | h
      · exact h
      · exfalso
        have : a ≤ m 0 * a := Nat.le_mul_of_pos_left a h
        omega
    simp [h0]
  have key : ∀ q : mv_poly_ring_weighted_homogeneity_frobenius_approximation p, pderiv 0 q = 0 → twisted_derivative_operator p b (Polynomial.C q) = 0 := by
    intro q zero_character_bounded_denominator
    rw [twisted_derivative_operator, Polynomial.sum_C_index (by simp), zero_character_bounded_denominator, Polynomial.derivative_C, mul_zero, sub_zero,
      Polynomial.monomial_zero_right]
  rw [hfC]
  exact key _ hd

private theorem iterate_reduce_E (hN : lev_and_derivation) {a b E : ℕ} {f : poly_over_mv_poly p} (hf : weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b E f) (k : ℕ) :
    weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b (E - k * a) ((twisted_derivative_operator p b)^[k] f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have e : E - (k + 1) * a = E - k * a - a := by rw [add_mul, one_mul, Nat.sub_sub]
    rw [e]
    exact (hN p a b (E - k * a) _ 0).1 ih

theorem iterate_operator_natDegree_nonincreasing (hN : lev_and_derivation) (b : ℕ) (f : poly_over_mv_poly p) (k : ℕ) :
    ((twisted_derivative_operator p b)^[k] f).natDegree ≤ f.natDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ((hN p 0 b 0 _ 0).2.1) ih

theorem iterate_operator_reduces_remainder (hI : step_down_one) {a b r : ℕ} {h : mv_poly_ring_weighted_homogeneity_frobenius_approximation p} {om Q : poly_over_mv_poly p} (hom : good_om_condition p a b h om)
    (hQ : coprime_factorization_condition p a b h om r Q) (k : ℕ) : coprime_factorization_condition p a b h om (r - k) ((twisted_derivative_operator p b)^[k] Q) := by
  induction k with
  | zero => simpa using hQ
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← Nat.sub_sub]
    exact hI p a b (r - k) h om _ hom ih

theorem eval_commutes_with_reduction_weighted_homogeneity_frobenius_approximation (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ) :
    eval (fun j => (x j : base_ring_p p)) (reduce_phi_mod_p p Φ) = ((eval x Φ : ℤ) : base_ring_p p) := by
  rw [reduce_phi_mod_p, eval_map]
  have := eval₂_comp_left (Int.castRingHom (base_ring_p p)) (RingHom.id ℤ) x Φ
  simpa [Function.comp_def] using this.symm

end

theorem main_theorem_under_all_hypotheses (h_frobenius_approx_2 : product_divides_delta_weighted_homogeneity_frobenius_approximation_3) (h_intro_57 : parameter_bounds_for_vanishing) (h_vanishing_exists : existence_of_vanishing_poly) (h_sum_vanishing_bound : sum_vanishing_bound)
    (h_frobenius_approx : from_weighted_homogeneity_frobenius_approximation) (h_step_down : step_down_one) (h_step_up_k : step_up_k) (h_nonzero_vanishing_3 : nonzero_vanishing_step) (h_lev_derivation : lev_and_derivation)
    (h_vanishing_condition_2 : base_vanishing_condition) (h_coprime_vanishing : coprime_vanishing) (h_relative_prime_eval : relative_prime_eval) (eval_const_poly_weighted : eval_constant_polynomial_weighted_homogeneity_frobenius_approximation) (const_coeff_cong : constant_coeff_congruence_weighted_homogeneity_frobenius_approximation) : main_vanishing_existence_weighted_homogeneity_frobenius_approximation := by
  intro p _ a b δ ν l m Φ x hΦ cone_satisfaction_2 hν p_ge_five hrel hdir hx
  have ha : 0 < a := hΦ.pos
  have hb : 0 < b := lt_of_lt_of_le hΦ.pos hΦ.le
  have hdvd : a * b ∣ δ := h_frobenius_approx_2 a b δ Φ hΦ
  have h_delta_in_p_2 : δ < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have uniform_height_bound_for_large_k : b < p := by have := hΦ.sigma_tendsto_at_top; omega
  have ab_lt_p : a * b < p := lt_of_le_of_lt (Nat.le_of_dvd (by have := hΦ.sigma_tendsto_at_top; omega) hdvd) h_delta_in_p_2
  have h_x_nonzero : ¬ (p : ℤ) ∣ x 0 * x 1 := fun h => hx (h.mul_right _)
  have phi_zero : reduce_phi_mod_p p Φ ≠ 0 := cone_satisfaction_2.1.ne_zero
  obtain ⟨T, E, delta_times_t_eq_zero, h_factorization_10, term_zfubxu⟩ := h_intro_57 a b δ ν p ha hΦ.le hΦ.frobenius_composition hΦ.sigma_tendsto_at_top hdvd hν p_ge_five
  obtain ⟨Q₁, hQ₁, h_aux_property, q1_nat_degree, h_indep_10⟩ :=
    h_vanishing_exists p a b δ E T ν l m Φ ha hb hΦ.frobenius_composition hdvd h_delta_in_p_2 hΦ.iso phi_zero hrel hdir h_factorization_10
  have derived_result := h_vanishing_condition_2 p a b δ Φ l m hΦ.iso hrel hdir
  have frobenius_composition_2 := h_coprime_vanishing p a b x ha hb hΦ.frobenius_composition ab_lt_p h_x_nonzero
  have h_main_bound_5 := h_relative_prime_eval p a b δ Φ x hΦ cone_satisfaction_2 h_delta_in_p_2 hx
  obtain ⟨i, le_one_plus_eta_times_lo, perm_avoiding_bound, h_bound_74⟩ : ∃ i, i ≤ p - 1 ∧
      coprime_factorization_condition p a b (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) (auxiliary_poly_b p b (binomial_gap_polynomial a b x)) i Q₁ ∧
      ∀ k, i < k → k ≤ p - 1 → ¬ coprime_factorization_condition p a b (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) (auxiliary_poly_b p b (binomial_gap_polynomial a b x)) k Q₁ := by
    classical
    let P : ℕ → Prop := fun k => coprime_factorization_condition p a b (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) (auxiliary_poly_b p b (binomial_gap_polynomial a b x)) k Q₁
    exact ⟨Nat.findGreatest P (p - 1), Nat.findGreatest_le _,
      Nat.findGreatest_spec (P := P) (Nat.zero_le _) (h_frobenius_approx p a b _ _ Q₁ frobenius_composition_2),
      fun k hk main_result_q_submodule_and_formal_series => Nat.findGreatest_is_greatest (P := P) hk main_result_q_submodule_and_formal_series⟩
  have h_t_upper_bound : T ≤ (δ + ν + 2) ^ 3 := by
    have : T ≤ 2 * δ * T := Nat.le_mul_of_pos_left T (by have := hΦ.sigma_tendsto_at_top; omega)
    omega
  have h_cd_positive : Q₁.natDegree < p := by
    have : (δ + ν + 2) ^ 3 ≤ (δ + ν + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h_d_eq_eval := h_sum_vanishing_bound p a b E Q₁.natDegree 2 ![reduce_phi_mod_p p Φ, reduce_phi_mod_p p (binomial_gap_polynomial a b x)]
    ![weighted_difference_poly p a b l m Φ, auxiliary_poly_b p b (binomial_gap_polynomial a b x)] ![δ, a * b] ![p * ν, i] Q₁ ha hb uniform_height_bound_for_large_k hQ₁ rfl h_cd_positive h_aux_property
    (Fin.forall_fin_two.mpr ⟨⟨map_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation_3 hΦ.iso, derived_result, h_indep_10⟩,
      ⟨map_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation_3 (specific_poly_weighted_homogeneous a b x), frobenius_composition_2, perm_avoiding_bound⟩⟩)
    (by
      intro s t hst
      fin_cases s <;> fin_cases t
      · exact absurd rfl hst
      · exact h_main_bound_5.symm
      · exact h_main_bound_5
      · exact absurd rfl hst)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h_d_eq_eval
  obtain ⟨hi1, h_sum_elim_comp⟩ := term_zfubxu Q₁.natDegree i q1_nat_degree h_d_eq_eval
  have hnot : ¬ coprime_factorization_condition p a b (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) (auxiliary_poly_b p b (binomial_gap_polynomial a b x)) (i + 1) Q₁ :=
    h_bound_74 (i + 1) (Nat.lt_succ_self i) (by omega)
  have hz := h_nonzero_vanishing_3 p a b E i x Q₁ ha hb hΦ.frobenius_composition ab_lt_p h_x_nonzero h_aux_property hi1 perm_avoiding_bound hnot
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ f : poly_over_mv_poly p, f = 0 → specialized_evaluation_weighted_homogeneity_frobenius_approximation p a b x f = 0 := by
    intro f hf
    have := eval_const_poly_weighted p a b x 0
    rw [map_zero, map_zero] at this
    rw [hf, this]
  have h_ia_le_e : i * a ≤ E := by
    by_contra hlt
    push_neg at hlt
    have hk : E / a < i := (Nat.div_lt_iff_lt_mul ha).mpr hlt
    have infimum_related_value : E - E / a * a < a := by
      have h1 := Nat.div_add_mod E a
      have h2 := Nat.mod_lt E ha
      rw [mul_comm] at h1
      omega
    have h0 : (twisted_derivative_operator p b)^[E / a + 1] Q₁ = 0 := by
      rw [Function.iterate_succ_apply']
      exact below_degree_implies_vanishing ha (iterate_reduce_E h_lev_derivation h_aux_property (E / a)) infimum_related_value
    have h_twisted_deriv_zero : twisted_derivative_operator p b 0 = 0 := by
      have h := (h_lev_derivation p a b 0 0 0).2.2.2
      simpa using h
    have : (twisted_derivative_operator p b)^[i] Q₁ = 0 := by
      have e : i = (i - (E / a + 1)) + (E / a + 1) := by omega
      rw [e, Function.iterate_add_apply, h0]
      exact Function.iterate_fixed h_twisted_deriv_zero _
    exact hz (house_zero_eq_zero_house_function_and_theta_polynomials _ this)
  refine ⟨Polynomial.C (reduce_phi_mod_p p Φ ^ i) * (twisted_derivative_operator p b)^[i] Q₁, E - i * a + i * δ, T, ?_, delta_times_t_eq_zero, ?_, ?_, ?_, ?_⟩
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (le_trans (iterate_operator_natDegree_nonincreasing h_lev_derivation b Q₁ i) q1_nat_degree)
  · have hw := (map_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation_3 (p := p) hΦ.iso).pow i
    rw [smul_eq_mul] at hw
    exact const_mul_preserves_weighted_bound hw (iterate_reduce_E h_lev_derivation h_aux_property i)
  · have e1 : i * (δ - a) + i * a = i * δ := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by have := hΦ.sigma_tendsto_at_top; omega)]
    have e : E - i * a + i * δ = E + i * (δ - a) := by omega
    rw [e]
    exact h_sum_elim_comp
  · have hip : i ≤ p * ν := le_trans (by omega) (Nat.le_mul_of_pos_right p hν)
    have h1 := iterate_operator_reduces_remainder h_step_down derived_result h_indep_10 i
    have h2 := h_step_up_k p a b (p * ν - i) i (reduce_phi_mod_p p Φ) 1 _ _ h1
    rwa [mul_one, Nat.sub_add_cancel hip] at h2
  · have hC : specialized_evaluation_weighted_homogeneity_frobenius_approximation p a b x (Polynomial.C (reduce_phi_mod_p p Φ ^ i)) ≠ 0 := by
      rw [eval_const_poly_weighted, map_pow, eval_commutes_with_reduction_weighted_homogeneity_frobenius_approximation]
      refine pow_ne_zero _ ?_
      rw [Ne, CharP.intCast_eq_zero_iff (base_ring_p p) p]
      exact fun h => hx (Dvd.dvd.mul_left h _)
    have hmul : specialized_evaluation_weighted_homogeneity_frobenius_approximation p a b x (Polynomial.C (reduce_phi_mod_p p Φ ^ i) * (twisted_derivative_operator p b)^[i] Q₁) =
        specialized_evaluation_weighted_homogeneity_frobenius_approximation p a b x (Polynomial.C (reduce_phi_mod_p p Φ ^ i)) * specialized_evaluation_weighted_homogeneity_frobenius_approximation p a b x ((twisted_derivative_operator p b)^[i] Q₁) := by
      simp only [specialized_evaluation_weighted_homogeneity_frobenius_approximation, map_mul]
    rw [hmul]
    exact mul_ne_zero hC hz

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
