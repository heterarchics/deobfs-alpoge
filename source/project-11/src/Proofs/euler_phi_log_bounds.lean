import Proofs.empty_module_10

open MvPolynomial
open scoped BigOperators

namespace multivariate_polynomial_homogeneous.gaussian_degree_bounds.multivariable_degree_bounds
open bounded_height_framework

private lemma euler_phi_multiplicative {x y : ℕ} (h : x.Coprime y) :
    diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (x * y) = diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds x * diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds y := by
  unfold diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

private lemma euler_phi_positive (x : ℕ) : 0 < diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds x :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma log_abs_nat_eq_log {x : ℕ} (hx : 0 < x) : bounded_height_framework.negation_vector (x : ℤ) = Real.log x := by
  have : (1 : ℝ) ≤ x := by exact_mod_cast hx
  simp [bounded_height_framework.negation_vector, max_eq_right this]

private lemma log_monotone_bounds {x c : ℕ} (hx : 0 < x) (hxc : x ≤ c) :
    0 ≤ Real.log x ∧ Real.log x ≤ Real.log c := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) (by exact_mod_cast hxc)⟩

private lemma sum_log_weighted_monotone {r x w : ℕ} {u : Fin r → ℕ} (hx : 0 < x)
    (h : x = w * ∏ e, u e ^ ((e : ℕ) + 1)) :
    ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (u e) ≤ Real.log x := by
  have hw : 0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h; omega
  have hu : ∀ e, 0 < u e := fun e => Nat.pos_of_ne_zero fun h0 => by
    have : ∏ e, u e ^ ((e : ℕ) + 1) = 0 := Finset.prod_eq_zero (Finset.mem_univ e) (by simp [h0])
    rw [this, mul_zero] at h; omega
  have hx' : (x : ℝ) = w * ∏ e, (u e : ℝ) ^ ((e : ℕ) + 1) := by exact_mod_cast h
  have hu' : ∀ e, (u e : ℝ) ^ ((e : ℕ) + 1) ≠ 0 := fun e => pow_ne_zero _
      (by exact_mod_cast (hu e).ne')
  rw [hx', Real.log_mul (by exact_mod_cast hw.ne') (Finset.prod_ne_zero_iff.mpr fun e _ => hu' e),
    Real.log_prod fun e _ => hu' e]
  simp only [Real.log_pow]
  push_cast
  have : 0 ≤ Real.log w := Real.log_nonneg (by exact_mod_cast hw)
  linarith

theorem main_result_implication_to_construction : ideal_factorization_to_main_construction_implication := by
  intro hS j r m D N κ k a b c hj hr hDN sieve_nonzero_cond hk ha hab hcop habc hc delta_bound_hypothesis
  let x : Fin 3 → ℕ := ![a, b, c]
  have hx0 : x 0 = a := rfl
  have hx1 : x 1 = b := rfl
  have hx2 : x 2 = c := rfl
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hxpos : ∀ v, 0 < x v := by
    intro v; fin_cases v <;> simp [x] <;> omega
  have hxc : ∀ v, x v ≤ c := by
    intro v; fin_cases v <;> simp [x] <;> omega
  have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have h_pairwise_coprime : Pairwise fun v v' => (x v).Coprime (x v') := by
    intro v v' hvv'
    fin_cases v <;> fin_cases v' <;> simp [x] at hvv' ⊢ <;>
      first | exact hcop | exact hcop.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
  choose W U hWU h_witness_32 h_choose_2 using fun v => hS (x v) r (hxpos v) hr
  have h_u_divides_x : ∀ v e, U v e ∣ x v := fun v e => by
    rw [hWU v]
    exact Dvd.dvd.mul_left ((dvd_pow_self (U v e) (Nat.succ_ne_zero _)).trans
      (Finset.dvd_prod_of_mem (fun e : Fin r => U v e ^ ((e : ℕ) + 1)) (Finset.mem_univ e))) _
  have w_dvd_x : ∀ v, W v ∣ x v := fun v => by rw [hWU v]; exact dvd_mul_right _ _
  let cone_vector : variable_type_a r → ℕ := Sum.elim ![a, b] (Sum.elim W fun p => U p.1 p.2)
  have h_kappa_in_set : ∀ l, 0 < cone_vector l ∧ cone_vector l ≤ c := by
    rintro (i | v | ⟨v, e⟩)
    · fin_cases i
      · exact ⟨ha, show a ≤ c by omega⟩
      · exact ⟨hb, show b ≤ c by omega⟩
    · exact ⟨Nat.pos_of_dvd_of_pos (w_dvd_x v) (hxpos v),
        (Nat.le_of_dvd (hxpos v) (w_dvd_x v)).trans (hxc v)⟩
    · exact ⟨Nat.pos_of_dvd_of_pos (h_u_divides_x v e) (hxpos v),
        (Nat.le_of_dvd (hxpos v) (h_u_divides_x v e)).trans (hxc v)⟩
  have ring_equiv_mul_div_identity : ∀ l, bounded_height_framework.negation_vector (cone_vector l : ℤ) = Real.log (cone_vector l) := fun l => log_abs_nat_eq_log (h_kappa_in_set l).1
  have nonvanishing_log_representation : ∀ l, 0 ≤ Real.log (cone_vector l) ∧ Real.log (cone_vector l) ≤ Real.log c :=
    fun l => log_monotone_bounds (h_kappa_in_set l).1 (h_kappa_in_set l).2
  have u_pos_at_places : ∀ v e, 0 < U v e := fun v e => (h_kappa_in_set (.inr (.inr (v, e)))).1
  have h_log_height_eq_2 : ∀ v e, 0 ≤ Real.log (U v e) ∧ Real.log (U v e) ≤ Real.log c :=
    fun v e => nonvanishing_log_representation (.inr (.inr (v, e)))
  have l_pos : 0 < Real.log c := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
  have h_log_pos_3 : 0 < 4 * Real.log c := by linarith
  have z_sub_x_ne_zero : 8 ≤ (r + 2) ^ 3 * (N + 1) := calc
    8 = 2 ^ 3 := by norm_num
    _ ≤ (r + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
  have tk_plus_one_le : (4 : ℝ) ≤ k := by unfold auxiliary_degree_bound_diophantine_complexity_bounds at hk; exact_mod_cast (by omega : 4 ≤ k)
  let τ : variable_type_a r → ℝ := Sum.elim (fun i => Real.log (cone_vector (.inl i)) / (4 * Real.log c))
      fun _ => 1 / 4
  have hτ : ∀ l, 0 ≤ τ l ∧ bounded_height_framework.negation_vector (cone_vector l : ℤ) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4 := by
    intro l
    rw [ring_equiv_mul_div_identity]
    rcases l with i | l
    · simp only [τ, Sum.elim_inl]
      refine ⟨div_nonneg (nonvanishing_log_representation _).1 h_log_pos_3.le, (div_mul_cancel₀ _ h_log_pos_3.ne').ge, ?_⟩
      rw [div_le_iff₀ h_log_pos_3]; linarith [(nonvanishing_log_representation (.inl i)).2]
    · simp only [τ, Sum.elim_inr]
      exact ⟨by norm_num, by linarith [(nonvanishing_log_representation (.inr l)).2], le_rfl⟩
  have group_convolution_form : ∀ v, eval (fun l => (cone_vector l : ℤ)) (submodule_x r v) = x v := by
    intro v; fin_cases v <;> simp [submodule_x, cone_vector, x, ← habc]
  refine ⟨fun l => (cone_vector l : ℤ), τ, rfl, rfl, hτ, ?_, ?_⟩
  · intro v
    rw [corrected_polynomials, map_sub, group_convolution_form v, hWU v]
    simp [cone_vector]
  intro s hs
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  ·
    have hp0 : ∀ (v : Fin 3) (e : Fin r),
        eval (fun l => (cone_vector l : ℤ)) (choose_witness r 0 (.inl (v, e))) = (U v e : ℤ) := by
      intro v e; simp [choose_witness, cone_vector]
    have h_pos_log_nonneg : ∀ i : Fin 2, eval (fun l => (cone_vector l : ℤ)) (choose_witness r 0 (.inr i)) = 1 := by
      intro i; rw [show choose_witness r 0 (.inr i) = 1 from rfl]; simp
    have h_split_degree_zero : ∀ i : Fin 2, finsupp_of_map r m D κ 0 (.inr i) = 0 := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (⟨v, e⟩ | i)
      · rw [hp0, log_abs_nat_eq_log (u_pos_at_places v e)]
        refine ⟨?_, by exact_mod_cast u_pos_at_places v e, (h_log_height_eq_2 v e).2⟩
        show (e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) ≤ k
        have h1 : (e : ℕ) * D ≤ r * (N + 1) := Nat.mul_le_mul e.2.le (by omega)
        have h2 : r ≤ (r + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
        have h3 := Nat.mul_le_mul_right (N + 1) h2
        unfold auxiliary_degree_bound_diophantine_complexity_bounds at hk
        omega
      · rw [h_pos_log_nonneg, h_split_degree_zero]
        exact ⟨Nat.zero_le _, one_pos, by simpa [bounded_height_framework.negation_vector] using l_pos.le⟩
    · rintro (⟨v, e⟩ | i) (⟨v', e'⟩ | i') hff'
      · rw [hp0, hp0, Nat.isCoprime_iff_coprime]
        by_cases boolean_component_weight : v = v'
        · subst boolean_component_weight
          exact h_witness_32 v fun h => hff' (by rw [h])
        · exact Nat.Coprime.coprime_dvd_right (h_u_divides_x v' e')
            (Nat.Coprime.coprime_dvd_left (h_u_divides_x v e) (h_pairwise_coprime boolean_component_weight))
      · rw [h_pos_log_nonneg]; exact isCoprime_one_right
      · rw [h_pos_log_nonneg]; exact isCoprime_one_left
      · rw [h_pos_log_nonneg]; exact isCoprime_one_left
    · show 0 ≤ (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
      have two_d_le_n : (2 * D : ℝ) ≤ N := by exact_mod_cast hDN
      exact add_nonneg (mul_nonneg (add_nonneg (hτ _).1 (hτ _).1) (Nat.cast_nonneg _))
        (div_nonneg (by linarith) (by norm_num))
    · show (Real.log (a : ℕ) / (4 * Real.log c) + Real.log (b : ℕ) / (4 * Real.log c)) * D
          + ((N : ℝ) - 2 * D) / 4 + 1 / k ≤ _
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [h_split_degree_zero, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have log_height_bound : ∀ (v : Fin 3) (e : Fin r),
          (((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1)) * Real.log (U v e) /
              (4 * Real.log c)
            ≤ (finsupp_of_map r m D κ 0 (.inl (v, e)) : ℝ) *
              (bounded_height_framework.negation_vector (eval (fun l => (cone_vector l : ℤ)) (choose_witness r 0 (.inl (v, e)))) /
                  (4 * Real.log c)) := by
        intro v e
        rw [hp0, log_abs_nat_eq_log (u_pos_at_places v e)]
        have h' : (e : ℕ) * D ≤ ((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1)) + 4 * (m + 1) ^ 2 *
            ((e : ℕ) + 1) :=
          le_tsub_add
        have h'' : ((e : ℕ) : ℝ) * D ≤ (((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) : ℕ) : ℝ)
            + 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1) := by exact_mod_cast h'
        have hE : ((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1)
            ≤ (finsupp_of_map r m D κ 0 (.inl (v, e)) : ℝ) := by
          show _ ≤ (((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) : ℕ) : ℝ)
          linarith
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hE (div_nonneg (h_log_height_eq_2 v e).1 h_log_pos_3.le)
      refine le_trans ?_ (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun e _ => log_height_bound v e)
      have hident : ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 *
          (((e : ℕ) : ℝ) + 1))
            * Real.log (U v e) / (4 * Real.log c)
          = (D * ∑ v, ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (U v e)
            - 4 * ((m : ℝ) + 1) ^ 2 * ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (U v e))
            / (4 * Real.log c) := by
        simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => by ring
      rw [hident, le_div_iff₀ h_log_pos_3]
      have h_radical_log_add : Real.log (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (a * b * c)) = Real.log (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds a) + Real.log
          (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds b)
          + Real.log (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds c) := by
        have h := fun y => (Nat.cast_pos.mpr (euler_phi_positive y) : (0 : ℝ) < diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds y)
        rw [euler_phi_multiplicative (Nat.Coprime.mul_right hac.symm hbc.symm).symm,
            euler_phi_multiplicative hcop]
        push_cast
        rw [Real.log_mul (mul_pos (h a) (h b)).ne' (h c).ne', Real.log_mul (h a).ne' (h b).ne']
      have hS1 : (1 - 2 / (r : ℝ)) * (Real.log a + Real.log b + Real.log c) - Real.log
          (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (a * b * c))
          ≤ ∑ v, ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (U v e) := by
        have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h_choose_2 v
        rw [h_radical_log_add]
        simp only [Fin.sum_univ_three, hx0, hx1, hx2] at this ⊢
        linarith
      have hS2 : ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (U v e)
          ≤ Real.log a + Real.log b + Real.log c := by
        have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => sum_log_weighted_monotone (hxpos v) (hWU v)
        simp only [Fin.sum_univ_three, hx0, hx1, hx2] at this ⊢
        linarith
      have hla := log_monotone_bounds ha (by omega : a ≤ c)
      have hlb := log_monotone_bounds hb (by omega : b ≤ c)
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      have h_bound_31 : ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1) *
          (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r) := by
        exact_mod_cast sieve_nonzero_cond
      have e1 : ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1 + 6 * D / r) * (j * r)
          = ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1) * (j * r) + 6 * j * D := by
        field_simp
      have e2 : ((D : ℝ) / j + 2 * D) * (j * r) = r * D + 2 * D * (j * r) := by
        field_simp
      have hG : (N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1 + 6 * D / r ≤ D / j + 2 * D :=
        le_of_mul_le_mul_right (by rw [e1, e2]; exact h_bound_31) (mul_pos hj0 hr0)
      have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by positivity
      have p1 := mul_le_mul_of_nonneg_left hS1 hD0
      have p2 := mul_le_mul_of_nonneg_left delta_bound_hypothesis hD0
      have two_pow_le_ack_three := mul_le_mul_of_nonneg_left hS2 quadratic_form_real_part_nonnegativity
      have pow_four_le_two_pow := mul_le_mul_of_nonneg_left (add_le_add hla.2 hlb.2) quadratic_form_real_part_nonnegativity
      have primrec2_const_second := mul_le_mul_of_nonneg_left (add_le_add hla.2 hlb.2) (div_nonneg hD0 hr0.le)
      have hecke_Hv_satisfies_condition := mul_le_mul_of_nonneg_left hG l_pos.le
      have prime_bound : 4 * (Real.log c * (k : ℝ)⁻¹) ≤ Real.log c := calc
        4 * (Real.log c * (k : ℝ)⁻¹) ≤ k * (Real.log c * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right tk_plus_one_le (mul_nonneg l_pos.le (inv_nonneg.mpr (Nat.cast_nonneg _)))
        _ = Real.log c := by field_simp
      have eL : ((Real.log (a : ℕ) / (4 * Real.log c) + Real.log (b : ℕ) / (4 * Real.log c)) * D
          + ((N : ℝ) - 2 * D) / 4 + 1 / k) * (4 * Real.log c)
          = (Real.log a + Real.log b) * D + ((N : ℝ) - 2 * D) * Real.log c + 4 *
              (Real.log c * (k : ℝ)⁻¹) := by
        field_simp
      rw [eL]
      simp only [div_eq_mul_inv] at p1 p2 primrec2_const_second hecke_Hv_satisfies_condition
      linarith [p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, primrec2_const_second, hecke_Hv_satisfies_condition, prime_bound]
  ·
    have hp1 : ∀ i : Fin 2, eval (fun l => (cone_vector l : ℤ)) (choose_witness r 1 (.inr i)) = (x i.succ : ℤ) := by
      intro i; exact group_convolution_form _
    have eval_cone_eq_one : ∀ p : Fin 3 × Fin r, eval (fun l => (cone_vector l : ℤ)) (choose_witness r 1 (.inl p)) = 1 := by
      intro p; rw [show choose_witness r 1 (.inl p) = 1 from rfl]; simp
    have fourier_parity : ∀ p : Fin 3 × Fin r, finsupp_of_map r m D κ 1 (.inl p) = 0 := fun _ => rfl
    have hj_bound : ∀ i : Fin 2, finsupp_of_map r m D κ 1 (.inr i) = 3 * κ + 2 := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (p | i)
      · rw [eval_cone_eq_one, fourier_parity]
        exact ⟨Nat.zero_le _, one_pos, by simpa [bounded_height_framework.negation_vector] using l_pos.le⟩
      · rw [hp1, hj_bound, log_abs_nat_eq_log (hxpos _)]
        refine ⟨?_, by exact_mod_cast hxpos _, (log_monotone_bounds (hxpos _) (hxc _)).2⟩
        unfold auxiliary_degree_bound_diophantine_complexity_bounds at hk; omega
    · rintro (p | i) (p' | i') hff'
      · rw [eval_cone_eq_one]; exact isCoprime_one_left
      · rw [eval_cone_eq_one]; exact isCoprime_one_left
      · rw [eval_cone_eq_one]; exact isCoprime_one_right
      · rw [hp1, hp1, Nat.isCoprime_iff_coprime]
        exact h_pairwise_coprime fun h => hff' (by rw [Fin.succ_injective _ h])
    · show (0 : ℝ) ≤ (2 * κ + 1) / 2
      positivity
    · show ((2 : ℝ) * κ + 1) / 2 + 1 / k ≤ _
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      simp only [fourier_parity, hj_bound, hp1, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
      rw [log_abs_nat_eq_log (hxpos _), log_abs_nat_eq_log (hxpos _)]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hx1, hx2]
      have h_place_height : c ≤ b * b := by nlinarith
      have log_c_le_two_log_b : Real.log c ≤ 2 * Real.log b := by
        have : Real.log c ≤ Real.log ((b : ℝ) * b) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < c)) (by exact_mod_cast h_place_height)
        rw [Real.log_mul (by exact_mod_cast hb.ne') (by exact_mod_cast hb.ne')] at this
        linarith
      have eval_rename_sum_inr_eq_aeval_map : ((3 * κ + 2 : ℕ) : ℝ) * (Real.log b / (4 * Real.log c))
          + ((3 * κ + 2 : ℕ) : ℝ) * (Real.log c / (4 * Real.log c))
          = ((3 : ℝ) * κ + 2) * (Real.log b + Real.log c) / (4 * Real.log c) := by
        push_cast; ring
      rw [eval_rename_sum_inr_eq_aeval_map, le_div_iff₀ h_log_pos_3]
      have q_bracket_bound : 0 ≤ ((3 : ℝ) * κ + 2) * (2 * Real.log b - Real.log c) := mul_nonneg
          (by positivity) (by linarith)
      have pm_identity : Real.log c * (1 / k) ≤ Real.log c * (1 / 4) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) tk_plus_one_le) l_pos.le
      have ev_negation_identity : 0 ≤ (κ : ℝ) * Real.log c := mul_nonneg (Nat.cast_nonneg _) l_pos.le
      nlinarith [q_bracket_bound, pm_identity, ev_negation_identity]

end multivariate_polynomial_homogeneous.gaussian_degree_bounds.multivariable_degree_bounds
