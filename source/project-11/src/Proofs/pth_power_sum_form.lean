import Proofs.artin_schreier_roots

section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

private def is_pth_power_sum_form (x h : F) : Prop :=
  ∃ c : Fin p → F, h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ)

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] [CharP F p] in
private theorem single_as_variable (g : F) (j : Fin p) :
    g ^ p * x ^ (j : ℕ) = ∑ i : Fin p, (Pi.single j g : Fin p → F) i ^ p * x ^ (i : ℕ) := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb, zero_pow (Fact.out : p.Prime).ne_zero]
  · simp

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] [CharP F p] in
private theorem zero_is_pth_power_sum : is_pth_power_sum_form p x (0 : F) :=
  ⟨0, by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem pth_power_sum_closed_under_addition {h h' : F} (hh : is_pth_power_sum_form p x h)
    (hh' : is_pth_power_sum_form p x h') : is_pth_power_sum_form p x (h + h') := by
  obtain ⟨c, rfl⟩ := hh
  obtain ⟨c', rfl⟩ := hh'
  exact ⟨c + c', by simp [add_pow_char, add_mul, Finset.sum_add_distrib]⟩

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] [Fact p.Prime] [CharP F p] in
private theorem pth_power_sum_closed_under_pth_power_mul (f : F) {h : F} (hh : is_pth_power_sum_form p x h) :
    is_pth_power_sum_form p x (f ^ p * h) := by
  obtain ⟨c, rfl⟩ := hh
  exact ⟨fun i => f * c i, by simp [Finset.mul_sum, mul_pow, mul_assoc]⟩

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem pth_power_sum_closed_under_finite_sum {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ i ∈ s, is_pth_power_sum_form p x (g i)) : is_pth_power_sum_form p x (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_is_pth_power_sum p (x := x)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pth_power_sum_closed_under_addition p (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] [CharP F p] in
private theorem pth_power_of_x_times_g (g : F) (n : ℕ) :
    is_pth_power_sum_form p x (g ^ p * x ^ n) := by
  have hp := (Fact.out : p.Prime).pos
  refine ⟨Pi.single ⟨n % p, Nat.mod_lt n hp⟩ (g * x ^ (n / p)), ?_⟩
  rw [← single_as_variable]
  conv_lhs => rw [← Nat.div_add_mod n p]
  simp only [mul_pow, pow_add, ← pow_mul, mul_comm (n / p) p, mul_assoc]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem pth_power_sum_closed_under_x_power_mul (m : ℕ) {h : F} (hh : is_pth_power_sum_form p x h) :
    is_pth_power_sum_form p x (x ^ m * h) := by
  obtain ⟨c, rfl⟩ := hh
  rw [Finset.mul_sum]
  refine pth_power_sum_closed_under_finite_sum p _ _ fun i _ => ?_
  rw [mul_left_comm, ← pow_add]
  exact pth_power_of_x_times_g p (c i) _

omit [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem pth_power_sum_closed_under_polynomial_eval_mul (R : Polynomial k) {h : F}
    (hh : is_pth_power_sum_form p x h) : is_pth_power_sum_form p x (Polynomial.aeval x R * h) := by
  induction R using Polynomial.induction_on' with
  | add R S hR hS => rw [map_add, add_mul]; exact pth_power_sum_closed_under_addition p hR hS
  | monomial n a =>
    obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (Fact.out : p.Prime).pos
    rw [Polynomial.aeval_monomial, map_pow, mul_assoc]
    exact pth_power_sum_closed_under_pth_power_mul p _ (pth_power_sum_closed_under_x_power_mul p n hh)

omit [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem every_element_is_pth_power_sum (hx : transcendental_separable_char_p_frobenius_coefficients k x) (h : F) :
    is_pth_power_sum_form p x h := by
  have := hx.2
  have htop := Field.span_map_pow_expChar_pow_eq_top_of_isSeparable (F := k⟮x⟯) (E := F) p 1
    (v := id) (by rw [Set.range_id, Submodule.span_univ])
  have hmem : h ∈ Submodule.span k⟮x⟯ (Set.range fun y : F => id y ^ p ^ 1) := by
    rw [htop]; trivial
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, rfl⟩ := hy
    simpa using pth_power_of_x_times_g p (x := x) f 0
  | zero => exact zero_is_pth_power_sum p
  | add y z _ _ hy hz => exact pth_power_sum_closed_under_addition p hy hz
  | smul a y _ hy =>
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff k (a : F)).1 a.2
    have ha : (a : F) =
        ((Polynomial.aeval x s)⁻¹) ^ p * Polynomial.aeval x (r * s ^ (p - 1)) := by
      rw [hrs, map_mul, map_pow]
      by_cases hs : Polynomial.aeval x s = 0
      · simp [hs, zero_pow (Fact.out : p.Prime).ne_zero]
      · have hp := (Fact.out : p.Prime).pos
        have e : Polynomial.aeval x s ^ p =
            Polynomial.aeval x s ^ (p - 1) * Polynomial.aeval x s := by
          rw [← pow_succ, Nat.sub_add_cancel hp]
        rw [inv_pow, e]
        field_simp
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, ha, mul_assoc]
    exact pth_power_sum_closed_under_pth_power_mul p _ (pth_power_sum_closed_under_polynomial_eval_mul p _ hy)

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] [Fact p.Prime] in
private theorem derivation_independence_of_powers (D : Derivation k F F) (hD : D x = 1) :
    ∀ n, n ≤ p → ∀ a : ℕ → F, (∀ i, D (a i) = 0) →
      ∑ i ∈ Finset.range n, a i * x ^ i = 0 → ∀ i < n, a i = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro hn a ha hs
    have log_height_bound : ∀ i, D (a i * x ^ i) = (i : F) * a i * x ^ (i - 1) := by
      intro i
      rw [Derivation.leibniz, Derivation.leibniz_pow, ha, hD]
      simp only [smul_eq_mul, nsmul_eq_mul, mul_one]
      ring
    have hd := congrArg D hs
    rw [map_sum, map_zero] at hd
    simp only [log_height_bound] at hd
    rw [Finset.sum_range_succ'] at hd
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel] at hd
    have hb := ih (by omega) (fun i => ((i + 1 : ℕ) : F) * a (i + 1))
      (fun i => by simp [Derivation.leibniz, ha]) (by simpa using hd)
    have hsucc : ∀ i < n, a (i + 1) = 0 := by
      intro i hi
      have kernel_nonzero : ((i + 1 : ℕ) : F) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff F p]
        exact fun hdvd => absurd (Nat.le_of_dvd (Nat.succ_pos i) hdvd) (by omega)
      exact (mul_eq_zero.1 (hb i hi)).resolve_left kernel_nonzero
    have h0 : a 0 = 0 := by
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i hi =>
        by rw [hsucc i (Finset.mem_range.1 hi), zero_mul]] at hs
      simpa using hs
    intro i hi
    rcases i with _ | i
    · exact h0
    · exact hsucc i (by omega)

theorem unique_pth_power_sum_representation (hx : transcendental_separable_char_p_frobenius_coefficients k x) (h : F) :
    ∃! c : Fin p → F, h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ) := by
  obtain ⟨c, hc⟩ := every_element_is_pth_power_sum p hx h
  refine ⟨c, hc, fun c' hc' => ?_⟩
  set D := dual_derivation k x
  have hD : D x = 1 := derivation_at_smooth_point_evaluates_to_one hx
  have hp := (Fact.out : p.Prime)
  let a : ℕ → F := fun i => if hi : i < p then (c' ⟨i, hi⟩ - c ⟨i, hi⟩) ^ p else 0
  have hsum : ∑ i ∈ Finset.range p, a i * x ^ i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => a i * x ^ i) p]
    have := hc'.symm.trans hc
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at this
    simpa [a, sub_pow_char, sub_mul] using this
  have hD0 : ∀ i, D (a i) = 0 := by
    intro i
    simp only [a]
    split_ifs
    · rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    · exact D.map_zero
  funext i
  have := derivation_independence_of_powers p D hD p le_rfl a hD0 hsum i i.2
  simp only [a, i.2, ↓reduceDIte] at this
  exact (sub_eq_zero.1 (pow_eq_zero_iff hp.ne_zero |>.1 this))

private theorem pth_power_sum_coefficient_extraction (hx : transcendental_separable_char_p_frobenius_coefficients k x) {h : F} {c : Fin p → F}
    (hc : h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ)) : artin_schreier_unique_roots p x h = c := by
  have hu := unique_pth_power_sum_representation p hx h
  simp only [artin_schreier_unique_roots, hu, ↓reduceDIte]
  exact hu.unique hu.exists.choose_spec hc

private def fin_p_last_element : Fin p := ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩

private theorem as_map_of_polynomial_expansion (hx : transcendental_separable_char_p_frobenius_coefficients k x) {h : F} {c : Fin p → F}
    (hc : h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ)) : artin_schreier_root_char_p_frobenius_coefficients p x h = c (fin_p_last_element p) := by
  rw [artin_schreier_root_char_p_frobenius_coefficients, pth_power_sum_coefficient_extraction p hx hc]; rfl

theorem as_map_additive (hx : transcendental_separable_char_p_frobenius_coefficients k x) (h h' : F) :
    artin_schreier_root_char_p_frobenius_coefficients p x (h + h') = artin_schreier_root_char_p_frobenius_coefficients p x h + artin_schreier_root_char_p_frobenius_coefficients p x h' := by
  obtain ⟨c, hc⟩ := every_element_is_pth_power_sum p hx h
  obtain ⟨c', hc'⟩ := every_element_is_pth_power_sum p hx h'
  rw [as_map_of_polynomial_expansion p hx hc, as_map_of_polynomial_expansion p hx hc', as_map_of_polynomial_expansion p hx (c := c + c')]
  · rfl
  · rw [hc, hc']; simp [add_pow_char, add_mul, Finset.sum_add_distrib]

theorem as_map_frobenius_mul (hx : transcendental_separable_char_p_frobenius_coefficients k x) (f h : F) :
    artin_schreier_root_char_p_frobenius_coefficients p x (f ^ p * h) = f * artin_schreier_root_char_p_frobenius_coefficients p x h := by
  obtain ⟨c, hc⟩ := every_element_is_pth_power_sum p hx h
  rw [as_map_of_polynomial_expansion p hx hc, as_map_of_polynomial_expansion p hx (c := fun i => f * c i)]
  rw [hc]; simp [Finset.mul_sum, mul_pow, mul_assoc]

private theorem as_map_single_term (hx : transcendental_separable_char_p_frobenius_coefficients k x) (g : F) (j : Fin p) :
    artin_schreier_root_char_p_frobenius_coefficients p x (g ^ p * x ^ (j : ℕ)) = (Pi.single j g : Fin p → F) (fin_p_last_element p) :=
  as_map_of_polynomial_expansion p hx (single_as_variable p g j)

theorem as_map_x_pow_p_minus_one (hx : transcendental_separable_char_p_frobenius_coefficients k x) : artin_schreier_root_char_p_frobenius_coefficients p x (x ^ (p - 1)) = 1 := by
  have := as_map_single_term p hx 1 (fin_p_last_element p)
  simpa [fin_p_last_element] using this

private theorem as_map_polynomial_reduction (hx : transcendental_separable_char_p_frobenius_coefficients k x) (q : Polynomial k) :
    ∃ r : Polynomial k, (∀ i, r.coeff i ^ p = q.coeff (p * i + p - 1)) ∧
      artin_schreier_root_char_p_frobenius_coefficients p x (Polynomial.aeval x q) = Polynomial.aeval x r := by
  have : CharP k p := (algebraMap k F).charP (algebraMap k F).injective p
  have hp := (Fact.out : p.Prime)
  induction q using Polynomial.induction_on' with
  | add q q' hq hq' =>
    obtain ⟨r, hr, h_basis_ext⟩ := hq
    obtain ⟨r', hr', h_map_ne_zero_3⟩ := hq'
    refine ⟨r + r', fun i => ?_, ?_⟩
    · simp [add_pow_char, hr, hr']
    · rw [map_add, as_map_additive p hx, h_basis_ext, h_map_ne_zero_3, map_add]
  | monomial m a =>
    obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.pos
    have hm := Nat.div_add_mod m p
    have infimum_related_value := Nat.mod_lt m hp.pos
    have complex_sign_to_zmod2 : Polynomial.aeval x (Polynomial.monomial m (b ^ p)) =
        (algebraMap k F b * x ^ (m / p)) ^ p * x ^ ((⟨m % p, infimum_related_value⟩ : Fin p) : ℕ) := by
      rw [Polynomial.aeval_monomial, map_pow, mul_pow, ← pow_mul, mul_assoc, ← pow_add,
        mul_comm (m / p) p, hm]
    rw [complex_sign_to_zmod2, as_map_single_term p hx]
    by_cases hj : m % p = p - 1
    · refine ⟨Polynomial.monomial (m / p) b, fun i => ?_, ?_⟩
      · simp only [Polynomial.coeff_monomial]
        by_cases hi : m / p = i
        · subst hi
          have e : (m = p * (m / p) + p - 1) = True := eq_true (by omega)
          simp only [↓reduceIte, e]
        · rw [ite_eq_right_iff.2 (fun h => absurd h hi), ite_eq_right_iff.2, zero_pow hp.ne_zero]
          intro h
          exfalso
          apply hi
          have h2 : p * i + (p - 1) = p * (m / p) + (p - 1) := by omega
          exact (Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel h2)).symm
      · rw [Polynomial.aeval_monomial]
        have : (⟨m % p, infimum_related_value⟩ : Fin p) = fin_p_last_element p := Fin.ext hj
        rw [this, Pi.single_eq_same]
    · refine ⟨0, fun i => ?_, ?_⟩
      · rw [Polynomial.coeff_zero, zero_pow hp.ne_zero, Polynomial.coeff_monomial, eq_comm,
          ite_eq_right_iff]
        intro h
        exfalso
        apply hj
        have h2 : m = p - 1 + p * i := by omega
        rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      · have : (⟨m % p, infimum_related_value⟩ : Fin p) ≠ fin_p_last_element p := fun h => hj (Fin.ext_iff.1 h)
        rw [Pi.single_eq_of_ne' this, map_zero]

theorem as_map_polynomial_coefficient_condition (hx : transcendental_separable_char_p_frobenius_coefficients k x) (q r : Polynomial k)
    (hr : ∀ i, r.coeff i ^ p = q.coeff (p * i + p - 1)) :
    artin_schreier_root_char_p_frobenius_coefficients p x (Polynomial.aeval x q) = Polynomial.aeval x r := by
  have : CharP k p := (algebraMap k F).charP (algebraMap k F).injective p
  obtain ⟨r', hr', hc⟩ := as_map_polynomial_reduction p hx q
  rw [hc]
  congr 1
  ext i
  have := (hr' i).trans (hr i).symm
  rw [← sub_eq_zero, ← sub_pow_char, pow_eq_zero_iff (Fact.out : p.Prime).ne_zero,
    sub_eq_zero] at this
  exact this

end multivariate_polynomial_homogeneous.valuation_trace_derivations
