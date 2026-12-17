module
public import Mathlib.NumberTheory.ModularForms.DedekindEta

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.q_pochhammer_and_jacobi_theta3
open Complex Real

def q_pochhammer_infinite_product (q x : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1) * x)

variable {q : ℂ}

theorem q_pochhammer_summable (hq : ‖q‖ < 1) (x : ℂ) : Summable fun n : ℕ => ‖q ^ (n + 1) * x‖ := by
  have h := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖q‖ * ‖x‖)
  refine h.congr fun n => ?_
  rw [norm_mul, norm_pow, pow_succ]
  ring

theorem q_pochhammer_recurrence (hq : ‖q‖ < 1) (x : ℂ) : q_pochhammer_infinite_product q x = (1 - q * x) * q_pochhammer_infinite_product q (q * x) := by
  have hm : Multipliable fun n : ℕ => 1 - q ^ (n + 1) * (q * x) :=
    multipliable_one_sub_of_summable (f := fun n : ℕ => q ^ (n + 1) * (q * x)) (q_pochhammer_summable hq _)
  have e : (fun n : ℕ => 1 - q ^ (n + 1 + 1) * x) = fun n : ℕ => 1 - q ^ (n + 1) * (q * x) :=
    funext fun n => by ring
  unfold q_pochhammer_infinite_product
  rw [tprod_eq_zero_mul' (f := fun n : ℕ => 1 - q ^ (n + 1) * x) (by rw [e]; exact hm), zero_add, pow_one]
  congr 1
  exact tprod_congr fun n => by ring

theorem q_pochhammer_vanishing (hq : ‖q‖ < 1) (x : ℂ) : q_pochhammer_infinite_product q x = 0 ↔ ∃ n : ℕ, q ^ (n + 1) * x = 1 := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    refine tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -(q ^ (n + 1) * x)) (fun n => ?_) ?_ ?_
    · rw [← sub_eq_add_neg, sub_ne_zero]
      exact (hn n).symm
    · simpa using q_pochhammer_summable hq x
    · simpa [q_pochhammer_infinite_product, ← sub_eq_add_neg] using h
  · rintro ⟨n, hn⟩
    exact tprod_of_exists_eq_zero ⟨n, by rw [hn, sub_self]⟩

theorem q_pochhammer_differentiable (hq : ‖q‖ < 1) : Differentiable ℂ (q_pochhammer_infinite_product q) := by
  have hloc : HasProdLocallyUniformlyOn (fun n x => 1 + -(q ^ (n + 1) * x))
      (fun x => ∏' n : ℕ, (1 + -(q ^ (n + 1) * x))) Set.univ := by
    apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine (q_pochhammer_summable hq R).hasProdUniformlyOn_nat_one_add hK
      (.of_forall fun n x hx => ?_) fun n => by fun_prop
    rw [norm_neg, norm_mul, norm_mul]
    gcongr
    exact (hR x hx).trans (by simpa using le_abs_self R)
  have hd := hloc.differentiableOn (.of_forall fun s => by
    simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun _ _ => by fun_prop)) isOpen_univ
  intro x
  have := (hd x (Set.mem_univ x)).differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ x))
  simp only [← sub_eq_add_neg] at this
  exact this

def jacobi_theta3 (τ u : ℂ) : ℂ :=
  (cexp (-(π * I * u)) - cexp (π * I * u)) * q_pochhammer_infinite_product (cexp (2 * π * I * τ)) (cexp (2 * π * I * u)) *
    q_pochhammer_infinite_product (cexp (2 * π * I * τ)) (cexp (-(2 * π * I * u)))

variable {τ : ℂ}

theorem exp_2pi_i_tau_norm_lt_one (hτ : 0 < τ.im) : ‖cexp (2 * π * I * τ)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have := Real.pi_pos
  simp
  nlinarith

theorem jacobi_theta3_differentiable (hτ : 0 < τ.im) : Differentiable ℂ (jacobi_theta3 τ) := by
  have hd := q_pochhammer_differentiable (exp_2pi_i_tau_norm_lt_one hτ)
  refine Differentiable.mul (Differentiable.mul (by fun_prop) ?_) ?_
  · exact hd.comp (f := fun u : ℂ => cexp (2 * π * I * u)) (by fun_prop)
  · exact hd.comp (f := fun u : ℂ => cexp (-(2 * π * I * u))) (by fun_prop)

theorem exp_integer_linear_combination (u : ℂ) (m n : ℤ) :
    cexp (m * (π * I * u) + n * (π * I * τ)) = cexp (π * I * u) ^ m * cexp (π * I * τ) ^ n := by
  rw [Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul]

theorem jacobi_theta3_anti_periodicity_shift_one (u : ℂ) : jacobi_theta3 τ (u + 1) = -jacobi_theta3 τ u := by
  have h1 : cexp (-(π * I * (u + 1))) = -cexp (-(π * I * u)) := by
    rw [show -(π * I * (u + 1)) = -(π * I * u) - π * I by ring, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  have h2 : cexp (π * I * (u + 1)) = -cexp (π * I * u) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have h3 : cexp (2 * π * I * (u + 1)) = cexp (2 * π * I * u) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h4 : cexp (-(2 * π * I * (u + 1))) = cexp (-(2 * π * I * u)) := by
    rw [show -(2 * π * I * (u + 1)) = -(2 * π * I * u) - 2 * π * I by ring, Complex.exp_sub,
      Complex.exp_two_pi_mul_I, div_one]
  unfold jacobi_theta3
  rw [h1, h2, h3, h4]
  ring

theorem jacobi_theta3_quasi_periodic_u_plus_tau (hτ : 0 < τ.im) (u : ℂ) :
    jacobi_theta3 τ (u + τ) = -cexp (-2 * π * I * (u + τ / 2)) * jacobi_theta3 τ u := by
  have hq := exp_2pi_i_tau_norm_lt_one hτ
  have q_pair : cexp (2 * π * I * τ) * cexp (2 * π * I * u) = cexp (2 * π * I * (u + τ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hq_mem : cexp (2 * π * I * τ) * cexp (-(2 * π * I * (u + τ))) = cexp (-(2 * π * I * u)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hx := q_pochhammer_recurrence hq (cexp (2 * π * I * u))
  rw [q_pair] at hx
  have hy := q_pochhammer_recurrence hq (cexp (-(2 * π * I * (u + τ))))
  rw [hq_mem] at hy
  unfold jacobi_theta3
  rw [hx, hy]
  have e : ∀ (E : ℂ) (m n : ℤ), E = m * (π * I * u) + n * (π * I * τ) →
      cexp E = cexp (π * I * u) ^ m * cexp (π * I * τ) ^ n := fun E m n h => by rw [h, exp_integer_linear_combination]
  rw [e (-(π * I * (u + τ))) (-1) (-1) (by push_cast; ring), e (π * I * (u + τ)) 1 1 (by push_cast; ring),
    e (-(π * I * u)) (-1) 0 (by push_cast; ring), e (-(2 * π * I * u)) (-2) 0 (by push_cast; ring),
    e (2 * π * I * (u + τ)) 2 2 (by push_cast; ring), e (-2 * π * I * (u + τ / 2)) (-2) (-1) (by push_cast; ring)]
  have ha := Complex.exp_ne_zero (π * I * u)
  have hb := Complex.exp_ne_zero (π * I * τ)
  simp only [zpow_neg, zpow_one, zpow_zero, mul_one]
  field_simp
  ring

theorem jacobi_theta3_quasi_periodic_integer_tau (hτ : 0 < τ.im) (k : ℤ) (u : ℂ) :
    jacobi_theta3 τ (u + k * τ) = (k.negOnePow : ℂ) * cexp (-2 * π * I * k * (u + k * τ / 2)) * jacobi_theta3 τ u := by
  induction k using Int.induction_on generalizing u with
  | zero => simp
  | succ k ih =>
    rw [show u + ((k + 1 : ℤ) : ℂ) * τ = (u + (k : ℤ) * τ) + τ by push_cast; ring, jacobi_theta3_quasi_periodic_u_plus_tau hτ, ih,
      Int.negOnePow_succ]
    have hE : cexp (-2 * π * I * ((k + 1 : ℤ) : ℂ) * (u + ((k + 1 : ℤ) : ℂ) * τ / 2)) =
        cexp (-2 * π * I * (u + (k : ℤ) * τ + τ / 2)) * cexp (-2 * π * I * (k : ℤ) * (u + (k : ℤ) * τ / 2)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hE]
    push_cast
    ring
  | pred k ih =>
    have h := jacobi_theta3_quasi_periodic_u_plus_tau hτ (u + ((-k - 1 : ℤ) : ℂ) * τ)
    rw [show u + ((-k - 1 : ℤ) : ℂ) * τ + τ = u + ((-k : ℤ) : ℂ) * τ by push_cast; ring, ih] at h
    have hE : cexp (-2 * π * I * (u + ((-k - 1 : ℤ) : ℂ) * τ + τ / 2)) *
        cexp (-2 * π * I * ((-k - 1 : ℤ) : ℂ) * (u + ((-k - 1 : ℤ) : ℂ) * τ / 2)) =
        cexp (-2 * π * I * ((-k : ℤ) : ℂ) * (u + ((-k : ℤ) : ℂ) * τ / 2)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hs : ((-k - 1 : ℤ).negOnePow : ℂ) = -(((-k : ℤ).negOnePow : ℤ) : ℂ) := by
      rw [show (-k - 1 : ℤ) = -k - 1 from rfl, Int.negOnePow_sub, Int.negOnePow_one]
      push_cast
      ring
    apply mul_left_cancel₀ (Complex.exp_ne_zero (-2 * π * I * (u + ((-k - 1 : ℤ) : ℂ) * τ + τ / 2)))
    rw [hs]
    linear_combination h + (((-k : ℤ).negOnePow : ℤ) : ℂ) * jacobi_theta3 τ u * hE

theorem jacobi_theta3_double_shift (hτ : 0 < τ.im) (m k : ℤ) (u : ℂ) :
    jacobi_theta3 τ (u + (m + k * τ)) =
      ((m + k + m * k).negOnePow : ℂ) * cexp (-2 * π * I * k * (u + (m + k * τ) / 2)) * jacobi_theta3 τ u := by
  have hm : jacobi_theta3 τ (u + m) = (m.negOnePow : ℂ) * jacobi_theta3 τ u := by
    simpa using (show Function.Antiperiodic (jacobi_theta3 τ) 1 from jacobi_theta3_anti_periodicity_shift_one).add_int_mul_eq (x := u) m
  have hpi : cexp (-2 * π * I * k * (m / 2)) = (((m * k : ℤ).negOnePow : ℤ) : ℂ) := by
    rw [Int.cast_negOnePow ℂ, show -2 * π * I * k * (m / 2) = ((-(m * k) : ℤ) : ℂ) * (π * I) by push_cast; ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg, ← inv_zpow, inv_neg, inv_one]
  rw [← add_assoc, jacobi_theta3_quasi_periodic_integer_tau hτ, hm, Int.negOnePow_add, Int.negOnePow_add, Units.val_mul,
    Units.val_mul, Int.cast_mul, Int.cast_mul, ← hpi]
  have hE : cexp (-2 * π * I * k * (u + m + k * τ / 2)) =
      cexp (-2 * π * I * k * (u + (m + k * τ) / 2)) * cexp (-2 * π * I * k * (m / 2)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hE]
  ring

theorem exp_power_mul_exp_combine (n : ℕ) (v : ℂ) :
    cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * v) = cexp (2 * π * I * (((n + 1 : ℕ) : ℂ) * τ + v)) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem cexp_eq_one_iff_int {w : ℂ} (h : cexp (2 * π * I * w) = 1) : ∃ m : ℤ, w = m := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  exact ⟨m, mul_left_cancel₀ Complex.two_pi_I_ne_zero (by rw [hm]; ring)⟩

theorem lattice_zero_iff_lattice_membership (hτ : 0 < τ.im) (u : ℂ) : jacobi_theta3 τ u = 0 ↔ ∃ m k : ℤ, u = m + k * τ := by
  have hq := exp_2pi_i_tau_norm_lt_one hτ
  unfold jacobi_theta3
  simp only [mul_eq_zero, q_pochhammer_vanishing hq]
  constructor
  · rintro ((h | ⟨n, h⟩) | ⟨n, h⟩)
    · rw [sub_eq_zero] at h
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h.symm
      refine ⟨m, 0, mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
      linear_combination hm
    · rw [exp_power_mul_exp_combine] at h
      obtain ⟨m, hm⟩ := cexp_eq_one_iff_int h
      exact ⟨m, -(n + 1 : ℕ), by push_cast at hm ⊢; linear_combination hm⟩
    · rw [show -(2 * π * I * u) = 2 * π * I * -u by ring, exp_power_mul_exp_combine] at h
      obtain ⟨m, hm⟩ := cexp_eq_one_iff_int h
      exact ⟨-m, (n + 1 : ℕ), by push_cast at hm ⊢; linear_combination -hm⟩
  · rintro ⟨m, k, rfl⟩
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · rcases n with _ | n
      · left; left
        rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
        exact ⟨-m, by push_cast; ring⟩
      · right
        refine ⟨n, ?_⟩
        rw [show -(2 * π * I * (m + ((n + 1 : ℕ) : ℤ) * τ)) = 2 * π * I * -(m + ((n + 1 : ℕ) : ℤ) * τ) by ring,
          exp_power_mul_exp_combine, show ((n + 1 : ℕ) : ℂ) * τ + -((m : ℂ) + ((n + 1 : ℕ) : ℤ) * τ) = ((-m : ℤ) : ℂ) by
            push_cast; ring]
        exact Complex.exp_eq_one_iff.mpr ⟨-m, by ring⟩
    · rcases n with _ | n
      · left; left
        rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
        exact ⟨-m, by push_cast; ring⟩
      · left; right
        refine ⟨n, ?_⟩
        rw [exp_power_mul_exp_combine, show ((n + 1 : ℕ) : ℂ) * τ + ((m : ℂ) + ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) * τ) = ((m : ℤ) : ℂ) by
            push_cast; ring]
        exact Complex.exp_eq_one_iff.mpr ⟨m, by ring⟩

theorem sigma_deriv_nonzero_at_zero (hτ : 0 < τ.im) : deriv (jacobi_theta3 τ) 0 ≠ 0 := by
  have hq := exp_2pi_i_tau_norm_lt_one hτ
  set q := cexp (2 * π * I * τ)
  have hd := q_pochhammer_differentiable hq
  have hS : HasDerivAt (fun u : ℂ => cexp (-(π * I * u)) - cexp (π * I * u)) (-(2 * π * I)) 0 := by
    have h1 : HasDerivAt (fun u : ℂ => -(π * I * u)) (-(π * I)) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-(π * I))
    have h2 : HasDerivAt (fun u : ℂ => π * I * u) (π * I) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (π * I)
    convert h1.cexp.sub h2.cexp using 1
    simp
    ring
  have h1 : DifferentiableAt ℂ (fun u : ℂ => q_pochhammer_infinite_product q (cexp (2 * π * I * u))) 0 :=
    (hd.comp (f := fun u : ℂ => cexp (2 * π * I * u)) (by fun_prop)) 0
  have h2 : DifferentiableAt ℂ (fun u : ℂ => q_pochhammer_infinite_product q (cexp (-(2 * π * I * u)))) 0 :=
    (hd.comp (f := fun u : ℂ => cexp (-(2 * π * I * u))) (by fun_prop)) 0
  have H : HasDerivAt (jacobi_theta3 τ) _ 0 := (hS.fun_mul h1.hasDerivAt).fun_mul h2.hasDerivAt
  have hθ : deriv (jacobi_theta3 τ) 0 = -(2 * π * I) * q_pochhammer_infinite_product q 1 * q_pochhammer_infinite_product q 1 := by
    rw [H.deriv]
    simp [q]
  have h0 : q_pochhammer_infinite_product q 1 ≠ 0 := by
    rw [Ne, q_pochhammer_vanishing hq]
    rintro ⟨n, hn⟩
    have : ‖q ^ (n + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    rw [mul_one] at hn
    rw [hn, norm_one] at this
    exact lt_irrefl _ this
  rw [hθ]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.two_pi_I_ne_zero) h0) h0

end valuation_height_bounds_4.main_result_and_hypothesis_chain.q_pochhammer_and_jacobi_theta3
