module
public import Proofs.hasse_derivative_char_p
public import Proofs.valuation_shift_bounds

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendence_cone_data k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

theorem artin_schreier_nonvanishing (hx : transcendental_separable_field_extension_valuation k x) (h : F) :
    x ^ (p - 1) + dual_derivation k x h ≠ 0 := by
  intro hsum
  have hneg : x ^ (p - 1) = dual_derivation k x (-h) := by
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left hsum
  have h1 := as_map_x_pow_p_minus_one p hx
  rw [hneg, hasse_derivative_of_formal_derivative_zero p hx] at h1
  exact zero_ne_one h1

theorem purely_inseparable_is_pth_power (hx : transcendental_separable_field_extension_valuation k x) {f : F} (hf : dual_derivation k x f = 0) :
    ∃ c : F, f = c ^ p := by
  have hp : p.Prime := Fact.out
  obtain ⟨c, hc, -⟩ := unique_pth_power_sum_representation p hx f
  have hD : ∀ i : ℕ, x * dual_derivation k x (x ^ i) = (i : F) * x ^ i := by
    intro i
    cases i with
    | zero => simp
    | succ n =>
      rw [Derivation.leibniz_pow, differential_at_tangent_vector_of_unit hx, nsmul_eq_mul, smul_eq_mul, mul_one,
        Nat.add_sub_cancel, pow_succ]
      push_cast
      ring
  have h_coeff_product : ∀ n : ℕ, (n : F) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hsum : x * dual_derivation k x f = ∑ i : Fin p, (((i : ℕ) : F) * c i) ^ p * x ^ (i : ℕ) := by
    conv_lhs => rw [hc]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, derivation_pth_power_zero p, smul_zero, add_zero, smul_eq_mul,
      mul_left_comm, hD, mul_pow, h_coeff_product]
    ring
  rw [hf, mul_zero] at hsum
  have house_zero_eq_zero_house_function_and_theta_polynomials : (0 : F) = ∑ i : Fin p, (fun _ : Fin p => (0 : F)) i ^ p * x ^ (i : ℕ) := by
    simp [zero_pow hp.ne_zero]
  have h_deg := (unique_pth_power_sum_representation p hx 0).unique hsum house_zero_eq_zero_house_function_and_theta_polynomials
  have hci : ∀ i : Fin p, (i : ℕ) ≠ 0 → c i = 0 := by
    intro i hi
    have h := congrFun h_deg i
    have kernel_nonzero : ((i : ℕ) : F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff F p]
      exact fun hdvd => hi (Nat.eq_zero_of_dvd_of_lt hdvd i.isLt)
    exact (mul_eq_zero.mp h).resolve_left kernel_nonzero
  refine ⟨c ⟨0, hp.pos⟩, ?_⟩
  rw [hc, Finset.sum_eq_single ⟨0, hp.pos⟩]
  · simp
  · intro i _ hi
    have hi' : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
    rw [hci i hi', zero_pow hp.ne_zero, zero_mul]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
