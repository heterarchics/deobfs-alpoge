import Proofs.symplectic_lattice_torsor
import Proofs.logheight_quartic_bound

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix Module Height

theorem nonvanishing_specialization_matrix_quadratic_forms {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (hM : Even M) (M₀ : M ≠ 0) :
    evaluate_quadratic_form M Ω ≠ 0 := fun e => nonvanishing_of_nonzero_coefficients h hM M₀ 0 (funext fun b => by
  rw [theta_shift_identity_matrix_quadratic_forms_2 h, sqrt_eight_lambda_eta, zero_add, show relation_data_fast_growing_bounds_algebraic _ _ = 0 from congrFun e b, mul_zero, Pi.zero_apply])

theorem computable_height_bound_matrix_quadratic_forms_3 : ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : theta_data_structure g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 → finrank ℚ L ≤ n → symmetric_positive_definite_imaginary W →
      bounded_height_representation_matrix_quadratic_forms n W → integral_factorization_condition z.Ω W k → logHeight z.y ≤ H n := by
  refine ⟨fun n => n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n)), by fun_prop, ?_⟩
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.linear_dependence_of_periods k₀ hM z.symm_implies hW
  obtain ⟨μ, μ₀, hμ⟩ := z.polarization_condition_dual_rational_subgroup
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => nonvanishing_specialization_matrix_quadratic_forms hW (M := 8) (by decide) (by decide) (funext fun b => by
    rw [eight_expansion hW, e, q, Pi.zero_apply, mul_zero])
  have infinite_place_coefficient_data := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := log_height_bound_via_cubic_decomposition (δ := extended_index_type_sieve_bilinear_intersection_axioms (Fin h) 2) (ε := extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • evaluate_quadratic_form (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero infinite_place_coefficient_data) (nonvanishing_specialization_matrix_quadratic_forms hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h) (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := fourth_power_sum_decomposition hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by omega, card _ _ _ (by omega) le_rfl two_pos]

theorem matrix_condition_transfer : computable_degree_bound_for_number_field := by
  obtain ⟨H, hH, bound⟩ := computable_height_bound_matrix_quadratic_forms_3
  refine ⟨fun n => 3 ^ (H (n + 8) + n), by fun_prop, ?_⟩
  rintro g h k n L _ z W hn k₀ hL hW ⟨L', _, i', w, κ, e, d, hw⟩ s
  exact z.period_matrix_height_bound (by decide) dvd_rfl (hL.trans le_add_self) ((bound g h k 8 (n + 8) L z W (by omega) k₀ (by decide)
    (hL.trans le_self_add) hW ⟨L', ‹_›, i', w, κ, e, d.trans le_self_add, hw.trans (Nat.cast_le.2 le_self_add)⟩
      s).trans (Nat.cast_le.2 le_self_add))

end matrix_quadratic_forms_2
