import Proofs.pairing_cardinality_lattice
import Proofs.power_series_bounds

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix

open multivariable_power_series_bounds

variable {g N M : ℕ} {a : V (Fin g)} {χ : connected_decomposition_group_action (Fin g) 2 → connected_decomposition_group_action (Fin g) M} {γ : equivalence_transform_data (Fin g)}

private theorem gauss_sum_vanishing_matrix_quadratic_forms (hP : theta_quasi_periodicity_matrix_quadratic_forms_2) (hE : theta_spanning_condition) (hM : M ≠ 0) (h₂ : Even M)
    (ha : congruent_mod_lattice_matrix_quadratic_forms_2 M a 0) (j : Option (Fin g)) : bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)} (2 * g + 2)
      fun ξ => j.elim 1 (fun _ => (M : ℂ)) * γ.phase_weighted_matrix_entry_matrix_quadratic_forms_2 (scaled_symmetric_matrix M ξ) a j := by
  obtain ⟨b, η, h₁, h₃⟩ := γ.gamma_eigenvalue_decomposition hP hM h₂ ha
  refine ((hE g M b j).bounded_mul_const (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * M, by omega, h₁⟩)).congr fun ξ hξ => ?_
  rw [h₃ _ hξ, mul_left_comm]

private theorem finite_order_of_symmetric_ratio (hM : M ≠ 0) {a' : V (Fin g)} (ha : congruent_mod_lattice_matrix_quadratic_forms_2 M a 0) (ha' : congruent_mod_lattice_matrix_quadratic_forms_2 M a' 0) :
    IsOfFinOrder (ex (sym a' a)) := by
  obtain ⟨l, rfl⟩ := congruence_zero_iff_lattice.1 ha
  obtain ⟨l', rfl⟩ := congruence_zero_iff_lattice.1 ha'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * M ^ 2, by positivity, ?_⟩
  rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1, ?_⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [sym, scaled_lattice_vector_matrix_quadratic_forms_2, energy_vector, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_mul_mul_comm _ _ (M : ℝ)⁻¹, ← Finset.mul_sum]
  push_cast
  field_simp

theorem divisor_character_sum_vanishing (hP : theta_quasi_periodicity_matrix_quadratic_forms_2) (hE : theta_spanning_condition) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (ha : congruent_mod_lattice_matrix_quadratic_forms_2 M a 0) (i : extended_index_type_matrix_quadratic_forms_2 g N M) : bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)} (aux_bound_g g)
      fun ξ => auxiliary_finset N M a χ (γ.phase_weighted_matrix_entry_matrix_quadratic_forms_2 (scaled_symmetric_matrix M ξ)) i := by
  have hn : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
    rw [Sym2.card, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  have hp : ∀ {n} (b : connected_decomposition_group_action (Fin g) n), n ∣ M → congruent_mod_lattice_matrix_quadratic_forms_2 M (scaled_base_point b) 0 := fun b hn => by
    simpa using (congruence_add_quotient_lift 0 b).action_relation_divisor hM hn
  have h₀ : ∀ b : connected_decomposition_group_action (Fin g) M, bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)} (2 * g + 2) fun ξ => γ.phase_weighted_matrix_entry_matrix_quadratic_forms_2 (scaled_symmetric_matrix M ξ) (scaled_base_point b) none :=
    fun b => by simpa using gauss_sum_vanishing_matrix_quadratic_forms hP hE hM h₂ (hp b dvd_rfl) none
  obtain ⟨e, he⟩ : ∃ e, e = (g + 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = Fintype.card (Sym2 (Fin g)) := ⟨_, rfl⟩
  have e₁ : (g + 1) * (2 * g + 2 + n) ≤ e := by
    rw [he, hn']
    nlinarith [Nat.mul_le_mul_left (g + 1) hn, Nat.zero_le (g ^ 2)]
  have e₂ : 2 * g + 2 + n ≤ e := le_trans (Nat.le_mul_of_pos_left _ g.succ_pos) e₁
  have e₃ : 1 ≤ 4 ^ g := Nat.one_le_pow _ _ (by norm_num)
  rcases i with b | b | ⟨I, b⟩
  · refine ((h₀ b).pow _).mono (Nat.mul_le_mul_left _ ?_)
    omega
  · refine (((bounded_order_power_series_expansion.finset_prod_x fun c _ => h₀ (χ c)).pow 4).mul ((h₀ b).pow _)).mono ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, ← hn',
      aux_bound_g, linear_times_four_times_four_pow_g_plus_one, four_times_four_pow_g, ← he, Nat.reduceMul]
    generalize 4 ^ g = k at e₃
    nlinarith [Nat.mul_le_mul_left k e₂, Nat.mul_le_mul_left (g * k) e₂, Nat.zero_le (g * k * e), Nat.zero_le (k * e),
      Nat.zero_le (((g + 3) * (4 * k) + 1) * (g + 1).factorial)]
  · have hd := bounded_order_power_series_expansion.det (F := fun ξ => of fun i j => ex (sym (scaled_base_point (I i)) a) *
      (j.elim 1 (fun _ => (M : ℂ)) * γ.phase_weighted_matrix_entry_matrix_quadratic_forms_2 (scaled_symmetric_matrix M ξ) (a + scaled_base_point (I i)) j)) fun i j =>
        (gauss_sum_vanishing_matrix_quadratic_forms hP hE hM h₂ (((congruence_add_quotient_lift a (I i)).action_relation_divisor hM hN).trans ha) j).bounded_mul_const
          (finite_order_of_symmetric_ratio hM ha (hp _ hN))
    refine (((hd.pow (four_times_four_pow_g g)).mul (h₀ b)).congr fun ξ _ => ?_).mono ?_
    · simp only [auxiliary_finset, mul_left_comm (ex _)]
      congr 2
      refine (det_mul_row (fun j : Option (Fin g) => j.elim 1 fun _ => (M : ℂ))
        (of fun i j => ex (sym (scaled_base_point (I i)) a) * γ.phase_weighted_matrix_entry_matrix_quadratic_forms_2 (scaled_symmetric_matrix M ξ) (a + scaled_base_point (I i)) j)).trans ?_
      simp [Fintype.prod_option]
    · simp only [Fintype.card_option, Fintype.card_fin, ← hn', aux_bound_g, linear_times_four_times_four_pow_g_plus_one, ← he]
      generalize four_times_four_pow_g g = k
      generalize (g + 1).factorial = q
      nlinarith [Nat.mul_le_mul_left k e₁, Nat.mul_le_mul_left k e₂, Nat.zero_le (g * k * e), Nat.zero_le (k * e),
        Nat.zero_le (g * k * q), Nat.zero_le (k * q), Nat.zero_le (k * g)]

end matrix_quadratic_forms
