import Proofs.polynomial_vanishing_bound
import Proofs.algebraic_independence_dense
import Proofs.log_height_quadratic_bound
import Proofs.separating_element_discriminant
import Proofs.roots_unity_height_bound
import Proofs.polynomial_root_bounds

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K schmidt_evertse_ferretti_toolkit elimination_height_bounds MvPolynomial NumberField Height Module

variable {g N d c : ℕ}

theorem bounded_height_of_small_finite_rank (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) (d H : ℕ) : ∃ m : ℕ, ∀ (L : Type) [Field L]
    [NumberField L] (o : diophantine_approximation_data_matrix_quadratic_forms g N L), finrank ℚ L ≤ d → ∃ j < m, H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, -, mem⟩ := roots_bounded_by_polynomial_list (bounded_integer_lists_iterated ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  refine ⟨vanishing_bound_threshold g N (1 + ∑ _t ∈ Z, 1), fun L _ _ o hd => by_contra fun low => ?_⟩
  push Not at low
  obtain ⟨f, free⟩ := existence_algebraic_independence o.symm_implies N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.eval_zero_iff_homogeneous hN N₀ hom.rename_isHomogeneous le_rfl (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.polarization_condition_dual_rational_subgroup j
  obtain ⟨l, hl, l₀, root⟩ := integer_relation_from_height_bound (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((quotient_mul_height_bound (o.y j) (f u) (f none)).trans
      (hB ▸ mul_height_from_log_height ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem exists_bound_under_log_condition (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) {s D : ℕ} (h : height_discriminant_bound_matrix_quadratic_forms g N d c s) {P : ℤ → Prop}
    (hP : ∀ z, P z → s * Real.log |(z : ℝ)| ≤ D) : ∃ c, height_bound_with_discriminant_condition g N d c P := by
  obtain ⟨m, hm⟩ := bounded_height_of_small_finite_rank g₀ N₀ hN d (1 + c * (2 + D) + 4 ^ g * d)
  refine ⟨c + (1 + c * (1 + D)) * m ^ 2, fun L _ _ o η hd p k => ?_⟩
  have zero : logHeight (o.y 0) ≤ c * (η + 1 + D) := (h L o η hd k).trans (by gcongr; exact hP _ p)
  have h_complexity_nn := k.nonneg_s
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    obtain ⟨j, hj, high⟩ := hm L o hd
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    have : η * j ^ 2 ≤ η * m ^ 2 := by gcongr
    have : (4 : ℝ) ^ g * finrank ℚ L ≤ 4 ^ g * d := by gcongr
    push_cast at high
    linarith [k.log_height_quadratic_bound N₀ hN j]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c * (1 + D) by positivity)]

section
variable {L : Type} [Field L] (o : diophantine_approximation_data_matrix_quadratic_forms g N L)

theorem diophantine_approximation_data_matrix_quadratic_forms.xi_zero_at_zero : evaluation_2 N o.Ω ((0 : ℕ) • o.a) = evaluate_quadratic_form N o.Ω := _root_.funext fun b => by
  simp [theta_shift_identity_matrix_quadratic_forms_2 o.symm_implies, sqrt_eight_lambda_eta, sym_zero_right, approximation_hypotheses_valuation_definitions.ex_zero, evaluate_quadratic_form]

theorem diophantine_approximation_data_matrix_quadratic_forms.monotone_in_k_property (hN : Even N) (N₀ : N ≠ 0) {k k' : ℕ} (hk : k ≤ k') :
    dense_evaluation_property N k o.Ω fun j : Fin (vanishing_bound_threshold g N k') => j.1 • o.a :=
  fun _ _ hn hQ z => o.eval_zero_iff_homogeneous hN N₀ hQ (hn.trans hk) fun j hj => z ⟨j, hj⟩

variable {o} in
theorem diophantine_approximation_data_matrix_quadratic_forms.subquadratic_height_growth.log_height_bound_with_degree [NumberField L] {η : ℝ} (h : o.subquadratic_height_growth η) (N₀ : N ≠ 0)
    (hN : Even N) (hd : finrank ℚ L ≤ d) {m : ℕ} (j : Fin m) :
    logHeight (o.y j) ≤ η * m ^ 2 + logHeight (o.y 0) + 4 ^ g * d := by
  have := h.nonneg_s
  refine (h.log_height_quadratic_bound N₀ hN j).trans ?_
  gcongr
  exact j.2.le

end

theorem exists_uniform_bound_matrix_quadratic_forms (d : ℕ) (T : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ∃ S, ∀ k ≤ d, ∀ n < T k, C k n ≤ S :=
  ⟨_, fun k hk _ hn => (le_sum_range_map_matrix_quadratic_forms_2 (C k) hn.le).trans
    (le_sum_range_map_matrix_quadratic_forms_2 (fun k => ((List.range (T k + 1)).map (C k)).sum) hk)⟩

theorem exists_c_with_s_equals_one (h : height_bound_system) (modified_energy_functional : height_inequality_property_matrix_quadratic_forms g N c) (N₀ : N ≠ 0) (hN : Even N) (d : ℕ) :
    ∃ c, height_discriminant_bound_matrix_quadratic_forms g N d c 1 := by
  obtain ⟨e, C, h⟩ := h
  obtain ⟨S, hS⟩ := exists_uniform_bound_matrix_quadratic_forms d (fun _ => bound e (auxiliary_natural_number_bound g N (coefficient_bound_g_n g N + 1))) fun k n => C n k
  obtain ⟨m, hm⟩ : ∃ m, vanishing_bound_threshold g N (extended_bound_e_g_n_r e g N (coefficient_bound_g_n g N + 1)) = m := ⟨_, rfl⟩
  refine ⟨coefficient_bound_g_n g N * m ^ 2 + (coefficient_bound_g_n g N + 1) * (c + 4 ^ g + 1) * d + S, fun L _ _ o η hd k => ?_⟩
  have D₀ : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  have h_complexity_nn := k.nonneg_s
  have H₀ := logHeight_nonneg (o.y 0)
  have := (o.monotone_in_k_property hN N₀ le_rfl).main_height_inequality_matrix_quadratic_forms_3 (τ := S * (1 + Real.log |(discr L : ℝ)|))
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h n σ ν B β ρ a b L) (fun n hn => by gcongr; exact hS _ hd n hn) modified_energy_functional o.symm_implies
    N₀ hN (fun j => o.polarization_condition_dual_rational_subgroup j) (by positivity) (k.log_height_bound_with_degree N₀ hN hd) (o.xi_zero_at_zero ▸ o.polarization_condition_dual_rational_subgroup 0)
  have d₁ : (finrank ℚ L : ℝ) ≤ d := Nat.cast_le.2 hd
  rw [hm] at this
  generalize coefficient_bound_g_n g N = K at this ⊢
  generalize Real.log |(discr L : ℝ)| = D at this D₀ ⊢
  push_cast at this ⊢
  nlinarith [mul_le_mul_of_nonneg_left d₁ (show (0 : ℝ) ≤ (K + 1) * c + K by positivity),
    show (0 : ℝ) ≤ K * m ^ 2 * (1 + D) + (K + 1) * (c + 4 ^ g + 1) * d * (η + D) + S * η + (4 ^ g + 1) * d by
      positivity]

theorem exists_c_with_s_equals_zero (h : pls_height_bound_system) (modified_energy_functional : height_inequality_property_matrix_quadratic_forms g N c) (N₀ : N ≠ 0) (hN : Even N) (d : ℕ) :
    ∃ c, height_discriminant_bound_matrix_quadratic_forms g N d c 0 := by
  choose e C h using h
  obtain ⟨A, hA⟩ := field_of_definition_with_small_discriminant d
  obtain ⟨r, hr⟩ : ∃ r, r = d * (coefficient_bound_g_n g N + A) + 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ := exists_uniform_bound_matrix_quadratic_forms d (fun k => bound (e k) (auxiliary_natural_number_bound g N r)) C
  obtain ⟨W, hW⟩ := exists_uniform_bound_matrix_quadratic_forms d (fun _ => 1) fun k _ => extended_bound_e_g_n_r (e k) g N r
  refine ⟨r * (vanishing_bound_threshold g N W ^ 2 + (d * c + 4 ^ g + 1) * d + 1) + d * S, fun L _ _ o η hd k => ?_⟩
  have h_complexity_nn := k.nonneg_s
  have H₀ := logHeight_nonneg (o.y 0)
  have low := k.log_height_bound_with_degree N₀ hN hd (m := vanishing_bound_threshold g N W)
  obtain ⟨F, _, _, f, x, hF, field_sum_sq_bound, hx⟩ := hA L _ _ _ _ hd (by positivity) low
  have rep (j) : residue_pair_def (o.i.comp f) (x j) (evaluation_2 N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, infinite_place_coefficient_data, q⟩ := o.polarization_condition_dual_rational_subgroup j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero infinite_place_coefficient_data ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.monotone_in_k_property hN N₀ (hW _ hF 0 one_pos)).main_height_inequality_matrix_quadratic_forms_3
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h _ n σ ν B β ρ a b F rfl)
    (fun n hn => add_le_add field_sum_sq_bound (Nat.cast_le.2 (hS _ hF n hn))) modified_energy_functional o.symm_implies N₀ hN rep (by positivity)
    (fun j => (hx j).2.1.trans (low j)) (o.xi_zero_at_zero ▸ rep ⟨0, Nat.succ_pos _⟩)
  have up := mul_le_mul_of_nonneg_left (hx ⟨0, Nat.succ_pos _⟩).2.2 (Nat.cast_nonneg (α := ℝ) r)
  have d₁ : (finrank ℚ F : ℝ) ≤ d := Nat.cast_le.2 hF
  replace this := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) d)
  generalize logHeight (x _) = H at this up
  generalize (vanishing_bound_threshold g N W) = m at this ⊢
  generalize coefficient_bound_g_n g N = K at this hr
  subst hr
  push_cast at this up ⊢
  nlinarith [mul_le_mul_of_nonneg_left d₁ (show (0 : ℝ) ≤ d * ((d * (K + A) + 1) * c + K) by positivity),
    show (0 : ℝ) ≤ (d * (K + A) + 1) * (m ^ 2 + ((d * c + 4 ^ g + 1) * d + 1) * η) + d * S * η + m ^ 2 * η +
      (4 ^ g + 1) * d + d * A * d + d * K + 1 by positivity]

theorem trivial_implication_for_height_bound : conditional_height_bound_conjecture := by
  intro g N d g₀ hN four
  obtain ⟨c, -, hc⟩ := modified_energy_functional
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hN).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
  refine ⟨fun h => (exists_c_with_s_equals_zero h (hc g N hN four) N₀ even d).elim fun _ k =>
    exists_bound_under_log_condition g₀ N₀ even k (D := 0) (by simp), fun h => ?_⟩
  obtain ⟨c', k⟩ := exists_c_with_s_equals_one h (hc g N hN four) N₀ even d
  refine ⟨⟨c', k⟩, fun D => exists_bound_under_log_condition g₀ N₀ even k (D := D) fun z hz => ?_⟩
  rw [Nat.cast_one, one_mul, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 hz)

end matrix_quadratic_forms_2
