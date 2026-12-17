import Proofs.low_discriminant_subfield
import Proofs.height_bound_computability_2
import Proofs.diophantine_approximation_extension
import Proofs.quadratic_form_divisibility

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K schmidt_evertse_ferretti_toolkit elimination_height_bounds MvPolynomial NumberField Height Module

variable {g N d c : ℕ}

theorem diophantine_approximation_data_matrix_quadratic_forms.small_height_element_exists {L : Type} [Field L] [NumberField L] (o : diophantine_approximation_data_matrix_quadratic_forms g N L) (g₀ : g ≠ 0)
    (N₀ : N ≠ 0) (hN : Even N) (hd : finrank ℚ L ≤ d) (H : ℕ) :
    ∃ j < vanishing_bound_threshold g N (1 + bound_sum_length (3 ^ (H + d))), H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, card, mem⟩ := roots_bounded_by_polynomial_list (bounded_integer_lists_iterated ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  rw [← hB]
  by_contra! low
  obtain ⟨f, free⟩ := existence_algebraic_independence o.symm_implies N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.eval_zero_iff_homogeneous hN N₀ hom.rename_isHomogeneous (k := 1 + bound_sum_length B)
    (add_le_add_right ((Finset.card_eq_sum_ones Z).ge.trans card) 1) (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.polarization_condition_dual_rational_subgroup j
  obtain ⟨l, hl, l₀, root⟩ := integer_relation_from_height_bound (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((quotient_mul_height_bound (o.y j) (f u) (f none)).trans
      (hB ▸ mul_height_from_log_height ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem height_discriminant_bound_matrix_quadratic_forms.height_initial_value_bound (h : height_discriminant_bound_matrix_quadratic_forms g N d c 0) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) :
    height_bound_with_discriminant_condition g N d (composite_bound_g_N_d_c g N d c) fun _ => True := fun L _ _ o η hd _ k => by
  obtain ⟨j, hj, high⟩ := o.small_height_element_exists g₀ N₀ hN hd (1 + c * 2 + 4 ^ g * d)
  have low := k.log_height_bound_with_degree N₀ hN hd ⟨j, hj⟩
  have zero : logHeight (o.y 0) ≤ c * (η + 1) := by simpa using h L o η hd k
  have h_complexity_nn := k.nonneg_s
  unfold composite_bound_g_N_d_c
  generalize vanishing_bound_threshold g N _ = m at hj low ⊢
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    push_cast at high
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c by positivity)]

theorem from_growth_conditions {e C : ℕ → ℕ → ℕ} (h : ∀ k ≤ d, height_bound_condition_elimination_height_bounds k (e k) (C k))
    (modified_energy_functional : height_inequality_property_matrix_quadratic_forms g N (auxiliary_nat_function_g_N_def g N)) (N₀ : N ≠ 0) (hN : Even N) : height_discriminant_bound_matrix_quadratic_forms g N d (main_expression_g_N_d e C g N d) 0 := by
  intro L _ _ o η hd k
  have hS {k n} (hk : k ≤ d) (hn : n < bound (e k) (auxiliary_natural_number_bound g N (threshold_g_N_d g N d))) := (le_sum_range_map_matrix_quadratic_forms_2 (C k) hn.le).trans
    (le_sum_range_map_matrix_quadratic_forms_2 (fun k => ((List.range (bound (e k) (auxiliary_natural_number_bound g N (threshold_g_N_d g N d)) + 1)).map (C k)).sum) hk)
  have hW {k} (hk : k ≤ d) := le_sum_range_map_matrix_quadratic_forms_2 (fun k => extended_bound_e_g_n_r (e k) g N (threshold_g_N_d g N d)) hk
  have hr : threshold_g_N_d g N d = d * (coefficient_bound_g_n g N + poly_d_explicit d) + 1 := rfl
  unfold main_expression_g_N_d
  generalize (List.map (fun k => extended_bound_e_g_n_r (e k) g N _) _).sum = W at hW ⊢
  generalize (List.map (fun k => (List.map (C k) _).sum) _).sum = S at hS ⊢
  generalize threshold_g_N_d g N d = r at hS hW hr ⊢
  generalize auxiliary_nat_function_g_N_def g N = c at modified_energy_functional ⊢
  have h_complexity_nn := k.nonneg_s
  have H₀ := logHeight_nonneg (o.y 0)
  have low := k.log_height_bound_with_degree N₀ hN hd (m := vanishing_bound_threshold g N W)
  obtain ⟨F, _, _, f, x, hF, field_sum_sq_bound, hx⟩ := existence_of_low_discriminant_subfield hd (by positivity) low
  generalize poly_d_explicit d = A at field_sum_sq_bound hr
  have rep (j) : residue_pair_def (o.i.comp f) (x j) (evaluation_2 N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, infinite_place_coefficient_data, q⟩ := o.polarization_condition_dual_rational_subgroup j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero infinite_place_coefficient_data ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.monotone_in_k_property hN N₀ (hW hF)).main_height_inequality_matrix_quadratic_forms_3
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h _ hF n σ ν B β ρ a b F rfl)
    (fun n hn => add_le_add field_sum_sq_bound (Nat.cast_le.2 (hS hF hn))) modified_energy_functional o.symm_implies N₀ hN rep (by positivity)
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

theorem main_existence_result_matrix_quadratic_forms : main_existence_with_computability := fun e C => by
  refine ⟨fun g N d g₀ hN => ?_, fun he hC => ?_⟩
  · have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hN).ne'
    have main (d) (four : 4 ∣ N) (h : ∀ k ≤ d, height_bound_condition_elimination_height_bounds k (e k) (C k)) :=
      have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
      (from_growth_conditions h (divisibility_bound_matrix_quadratic_forms hN four) N₀ even).height_initial_value_bound g₀ N₀ even
    exact ⟨main d, fun z_sub_x_ne_zero h => (main _ (.trans (by decide) z_sub_x_ne_zero) h).degree_bound_extension_to_larger_dimension N₀ z_sub_x_ne_zero rfl⟩
  · have hN : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp .snd
    have hd : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp .snd
    exact ⟨computable_of_computable_e_C_d_matrix_quadratic_forms_2 .fst hN he hC hd, computable_of_computable_e_C_d_matrix_quadratic_forms_3 .fst hN he hC hd⟩

end matrix_quadratic_forms_2
