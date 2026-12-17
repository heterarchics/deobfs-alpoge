import Proofs.voronoi_lattice_morphism
import Proofs.height_proportionality_relation
import Proofs.quadratic_form_height_bound_3

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K schmidt_evertse_ferretti_toolkit elimination_height_bounds MvPolynomial NumberField Height Module

namespace height_growth_bound_for_sequences

structure auxiliary_data_bundle (g N D : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  y : ℕ → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → L
  symm_implies : symmetric_positive_definite_imaginary Ω
  polarization_condition_dual_rational_subgroup : ∀ j, residue_pair_def i (y j) (evaluation_2 N Ω (j • a))
  monotone_in_k_property : dense_evaluation_property N D Ω fun j : ℕ => j • a

variable {g N D d : ℕ} {L : Type} [Field L]

theorem auxiliary_data_bundle.eval_zero_iff_homogeneous (o : auxiliary_data_bundle g N D L) (hN : Even N) (N₀ : N ≠ 0) {Q : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) ℂ}
    {n m : ℕ} (hQ : Q.IsHomogeneous n) (hn : n ≤ m) (hm : m ≤ D)
    (z : ∀ j < vanishing_bound_threshold g N m, eval (evaluation_2 N o.Ω (j • o.a)) Q = 0) (x) : eval (evaluation_2 N o.Ω x) Q = 0 := by
  rcases eq_or_ne n 0 with rfl | n₀
  · have := z 0 (Nat.succ_pos _)
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hQ.totalDegree_le), eval_C] at this ⊢
    exact this
  · exact o.monotone_in_k_property Q n (hn.trans hm) hQ ((homogeneous_poly_theta_eval_weighted o.symm_implies hN id hQ).vanishing_extension_from_finite_range o.symm_implies hN N₀ n₀
      fun j hj => z j (hj.trans_le (le_add_right (by gcongr)))) x

theorem auxiliary_data_bundle.xi_zero_at_zero (o : auxiliary_data_bundle g N D L) : evaluation_2 N o.Ω ((0 : ℕ) • o.a) = evaluate_quadratic_form N o.Ω :=
  _root_.funext fun b => by simp [theta_shift_identity_matrix_quadratic_forms_2 o.symm_implies, sqrt_eight_lambda_eta, sym_zero_right, approximation_hypotheses_valuation_definitions.ex_zero, evaluate_quadratic_form]

theorem auxiliary_data_bundle.dense_evaluation_property_preservation (o : auxiliary_data_bundle g N D L) (hN : Even N) (N₀ : N ≠ 0) {m m' : ℕ} (hm : m ≤ m') (hD : m' ≤ D) :
    dense_evaluation_property N m o.Ω fun j : Fin (vanishing_bound_threshold g N m') => j.1 • o.a :=
  fun _ _ hn hQ z => o.eval_zero_iff_homogeneous hN N₀ hQ (hn.trans hm) hD fun j hj => z ⟨j, hj⟩

theorem height_bound_implies_eta_nonneg [NumberField L] {y : ℕ → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → L} {η : ℝ} (h : quadratic_log_height_bound y η) :
    0 ≤ η := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨j, k, j₀⟩ := ((h ε hε).and (Filter.eventually_gt_atTop 0)).exists
  exact nonneg_of_mul_nonneg_left ((logHeight_nonneg _).trans k) (by positivity)

theorem auxiliary_data_bundle.log_height_quadratic_bound [NumberField L] (o : auxiliary_data_bundle g N D L) {η : ℝ} (h : quadratic_log_height_bound o.y η) (N₀ : N ≠ 0)
    (hN : Even N) (j : ℕ) : logHeight (o.y j) ≤ η * j ^ 2 + logHeight (o.y 0) + 4 ^ g * finrank ℚ L := by
  have c₀ : (0 : ℝ) ≤ 4 ^ g * finrank ℚ L := by positivity
  rcases j.eq_zero_or_pos with rfl | j₀
  · simp
  have step (n : ℕ) := logHeight_inequality o.symm_implies N₀ hN (o.polarization_condition_dual_rational_subgroup n) (mul_smul 2 n o.a ▸ o.polarization_condition_dual_rational_subgroup (2 * n))
    (zero_smul ℕ o.a ▸ o.polarization_condition_dual_rational_subgroup 0)
  generalize (4 : ℝ) ^ g * finrank ℚ L = c at *
  have iterate (i : ℕ) : 4 ^ i * (logHeight (o.y j) - logHeight (o.y 0) - c) ≤
      logHeight (o.y (2 ^ i * j)) - logHeight (o.y 0) - c := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      linarith [step (2 ^ i * j)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have j₁ : (0 : ℝ) < j ^ 2 := by positivity
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (h (ε / j ^ 2) (by positivity))
  have k := hn (2 ^ n * j) (n.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ j₀))
  rw [Nat.cast_mul, mul_pow, Nat.cast_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_left_comm, add_mul,
    div_mul_cancel₀ _ j₁.ne', show ((2 : ℕ) : ℝ) ^ 2 = 4 by norm_num] at k
  have := le_of_mul_le_mul_left ((iterate n).trans (by linarith [logHeight_nonneg (o.y 0)] : _ ≤ 4 ^ n * (η * j ^ 2 + ε)))
    (by positivity)
  linarith

theorem auxiliary_data_bundle.log_height_bound_with_degree [NumberField L] (o : auxiliary_data_bundle g N D L) {η : ℝ} (h : quadratic_log_height_bound o.y η) (N₀ : N ≠ 0)
    (hN : Even N) (hd : finrank ℚ L ≤ d) {m : ℕ} (j : Fin m) :
    logHeight (o.y j) ≤ η * m ^ 2 + logHeight (o.y 0) + 4 ^ g * d := by
  have := height_bound_implies_eta_nonneg h
  refine (o.log_height_quadratic_bound h N₀ hN j).trans ?_
  gcongr
  exact j.2.le

theorem auxiliary_data_bundle.small_height_element_exists [NumberField L] (o : auxiliary_data_bundle g N D L) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N)
    (hd : finrank ℚ L ≤ d) (H : ℕ) (hD : 1 + bound_sum_length (3 ^ (H + d)) ≤ D) :
    ∃ j < vanishing_bound_threshold g N (1 + bound_sum_length (3 ^ (H + d))), H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, card, mem⟩ := roots_bounded_by_polynomial_list (bounded_integer_lists_iterated ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  rw [← hB] at hD ⊢
  by_contra! low
  obtain ⟨f, free⟩ := existence_algebraic_independence o.symm_implies N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.eval_zero_iff_homogeneous hN N₀ hom.rename_isHomogeneous (m := 1 + bound_sum_length B)
    (add_le_add_right ((Finset.card_eq_sum_ones Z).ge.trans card) 1) hD (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.polarization_condition_dual_rational_subgroup j
  obtain ⟨l, hl, l₀, root⟩ := integer_relation_from_height_bound (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((quotient_mul_height_bound (o.y j) (f u) (f none)).trans
      (hB ▸ mul_height_from_log_height ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem auxiliary_data_bundle.height_initial_value_bound [NumberField L] {c : ℕ} (o : auxiliary_data_bundle g N D L) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N)
    {η : ℝ} (hD : 1 + bound_sum_length (3 ^ (1 + c * 2 + 4 ^ g * d + d)) ≤ D) (hd : finrank ℚ L ≤ d)
    (k : quadratic_log_height_bound o.y η) (zero : logHeight (o.y 0) ≤ c * (η + 1)) :
    1 + logHeight (o.y 0) ≤ composite_bound_g_N_d_c g N d c * η := by
  obtain ⟨j, hj, high⟩ := o.small_height_element_exists g₀ N₀ hN hd (1 + c * 2 + 4 ^ g * d) hD
  have low := o.log_height_bound_with_degree k N₀ hN hd ⟨j, hj⟩
  have h_complexity_nn := height_bound_implies_eta_nonneg k
  unfold composite_bound_g_N_d_c
  generalize vanishing_bound_threshold g N _ = m at hj low ⊢
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    push_cast at high
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c by positivity)]

theorem auxiliary_data_bundle.initial_height_refined_bound [NumberField L] {e C : ℕ → ℕ → ℕ} (h : ∀ k ≤ d, height_bound_condition_elimination_height_bounds k (e k) (C k))
    (modified_energy_functional : height_inequality_property_matrix_quadratic_forms g N (auxiliary_nat_function_g_N_def g N)) (N₀ : N ≠ 0) (hN : Even N) (o : auxiliary_data_bundle g N D L) {η : ℝ}
    (hD : ((List.range (d + 1)).map fun k => extended_bound_e_g_n_r (e k) g N (threshold_g_N_d g N d)).sum ≤ D)
    (hd : finrank ℚ L ≤ d) (k : quadratic_log_height_bound o.y η) : logHeight (o.y 0) ≤ main_expression_g_N_d e C g N d * (η + 1) := by
  have hS {k n} (hk : k ≤ d) (hn : n < bound (e k) (auxiliary_natural_number_bound g N (threshold_g_N_d g N d))) := (le_sum_range_map_matrix_quadratic_forms_2 (C k) hn.le).trans
    (le_sum_range_map_matrix_quadratic_forms_2 (fun k => ((List.range (bound (e k) (auxiliary_natural_number_bound g N (threshold_g_N_d g N d)) + 1)).map (C k)).sum) hk)
  have hW {k} (hk : k ≤ d) := le_sum_range_map_matrix_quadratic_forms_2 (fun k => extended_bound_e_g_n_r (e k) g N (threshold_g_N_d g N d)) hk
  have hr : threshold_g_N_d g N d = d * (coefficient_bound_g_n g N + poly_d_explicit d) + 1 := rfl
  unfold main_expression_g_N_d
  generalize (List.map (fun k => extended_bound_e_g_n_r (e k) g N _) _).sum = W at hW hD ⊢
  generalize (List.map (fun k => (List.map (C k) _).sum) _).sum = S at hS ⊢
  generalize threshold_g_N_d g N d = r at hS hW hr ⊢
  generalize auxiliary_nat_function_g_N_def g N = c at modified_energy_functional ⊢
  have h_complexity_nn := height_bound_implies_eta_nonneg k
  have H₀ := logHeight_nonneg (o.y 0)
  have low := o.log_height_bound_with_degree k N₀ hN hd (m := vanishing_bound_threshold g N W)
  obtain ⟨F, _, _, f, x, hF, field_sum_sq_bound, hx⟩ := existence_of_low_discriminant_subfield hd (by positivity) low
  generalize poly_d_explicit d = A at field_sum_sq_bound hr
  have rep (j) : residue_pair_def (o.i.comp f) (x j) (evaluation_2 N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, infinite_place_coefficient_data, q⟩ := o.polarization_condition_dual_rational_subgroup j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero infinite_place_coefficient_data ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.dense_evaluation_property_preservation hN N₀ (hW hF) hD).main_height_inequality_matrix_quadratic_forms_3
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

end height_growth_bound_for_sequences

theorem main_height_growth_bound : height_growth_bound_for_sequences := by
  intro e C g N d Ω a L _ _ i y η h g₀ hN four sym_implies hd hy k T
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hN).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
  let o : height_growth_bound_for_sequences.auxiliary_data_bundle g N (sum_bound_gNd e C g N d) L := ⟨Ω, a, i, y, sym_implies, hy, T⟩
  have zero := o.initial_height_refined_bound (fun t _ => h t) (divisibility_bound_matrix_quadratic_forms hN four) N₀ even
    (by unfold sum_bound_gNd; exact Nat.le_add_right _ _) hd k
  refine ⟨o.height_initial_value_bound g₀ N₀ even (by unfold sum_bound_gNd; exact Nat.le_add_left _ _) hd k zero, fun j => ?_⟩
  refine (o.log_height_quadratic_bound k N₀ even j).trans ?_
  gcongr

end matrix_quadratic_forms_2.height_approximation_main
