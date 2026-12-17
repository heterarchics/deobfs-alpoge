import Proofs.submatrix_isomorphism_lift
import Proofs.place_sum_log_height

set_option autoImplicit false
noncomputable section
namespace good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial Height
open approximation_growth_bounds (growth_param_conditions iterated_power_tower_bounded_height_finiteness Le)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions ht normalized_log_discriminant_height_bounds_and_theta_series_approximation p_adic_condition)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
variable {γ ν : Type} [Fintype γ] [Fintype ν] {k : vector_field_and_frame_conditions} [NumberField k] {X Y : ℕ} {κ : γ → k} {x : ν → k}
  {option_condition : ValuationSubring ℂ → Prop} {t : ℝ}

theorem pderiv_eval_single {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] (z : ι → A) (i : ι) (f : MvPolynomial ι ℤ) :
    dvd_map z (Pi.single i 1) f = aeval z (pderiv i f) := by simp [dvd_map, Pi.single_apply]

theorem apply_group_element_at_index (neg_j_times_tau : H.number_field_height_bound_height_growth_bounds_2 (iterated_power_tower_bounded_height_finiteness 20)) (h : good_tuple_structure_polynomial_representation_and_determinant_solvers X Y (Sum.elim κ x)) (hW : p_adic_condition k option_condition t) : valuation_bound_condition_height_growth_bounds_2 (param_growth (iterated_power_tower_bounded_height_finiteness 4 X) κ x) x option_condition
    (2 * ht (Sum.elim κ x) / Y + iterated_power_tower_bounded_height_finiteness 20 Y * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + Module.finrank ℚ k) + t + 2 * ht κ + X) := by
  classical
  intro τ _ ρ' a n d theta_log_map s y y' ha hρ hd y0_in_domain_X hl
  obtain ⟨ρ, m, J, I, P, Q, c1, c2, ex⟩ := h.lifting_decomposition .inl
  have right_gap_positive_part_langlands_T_sequence_bounds := (h.tower_one_lower_bound.iterated_power_tower_bounded_height_finiteness 4).mono h.le
  have one : 1 ≤ iterated_power_tower_bounded_height_finiteness 40 Y := le_trans (by norm_num) (right_gap_positive_part_langlands_T_sequence_bounds.iterated_power_tower_bounded_height_finiteness 40)
  have inj := indep_implies_injective c1.ind one
  have cd := (Fintype.card_le_of_injective _ inj).trans h.card
  obtain rfl : ρ' = ρ := by
    let f : param_growth (iterated_power_tower_bounded_height_finiteness 4 X) κ x →ₗ[k] Fin ρ → k := ⟨⟨fun v j => Sum.elim (0 : γ → k) v.1 (J j), fun _ _ => funext fun j => by
      cases e : J j <;> simp [e]⟩, fun _ _ => funext fun j => by cases e : J j <;> simp [e]⟩
    rw [hρ, (LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun v e => Subtype.ext (funext fun i =>
      congrFun (c1.is_lift_unique v.2 (funext (Sum.rec (congrFun e) fun _ => rfl))) (.inr i)), fun w => ?_⟩).finrank_eq,
      Module.finrank_fin_fun]
    obtain ⟨v, h1, h2⟩ := ex (Sum.elim w 0)
    have e : Sum.elim (0 : γ → k) (v ∘ .inr) = v := funext (Sum.rec (congrFun (c2.is_lift_unique (mem_set_precompose (mem_set_monotone h.le h1) .inl)
      (funext fun s => congrFun h2 (.inr s))).symm) fun _ => rfl)
    exact ⟨⟨v ∘ .inr, membership_via_inclusion.2 (e.symm ▸ mem_set_monotone h.le h1)⟩, funext fun j =>
      (congrFun e (J j)).trans (congrFun h2 (.inl j))⟩
  generalize hz : Sum.elim κ x = z at c1 h ⊢
  generalize hI : Sum.elim J (Sum.inl ∘ I) = I' at c1 inj
  let V : Fin ρ' ⊕ Fin m → (Fin ρ' ⊕ Fin m) ⊕ γ ⊕ ν → k := fun s => Sum.elim (fun t => if s = t then 1 else 0) (construct_H_from_e z I' P s)
  have shift_odd_indexed_linear_map : ∀ j, Sum.elim (z ∘ I') z ∘ option_elim_extend .inl (.inr j) = z ∘ option_elim_extend I' j := fun j => funext (Option.rec rfl fun _ => rfl)
  obtain ⟨A, B, A1, germ_valuation_axioms, g⟩ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K.eq_on_X_from_aeq (Sum.elim (z ∘ I') z) V (fun _ _ => rfl) (fun i => Sum.elim (0 : γ → k) (d i))
    (Matrix.of fun i l => Sum.elim (0 : γ → k) (d i) (J l)) (fun i j => by
      have m1 : Sum.elim (0 : γ → k) (d i) ∈ derivative_vanishing_submodule (iterated_power_tower_bounded_height_finiteness 4 X) z := hz ▸ membership_via_inclusion.1 (hd i)
      refine (jacobian_inversion_formula c1.sep (fun j => m1 _ (rank_preserved_under_injective_rename (c1.sz j) _) (by rw [aeval_rename, c1.root])) j).trans ?_
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m))) fun c _ =>
        mul_eq_zero_of_left (by rw [← hI]; rfl) _, add_zero]
      exact Finset.sum_congr rfl fun l _ => congrArg (· * construct_H_from_e z I' P (.inl l) j) (by rw [← hI]; rfl))
    (κ := fun _ : Option τ => Fin 2) (fun b => b.elim ![y, y'] fun x => ![s x, 1]) (fun b => b.elim 1 fun _ => -n) a n hW
    (by
      rintro (_ | x) e
      · exact y0_in_domain_X (congrFun e 1)
      · exact one_ne_zero (congrFun e 1)) fun v u hs boolean_component_weight => by
      subst hz
      obtain ⟨Q, q_bracket_bound, pm_identity⟩ := hl v
      obtain ⟨I, i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose⟩ := schmidt_subspace_thm_ultrametric_germ_davenport ha v theta_log_map x d s y0_in_domain_X hs boolean_component_weight (fun j hj e => (q_bracket_bound j hj e).1) pm_identity
      refine ⟨fun j => .inr (I j), fun j => theta_log_map (I j), inv_gamma_mul_eq_one, fun j => q_bracket_bound _ (i_two_ge_one j), le_trans (le_of_eq ?_) iterate_three_eq_compose⟩
      refine (option_sum_decomposition_ultrametric_germ_davenport n _).trans (congrArg₂ (fun p q : ℝ => p - n * q) (congrArg Real.log (sup_pair_eq_max _ _))
        (Finset.sum_congr rfl fun x _ => (congrArg Real.log (sup_pair_eq_max _ _)).trans ?_))
      rw [map_one, max_comm, Real.posLog_eq_log_max_one (v.nonneg _)]
  have hc := h.card
  have q := neg_j_times_tau _ _ (fun j => rename (option_elim_extend .inl (.inr j)) (P j)) Y right_gap_positive_part_langlands_T_sequence_bounds (le_trans (by
      rw [Fintype.card_sum]; exact (show Le 4 X _ from .add (.le_of_le_R cd) (.le_of_le_R hc)) h.tower_one_lower_bound) h.le)
    (fun j => rank_preserved_under_injective_rename ((c1.sz j).mono h.le) _) k (Sum.elim (z ∘ I') z) V ⟨fun j => by rw [aeval_rename, shift_odd_indexed_linear_map, c1.root], by
      rw [show (Matrix.of fun i j => aeval (Sum.elim (z ∘ I') z) (pderiv (.inr j) (rename (option_elim_extend .inl (.inr i)) (P i)))) =
        Matrix.diagonal fun j => aeval (z ∘ option_elim_extend I' j) (pderiv none (P j)) from Matrix.ext fun i j => by
          rw [Matrix.of_apply, ← pderiv_eval_single, rename_shift_derivative_formula, shift_odd_indexed_linear_map]
          by_cases e : i = j <;> simp [e], Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun j _ => c1.sep j, fun _ _ => rfl, fun s j => (rename_shift_derivative_formula (V s) _ _ _).trans (by
        simp only [shift_odd_indexed_linear_map, V, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          if_true, construct_H_from_e]
        rw [div_mul_cancel₀ _ (c1.sep j), neg_add_cancel])⟩
    (indep_congr_x (indep_decrease c1.ind (approximation_growth_bounds.iterated_op_monotone (by norm_num) Y)) fun _ => rfl) A B A1 germ_valuation_axioms
  have d0 := cyclotomic_field_degree_at_least_one (k := k)
  have hs : ∀ {ι : Type} [Fintype ι] (w : ι → k), ∑ i, logHeight₁ (w i) = ht w * Module.finrank ℚ k := fun w =>
    (div_mul_cancel₀ _ d0.ne').symm
  rw [option_sum_decomposition_ultrametric_germ_davenport] at g
  simp only [Option.elim, ← logHeight₁_eq_logHeight, ← logHeight₁_div_eq_logHeight, div_one] at g
  rw [hs, hs] at g
  rw [hs, ht_additive, mul_div_right_comm] at q
  have a1 := div_le_div_of_nonneg_right (add_le_add_left (ht_submultiplicative_embedding z inj) (ht z)) (Nat.cast_nonneg (α := ℝ) Y)
  have a2 : ht (fun c => Sum.elim (z ∘ I') z (.inl (.inr c))) ≤ ht κ := by
    subst hz hI; exact ht_submultiplicative_embedding κ (indep_implies_injective c2.ind one)
  have a3 : (ρ' + m : ℝ) ≤ X := by exact_mod_cast (by simpa using cd : ρ' + m ≤ X)
  rw [← two_mul] at a1
  change _ ≤ _ + _ * (_ * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + _)) at q
  have a0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) d0.le
  rw [recursive_sequence_def, div_le_iff₀ d0]
  linarith [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) a), mul_le_mul_of_nonneg_left a1 a0,
    mul_le_mul_of_nonneg_left a2 a0, mul_le_mul_of_nonneg_left a3 a0]

theorem sum_bound_by_fourth_power {K X : ℕ} (h : growth_param_conditions X) : 4 * iterated_power_tower_bounded_height_finiteness K X * iterated_power_tower_bounded_height_finiteness 16 X ≤ iterated_power_tower_bounded_height_finiteness (4 + (K + 26)) X := by
  refine (Le.mul (j := 13) (Le.mul (j := 12) .rational_num_bound (.le_of_le_R (approximation_growth_bounds.iterated_op_monotone (Nat.le_add_right K 16) X)))
    (.le_of_le_R (approximation_growth_bounds.iterated_op_monotone (Nat.le_add_left 16 K) X)) (h.iterated_power_tower_bounded_height_finiteness _)).trans_eq ?_
  rw [approximation_growth_bounds.polynomial_ring_hom_composition]; congr 1; omega
theorem main_inequality_bound_quadratic_form_packing_bounds {K X P c n : ℕ} (h : growth_param_conditions X) (h2 : X ≤ iterated_power_tower_bounded_height_finiteness ((44 + (K + 26)) * 2 ^ c) P) (m : c ≤ n) :
    1 + 2 * iterated_power_tower_bounded_height_finiteness K X * (iterated_power_tower_bounded_height_finiteness 20 (iterated_power_tower_bounded_height_finiteness (4 + (K + 26)) X) + 2 + X) ≤ iterated_power_tower_bounded_height_finiteness ((K + 99) * (2 ^ n + 1)) P := by
  have bound_iterated := (approximation_growth_bounds.iterated_op_monotone (show K ≤ 4 + (K + 26) by omega) X).trans (approximation_growth_bounds.iterate_extensive 20 _)
  have k_leq_R_bound := (approximation_growth_bounds.iterate_extensive K X).trans bound_iterated
  refine (Le.add (j := 3) .rational_num_bound (Le.mul (j := 2) (Le.mul (j := 1) .rational_num_bound (.le_of_le_R bound_iterated)) (Le.add (j := 1)
    (Le.add (j := 0) (.le_of_le_R le_rfl) .rational_num_bound) (.le_of_le_R k_leq_R_bound))) ((h.iterated_power_tower_bounded_height_finiteness _).iterated_power_tower_bounded_height_finiteness 20)).trans ?_
  rw [approximation_growth_bounds.polynomial_ring_hom_composition, approximation_growth_bounds.polynomial_ring_hom_composition]
  refine (approximation_growth_bounds.mono_right_2 _ h2).trans ?_
  rw [approximation_growth_bounds.polynomial_ring_hom_composition, mul_add (K + 99), mul_one, add_comm]
  exact approximation_growth_bounds.iterated_op_monotone (add_le_add (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos m)) (by omega)) P
theorem real_exponent_bound_triple {l t d c h z k U T Y X : ℝ} (p1 : 0 ≤ l) (p2 : 0 ≤ t) (two_pow_le_ack_three : 1 ≤ d) (pow_four_le_two_pow : 0 ≤ c) (ad_H_is_diagonalizable : 0 ≤ h) (hecke_Hv_satisfies_condition : 0 ≤ z)
    (kappa_injective : 0 ≤ k) (x0 : 0 ≤ X) (covering_property_fast_growing_bounds_algebraic : 0 < Y) (T1 : 1 ≤ T) (r1 : 4 * k * U ≤ Y) (a : z ≤ U * (c + h + 1))
    (b : c + (l + t + d) ≤ 2 * z / Y + T * (l + d) + t + 2 * c + X → h ≤ k * (2 * z / Y + T * (l + d) + t + 2 * c + X)) :
    h ≤ (1 + 2 * k * (T + 2 + X)) * (c + (l + t + d)) := by
  replace b := b (by
    have : 0 ≤ 2 * z / Y := by positivity
    linarith [le_mul_of_one_le_left (show 0 ≤ l + d by linarith) T1])
  have c1 : k * (2 * z / Y) ≤ (c + h + 1) / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ covering_property_fast_growing_bounds_algebraic two_pos]
    linarith [mul_le_mul_of_nonneg_left a kappa_injective, mul_le_mul_of_nonneg_left r1 (show 0 ≤ c + h + 1 by linarith)]
  have c2 : T * (l + d) + t + 2 * c + X ≤ (T + 2 + X) * (c + (l + t + d)) := by
    linarith [mul_nonneg (zero_le_one.trans T1) (add_nonneg pow_four_le_two_pow p2),
      mul_le_mul_of_nonneg_left (show 1 ≤ c + (l + t + d) by linarith) x0]
  linarith [mul_le_mul_of_nonneg_left c2 kappa_injective]

theorem height_bound_injection (neg_j_times_tau : H.number_field_height_bound_height_growth_bounds_2 (iterated_power_tower_bounded_height_finiteness 20)) (hW : p_adic_condition k option_condition t) {w_measure : Type} [Fintype w_measure] (e : w_measure → ν) {P n K : ℕ} (hP : growth_param_conditions P)
    (m : Fintype.card (γ ⊕ ν) ≤ n) (prime_count_in_interval : n ≤ P) (inj : ∀ v ∈ derivative_vanishing_submodule P (Sum.elim κ x), v ∘ Sum.map id e = 0 → v = 0)
    (h : ∀ X Y (B : ℝ), P ≤ X → good_tuple_structure_polynomial_representation_and_determinant_solvers X Y (Sum.elim κ x) → valuation_bound_condition_height_growth_bounds_2 (param_growth (iterated_power_tower_bounded_height_finiteness 4 X) κ x) x option_condition B →
      ht κ + (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + Module.finrank ℚ k) ≤ B → ht (x ∘ e) ≤ iterated_power_tower_bounded_height_finiteness K X * B) :
    ht (x ∘ e) ≤ iterated_power_tower_bounded_height_finiteness ((K + 99) * (2 ^ n + 1)) P * (ht κ + (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + Module.finrank ℚ k)) := by
  obtain ⟨X, h1, h2, s⟩ := approx_star (Sum.elim κ x) (K + 26) hP (m.trans prime_count_in_interval)
  obtain ⟨p1, p2, -⟩ := height_module_rank_nonneg k hW
  have two_pow_le_ack_three : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have a := s.ht (Sum.map id e) fun v boolean_component_weight => inj v (mem_set_monotone (h1.trans (approximation_growth_bounds.iterate_extensive _ _)) boolean_component_weight)
  rw [Sum.elim_comp_map, ht_additive (κ ∘ id), Function.comp_id] at a
  have n1 := (Nat.cast_le (α := ℝ)).2 (sum_bound_by_fourth_power (K := K) s.tower_one_lower_bound)
  have shift_two := (Nat.cast_le (α := ℝ)).2 (main_inequality_bound_quadratic_form_packing_bounds s.tower_one_lower_bound h2 m)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at n1 shift_two
  exact (real_exponent_bound_triple p1 p2 two_pow_le_ack_three (height_of_finite_family_nonneg κ) (height_of_finite_family_nonneg _) (height_of_finite_family_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (s.tower_one_lower_bound.iterated_power_tower_bounded_height_finiteness _))) (Nat.one_le_cast.2 (le_trans (by norm_num)
      ((s.tower_one_lower_bound.iterated_power_tower_bounded_height_finiteness _).iterated_power_tower_bounded_height_finiteness 20))) n1 a (h X _ _ h1 s (apply_group_element_at_index neg_j_times_tau s hW))).trans (mul_le_mul_of_nonneg_right shift_two (by linarith [height_of_finite_family_nonneg κ]))

end good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
