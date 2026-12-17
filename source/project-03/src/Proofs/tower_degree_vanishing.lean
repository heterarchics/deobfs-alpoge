import Proofs.homogeneous_vanishing_height
import Proofs.log_height_product_bound
import Proofs.theta_weighted_homogeneity
import Proofs.computable_fn_closure

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K MvPolynomial Height Module homogeneous_vanishing_height

def tower_exponent_bound_matrix_quadratic_forms (g N : ℕ) : ℕ := (g + 1) * ((g + 1) * N ^ 2) ^ g

def tower_degree_bound_matrix_quadratic_forms (g N : ℕ) : ℕ :=
  N ^ g * N ^ g * ((g + 2) ^ tower_exponent_bound_matrix_quadratic_forms g N * ((g + 2) ^ tower_exponent_bound_matrix_quadratic_forms g N + tower_exponent_bound_matrix_quadratic_forms g N)) +
    tower_exponent_bound_matrix_quadratic_forms g N

theorem tower_degree_bound_computable : Computable₂ tower_degree_bound_matrix_quadratic_forms := by
  have hg : Computable fun x : ℕ × ℕ => x.1 + 1 := number_field_discriminant_height_bounds.computable_function_closure_3.add .fst (.const 1)
  have hd : Computable fun x : ℕ × ℕ => tower_exponent_bound_matrix_quadratic_forms x.1 x.2 :=
    number_field_discriminant_height_bounds.computable_function_closure_3.mul hg (number_field_discriminant_height_bounds.computable_function_closure_3.pow (number_field_discriminant_height_bounds.computable_function_closure_3.mul hg (number_field_discriminant_height_bounds.computable_function_closure_3.pow .snd (.const 2))) .fst)
  have hn : Computable fun x : ℕ × ℕ => (x.1 + 2) ^ tower_exponent_bound_matrix_quadratic_forms x.1 x.2 := number_field_discriminant_height_bounds.computable_function_closure_3.pow (number_field_discriminant_height_bounds.computable_function_closure_3.add .fst (.const 2)) hd
  have hN : Computable fun x : ℕ × ℕ => x.2 ^ x.1 := number_field_discriminant_height_bounds.computable_function_closure_3.pow .snd .fst
  exact number_field_discriminant_height_bounds.computable_function_closure_3.add (number_field_discriminant_height_bounds.computable_function_closure_3.mul (number_field_discriminant_height_bounds.computable_function_closure_3.mul hN hN) (number_field_discriminant_height_bounds.computable_function_closure_3.mul hn (number_field_discriminant_height_bounds.computable_function_closure_3.add hn hd))) hd

namespace homogeneous_vanishing_height

theorem auxiliary_height_bound_with_nonvanishing_derivative {A Λ κ L : Type} [Fintype κ] [Field L] [NumberField L] (i : L →+* ℂ) {q : A → κ → ℂ}
    {t : Λ → A} {x : Λ → κ → L} {h : ℝ} (h0 : 0 ≤ h) (hx : ∀ l, residue_pair_def i (x l) (q (t l)))
    (hh : ∀ l, logHeight (x l) ≤ h) {d : ℕ}
    (dense : ∀ ρ : (Fin d → κ) → ℂ, (∀ l, ∑ m, ρ m * ∏ j, q (t l) (m j) = 0) → ∀ a, ∑ m, ρ m * ∏ j, q a (m j) = 0)
    {R : MvPolynomial κ ℂ} (hR : R.IsHomogeneous d) (boolean_component_weight : ∀ a, eval (q a) R = 0) {s : κ}
    (hd : ∃ a, eval (q a) (pderiv s R) ≠ 0) :
    ∃ v : (Fin d → κ) → L, (∀ a, eval (q a) (∑ m, C (i (v m)) * ∏ j, X (m j)) = 0) ∧
      (∃ a, eval (q a) (pderiv s (∑ m, C (i (v m)) * ∏ j, X (m j) : MvPolynomial κ ℂ)) ≠ 0) ∧ (∃ m, v m = 1) ∧
      logHeight v ≤ Fintype.card κ ^ d * (Fintype.card κ ^ d * finrank ℚ L + d * h) := by
  obtain ⟨ρ, rfl⟩ := homogeneous_poly_as_monomial_sum_homogeneous_vanishing_height d R hR
  obtain ⟨a, ha⟩ := hd
  have value : ∀ (w : (Fin d → κ) → ℂ) l,
      ∑ m, w m * ∏ j, q (t l) (m j) = 0 ↔ ∑ m, w m * i (∏ j, x l (m j)) = 0 := fun w l => by
    obtain ⟨c, c0, e⟩ := hx l
    rw [← mul_eq_zero_iff_left (pow_ne_zero d c0) (b := ∑ m, w m * i _), Finset.mul_sum, e]
    simp [Finset.prod_mul_distrib, mul_left_comm]
  simp only [map_sum, pderiv_C_mul, map_mul, eval_C, eval_prod, eval_X] at boolean_component_weight ha ⊢
  obtain ⟨v, v1, v2, v3, bound_g_by_beta_J⟩ := rational_null_vector_with_bounded_height i (fun l (m : Fin d → κ) => ∏ j, x l (m j))
    (mul_nonneg d.cast_nonneg h0)
    (fun l => (logHeight_finset_prod_le_sum fun _ => x l).trans (by simpa using mul_le_mul_of_nonneg_left (hh l) d.cast_nonneg))
    _ ρ (fun l => (value ρ l).1 (boolean_component_weight _)) ha
  refine ⟨v, dense _ fun l => (value _ l).2 ?_, ⟨a, v2⟩, v3, by simpa using bound_g_by_beta_J⟩
  simpa only [map_sum, map_mul, map_zero] using congrArg i (v1 l)

variable {g N M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : Type}

theorem even_N_composition_property (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) (f : κ → connected_decomposition_group_action (Fin g) N) : noetherian_property_homogeneous_vanishing_height fun a => lift_to_away_den N Ω a ∘ f := by
  intro τ _ H hH
  have := Fintype.ofFinite τ
  choose n hn using fun t => (hH t).1
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (periodic_eigenform_structure.weighted_homogeneous_prod_nonvanishing h Finset.univ
    (fun t _ => homogeneous_poly_theta_eval_weighted h hN f (hn t)) fun t _ => Function.ne_iff.2 (hH t).2)
  rw [Finset.prod_apply] at ha
  exact ⟨a, fun t => Finset.prod_ne_zero_iff.1 ha t (Finset.mem_univ t)⟩

theorem zmodq_module_extension (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) (N₀ : N ≠ 0) (f : Option (Option (Fin g)) → connected_decomposition_group_action (Fin g) N) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous (tower_exponent_bound_matrix_quadratic_forms g N) ∧ ∀ a, eval (lift_to_away_den N Ω a ∘ f) Q = 0 := by
  obtain ⟨P, hP, hi⟩ := linear_independent_homogeneous_option_polynomials (κ := Option (Fin g)) (((g + 1) * N ^ 2) ^ g)
  rw [Fintype.card_option, Fintype.card_fin] at hP
  refine dependent_eval_yields_common_vanishing_polynomial _ hP hi fun hi => ?_
  have e := periodic_eigenform_structure.plus_two_bounded_by_l h hN N₀ (by positivity) (fun u => homogeneous_poly_theta_eval_weighted h hN f (hP u)) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
    mul_pow _ (_ ^ g), ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)

theorem density_extension_from_special_points [Fintype κ] (dense : weighted_homogeneous_nonvanishing_matrix_quadratic_forms_2) (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) (M₀ : M ≠ 0) {d : ℕ}
    (hM : N * d.factorial ∣ M) (f : κ → connected_decomposition_group_action (Fin g) N) (ρ : (Fin d → κ) → ℂ)
    (hρ : ∀ l, ∑ m, ρ m * ∏ j, lift_to_away_den N Ω (scaled_lattice_vector_matrix_quadratic_forms_2 M l) (f (m j)) = 0) (a : V (Fin g)) :
    ∑ m, ρ m * ∏ j, lift_to_away_den N Ω a (f (m j)) = 0 := by
  by_contra ha
  obtain ⟨l, hl⟩ := dense g N M d 1 Ω {∑ m, C (ρ m) * ∏ j, X (0, f (m j))} h hN M₀ hM
    (by
      rw [Finset.sum_singleton]
      refine (IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul ?_ _).totalDegree_le
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ ((0 : Fin 1), f (m j)))
    fun H hH => by
      rw [Finset.mem_singleton.1 hH]
      exact ⟨⟨∑ _j : Fin d, Pi.single 0 1, IsWeightedHomogeneous.sum _ _ _ fun m _ =>
        (IsWeightedHomogeneous.prod _ _ _ fun j _ => isWeightedHomogeneous_X ℂ _ _).C_mul _⟩,
        fun _ => a, by simpa using ha⟩
  exact hl _ (Finset.mem_singleton_self _) (by simpa using hρ (l 0))

theorem pderiv_rename_commute_homogeneous_vanishing_height_2 {ι : Type} [Fintype ι] [Fintype κ] {f : κ → ι} {b : ι} (hb : b ∉ Set.range f) (x : ι → ℂ)
    (Q : MvPolynomial (Option κ) ℂ) :
    eval x (pderiv b (rename (fun o => o.elim b f) Q)) = eval (x ∘ fun o => o.elim b f) (pderiv none Q) := by
  classical
  have c := sum_pderiv_rename_reindex (fun o : Option κ => o.elim b f) x (Pi.single b 1) Q
  have hf : ∀ o, f o ≠ b := fun o h => hb ⟨o, h⟩
  simpa [Fintype.sum_option, Pi.single_apply, hf] using c

theorem exists_monic_polynomial (bounded_degree_polynomial_representation_height_integrality_etal : height_bounded_proportional_point) (dense : weighted_homogeneous_nonvanishing_matrix_quadratic_forms_2) {L : Type} [Field L] [NumberField L]
    (z : theta_data_structure g M L) (hN : Even N) (M₀ : M ≠ 0) (hM : N * (tower_exponent_bound_matrix_quadratic_forms g N).factorial ∣ M)
    (e : Option (Option (Fin g)) → connected_decomposition_group_action (Fin g) N) (free : ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n,
      Q.IsHomogeneous n → (∀ a, eval ((lift_to_away_den N z.Ω a ∘ e) ∘ some) Q = 0) → Q = 0) :
    ∃ v : (Fin (tower_exponent_bound_matrix_quadratic_forms g N) → Option (Option (Fin g))) → L,
      (∀ a, eval (lift_to_away_den N z.Ω a ∘ e) (∑ m, C (z.i (v m)) * ∏ j, X (m j)) = 0) ∧
      (∃ a, eval (lift_to_away_den N z.Ω a ∘ e) (pderiv none (∑ m, C (z.i (v m)) * ∏ j, X (m j) : MvPolynomial _ ℂ)) ≠ 0) ∧
      (∃ m, v m = 1) ∧ logHeight v ≤ ((g + 2) ^ tower_exponent_bound_matrix_quadratic_forms g N * ((g + 2) ^ tower_exponent_bound_matrix_quadratic_forms g N +
        tower_exponent_bound_matrix_quadratic_forms g N) : ℕ) * (logHeight z.y + finrank ℚ L) := by
  choose x hx hh using bounded_degree_polynomial_representation_height_integrality_etal g N M L z M₀ (dvd_of_mul_right_dvd hM)
  have h0 := logHeight_nonneg z.y
  obtain ⟨Q, vandermonde_and_nonvanishing, hQ, boolean_component_weight⟩ := zmodq_module_extension z.symm_implies hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) e
  obtain ⟨R, hR, hw, hs⟩ := homogeneous_vanishing_with_nonzero_derivative (even_N_composition_property z.symm_implies hN e) none free _ Q vandermonde_and_nonvanishing hQ boolean_component_weight
  obtain ⟨v, v1, v2, v3, bound_g_by_beta_J⟩ := auxiliary_height_bound_with_nonvanishing_derivative z.i (q := fun a => lift_to_away_den N z.Ω a ∘ e) (t := scaled_lattice_vector_matrix_quadratic_forms_2 M)
    (x := fun l => x l ∘ e) h0 (fun l => (hx l).imp fun c hc => ⟨hc.1, congrArg (· ∘ e) hc.2⟩)
    (fun l => (logHeight_comp_le _ _).trans (hh l)) (density_extension_from_special_points dense z.symm_implies hN M₀ hM e) hR hw hs
  refine ⟨v, v1, v2, v3, bound_g_by_beta_J.trans ?_⟩
  rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin, ← Nat.cast_pow]
  generalize (g + 2) ^ tower_exponent_bound_matrix_quadratic_forms g N = n
  generalize tower_exponent_bound_matrix_quadratic_forms g N = d
  push_cast
  rw [mul_assoc]
  gcongr
  nlinarith [mul_nonneg n.cast_nonneg h0, mul_nonneg (d.cast_nonneg (α := ℝ)) (finrank ℚ L).cast_nonneg]

end homogeneous_vanishing_height

theorem final_conclusion_matrix_quadratic_forms_2 (kernel : homogeneous_derivative_vanishing) (bounded_degree_polynomial_representation_height_integrality_etal : height_bounded_proportional_point) (dense : weighted_homogeneous_nonvanishing_matrix_quadratic_forms_2) :
    spec_map_vanishing tower_degree_bound_matrix_quadratic_forms := by
  intro g N M L _ _ z hN hI M₀ hM
  have hd : tower_exponent_bound_matrix_quadratic_forms g N ≤ tower_degree_bound_matrix_quadratic_forms g N := Nat.le_add_left _ _
  obtain ⟨f, free⟩ := existence_polynomial_nonvanishing (p := lift_to_away_den N z.Ω) (build_frame N z.Ω) (even_N_composition_property z.symm_implies hN id)
    (fun n Q => kernel g N n z.Ω Q z.symm_implies) fun a => Function.ne_iff.1 (hI _ z.symm_implies a)
  choose ρ product_triple_le rho_eq_s_on_G2 h_rho_properties h_rho_property using fun b : connected_decomposition_group_action (Fin g) N => exists_monic_polynomial bounded_degree_polynomial_representation_height_integrality_etal dense z hN M₀
    ((mul_dvd_mul_left N (Nat.factorial_dvd_factorial hd)).trans hM) (fun o => o.elim b f) free
  refine ⟨f, _, ρ, hd, free, ?_, fun b hb => ?_⟩
  · refine ((log_height_flattened_product_bound ρ h_rho_properties).trans (Finset.sum_le_sum fun b _ => h_rho_property b)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right _ _))
      (add_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _))
  · intro P
    have e : P = rename (fun o : Option (Option (Fin g)) => o.elim b f) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) := by
      simp only [P, map_sum, map_mul, map_prod, rename_C, rename_X]
    simp only [e, eval_rename, pderiv_rename_commute_homogeneous_vanishing_height_2 hb]
    exact ⟨product_triple_le b, rho_eq_s_on_G2 b⟩

end matrix_quadratic_forms
