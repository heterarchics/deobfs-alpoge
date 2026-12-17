import Proofs.covers_log_bound
import Proofs.galois_vanishing_ratios

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.U
open Matrix Complex matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open MvPolynomial (aeval eval monomial)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open matrix_quadratic_form_bounds.number_theoretic_transfer (bounded_prime_ideal valuation_ring_contraction filter_add_step)
open scoped IntermediateField
open NumberField
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {ζ : ℂ} {m m₀ : ℕ}

theorem congruence_preserves {n l : ℕ} {A B : sq_matrix n ℤ} (h : congruent_mod_n l A B) : gamma_existence_2 l A = gamma_existence_2 l B := Matrix.ext fun i j =>
  sub_eq_zero.1 ((Int.cast_sub _ _).symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h i j)))
theorem reduction_mul_multiplicative {n l : ℕ} (A B : sq_matrix n ℤ) : gamma_existence_2 l (A * B) = gamma_existence_2 l A * gamma_existence_2 l B := Matrix.map_mul (f := Int.castRingHom _)
theorem refl_conjugation_membership (field_automorphism_transfer_instance : field_automorphism_transfer) (fr : h_injectivity_bound) (z : is_admissible_algebraic_number C ζ) (eval_shift_hom : commutativity_under_transfer C) : ∃ c : ℕ, ∀ (I : index_data_structure C m) x S X U N v σ₁ u₁, shift_le_x I ζ x S → Is I X S →
    I.t → (∀ i, IsAlgebraic ℚ (S i)) → unimodular_closure_property D U (x false) → D.projection_structure_step_filtration_projection U N v → C.is_Galois_equivariant_pair σ₁ (x false) (x true) u₁ →
    ∀ l Y (Λ : AuxiliaryDataStructure C ζ m₀ l Y), 0 < l → 2 ≤ Y → ∃ (M : ℕ) (v' : _), 0 < M ∧ M ≤ 2 ^ Y ^ c ∧ ∀ (O : ValuationSubring ℂ) σ,
      O.valuation (M : ℂ) = 1 → (∀ i, S i ∈ O) → valuation_ring_contraction O σ → σ ζ = ζ → (∀ c, σ (S (I.u false c)) = S (I.u true c)) →
      symplectic_family_condition I Λ (gamma_existence_2 l v) v' X x S O true := by
  obtain ⟨c, fr⟩ := fr D C ζ z m₀
  refine ⟨c, fun I x S X U N v σ₁ u₁ hat his t alg block_sign_matrix hpr m1 l Y Λ p_adic_prime_nonzero homogeneous_valuation_norm_bounds => ?_⟩
  obtain ⟨M, M0, good_point_struct, fr⟩ := fr l Y Λ homogeneous_valuation_norm_bounds
  obtain ⟨u', m', i⟩ := C.inv _ _ _ _ m1
  refine ⟨M, gamma_existence_2 l (u₁ l) * gamma_existence_2 l v * gamma_existence_2 l (u' l), M0, good_point_struct, fun O σ unit_divisor hO iterated_f_final_property e f g rel => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hat.2 false
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := hat.2 true
  obtain ⟨u, mk⟩ := field_automorphism_transfer_instance D C ζ z σ I.c₀ _ a1 _ bound_iterated a2 e fun c => by rw [← a3, ← card_le_two_pow_T, f]
  obtain ⟨g', r, h⟩ := Λ.p_adic_main_theorem σ _ _ u e mk
  obtain ⟨T, q, A, -, mem_A_zero_iff, hT⟩ := his.1
  obtain rfl : g' = g := Subtype.ext (Equiv.ext fun ω => fr _ bound_iterated _ O k_leq_R_bound unit_divisor (fun c => card_le_two_pow_T c ▸ hO _) ⟨T, q, by
      simp only [← card_le_two_pow_T]
      exact matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.valuation_product_unit _ ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => hO _)) ((O.valuation_le_one_iff _).2 (hO (I.χ true)))
        (by rw [mul_comm, hT, mem_A_zero_iff t, pow_zero, map_one])⟩ _ _ fun a => by
    have b := real_unit_in_integral_closure (Λ := Λ) hat false (a, ω)
    have := O.valuation.map_add_lt (iterated_f_final_property _ (algebraic_integral_closure_preserved alg b) (mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 b O hO)) (rel (a, ω))
    rwa [sub_add_sub_cancel, show σ (Λ.U I.c₀ (x false) (a, ω)) = Λ.U I.c₀ (x true) (a, g'.1 ω) from h _ _ _] at this)
  have i_two_ge_one := congruence_preserves (i l p_adic_prime_nonzero)
  have inv_gamma_mul_eq_one := congruence_preserves (eval_shift_hom _ _ _ U N v (C.mul _ _ _ _ _ _ _ mk m') block_sign_matrix hpr l p_adic_prime_nonzero)
  simp only [reduction_mul_multiplicative] at i_two_ge_one inv_gamma_mul_eq_one
  rw [r, mul_assoc, mul_assoc, ← inv_gamma_mul_eq_one, ← mul_assoc, ← mul_assoc,
    mul_eq_one_comm.1 (i_two_ge_one.trans (Matrix.map_one _ Int.cast_zero Int.cast_one)), one_mul]
theorem log_height_option_bound_diophantine_approximation_valuation_3 (hH : matrix_quadratic_form_bounds.number_theoretic_transfer.solution_set_linear_encoding) {k : Type} [Field k] [NumberField k] {y : Fin m → k} {H : ℝ} (h : ∀ i, Height.logHeight₁ (y i) ≤ H) :
    (Height.logHeight fun o : Option (Fin m) => o.elim 1 y) ≤ m * H := by
  simpa using (hH k k _ y).2.2.trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i)
theorem predicate_multiplicative_over_product {k : Type} [Field k] [NumberField k] {r : ℕ} {u : Fin r → k} {H : ℝ} (h : ∀ c, Height.logHeight₁ (u c) ≤ H)
    (H0 : 0 ≤ H) (T : Finset (Fin r)) : Height.logHeight₁ (∏ c ∈ T, u c) ≤ r * H := by
  have := (Height.logHeight₁_prod_le T u).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => h c)
  rw [nsmul_eq_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by simpa using T.card_le_univ)) H0)
theorem sum_log_primes_bound_diophantine_approximation_valuation_3_2 {c : ℕ} (c0 : 0 < c) (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime ∧ p ∣ c) : ∑ p ∈ s, Real.log p ≤ c :=
  (sum_log_weighted_monotone s c0 h).trans (log_le_pow_bound c0 Nat.lt_two_pow_self.le)

def bad_prime_condition (ζ : ℂ) {r : ℕ} (u : Fin r → ℂ) (T : Finset (Fin r)) {k : vector_field_and_frame_conditions} (φ : k →+* ℂ) (c₁ : Fin r) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ), O.valuation (p : ℂ) < 1 ∧ valuation_ring_contraction O σ ∧ σ ζ = ζ ∧ (∀ a : k, σ a = φ a) ∧
    σ (u c₁) ≠ u c₁ ∧ O.valuation (∏ c ∈ T, u c) = 1 ∧ (∀ c, u c ∈ O) ∧ ∀ c, O.valuation (u c - σ (u c)) ≤ O.valuation (u c₁ - σ (u c₁))
theorem main_bad_prime_application (field_automorphism_transfer_instance : field_automorphism_transfer) (fr : h_injectivity_bound) (left_kernel_of_one_minus_eps : matrix_quadratic_form_bounds.number_theoretic_transfer.rational_point_approximation_bound) (hH : matrix_quadratic_form_bounds.number_theoretic_transfer.solution_set_linear_encoding) (z : is_admissible_algebraic_number C ζ) (eval_shift_hom : commutativity_under_transfer C) (e : extended_configuration_data (C.r 3) Empty ↪ Fin m)
    {a : ℕ} (ho : bounded_integral_element_diophantine_approximation_valuation_3 a ζ) : ∃ c : ℕ, ∀ y (k k₁ : vector_field_and_frame_conditions) [NumberField k₁] η U N v c₀ T (φ : k₁ →+* ℂ) c₁ (s : Finset ℕ) (B : ℕ), C.monotone_predicate_le k y →
    C.bounded_growth_embeddings k y η → k ≤ k₁ → ζ ∈ k₁ → unimodular_closure_property D U y → D.projection_structure_step_filtration_projection U N v → C.θ 3 y c₀ ≠ 0 → T ∈ C.𝒯 3 →
    (m * ((C.r 3 + 6) * (a + 1)) + 1) * Module.finrank ℚ k₁ ^ 2 ≤ B → s.Nonempty →
    (∀ p ∈ s, bad_prime_condition ζ (proportional_entries_from (C.θ 3) c₀ y) T φ c₁ p) → compatible_subring_structure C ζ m₀ m c B η y v s := by
  obtain ⟨c, refl_conjugation_membership⟩ := refl_conjugation_membership (m := m) (m₀ := m₀) field_automorphism_transfer_instance fr z eval_shift_hom
  refine ⟨c, fun y k k₁ _ η U N v c₀ T φ c₁ s B opaque_X_property_from_group_data hs le conditional_vector_map block_sign_matrix hpr n0 hT hB ⟨p₁, hp₁⟩ hQ => ?_⟩
  obtain ⟨-, O₁, τ, -, -, f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, -⟩ := hQ p₁ hp₁
  obtain ⟨x', u₁, m1, -⟩ := (C.ex 3 τ three_pos dvd_rfl (ring_aut_fixes_primitive_root z f1)).1 y opaque_X_property_from_group_data.1
  obtain ⟨n1, r1⟩ := galois_vanishing_ratios.equiv_preserves_nonvanishing_and_ratio z f1 m1 c₀
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := number_field_embedding_pair_extension k₁ φ
  have h_mem_lattice_2 : ∀ b ∈ k₁, b ∈ k' := fun b h => (congrArg (· ∈ k') (hι ⟨b, h⟩)).mp (ι ⟨b, h⟩).2
  have h_mem_lattice_4 : ∀ b ∈ k₁, τ b ∈ k' := fun b h => (congrArg (· ∈ k') ((hι' ⟨b, h⟩).trans (f2 ⟨b, h⟩).symm)).mp (ι' ⟨b, h⟩).2
  have h_pi_val_discrete : ∀ c, proportional_entries_from (C.θ 3) c₀ y c ∈ k₁ := fun c => le (opaque_X_property_from_group_data.2.2.2 c c₀)
  obtain ⟨u, u1, double_submodule_via_product⟩ : ∃ u : Bool → Fin (C.r 3) → k', (∀ c, (u false c : ℂ) = proportional_entries_from (C.θ 3) c₀ y c) ∧
      ∀ c, (u true c : ℂ) = τ (proportional_entries_from (C.θ 3) c₀ y c) :=
    ⟨fun j c => cond j ⟨_, h_mem_lattice_4 _ (h_pi_val_discrete c)⟩ ⟨_, h_mem_lattice_2 _ (h_pi_val_discrete c)⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y', yz, h_cubic_result, diophantine_soln, h_eventual_log_bound, diophantine_bound, -, -, cubic_diophantine_bound_for_helper_fn⟩ := coord_change_map e c₀ true (u false c₁ - u true c₁) ⟨ζ, h_mem_lattice_2 _ conditional_vector_map⟩
    (fun j => (∏ c ∈ T, u j c)⁻¹) u (fun c => (u false c - u true c) / (u false c₁ - u true c₁)) (fun _ => 0) Empty.elim
  have z0 : u false c₁ - u true c₁ ≠ 0 := sub_ne_zero.2 fun e => l_fixes_vector_c (by rw [← double_submodule_via_product, ← e, u1])
  have p1 : ((∏ c ∈ T, u false c : k') : ℂ) = ∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c := by simp [u1]
  have p2 : ((∏ c ∈ T, u true c : k') : ℂ) = τ (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c) := by simp [double_submodule_via_product]
  have p0 : ∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c ≠ 0 := fun e => by simp [e] at bracket_mul_vec_commute_phi
  have hat : shift_le_x (branching_selector e c₀ true) ζ (cond · x' y) fun i => y' i := ⟨by simp only [h_cubic_result], Bool.forall_bool.2
    ⟨⟨opaque_X_property_from_group_data.1, n0, fun c => by simp only [h_eventual_log_bound, u1]; rfl⟩, (C.wf _ _ _ _ m1).2.1, n1.1 n0, fun c => by simp only [h_eventual_log_bound, double_submodule_via_product, r1]; rfl⟩⟩
  have his : ∀ X, Is (branching_selector e c₀ true) X y' := fun X => ⟨⟨T, hT, 0, Nat.zero_le _, fun _ => rfl, fun j => by
      simp only [diophantine_soln, h_eventual_log_bound, pow_zero]
      refine inv_mul_cancel₀ fun h => p0 ?_
      cases j
      exacts [p1.symm.trans (congrArg Subtype.val h), (map_eq_zero τ).1 (p2.symm.trans (congrArg Subtype.val h))]⟩,
    fun _ => ⟨⟨c₁, by rw [yz, h_eventual_log_bound, h_eventual_log_bound]⟩, fun c => by rw [yz, h_eventual_log_bound, h_eventual_log_bound, diophantine_bound, mul_div_cancel₀ _ z0]⟩, fun h => absurd rfl h⟩
  have eta_pos := hs.1
  obtain ⟨t, real_commutation_property, t0, t1, t2⟩ := nonzero_element_existence hs n0
  obtain ⟨H, one_le_h, h_coeff_vanishes_3⟩ : ∃ H : ℝ, Module.finrank ℚ k' * (η + a + 1) ≤ H ∧ m * ((C.r 3 + 6) * H) ≤ B * (η + 1) :=
    ⟨Module.finrank ℚ k₁ ^ 2 * ((a + 1) * (η + 1)), mul_le_mul (by exact_mod_cast hk') (by nlinarith [mul_nonneg a.cast_nonneg eta_pos])
      (by positivity) (by positivity), by
      have : ((m * ((C.r 3 + 6) * (a + 1)) * Module.finrank ℚ k₁ ^ 2 : ℕ) : ℝ) ≤ B :=
        Nat.cast_le.2 ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hB)
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this (by positivity))
      push_cast; ring⟩
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')
  have d1 := mul_nonneg d0 eta_pos
  have d2 := mul_nonneg d0 a.cast_nonneg
  have hu : ∀ j c, Height.logHeight₁ (u j c) ≤ H := Bool.forall_bool.2
    ⟨fun c => (main_theorem_17 _ (h_mem_lattice_2 _ (le real_commutation_property)) t0 t1 (u1 c ▸ t2 c)).trans (by linarith), fun c => (main_theorem_17 _ (h_mem_lattice_4 _ (le real_commutation_property))
      ((map_ne_zero τ).2 t0) (t1.map τ) (by rw [double_submodule_via_product, ← map_mul]; exact (t2 c).map τ)).trans (by linarith)⟩
  have hd : ∀ c, Height.logHeight₁ (u false c - u true c) ≤ 3 * H := fun c => by
    have a := Height.logHeight₁_sub_le (u false c) (u true c)
    rw [totalWeight_eq_finrank] at a
    have := mul_le_of_le_one_right d0 (show Real.log 2 ≤ 1 by have := Real.log_two_lt_d9; linarith)
    linarith [hu false c, hu true c]
  have H0 : 0 ≤ H := by linarith
  have H1 := mul_nonneg (C.r 3).cast_nonneg H0
  choose! pp O σ vp iterated_f_final_property g1 g2 _ un mem max_bound_bounded_arithmetic_instances_3_2 using hQ
  have eta2_over_eta3_cubed : ∀ p ∈ s, ∀ b ∈ k₁, σ p b = τ b := fun p h b c => (g2 p h ⟨b, c⟩).trans (f2 ⟨b, c⟩).symm
  have lt : ∀ p ∈ s, ∀ b ∈ k₁, b ∈ O p → (O p).valuation (b - τ b) < 1 := fun p h b c d => by
    rw [Valuation.map_sub_swap, ← eta2_over_eta3_cubed p h b c]; exact iterated_f_final_property p h b (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.elements_of_k_are_algebraic _ c) d
  have rotated_exponential : ∀ p ∈ s, ∀ i, (y' i : ℂ) ∈ O p := fun p h => by
    have good_dim := fun c => ((O p).valuation_le_one_iff _).1 (lt p h _ (h_pi_val_discrete c) (mem p h c)).le
    refine cubic_diophantine_bound_for_helper_fn (fun x => (x : ℂ) ∈ O p) (zero_mem _) (by simpa [u1, double_submodule_via_product] using good_dim c₁) (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.integral_implies_mem_R _ z.1) (fun j => ?_)
      (Bool.forall_bool.2 ⟨fun c => u1 c ▸ mem p h c, fun c => by simpa [double_submodule_via_product] using sub_mem (mem p h c) (good_dim c)⟩) (fun c => ?_)
      (fun _ => zero_mem _) (·.elim) <;> rw [← ValuationSubring.valuation_le_one_iff]
    · have := lt p h _ (prod_mem fun c _ => h_pi_val_discrete c) (prod_mem (t := T) fun c _ => mem p h c)
      cases j <;> rw [IntermediateField.coe_inv, map_inv₀]
      · rw [p1, un p h, inv_one]
      · rw [p2, ← sub_sub_cancel (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c) (τ _), Valuation.map_sub_eq_of_lt_left _ (this.trans_eq (un p h).symm),
          un p h, inv_one]
    · simpa [u1, double_submodule_via_product, eta2_over_eta3_cubed p h _ (h_pi_val_discrete _)] using div_le_one_of_le₀ (max_bound_bounded_arithmetic_instances_3_2 p h c) zero_le
  have wp := fun p h => (valuation_lt_one_comap_iff (algebraMap k' ℂ) (O p) (p : k')).2 (by simpa using vp p h)
  refine ⟨branching_selector e c₀ true, (cond · x' y), k', ‹_›, y', fun p => (O p).comap (algebraMap k' ℂ), rfl, hat, by rwa [yz],
    hk'.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hB), (log_height_option_bound_diophantine_approximation_valuation_3 hH (cubic_diophantine_bound_for_helper_fn (Height.logHeight₁ · ≤ (C.r 3 + 6) * H)
      (by rw [Height.logHeight₁_zero]; linarith) (by linarith [hd c₁])
      ((main_theorem_17 _ (one_mem _) one_ne_zero (one_bounded_integral_diophantine_approximation_valuation_3.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith))
      (fun j => by rw [Height.logHeight₁_inv]; linarith [predicate_multiplicative_over_product (hu j) H0 T]) (fun j c => by linarith [hu j c])
      (fun c => by linarith [hd c, hd c₁, log_height_quotient_subadditivity (u false c - u true c) (u false c₁ - u true c₁)])
      (fun _ => by rw [Height.logHeight₁_zero]; linarith) (·.elim))).trans h_coeff_vanishes_3, fun P _ => ⟨his P, fun p h => ⟨pp p h, wp p h, rotated_exponential p h,
      (valuation_lt_one_comap_iff _ _ _).2 (by simpa [yz, u1, double_submodule_via_product] using lt p h _ (h_pi_val_discrete c₁) (mem p h c₁))⟩, fun l Y Λ lp _ homogeneous_valuation_norm_bounds => ?_⟩⟩
  obtain ⟨M, v', M0, good_point_struct, hM⟩ := refl_conjugation_membership _ _ _ P U N v τ u₁ hat (is_property_preserved_under_ring_hom (algebraMap k' ℂ) (his P) le_rfl) rfl
    (fun i => matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.elements_of_k_are_algebraic _ (y' i).2) block_sign_matrix hpr m1 l Y Λ lp.pos homogeneous_valuation_norm_bounds
  refine ⟨M, v', M0, good_point_struct.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)), fun p h n O' e' => ?_⟩
  replace e' : O'.comap (algebraMap k' ℂ) = (O p).comap (algebraMap k' ℂ) := e'
  obtain ⟨σ', h_sigma_mem, hσ'⟩ := left_kernel_of_one_minus_eps k' (O p) O' (σ p) e'.symm (iterated_f_final_property p h)
  have analytic_zeta_polynomial_dependence_result : ∀ b ∈ k₁, σ' b = τ b := fun b c => (hσ' b (h_mem_lattice_2 b c) (eta2_over_eta3_cubed p h b c ▸ h_mem_lattice_4 b c)).trans (eta2_over_eta3_cubed p h b c)
  exact hM O' σ' (valuation_nat_eq_one_when_coprime O' (by rw [← map_natCast (algebraMap k' ℂ), ← valuation_lt_one_comap_iff, e']; exact wp p h) (pp p h) n)
    (fun i => (e'.ge (rotated_exponential p h i) : y' i ∈ O'.comap (algebraMap k' ℂ))) h_sigma_mem ((analytic_zeta_polynomial_dependence_result _ conditional_vector_map).trans f1) fun c => by
      simp only [h_eventual_log_bound, u1, double_submodule_via_product, analytic_zeta_polynomial_dependence_result _ (h_pi_val_discrete c)]

end almost_complex_lattice_automorphic.H.U
