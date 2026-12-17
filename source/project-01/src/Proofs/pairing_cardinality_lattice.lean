import Proofs.lattice_congruence_quadratic

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M} {γ : equivalence_transform_data (Fin g)}

private theorem card_symmetric_group_pairing (g M : ℕ) : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) = M ^ (2 * g) := by
  simp [two_mul, pow_add]

theorem card_pairings_binary (g : ℕ) : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) = 4 ^ g := by
  rw [card_symmetric_group_pairing, pow_mul]; norm_num

theorem base_point_in_lattice (hM : M ≠ 0) (hN : N ∣ M) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) : congruent_mod_lattice_matrix_quadratic_forms_2 M (scaled_y0 b) 0 := by
  simpa using (congruence_add_quotient_lift 0 b).val_aeval_dvd hM hN

theorem congruence_of_equal_functions {ρ ρ' : V (Fin g) → Option (Fin g) → ℂ} (h : ∀ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M, ρ (scaled_y0 b) = ρ' (scaled_y0 b))
    (h' : ∀ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N, ρ (a + scaled_y0 b) = ρ' (a + scaled_y0 b)) : ideal_generator_map N M a χ ρ = ideal_generator_map N M a χ ρ' := by
  funext i
  rcases i with b | b | ⟨I, b⟩ <;> simp only [ideal_generator_map, h, h']

theorem equivalence_transform_data.perm_preserves_agreement_sets.proportional_under_isomorphism (hP : theta_quasi_periodicity_matrix_quadratic_forms_2) (sym_implies : symmetric_positive_definite_imaginary Ω) (h_is_symm_3 : symmetric_positive_definite_imaginary Ω') (h : γ.perm_preserves_agreement_sets Ω Ω') :
    ∃ c : ℂ, c ≠ 0 ∧ ideal_generator_map N M a χ (cons_derivations Ω) = c • ideal_generator_map N M a χ (γ.subset_product_x Ω') := by
  obtain ⟨c, hc, hT, hW⟩ := h
  have h₀ (a : V (Fin g)) : cons_derivations Ω a none = c * γ.subset_product_x Ω' a none := by
    rw [(hP g Ω sym_implies a).1, hT, equivalence_transform_data.subset_product_x, (hP g Ω' h_is_symm_3 _).1, mul_assoc]
  refine ⟨c ^ linear_times_four_times_four_pow_g_plus_one g, pow_ne_zero _ hc, funext fun i => ?_⟩
  rcases i with b | b | ⟨I, b⟩
  · simp only [ideal_generator_map, h₀, Pi.smul_apply, smul_eq_mul, mul_pow]
  · simp only [ideal_generator_map, h₀, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, card_pairings_binary, linear_times_four_times_four_pow_g_plus_one, four_times_four_pow_g]
    ring
  · have h₁ : (of fun i j => ex (sym (scaled_y0 (I i)) a) * γ.subset_product_x Ω' (a + scaled_y0 (I i)) j).det =
        (∏ i, ex (sym (scaled_y0 (I i)) a)) * ((∏ i, γ.phase (a + scaled_y0 (I i))) *
          theta_determinant Ω' fun i => γ.map (a + scaled_y0 (I i))) := by
      rw [← mul_assoc, ← Finset.prod_mul_distrib, ← det_eta_scaling]
      simp only [equivalence_transform_data.subset_product_x, mul_assoc]
    have h₂ := congrArg (· ^ 4 ^ g) (hW fun i => a + scaled_y0 (I i))
    simp only [← pow_mul, Fintype.card_fin] at h₂
    simp only [ideal_generator_map, Pi.smul_apply, smul_eq_mul]
    rw [h₁, det_eta_scaling Ω (fun i => ex (sym (scaled_y0 (I i)) a)) fun i => a + scaled_y0 (I i), h₀, linear_times_four_times_four_pow_g_plus_one, four_times_four_pow_g]
    simp only [mul_pow, h₂]
    ring

theorem equivalence_transform_data.gamma_eigenvalue_decomposition (hP : theta_quasi_periodicity_matrix_quadratic_forms_2) (γ : equivalence_transform_data (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (ha : congruent_mod_lattice_matrix_quadratic_forms_2 M a 0) :
    ∃ (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) (η : ℂ), η ^ (4 * M) = 1 ∧ ∀ Ω, symmetric_positive_definite_imaginary Ω → ∀ j, γ.subset_product_x Ω a j = η * cons_derivations Ω (scaled_y0 b) j := by
  obtain ⟨l, rfl⟩ := congruence_zero_iff_lattice.1 ha
  obtain ⟨b, hb⟩ := (((γ.congruence_iff_mapped _ _ _).2 ha).trans (γ.map_zero.val_aeval_dvd hM h₂.two_dvd)).congruence_one_map_shift hM
  rw [zero_add] at hb
  obtain ⟨η, -, hη, h⟩ := hb.unit_eta_phase_factor hP
  refine ⟨b, γ.phase (main_result_degree_four M l) * η, ?_, fun Ω sym_implies j => by rw [equivalence_transform_data.subset_product_x, h Ω sym_implies, mul_assoc]⟩
  rw [mul_pow, γ.root_of_unity_inner_product M l h₂, one_mul, show 4 * M = 2 * M * 2 by ring, pow_mul,
    hη M (base_point_in_lattice hM dvd_rfl b), one_pow]

theorem finite_spanning_set_for (hP : theta_quasi_periodicity_matrix_quadratic_forms_2) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (ha : congruent_mod_lattice_matrix_quadratic_forms_2 M a 0)
    (χ : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : ∃ (S : Type) (_ : Fintype S) (δ : S → equivalence_transform_data (Fin g)),
      Fintype.card S ≤ exponential_bound_parameter g M ∧ (∀ s, (δ s).twist_surjectivity) ∧ ∀ γ : equivalence_transform_data (Fin g), γ.twist_surjectivity → ∃ s, ∀ Ω, symmetric_positive_definite_imaginary Ω →
        ideal_generator_map N M a χ (γ.subset_product_x Ω) = ideal_generator_map N M a χ ((δ s).subset_product_x Ω) := by
  classical
  have h₄ : 4 * M ≠ 0 := by omega
  have : NeZero (4 * M) := ⟨h₄⟩
  have hζ := Complex.isPrimitiveRoot_exp _ h₄
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((4 * M : ℕ) : ℂ))
  let p : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M ⊕ extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → V (Fin g) := Sum.elim scaled_y0 fun b => a + scaled_y0 b
  have hp : ∀ x, congruent_mod_lattice_matrix_quadratic_forms_2 M (p x) 0 := by
    rintro (b | b)
    · exact base_point_in_lattice hM dvd_rfl b
    · exact ((congruence_add_quotient_lift a b).val_aeval_dvd hM hN).trans ha
  let equiv_transform_prop (γ : equivalence_transform_data (Fin g)) (κ : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M ⊕ extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M × Fin (4 * M)) : Prop :=
    ∀ x Ω, symmetric_positive_definite_imaginary Ω → ∀ j, γ.subset_product_x Ω (p x) j = ζ ^ ((κ x).2 : ℕ) * cons_derivations Ω (scaled_y0 (κ x).1) j
  have hc (γ : equivalence_transform_data (Fin g)) : ∃ κ, equiv_transform_prop γ κ := by
    choose b η hη h using fun x => γ.gamma_eigenvalue_decomposition hP hM h₂ (hp x)
    choose k hk hk' using fun x => hζ.eq_pow_of_pow_eq_one (hη x)
    exact ⟨fun x => (b x, ⟨k x, hk x⟩), fun x Ω sym_implies j => by rw [h x Ω sym_implies, ← hk' x]⟩
  refine ⟨{κ // ∃ γ : equivalence_transform_data (Fin g), γ.twist_surjectivity ∧ equiv_transform_prop γ κ}, inferInstance, fun s => s.2.choose, ?_,
    fun s => s.2.choose_spec.1, fun γ hγ => ?_⟩
  · refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, card_symmetric_group_pairing, card_symmetric_group_pairing, Fintype.card_fin, exponential_bound_parameter]
    refine Nat.pow_le_pow_right (by positivity) ?_
    have := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN) (2 * g)
    omega
  · obtain ⟨κ, hκ⟩ := hc γ
    have he : ∃ γ : equivalence_transform_data (Fin g), γ.twist_surjectivity ∧ equiv_transform_prop γ κ := ⟨γ, hγ, hκ⟩
    have key (Ω) (sym_implies : symmetric_positive_definite_imaginary Ω) (x) : γ.subset_product_x Ω (p x) = he.choose.subset_product_x Ω (p x) :=
      funext fun j => (hκ x Ω sym_implies j).trans (he.choose_spec.2 x Ω sym_implies j).symm
    exact ⟨⟨κ, he⟩, fun Ω sym_implies => congruence_of_equal_functions (fun b => key Ω sym_implies (.inl b)) fun b => key Ω sym_implies (.inr b)⟩

theorem norm_upper_bound_matrix_quadratic_forms (hB : theta_growth_bound) (hM : M ≠ 0) (hR : R ≠ 0) (h : imaginary_part_lower_bound_matrix_quadratic_forms (1 / R) Ω) :
    ‖ideal_generator_map N M a χ (γ.subset_product_x Ω)‖ ≤ aux_power_bound_g_M_R g M R := by
  set B : ℝ := (10 * R) ^ (g + 1) with b_def
  have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hf : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hB₁ : 1 ≤ B := one_le_pow₀ (by linarith)
  have height_bound_bilinear (a j) : ‖γ.subset_product_x Ω a j‖ ≤ B := by
    rw [equivalence_transform_data.subset_product_x, norm_mul, γ.phase_norm_one, one_mul]
    exact hB g R Ω hR h _ j
  set T : ℝ := (g + 1).factorial * (M * B) ^ (g + 1) with hT
  have ps_val_galois : 1 ≤ (M : ℝ) * B := one_le_mul_of_one_le_of_one_le hM₁ hB₁
  have h_busemann_retraction_3 : B ≤ T :=
    ((le_mul_of_one_le_left (by linarith) hM₁).trans (le_self_pow₀ ps_val_galois (by omega))).trans
      (le_mul_of_one_le_left (by positivity) hf)
  have ratio_le_sum_cross : (aux_power_bound_g_M_R g M R : ℝ) = T ^ linear_times_four_times_four_pow_g_plus_one g := by
    rw [aux_power_bound_g_M_R, hT, b_def]
    push_cast
    rfl
  rw [ratio_le_sum_cross]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rcases i with b | b | ⟨I, b⟩
  · rw [ideal_generator_map, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((height_bound_bilinear _ _).trans h_busemann_retraction_3) _
  · have hp : ‖∏ c, γ.subset_product_x Ω (scaled_y0 (χ c)) none‖ ≤ T ^ 4 ^ g := by
      rw [norm_prod, ← card_pairings_binary, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => (height_bound_bilinear _ _).trans h_busemann_retraction_3
    rw [ideal_generator_map, norm_mul, norm_pow, norm_pow]
    calc _ ≤ (T ^ 4 ^ g) ^ 4 * T ^ ((g + 2) * four_times_four_pow_g g + 1) := by
          gcongr
          exact (height_bound_bilinear _ _).trans h_busemann_retraction_3
      _ = _ := by rw [linear_times_four_times_four_pow_g_plus_one, four_times_four_pow_g]; ring
  · have hd : ‖(of fun i j => ex (sym (scaled_y0 (I i)) a) * γ.subset_product_x Ω (a + scaled_y0 (I i)) j).det‖ ≤
        (g + 1).factorial * B ^ (g + 1) := by
      have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (x := B)
        (A := of fun i j => ex (sym (scaled_y0 (I i)) a) * γ.subset_product_x Ω (a + scaled_y0 (I i)) j) fun i j => by
          change ‖ex (sym (scaled_y0 (I i)) a) * γ.subset_product_x Ω (a + scaled_y0 (I i)) j‖ ≤ B
          rw [norm_mul, exp_norm_one, one_mul]
          exact height_bound_bilinear _ _
      rwa [Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at this
    have hT₁ : 1 ≤ T := hB₁.trans h_busemann_retraction_3
    have hd' : ‖(M : ℂ) ^ g * (of fun i j => ex (sym (scaled_y0 (I i)) a) * γ.subset_product_x Ω (a + scaled_y0 (I i)) j).det‖ ≤ T := by
      rw [norm_mul, norm_pow, Complex.norm_natCast, hT, mul_pow]
      calc _ ≤ (M : ℝ) ^ (g + 1) * ((g + 1).factorial * B ^ (g + 1)) := by
            gcongr
            omega
        _ = _ := by ring
    rw [ideal_generator_map, norm_mul, norm_pow]
    calc _ ≤ T ^ four_times_four_pow_g g * T := by
          gcongr
          exact (height_bound_bilinear _ _).trans h_busemann_retraction_3
      _ ≤ _ := by
          rw [← pow_succ, linear_times_four_times_four_pow_g_plus_one]
          exact pow_le_pow_right₀ hT₁ (by nlinarith [Nat.zero_le (four_times_four_pow_g g)])

theorem reduction_set_properties_matrix_quadratic_forms_2.exists_lattice_point_large_norm (hP : theta_quasi_periodicity_matrix_quadratic_forms_2) (h : reduction_set_properties_matrix_quadratic_forms_2 N R F) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (sym_implies : Ω ∈ F) (γ : equivalence_transform_data (Fin g)) : ∃ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M, 1 / 2 ≤ ‖γ.subset_product_x Ω (scaled_y0 b) none‖ := by
  obtain ⟨b₀, hb₀⟩ := h.null Ω sym_implies
  obtain ⟨b, hb⟩ := γ.congruence_even_map_quotient hM h₂ (base_point_in_lattice hM hN b₀)
  obtain ⟨η, hη, -, hj⟩ := hb.unit_eta_phase_factor hP
  refine ⟨b, ?_⟩
  rwa [equivalence_transform_data.subset_product_x, norm_mul, γ.phase_norm_one, one_mul, hj Ω (h.symm_implies Ω sym_implies), norm_mul, hη, one_mul,
    (hP g Ω (h.symm_implies Ω sym_implies) _).1]

theorem reduction_set_properties_matrix_quadratic_forms_2.norm_lower_bound_matrix_quadratic_forms (hP : theta_quasi_periodicity_matrix_quadratic_forms_2) (h : reduction_set_properties_matrix_quadratic_forms_2 N R F) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (sym_implies : Ω ∈ F) : 1 ≤ 2 ^ linear_times_four_times_four_pow_g_plus_one g * ‖ideal_generator_map N M a χ (γ.subset_product_x Ω)‖ := by
  obtain ⟨b, hb⟩ := h.exists_lattice_point_large_norm hP hM h₂ hN sym_implies γ
  have h₁ := norm_le_pi_norm (ideal_generator_map N M a χ (γ.subset_product_x Ω)) (.inl b)
  rw [ideal_generator_map, norm_pow] at h₁
  calc (1 : ℝ) = 2 ^ linear_times_four_times_four_pow_g_plus_one g * (1 / 2) ^ linear_times_four_times_four_pow_g_plus_one g := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
        gcongr
        exact (pow_le_pow_left₀ (by norm_num) hb _).trans h₁

end matrix_quadratic_forms_2
