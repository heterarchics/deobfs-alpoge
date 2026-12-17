import Proofs.gauss_jacobi_update

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : phase_space_pair (Fin g)}
  {χ : pair_of_fin_functions (Fin g) 2 → pair_of_fin_functions (Fin g) M} {γ : phase_map_structure_matrix_quadratic_forms_3 (Fin g)}

private theorem pairing_additive_matrix_quadratic_forms (n : ℕ) (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    scaled_lattice_vector_matrix_quadratic_forms_3 n (l + l') = scaled_lattice_vector_matrix_quadratic_forms_3 n l + scaled_lattice_vector_matrix_quadratic_forms_3 n l' := by
  rw [scaled_lattice_vector_matrix_quadratic_forms_3, lattice_map_additive_gaussian_sum_identities, smul_add, scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3]

private theorem pairing_negation (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    scaled_lattice_vector_matrix_quadratic_forms_3 n (-l) = -scaled_lattice_vector_matrix_quadratic_forms_3 n l := by
  ext <;> simp [scaled_lattice_vector_matrix_quadratic_forms_3, cast_integer_to_real_pair]

private theorem decomposition_mod_N_matrix_quadratic_forms (hN : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (b : pair_of_fin_functions (Fin g) N) (l' : (Fin g → ℤ) × (Fin g → ℤ)),
      l = pair_nat_to_int_cast b + (N : ℤ) • l' := by
  have := NeZero.mk hN
  obtain ⟨r, hr⟩ := shift_decomposition_mod_m (m := N) l
  obtain ⟨l', hl⟩ := hr 0
  exact ⟨r, l', by
    rw [zero_add] at hl; rw [← hl, show pair_nat_to_int_cast (0 : pair_of_fin_functions (Fin g) N) = 0 by
      ext <;> simp [pair_nat_to_int_cast], zero_add]⟩

theorem congruent_mod_lattice_matrix_quadratic_forms_3.symm (h : congruent_mod_lattice_matrix_quadratic_forms_3 N a a') : congruent_mod_lattice_matrix_quadratic_forms_3 N a' a := by
  obtain ⟨l, hl⟩ := h
  exact ⟨-l, by rw [pairing_negation, ← hl, neg_sub]⟩

theorem congruent_mod_lattice_matrix_quadratic_forms_3.congruence_divisibility_trans (hM : M ≠ 0) (hN : N ∣ M) (h : congruent_mod_lattice_matrix_quadratic_forms_3 N a a') : congruent_mod_lattice_matrix_quadratic_forms_3 M a a' := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hN
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3, lattice_map_smul_gaussian_sum_identities, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast,
    inv_mul_cancel_right₀ hk]

theorem congruence_shift_by_lattice (a : phase_space_pair (Fin g)) (b : pair_of_fin_functions (Fin g) N) :
    congruent_mod_lattice_matrix_quadratic_forms_3 N (a + scale_lattice_point b) a := by
  exact ⟨pair_nat_to_int_cast b, by
    rw [add_sub_cancel_left, canonical_rep_formula, scaled_lattice_vector_matrix_quadratic_forms_3]⟩

theorem congruence_zero_iff_lattice : congruent_mod_lattice_matrix_quadratic_forms_3 N a 0 ↔ ∃ l, a = scaled_lattice_vector_matrix_quadratic_forms_3 N l := by
  simp only [congruent_mod_lattice_matrix_quadratic_forms_3, sub_zero]

theorem congruent_mod_lattice_matrix_quadratic_forms_3.congruence_map_shift (hN : N ≠ 0) (h : congruent_mod_lattice_matrix_quadratic_forms_3 N a' a) :
    ∃ b : pair_of_fin_functions (Fin g) N, congruent_mod_lattice_matrix_quadratic_forms_3 1 a' (a + scale_lattice_point b) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨b, l', rfl⟩ := decomposition_mod_N_matrix_quadratic_forms hN l
  refine ⟨b, l', ?_⟩
  rw [← sub_sub, hl, canonical_rep_formula, scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3, lattice_map_additive_gaussian_sum_identities,
    lattice_map_smul_gaussian_sum_identities, smul_add, add_sub_cancel_left, Int.cast_natCast,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 hN), Nat.cast_one, inv_one, one_smul]

theorem phase_map_structure_matrix_quadratic_forms_3.congruence_map_shift (γ : phase_map_structure_matrix_quadratic_forms_3 (Fin g)) (a : phase_space_pair (Fin g)) (hN : N ≠ 0)
    (b : pair_of_fin_functions (Fin g) N) :
    ∃ b' : pair_of_fin_functions (Fin g) N, congruent_mod_lattice_matrix_quadratic_forms_3 1 (γ.map (a + scale_lattice_point b'))
      (γ.map a + scale_lattice_point b) := by
  have h : congruent_mod_lattice_matrix_quadratic_forms_3 N (γ.map (γ.map.symm (γ.map a + scale_lattice_point b))) (γ.map a) := by
    rw [Equiv.apply_symm_apply]
    exact congruence_shift_by_lattice _ _
  obtain ⟨b', hb⟩ := ((γ.congruence_iff_mapped _ _ _).1 h).congruence_map_shift hN
  exact ⟨b', by simpa only [Equiv.apply_symm_apply] using (γ.congruence_iff_mapped _ _ _).2 hb.symm⟩

theorem phase_map_structure_matrix_quadratic_forms_3.even_congruence_lattice_image (γ : phase_map_structure_matrix_quadratic_forms_3 (Fin g)) (hM : M ≠ 0) (h₂ : Even M)
    (h : congruent_mod_lattice_matrix_quadratic_forms_3 M a 0) :
    ∃ b : pair_of_fin_functions (Fin g) M, congruent_mod_lattice_matrix_quadratic_forms_3 1 (γ.map (scale_lattice_point b)) a := by
  have h' : congruent_mod_lattice_matrix_quadratic_forms_3 M (γ.map (γ.map.symm a)) (γ.map 0) := by
    rw [Equiv.apply_symm_apply]
    exact h.trans (γ.map_zero.congruence_divisibility_trans hM h₂.two_dvd).symm
  obtain ⟨b, hb⟩ := ((γ.congruence_iff_mapped _ _ _).1 h').congruence_map_shift hM
  exact ⟨b, by simpa only [Equiv.apply_symm_apply, zero_add] using (γ.congruence_iff_mapped _ _ _).2 hb.symm⟩

theorem congruent_mod_lattice_matrix_quadratic_forms_3.equiv_scalar_root_of_unity (hP : theta_function_recurrence) (h : congruent_mod_lattice_matrix_quadratic_forms_3 1 a' a) : ∃ η : ℂ, ‖η‖ = 1 ∧
    (∀ M, congruent_mod_lattice_matrix_quadratic_forms_3 M a 0 → η ^ (2 * M) = 1) ∧ ∀ Ω, valid_kahler_potential Ω → ∀ j,
      gaussian_sum_kernel Ω a' j = η * gaussian_sum_kernel Ω a j := by
  obtain ⟨m, hm⟩ := h
  rw [scaled_lattice_vector_matrix_quadratic_forms_3, Nat.cast_one, inv_one, one_smul, sub_eq_iff_eq_add'] at hm
  refine ⟨_, ?_, fun M hM => ?_, fun Ω sym_implies j => hm ▸ (hP g Ω sym_implies a).2 m j⟩
  · rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, complex_exponential_factor, mul_right_comm,
      ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  · obtain ⟨l, rfl⟩ := congruence_zero_iff_lattice.1 hM
    rcases eq_or_ne M 0 with rfl | h0
    · simp
    have k_nonneg : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0
    rw [complex_exponential_factor, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I
      (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1 + M * (m.1 ⬝ᵥ m.2)), scaled_lattice_vector_matrix_quadratic_forms_3, bilinear_smul_left,
        bilinear_on_lattice_components]
    congr 1
    push_cast
    field_simp

theorem norm_invariant_under_equiv_matrix_quadratic_forms (hP : theta_function_recurrence) (sym_implies : valid_kahler_potential Ω) {A A' : Option (Fin g) →
    phase_space_pair (Fin g)}
    (h : ∀ i, congruent_mod_lattice_matrix_quadratic_forms_3 1 (A i) (A' i)) : ‖determinant_of_submatrix Ω A‖ = ‖determinant_of_submatrix Ω A'‖ := by
  choose η h1 _ h2 using fun i => (h i).equiv_scalar_root_of_unity hP
  have h3 : determinant_of_submatrix Ω A = (∏ i, η i) * determinant_of_submatrix Ω A' := by
    simp only [determinant_of_submatrix, h2 _ Ω sym_implies]
    exact det_mul_column η _
  simp [h3, h1]

theorem det_scaled_matrix_eq_prod_times (Ω : Matrix (Fin g) (Fin g) ℂ) (η : Option (Fin g) →
    ℂ) (A : Option (Fin g) → phase_space_pair (Fin g)) :
    (of fun i j => η i * gaussian_sum_kernel Ω (A i) j).det = (∏ i, η i) * determinant_of_submatrix Ω A := by
  exact det_mul_column η _

theorem norm_eq_one_matrix_quadratic_forms (t : ℝ) : ‖complex_exponential_factor t‖ = 1 := by
  rw [complex_exponential_factor, mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem reduction_set_properties_matrix_quadratic_forms_3.exists_nonvanishing_shift_matrix_quadratic_forms_4 (hP : theta_function_recurrence) (hA : reduction_preserves_phase_equivalence) (h : reduction_set_properties_matrix_quadratic_forms_3 N R F)
    (hN : N ≠ 0)
    (sym_implies : valid_kahler_potential Ω) (a : phase_space_pair (Fin g)) :
      ∃ I : Option (Fin g) → pair_of_fin_functions (Fin g) N, (determinant_of_submatrix Ω fun i =>
      a + scale_lattice_point (I i)) ≠ 0 := by
  obtain ⟨Ω', hF, hs⟩ := h.reduce Ω sym_implies
  obtain ⟨γ, -, c, hc, -, hw⟩ := hA g Ω Ω' sym_implies hs
  obtain ⟨c', C, s, t, hc', -, hd⟩ := h.decay
  obtain ⟨I, hI⟩ := (hd Ω' hF).1 (γ.map a)
  choose I' hI' using fun i => γ.congruence_map_shift a hN (I i)
  rw [← norm_invariant_under_equiv_matrix_quadratic_forms hP (h.symmetric_implies Ω' hF) hI'] at hI
  refine ⟨I', fun h0 => ?_⟩
  have h1 := hw fun i => a + scale_lattice_point (I' i)
  rw [h0, zero_pow four_ne_zero] at h1
  exact pow_ne_zero 4 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc)
    (Finset.prod_ne_zero_iff.2 fun i _ =>
    norm_ne_zero_iff.1 ((γ.phase_norm_one _).trans_ne one_ne_zero)))
    (norm_pos_iff.1 ((mul_pos hc' (Real.exp_pos _)).trans_le hI))) h1.symm

theorem reduction_set_properties_matrix_quadratic_forms_3.holds_matrix_quadratic_forms_4 (hP : theta_function_recurrence) (hA : reduction_preserves_phase_equivalence) (h : reduction_set_properties_matrix_quadratic_forms_3 N R F)
    (hN : N ≠ 0) :
    nonvanishing_submatrix_det g N := by
  intro Ω sym_implies a h0
  obtain ⟨I, hI⟩ := h.exists_nonvanishing_shift_matrix_quadratic_forms_4 hP hA hN sym_implies a
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => complex_exp_never_zero _) hI
    ((det_scaled_matrix_eq_prod_times Ω (fun i => complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point (I i)) a)) fun i =>
      a + scale_lattice_point (I i)).symm.trans (congrFun h0 I))

theorem exists_injective_map_nonvanishing (hP : theta_function_recurrence) (hC : nonvanishing_theta_entry) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    (sym_implies : valid_kahler_potential Ω) :
    ∃ χ : pair_of_fin_functions (Fin g) 2 → pair_of_fin_functions (Fin g) M, covering_condition_matrix_quadratic_forms_3 χ ∧ ∀ c,
      gauss_sum_shifted Ω (scale_lattice_point (χ c)) ≠ 0 := by
  have key (c : pair_of_fin_functions (Fin g) 2) :
    ∃ b : pair_of_fin_functions (Fin g) M, congruent_mod_lattice_matrix_quadratic_forms_3 2 (scale_lattice_point b) (scaled_lattice_vector_matrix_quadratic_forms_3 4 (pair_nat_to_int_cast c)) ∧
    gauss_sum_shifted Ω (scale_lattice_point b) ≠ 0 := by
    obtain ⟨a, ha, h0⟩ := hC g Ω sym_implies (scaled_lattice_vector_matrix_quadratic_forms_3 4 (pair_nat_to_int_cast c))
    obtain ⟨b, hb⟩ := ((ha.congruence_divisibility_trans hM (Dvd.dvd.trans (by norm_num) h₄)).trans
      ((congruence_zero_iff_lattice.2 ⟨_, rfl⟩).congruence_divisibility_trans hM h₄)).congruence_map_shift hM
    rw [zero_add] at hb
    obtain ⟨η, -, -, hη⟩ := hb.equiv_scalar_root_of_unity hP
    refine ⟨b, (hb.symm.congruence_divisibility_trans two_ne_zero (one_dvd 2)).trans ha, fun h => h0 ?_⟩
    rw [← (hP g Ω sym_implies a).1, hη Ω sym_implies, (hP g Ω sym_implies _).1, h, mul_zero]
  choose χ h1 h2 using key
  refine ⟨χ, fun q hq => ?_, h2⟩
  obtain ⟨l, rfl⟩ := congruence_zero_iff_lattice.1 hq
  obtain ⟨c, l', rfl⟩ := decomposition_mod_N_matrix_quadratic_forms two_ne_zero l
  refine ⟨c, (h1 c).trans (congruent_mod_lattice_matrix_quadratic_forms_3.symm ⟨l', ?_⟩)⟩
  rw [pairing_additive_matrix_quadratic_forms, add_sub_cancel_left, scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3, lattice_map_smul_gaussian_sum_identities, smul_smul]
  norm_num

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : phase_space_pair (Fin g)}
  {χ : pair_of_fin_functions (Fin g) 2 → pair_of_fin_functions (Fin g) M} {γ : phase_map_structure_matrix_quadratic_forms_3 (Fin g)}

private theorem card_eq_pow (g M : ℕ) : Fintype.card (pair_of_fin_functions (Fin g) M) = M ^ (2 * g) := by
  simp [two_mul, pow_add]

private theorem card_two_eq_pow4 (g : ℕ) : Fintype.card (pair_of_fin_functions (Fin g) 2) = 4 ^ g := by
  rw [card_eq_pow, pow_mul]; norm_num

theorem of_divisor (hM : M ≠ 0) (hN : N ∣ M) (b : pair_of_fin_functions (Fin g) N) :
    congruent_mod_lattice_matrix_quadratic_forms_3 M (scale_lattice_point b) 0 := by
  simpa using (congruence_shift_by_lattice 0 b).congruence_divisibility_trans hM hN

theorem congruence_matrix_quadratic_forms_2 {ρ ρ' : phase_space_pair (Fin g) → Option (Fin g) →
    ℂ} (h : ∀ b : pair_of_fin_functions (Fin g) M, ρ (scale_lattice_point b) = ρ' (scale_lattice_point b))
    (h' : ∀ b : pair_of_fin_functions (Fin g) N,
      ρ (a + scale_lattice_point b) = ρ' (a + scale_lattice_point b)) :
      tree_eval N M a χ ρ = tree_eval N M a χ ρ' := by
  funext i
  rcases i with b | b | ⟨I, b⟩ <;> simp only [tree_eval, h, h']

theorem phase_map_structure_matrix_quadratic_forms_3.perm_preserves_agreement_sets.proportional_under_equiv (hP : theta_function_recurrence) (sym_implies : valid_kahler_potential Ω) (h_is_symm : valid_kahler_potential Ω')
    (h : γ.perm_preserves_agreement_sets Ω Ω') :
    ∃ c : ℂ, c ≠ 0 ∧ tree_eval N M a χ (gaussian_sum_kernel Ω) = c • tree_eval N M a χ (γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω') := by
  obtain ⟨c, hc, hT, hW⟩ := h
  have h₀ (a : phase_space_pair (Fin g)) : gaussian_sum_kernel Ω a none = c * γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω' a none := by
    rw [(hP g Ω sym_implies a).1, hT, phase_map_structure_matrix_quadratic_forms_3.phase_weighted_matrix_entry_matrix_quadratic_forms_3, (hP g Ω' h_is_symm _).1, mul_assoc]
  refine ⟨c ^ linear_times_four_times_four_pow_g_plus_one g, pow_ne_zero _ hc, funext fun i => ?_⟩
  rcases i with b | b | ⟨I, b⟩
  · simp only [tree_eval, h₀, Pi.smul_apply, smul_eq_mul, mul_pow]
  · simp only [tree_eval, h₀, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_const,
      Finset.card_univ, card_two_eq_pow4, linear_times_four_times_four_pow_g_plus_one, four_times_four_pow_g]
    ring
  · have h₁ : (of fun i j => complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point (I i)) a) * γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω'
      (a + scale_lattice_point (I i)) j).det =
        (∏ i, complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point (I i)) a)) * ((∏ i,
          γ.phase (a + scale_lattice_point (I i))) *
          determinant_of_submatrix Ω' fun i => γ.map (a + scale_lattice_point (I i))) := by
      rw [← mul_assoc, ← Finset.prod_mul_distrib, ← det_scaled_matrix_eq_prod_times]
      simp only [phase_map_structure_matrix_quadratic_forms_3.phase_weighted_matrix_entry_matrix_quadratic_forms_3, mul_assoc]
    have h₂ := congrArg (· ^ 4 ^ g) (hW fun i => a + scale_lattice_point (I i))
    simp only [← pow_mul, Fintype.card_fin] at h₂
    simp only [tree_eval, Pi.smul_apply, smul_eq_mul]
    rw [h₁, det_scaled_matrix_eq_prod_times Ω (fun i =>
      complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point (I i)) a)) fun i => a + scale_lattice_point (I i),
        h₀, linear_times_four_times_four_pow_g_plus_one, four_times_four_pow_g]
    simp only [mul_pow, h₂]
    ring

theorem phase_map_structure_matrix_quadratic_forms_3.gamma_entry_root_of_unity_factor (hP : theta_function_recurrence) (γ : phase_map_structure_matrix_quadratic_forms_3 (Fin g)) (hM : M ≠ 0) (h₂ : Even M)
    (ha : congruent_mod_lattice_matrix_quadratic_forms_3 M a 0) :
    ∃ (b : pair_of_fin_functions (Fin g) M) (η : ℂ), η ^ (4 * M) = 1 ∧ ∀ Ω, valid_kahler_potential Ω → ∀ j,
      γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω a j = η * gaussian_sum_kernel Ω (scale_lattice_point b) j := by
  obtain ⟨l, rfl⟩ := congruence_zero_iff_lattice.1 ha
  obtain ⟨b, hb⟩ :=
    (((γ.congruence_iff_mapped _ _ _).2 ha).trans (γ.map_zero.congruence_divisibility_trans hM h₂.two_dvd)).congruence_map_shift
    hM
  rw [zero_add] at hb
  obtain ⟨η, -, hη, h⟩ := hb.equiv_scalar_root_of_unity hP
  refine ⟨b, γ.phase (scaled_lattice_vector_matrix_quadratic_forms_3 M l) * η, ?_, fun Ω sym_implies j => by rw [phase_map_structure_matrix_quadratic_forms_3.phase_weighted_matrix_entry_matrix_quadratic_forms_3, h Ω sym_implies, mul_assoc]⟩
  rw [mul_pow, γ.root_of_unity_inner_product M l h₂, one_mul, show 4 * M = 2 * M * 2 by ring, pow_mul,
    hη M (of_divisor hM dvd_rfl b), one_pow]

theorem finite_covering_of (hP : theta_function_recurrence) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (ha : congruent_mod_lattice_matrix_quadratic_forms_3 M a 0)
    (χ : pair_of_fin_functions (Fin g) 2 → pair_of_fin_functions (Fin g) M) :
      ∃ (S : Type) (_ : Fintype S) (δ : S → phase_map_structure_matrix_quadratic_forms_3 (Fin g)),
      Fintype.card S ≤ exponential_bound_parameter g M ∧ (∀ s, (δ s).bidirectional_relation) ∧ ∀ γ : phase_map_structure_matrix_quadratic_forms_3 (Fin g), γ.bidirectional_relation →
        ∃ s, ∀ Ω, valid_kahler_potential Ω →
        tree_eval N M a χ (γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω) = tree_eval N M a χ ((δ s).phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω) := by
  classical
  have h₄ : 4 * M ≠ 0 := by omega
  have : NeZero (4 * M) := ⟨h₄⟩
  have hζ := Complex.isPrimitiveRoot_exp _ h₄
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((4 * M : ℕ) : ℂ))
  let p : pair_of_fin_functions (Fin g) M ⊕ pair_of_fin_functions (Fin g) N → phase_space_pair (Fin g) :=
    Sum.elim scale_lattice_point fun b => a + scale_lattice_point b
  have hp : ∀ x, congruent_mod_lattice_matrix_quadratic_forms_3 M (p x) 0 := by
    rintro (b | b)
    · exact of_divisor hM dvd_rfl b
    · exact ((congruence_shift_by_lattice a b).congruence_divisibility_trans hM hN).trans ha
  let equiv_transform_prop (γ : phase_map_structure_matrix_quadratic_forms_3 (Fin g)) (κ : pair_of_fin_functions (Fin g) M ⊕ pair_of_fin_functions (Fin g) N →
    pair_of_fin_functions (Fin g) M × Fin (4 * M)) : Prop :=
    ∀ x Ω, valid_kahler_potential Ω → ∀ j, γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω (p x) j = ζ ^ ((κ x).2 : ℕ) * gaussian_sum_kernel Ω
      (scale_lattice_point (κ x).1) j
  have hc (γ : phase_map_structure_matrix_quadratic_forms_3 (Fin g)) : ∃ κ, equiv_transform_prop γ κ := by
    choose b η hη h using fun x => γ.gamma_entry_root_of_unity_factor hP hM h₂ (hp x)
    choose k hk hk' using fun x => hζ.eq_pow_of_pow_eq_one (hη x)
    exact ⟨fun x => (b x, ⟨k x, hk x⟩), fun x Ω sym_implies j => by rw [h x Ω sym_implies, ← hk' x]⟩
  refine ⟨{κ // ∃ γ : phase_map_structure_matrix_quadratic_forms_3 (Fin g), γ.bidirectional_relation ∧ equiv_transform_prop γ κ}, inferInstance, fun s => s.2.choose, ?_,
    fun s => s.2.choose_spec.1, fun γ hγ => ?_⟩
  · refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, card_eq_pow, card_eq_pow,
      Fintype.card_fin, exponential_bound_parameter]
    refine Nat.pow_le_pow_right (by positivity) ?_
    have := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN) (2 * g)
    omega
  · obtain ⟨κ, hκ⟩ := hc γ
    have he : ∃ γ : phase_map_structure_matrix_quadratic_forms_3 (Fin g), γ.bidirectional_relation ∧ equiv_transform_prop γ κ := ⟨γ, hγ, hκ⟩
    have key (Ω) (sym_implies : valid_kahler_potential Ω) (x) : γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω (p x) = he.choose.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω (p x) :=
      funext fun j => (hκ x Ω sym_implies j).trans (he.choose_spec.2 x Ω sym_implies j).symm
    exact ⟨⟨κ, he⟩, fun Ω sym_implies => congruence_matrix_quadratic_forms_2 (fun b => key Ω sym_implies (.inl b)) fun b =>
      key Ω sym_implies (.inr b)⟩

theorem norm_bound_matrix_quadratic_forms_3 (hB : theta_function_polynomial_bound_matrix_quadratic_forms_2) (hM : M ≠ 0) (hR : R ≠ 0) (h : imaginary_part_coercivity (1 / R) Ω) :
    ‖tree_eval N M a χ (γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω)‖ ≤ factorial_power_bound_result g M R := by
  set B : ℝ := (10 * R) ^ (g + 1) with b_def
  have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hf : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hB₁ : 1 ≤ B := one_le_pow₀ (by linarith)
  have height_bound_bilinear (a j) : ‖γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω a j‖ ≤ B := by
    rw [phase_map_structure_matrix_quadratic_forms_3.phase_weighted_matrix_entry_matrix_quadratic_forms_3, norm_mul, γ.phase_norm_one, one_mul]
    exact hB g R Ω hR h _ j
  set T : ℝ := (g + 1).factorial * (M * B) ^ (g + 1) with hT
  have ps_val_galois : 1 ≤ (M : ℝ) * B := one_le_mul_of_one_le_of_one_le hM₁ hB₁
  have h_busemann_retraction : B ≤ T :=
    ((le_mul_of_one_le_left (by linarith) hM₁).trans (le_self_pow₀ ps_val_galois (by omega))).trans
      (le_mul_of_one_le_left (by positivity) hf)
  have boolean_component_weight : (factorial_power_bound_result g M R : ℝ) = T ^ linear_times_four_times_four_pow_g_plus_one g := by
    rw [factorial_power_bound_result, hT, b_def]
    push_cast
    rfl
  rw [boolean_component_weight]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rcases i with b | b | ⟨I, b⟩
  · rw [tree_eval, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((height_bound_bilinear _ _).trans h_busemann_retraction) _
  · have hp : ‖∏ c, γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω (scale_lattice_point (χ c)) none‖ ≤ T ^ 4 ^ g := by
      rw [norm_prod, ← card_two_eq_pow4, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => (height_bound_bilinear _ _).trans h_busemann_retraction
    rw [tree_eval, norm_mul, norm_pow, norm_pow]
    calc _ ≤ (T ^ 4 ^ g) ^ 4 * T ^ ((g + 2) * four_times_four_pow_g g + 1) := by
          gcongr
          exact (height_bound_bilinear _ _).trans h_busemann_retraction
      _ = _ := by rw [linear_times_four_times_four_pow_g_plus_one, four_times_four_pow_g]; ring
  · have hd : ‖(of fun i j => complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point (I i)) a) * γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω
      (a + scale_lattice_point (I i)) j).det‖ ≤
        (g + 1).factorial * B ^ (g + 1) := by
      have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (x := B)
        (A := of fun i j => complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point (I i)) a) * γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω
          (a + scale_lattice_point (I i)) j) fun i j => by
          change ‖complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point (I i)) a) * γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω
            (a + scale_lattice_point (I i)) j‖ ≤ B
          rw [norm_mul, norm_eq_one_matrix_quadratic_forms, one_mul]
          exact height_bound_bilinear _ _
      rwa [Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at this
    have hT₁ : 1 ≤ T := hB₁.trans h_busemann_retraction
    have hd' : ‖(M : ℂ) ^ g * (of fun i j =>
      complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point (I i)) a) * γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω (a + scale_lattice_point
        (I i)) j).det‖ ≤ T := by
      rw [norm_mul, norm_pow, Complex.norm_natCast, hT, mul_pow]
      calc _ ≤ (M : ℝ) ^ (g + 1) * ((g + 1).factorial * B ^ (g + 1)) := by
            gcongr
            omega
        _ = _ := by ring
    rw [tree_eval, norm_mul, norm_pow]
    calc _ ≤ T ^ four_times_four_pow_g g * T := by
          gcongr
          exact (height_bound_bilinear _ _).trans h_busemann_retraction
      _ ≤ _ := by
          rw [← pow_succ, linear_times_four_times_four_pow_g_plus_one]
          exact pow_le_pow_right₀ hT₁ (by nlinarith [Nat.zero_le (four_times_four_pow_g g)])

theorem reduction_set_properties_matrix_quadratic_forms_3.exists_large_gamma_entry (hP : theta_function_recurrence) (h : reduction_set_properties_matrix_quadratic_forms_3 N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (sym_implies : Ω ∈ F) (γ : phase_map_structure_matrix_quadratic_forms_3 (Fin g)) :
      ∃ b : pair_of_fin_functions (Fin g) M, 1 / 2 ≤ ‖γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω (scale_lattice_point b) none‖ := by
  obtain ⟨b₀, hb₀⟩ := h.null Ω sym_implies
  obtain ⟨b, hb⟩ :=
    γ.even_congruence_lattice_image hM h₂ (of_divisor hM hN b₀)
  obtain ⟨η, hη, -, hj⟩ := hb.equiv_scalar_root_of_unity hP
  refine ⟨b, ?_⟩
  rwa [phase_map_structure_matrix_quadratic_forms_3.phase_weighted_matrix_entry_matrix_quadratic_forms_3, norm_mul, γ.phase_norm_one, one_mul, hj Ω (h.symmetric_implies Ω sym_implies), norm_mul, hη, one_mul,
    (hP g Ω (h.symmetric_implies Ω sym_implies) _).1]

theorem reduction_set_properties_matrix_quadratic_forms_3.lower_bound_on_norm_product (hP : theta_function_recurrence) (h : reduction_set_properties_matrix_quadratic_forms_3 N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (sym_implies : Ω ∈ F) : 1 ≤ 2 ^ linear_times_four_times_four_pow_g_plus_one g * ‖tree_eval N M a χ (γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω)‖ := by
  obtain ⟨b, hb⟩ := h.exists_large_gamma_entry hP hM h₂ hN sym_implies γ
  have h₁ := norm_le_pi_norm (tree_eval N M a χ (γ.phase_weighted_matrix_entry_matrix_quadratic_forms_3 Ω)) (.inl b)
  rw [tree_eval, norm_pow] at h₁
  calc (1 : ℝ) = 2 ^ linear_times_four_times_four_pow_g_plus_one g * (1 / 2) ^ linear_times_four_times_four_pow_g_plus_one g := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
        gcongr
        exact (pow_le_pow_left₀ (by norm_num) hb _).trans h₁

end matrix_quadratic_forms

end
