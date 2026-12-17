import Proofs.matrix_quadratic_forms_bound
import Proofs.morphism_kernel_relation

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : connected_decomposition_group_action (Fin g) 2 → connected_decomposition_group_action (Fin g) M} {γ : equivalence_transform_data (Fin g)}

private theorem lattice_embedding_additive (n : ℕ) (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    scaled_lattice_vector_matrix_quadratic_forms_2 n (l + l') = scaled_lattice_vector_matrix_quadratic_forms_2 n l + scaled_lattice_vector_matrix_quadratic_forms_2 n l' := by
  rw [scaled_lattice_vector_matrix_quadratic_forms_2, embed_additive_theta_exponential_symmetry, smul_add, scaled_lattice_vector_matrix_quadratic_forms_2, scaled_lattice_vector_matrix_quadratic_forms_2]

private theorem neg_matrix_quadratic_forms (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : scaled_lattice_vector_matrix_quadratic_forms_2 n (-l) = -scaled_lattice_vector_matrix_quadratic_forms_2 n l := by
  ext <;> simp [scaled_lattice_vector_matrix_quadratic_forms_2, energy_vector]

private theorem lattice_decomposition_mod_N (hN : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (b : connected_decomposition_group_action (Fin g) N) (l' : (Fin g → ℤ) × (Fin g → ℤ)), l = up b + (N : ℤ) • l' := by
  have := NeZero.mk hN
  obtain ⟨r, hr⟩ := lift_to_residue_field (m := N) l
  obtain ⟨l', hl⟩ := hr 0
  exact ⟨r, l', by rw [zero_add] at hl; rw [← hl, show up (0 : connected_decomposition_group_action (Fin g) N) = 0 by ext <;> simp [up], zero_add]⟩

theorem congruent_mod_lattice_matrix_quadratic_forms_2.symm (h : congruent_mod_lattice_matrix_quadratic_forms_2 N a a') : congruent_mod_lattice_matrix_quadratic_forms_2 N a' a := by
  obtain ⟨l, hl⟩ := h
  exact ⟨-l, by rw [neg_matrix_quadratic_forms, ← hl, neg_sub]⟩

theorem congruent_mod_lattice_matrix_quadratic_forms_2.action_relation_divisor (hM : M ≠ 0) (hN : N ∣ M) (h : congruent_mod_lattice_matrix_quadratic_forms_2 N a a') : congruent_mod_lattice_matrix_quadratic_forms_2 M a a' := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hN
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, scaled_lattice_vector_matrix_quadratic_forms_2, scaled_lattice_vector_matrix_quadratic_forms_2, embed_int_smul, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast, inv_mul_cancel_right₀ hk]

theorem congruence_add_quotient_lift (a : V (Fin g)) (b : connected_decomposition_group_action (Fin g) N) : congruent_mod_lattice_matrix_quadratic_forms_2 N (a + scaled_base_point b) a := by
  exact ⟨up b, by rw [add_sub_cancel_left, eq_scaled_up, scaled_lattice_vector_matrix_quadratic_forms_2]⟩

theorem congruence_zero_iff_lattice : congruent_mod_lattice_matrix_quadratic_forms_2 N a 0 ↔ ∃ l, a = scaled_lattice_vector_matrix_quadratic_forms_2 N l := by
  simp only [congruent_mod_lattice_matrix_quadratic_forms_2, sub_zero]

theorem congruent_mod_lattice_matrix_quadratic_forms_2.congruence_one_map_shift (hN : N ≠ 0) (h : congruent_mod_lattice_matrix_quadratic_forms_2 N a' a) : ∃ b : connected_decomposition_group_action (Fin g) N, congruent_mod_lattice_matrix_quadratic_forms_2 1 a' (a + scaled_base_point b) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨b, l', rfl⟩ := lattice_decomposition_mod_N hN l
  refine ⟨b, l', ?_⟩
  rw [← sub_sub, hl, eq_scaled_up, scaled_lattice_vector_matrix_quadratic_forms_2, scaled_lattice_vector_matrix_quadratic_forms_2, embed_additive_theta_exponential_symmetry, embed_int_smul, smul_add, add_sub_cancel_left, Int.cast_natCast,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 hN), Nat.cast_one, inv_one, one_smul]

theorem equivalence_transform_data.congruence_one_map_shift (γ : equivalence_transform_data (Fin g)) (a : V (Fin g)) (hN : N ≠ 0) (b : connected_decomposition_group_action (Fin g) N) :
    ∃ b' : connected_decomposition_group_action (Fin g) N, congruent_mod_lattice_matrix_quadratic_forms_2 1 (γ.map (a + scaled_base_point b')) (γ.map a + scaled_base_point b) := by
  have h : congruent_mod_lattice_matrix_quadratic_forms_2 N (γ.map (γ.map.symm (γ.map a + scaled_base_point b))) (γ.map a) := by
    rw [Equiv.apply_symm_apply]
    exact congruence_add_quotient_lift _ _
  obtain ⟨b', hb⟩ := ((γ.congruence_iff_mapped _ _ _).1 h).congruence_one_map_shift hN
  exact ⟨b', by simpa only [Equiv.apply_symm_apply] using (γ.congruence_iff_mapped _ _ _).2 hb.symm⟩

theorem equivalence_transform_data.congruence_even_map_quotient (γ : equivalence_transform_data (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (h : congruent_mod_lattice_matrix_quadratic_forms_2 M a 0) :
    ∃ b : connected_decomposition_group_action (Fin g) M, congruent_mod_lattice_matrix_quadratic_forms_2 1 (γ.map (scaled_base_point b)) a := by
  have h' : congruent_mod_lattice_matrix_quadratic_forms_2 M (γ.map (γ.map.symm a)) (γ.map 0) := by
    rw [Equiv.apply_symm_apply]
    exact h.trans (γ.map_zero.action_relation_divisor hM h₂.two_dvd).symm
  obtain ⟨b, hb⟩ := ((γ.congruence_iff_mapped _ _ _).1 h').congruence_one_map_shift hM
  exact ⟨b, by simpa only [Equiv.apply_symm_apply, zero_add] using (γ.congruence_iff_mapped _ _ _).2 hb.symm⟩

theorem congruent_mod_lattice_matrix_quadratic_forms_2.unit_eta_phase_factor (hP : theta_quasi_periodicity_matrix_quadratic_forms_2) (h : congruent_mod_lattice_matrix_quadratic_forms_2 1 a' a) : ∃ η : ℂ, ‖η‖ = 1 ∧
    (∀ M, congruent_mod_lattice_matrix_quadratic_forms_2 M a 0 → η ^ (2 * M) = 1) ∧ ∀ Ω, symmetric_positive_definite_imaginary Ω → ∀ j, truncation_submodule Ω a' j = η * truncation_submodule Ω a j := by
  obtain ⟨m, hm⟩ := h
  rw [scaled_lattice_vector_matrix_quadratic_forms_2, Nat.cast_one, inv_one, one_smul, sub_eq_iff_eq_add'] at hm
  refine ⟨_, ?_, fun M hM => ?_, fun Ω sym_implies j => hm ▸ (hP g Ω sym_implies a).2 m j⟩
  · rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, ex, mul_right_comm, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  · obtain ⟨l, rfl⟩ := congruence_zero_iff_lattice.1 hM
    rcases eq_or_ne M 0 with rfl | h0
    · simp
    have k_nonneg : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0
    rw [ex, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I
      (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1 + M * (m.1 ⬝ᵥ m.2)), scaled_lattice_vector_matrix_quadratic_forms_2, sym_smul_left_theta_exponential_symmetry, sym_of_embed_pair_formula]
    congr 1
    push_cast
    field_simp

theorem norm_invariant_under_congruence (hP : theta_quasi_periodicity_matrix_quadratic_forms_2) (sym_implies : symmetric_positive_definite_imaginary Ω) {A A' : Option (Fin g) → V (Fin g)}
    (h : ∀ i, congruent_mod_lattice_matrix_quadratic_forms_2 1 (A i) (A' i)) : ‖theta_determinant Ω A‖ = ‖theta_determinant Ω A'‖ := by
  choose η h1 _ h2 using fun i => (h i).unit_eta_phase_factor hP
  have h3 : theta_determinant Ω A = (∏ i, η i) * theta_determinant Ω A' := by
    simp only [theta_determinant, h2 _ Ω sym_implies]
    exact det_mul_column η _
  simp [h3, h1]

theorem det_eta_scaling (Ω : Matrix (Fin g) (Fin g) ℂ) (η : Option (Fin g) → ℂ) (A : Option (Fin g) → V (Fin g)) :
    (of fun i j => η i * truncation_submodule Ω (A i) j).det = (∏ i, η i) * theta_determinant Ω A := by
  exact det_mul_column η _

theorem exp_norm_one (t : ℝ) : ‖ex t‖ = 1 := by
  rw [ex, mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem reduction_set_properties_matrix_quadratic_forms_2.exists_nonvanishing_shift_matrix_quadratic_forms_3 (hP : theta_quasi_periodicity_matrix_quadratic_forms_2) (hA : reduction_implies_equivalence) (h : reduction_set_properties_matrix_quadratic_forms_2 N R F) (hN : N ≠ 0)
    (sym_implies : symmetric_positive_definite_imaginary Ω) (a : V (Fin g)) : ∃ I : Option (Fin g) → connected_decomposition_group_action (Fin g) N, (theta_determinant Ω fun i => a + scaled_base_point (I i)) ≠ 0 := by
  obtain ⟨Ω', hF, hs⟩ := h.reduce Ω sym_implies
  obtain ⟨γ, -, c, hc, -, hw⟩ := hA g Ω Ω' sym_implies hs
  obtain ⟨c', C, s, t, hc', -, hd⟩ := h.decay
  obtain ⟨I, hI⟩ := (hd Ω' hF).1 (γ.map a)
  choose I' hI' using fun i => γ.congruence_one_map_shift a hN (I i)
  rw [← norm_invariant_under_congruence hP (h.symm_implies Ω' hF) hI'] at hI
  refine ⟨I', fun h0 => ?_⟩
  have h1 := hw fun i => a + scaled_base_point (I' i)
  rw [h0, zero_pow four_ne_zero] at h1
  exact pow_ne_zero 4 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (Finset.prod_ne_zero_iff.2 fun i _ =>
    norm_ne_zero_iff.1 ((γ.phase_norm_one _).trans_ne one_ne_zero)))
    (norm_pos_iff.1 ((mul_pos hc' (Real.exp_pos _)).trans_le hI))) h1.symm

theorem reduction_set_properties_matrix_quadratic_forms_2.period_lattice_property (hP : theta_quasi_periodicity_matrix_quadratic_forms_2) (hA : reduction_implies_equivalence) (h : reduction_set_properties_matrix_quadratic_forms_2 N R F) (hN : N ≠ 0) :
    theta_determinant_nonvanishing g N := by
  intro Ω sym_implies a h0
  obtain ⟨I, hI⟩ := h.exists_nonvanishing_shift_matrix_quadratic_forms_3 hP hA hN sym_implies a
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ex_never_zero_periodic_function_fourier _) hI
    ((det_eta_scaling Ω (fun i => ex (sym (scaled_base_point (I i)) a)) fun i => a + scaled_base_point (I i)).symm.trans (congrFun h0 I))

theorem exists_character_nonvanishing_mod_M (hP : theta_quasi_periodicity_matrix_quadratic_forms_2) (hC : theta_nonvanishing_matrix_quadratic_forms_4) (hM : M ≠ 0) (h₄ : 4 ∣ M) (sym_implies : symmetric_positive_definite_imaginary Ω) :
    ∃ χ : connected_decomposition_group_action (Fin g) 2 → connected_decomposition_group_action (Fin g) M, covering_condition_matrix_quadratic_forms_2 χ ∧ ∀ c, gaussian_lattice_product Ω (scaled_base_point (χ c)) ≠ 0 := by
  have key (c : connected_decomposition_group_action (Fin g) 2) : ∃ b : connected_decomposition_group_action (Fin g) M, congruent_mod_lattice_matrix_quadratic_forms_2 2 (scaled_base_point b) (scaled_lattice_vector_matrix_quadratic_forms_2 4 (up c)) ∧ gaussian_lattice_product Ω (scaled_base_point b) ≠ 0 := by
    obtain ⟨a, ha, h0⟩ := hC g Ω sym_implies (scaled_lattice_vector_matrix_quadratic_forms_2 4 (up c))
    obtain ⟨b, hb⟩ := ((ha.action_relation_divisor hM (Dvd.dvd.trans (by norm_num) h₄)).trans
      ((congruence_zero_iff_lattice.2 ⟨_, rfl⟩).action_relation_divisor hM h₄)).congruence_one_map_shift hM
    rw [zero_add] at hb
    obtain ⟨η, -, -, hη⟩ := hb.unit_eta_phase_factor hP
    refine ⟨b, (hb.symm.action_relation_divisor two_ne_zero (one_dvd 2)).trans ha, fun h => h0 ?_⟩
    rw [← (hP g Ω sym_implies a).1, hη Ω sym_implies, (hP g Ω sym_implies _).1, h, mul_zero]
  choose χ h1 h2 using key
  refine ⟨χ, fun q hq => ?_, h2⟩
  obtain ⟨l, rfl⟩ := congruence_zero_iff_lattice.1 hq
  obtain ⟨c, l', rfl⟩ := lattice_decomposition_mod_N two_ne_zero l
  refine ⟨c, (h1 c).trans (congruent_mod_lattice_matrix_quadratic_forms_2.symm ⟨l', ?_⟩)⟩
  rw [lattice_embedding_additive, add_sub_cancel_left, scaled_lattice_vector_matrix_quadratic_forms_2, scaled_lattice_vector_matrix_quadratic_forms_2, embed_int_smul, smul_smul]
  norm_num

end matrix_quadratic_forms
