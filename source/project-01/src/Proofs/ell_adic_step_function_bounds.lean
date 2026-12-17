import Proofs.step_relation_bound_property
import Proofs.lattice_sieve_nonzero

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace ell_adic_step_quadratic_bounds
variable {A : masking_structure} {k : ℕ}

theorem ell_adic_ev_ne_top (E : A.B.bounded_matrix_family k) (ℓ : Nat.Primes) (e : ℕ) :
    A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 e) (E.atom_collection e) ≠ ⊤ := by
  have sum := A.dg.summable (padic_matrix_height_bounds.ev 0 e) (E.atom_collection e) (E.unit_set_membership_of_bounds (fun v => (E.fin v).2) e e).2
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem sum_step_bound (frobenius_twist_evaluation : degree_bound_main_theorems.relation_bound_property) (E : A.B.bounded_matrix_family k) {s u : A.computable_with_exp_bound} {G : ℕ} (hk : 2 ≤ k)
    (hs : s ≠ 0) (hu : u ∣ s) (h0 : E.exists_nonvanishing_homogeneous (0, 1)) (h1 : E.exists_nonvanishing_homogeneous ((s : A.F), 1)) (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, A.B.submodule_rel_value ℓ (u ^ G) ((E.ef (0, 1)).step a) ((E.ef ((s : A.F), 1)).step ((a : ℝ) - G * k)) ≤
      degree_bound_main_theorems.sum_to_real A E ℓ := by
  set f : ℤ → ℝ := fun a => A.B.submodule_rel_value ℓ (u ^ G) ((E.ef (0, 1)).step a)
    ((E.ef ((s : A.F), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.ef (0, 1)) E.is_real_vector := E.step_identity_on_valid_points h0 ▸ E.ratio_bound_at_origin h0.1
  have hI1 : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.ef ((s : A.F), 1)) E.is_real_vector := E.step_identity_on_valid_points h1 ▸ E.ratio_bound_at_origin h1.1
  have h_g_le_k : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.is_real_vector)).image (fun j : ℕ => (E.is_real_vector : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.is_real_vector : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.is_real_vector : ℝ) := by exact_mod_cast h
      have e0 : (E.ef (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.ef (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.ef ((s : A.F), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.ef ((s : A.F), 1)).anti (show (a : ℝ) - G * k ≤ -(E.is_real_vector : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, structure_tate_data.submodule_rel_value, e0, e1]
      rw [(A.prime_subgroup ℓ).T.rel_eq_zero_of_le_modular_lattice_metric le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.is_real_vector : ℤ) < a := by
        by_contra h'
        rw [not_lt] at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.is_real_vector - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.is_real_vector : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.ef (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.ef (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, structure_tate_data.submodule_rel_value, e0]
      rw [(A.prime_subgroup ℓ).T.rel_eq_zero_of_le_modular_lattice_metric (((A.B.d_minus ℓ).mono bot_le).trans le_sup_left), ENNReal.toReal_zero]
  have opaque_X_property_from_group_data : ∀ j ∈ Finset.range (2 * E.is_real_vector),
      f ((E.is_real_vector : ℤ) - j) ≤ (A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (j + 1)) (E.atom_collection (j + 1))).toReal := by
    intro j _
    have reduce_polynomial_identity_to_S := frobenius_twist_evaluation A E ℓ s u j G hk hs hu h0 h1
    simp only [hf, structure_tate_data.submodule_rel_value]
    push_cast
    exact ENNReal.toReal_mono (ell_adic_ev_ne_top E ℓ (j + 1)) reduce_polynomial_identity_to_S
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ => ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.is_real_vector), f ((E.is_real_vector : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.is_real_vector), (A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (j + 1)) (E.atom_collection (j + 1))).toReal :=
        Finset.sum_le_sum opaque_X_property_from_group_data
    _ = degree_bound_main_theorems.sum_to_real A E ℓ := rfl

theorem two_r_times_five_phi_bound (k R H : ℕ) :
    400 * ((k * R : ℕ) : ℝ) ^ 2 * Real.log (2 * (H : ℝ) * (k * R : ℕ)) ≤ error_term_bound_sieve_bilinear_intersection_axioms 2000 k R H := by
  have nonvanishing_log_representation : 0 ≤ Real.log (2 * (H : ℝ) * (k * R : ℕ)) := by
    have h := Real.log_natCast_nonneg (2 * H * (k * R))
    push_cast at h ⊢
    exact h
  have hsq : (0 : ℝ) ≤ ((k * R : ℕ) : ℝ) ^ 2 := by positivity
  unfold error_term_bound_sieve_bilinear_intersection_axioms
  push_cast at nonvanishing_log_representation hsq ⊢
  nlinarith [mul_nonneg hsq nonvanishing_log_representation]

end ell_adic_step_quadratic_bounds

open ell_adic_step_quadratic_bounds in
theorem main_result_placeholder_bilinear_form_box_bounds (h_intro_19 : degree_bound_main_theorems.elliptic_integral_height_bounds) (frobenius_twist_evaluation : degree_bound_main_theorems.relation_bound_property) : step_function_existence := by
  intro A k R H N z C q s u G L a₀ hk hs hu hN hsN hL
  have h0 : C.E.exists_nonvanishing_homogeneous (0, 1) := by
    have h := degree_bound_main_assembly.sieve_nonzero_property.sqrt_2 C (s := 0) fun v e => hN v (by exact_mod_cast e.symm)
    simpa using h
  have h1 : C.E.exists_nonvanishing_homogeneous ((s : A.F), 1) := degree_bound_main_assembly.sieve_nonzero_property.sqrt_2 C hsN
  have h_summable_eval : C.ef 0 = C.E.ef (0, 1) := by simp [masking_structure.step_function_structure_matrix_step_filtration_foundations.ef]
  have h_matrix_eq : C.E.is_real_vector = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, C.range]
  set product_formula_admissible : ℝ := ∑ v, A.D (z v) - A.D (C.ef 0) + error_term_bound_sieve_bilinear_intersection_axioms 2000 k R H with h_energy_sum
  set f : ℤ → ℝ := fun a => A.B.prime_sum_log_relation q (u ^ G) ((C.ef 0).step a) ((C.ef s).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ product_formula_admissible := by
    classical
    set S := (measure_minkowski_constructions.mirror_pair_structure.support_function_set (Algebra.norm ℤ (u ^ G)).natAbs).erase q with hS
    have hT := h_intro_19 A C.E h0 S
    rw [h_matrix_eq, C.H_eq_via_subtype] at hT
    simp only [C.approximation_step_frobenius_approximation_convergence] at hT
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ S, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L), A.B.submodule_rel_value ℓ (u ^ G) ((C.E.ef (0, 1)).step a)
            ((C.E.ef ((s : A.F), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, structure_tate_data.prime_sum_log_relation, Finset.mul_sum, masking_structure.step_function_structure_matrix_step_filtration_foundations.ef, hS]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ S, Real.log ℓ * degree_bound_main_theorems.sum_to_real A C.E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (sum_step_bound frobenius_twist_evaluation C.E hk hs hu h0 h1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ S, degree_bound_main_theorems.sum_to_real A C.E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ product_formula_admissible := by
          rw [h_energy_sum, h_summable_eval]
          linarith [two_r_times_five_phi_bound k R H]
  have kernel_nonzero : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le kernel_nonzero (f := fun a => (L : ℝ) * f a)
    (g := fun _ => product_formula_admissible) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility
