import Proofs.valuation_deriv_axioms

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical

namespace derivation_power_rule_taylor_vanishing

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

theorem frame_derivative_formula (X : Frame k F) (f h : F) : node_image X f h = f * X.D h := rfl

theorem taylor_coeff_beyond_degree_is_zero (P : valuation_subring_data_reduced_basis_valuation k F) (z : F) {i : ℤ} {f : F} (h : i < P.to_fin_conversion f) : P.basis_enum z i f = 0 := by
  unfold valuation_subring_data_reduced_basis_valuation.basis_enum; rw [if_pos h]

theorem derivation_power_rule_frame_derivations (a : Derivation ℤ F F) {u : F} (hu : u ≠ 0) (n : ℤ) :
    a (u ^ n) = n * u ^ n * (a u / u) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one₀ hu, a.leibniz, ih, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring
  | pred m ih =>
    rw [zpow_sub_one₀ hu, a.leibniz, ih, a.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

theorem eval_zero_at_integer (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) (n : ℤ) : P.upper_tail_sup 0 (n : F) := by
  have := P.zero_algebraMap hC.trivial_on_base (n : k)
  rwa [map_intCast] at this

end derivation_power_rule_taylor_vanishing

open derivation_power_rule_taylor_vanishing in
theorem main_implication_3_holds : main_implication_3_lattice_reduction_core := by
  intro hC co la k F _ _ _ _ X d a ha
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio; have hA := hC.multiplicative_to_additive_valuation
  refine ⟨?_, fun P z hz => ?_⟩
  · let Z : F → Finset (valuation_subring_data_reduced_basis_valuation k F) := fun f => if hf : f = 0 then ∅ else (hC.valuation_finite_support_3 k F f hf).toFinset
    have morphism_evaluation_at_points : ∀ f P, P ∉ Z f → P.upper_tail_sup 0 f := by
      intro f P hP
      by_cases hf : f = 0
      · exact Or.inl hf
      · right
        simp only [Z, dif_neg hf, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hP
        omega
    let D := X.K.support ∪ Z X.x ∪ Z (a X.x)
    refine ⟨D, D.sup fun P => (1 - P.to_fin_conversion (a P.frame_K_of_other_place)).toNat, fun P hP => ⟨P.valuation_uniformizer_val hC.h_val_surjective, ?_⟩,
      fun P hP => ?_⟩
    · by_cases h0 : a P.frame_K_of_other_place = 0
      · exact Or.inl h0
      · right
        beta_reduce
        have : (1 - P.to_fin_conversion (a P.frame_K_of_other_place)).toNat ≤ D.sup fun P => (1 - P.to_fin_conversion (a P.frame_K_of_other_place)).toNat :=
          Finset.le_sup (f := fun P : valuation_subring_data_reduced_basis_valuation k F => (1 - P.to_fin_conversion (a P.frame_K_of_other_place)).toNat) hP
        omega
    · simp only [D, Finset.mem_union, not_or] at hP
      obtain ⟨⟨hK0, hx⟩, hax⟩ := hP
      have hKP : X.K P = 0 := by simpa using hK0
      have hx0 := morphism_evaluation_at_points _ _ hx
      have h_eval_4 := morphism_evaluation_at_points _ _ hax
      obtain ⟨t, htd⟩ : ∃ t, t = X.x - algebraMap k F (P.val X.x) := ⟨_, rfl⟩
      have height_eq_one_when_in_ring : P.upper_tail_sup 1 t := htd ▸ P.val_residue_exists hC.val_residue_approx hx0
      have h_diff_det : X.D t = 1 := by rw [htd, map_sub, X.hD, X.D.map_algebraMap, sub_zero]
      have height_of_finite_family_nonneg : t ≠ 0 := by intro h; rw [h, X.D.map_zero] at h_diff_det; exact zero_ne_one h_diff_det
      have hz := P.valuation_uniformizer_val hC.h_val_surjective
      obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index, main_result_280, main_classification_result, secondary_classification_result, combined_symplectic_specialization_result, weight_bound_via_dp_holds⟩ := co k F X P P.frame_K_of_other_place hz
      obtain ⟨hDz, h_valuation_power⟩ := X.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula P hz
      have hm : P.to_fin_conversion t = 1 := by
        have independent_on_Z : P.upper_tail_sup (P.to_fin_conversion t - 1) (X.D t / X.D P.frame_K_of_other_place) := by
          rw [shifted_cl_index]; intro l hl; rw [main_result_280, taylor_coeff_beyond_degree_is_zero P _ (show l + 1 < P.to_fin_conversion t by omega), mul_zero]
        rw [h_diff_det, P.iff_le_valuation (one_div_ne_zero hDz), one_div, P.valuation_inv_negates hM hDz] at independent_on_Z
        have := (P.iff_le_valuation height_of_finite_family_nonneg).mp height_eq_one_when_in_ring
        omega
      have hat : a t ∈ P.R := by
        rw [hC.valuation_ring_char k F P]
        have : a t = a X.x - algebraMap k F (d (P.val X.x)) := by rw [htd, map_sub, ha]
        rw [this]; exact P.val_sub_valuation_algebraic_properties_3 hM hA h_eval_4 (P.zero_algebraMap hC.trivial_on_base _)
      have hpres := ((hC.h_derivation_coeff_formula k F P t a d hm ha).1).mpr hat
      rw [← hC.valuation_ring_char k F P]
      exact hpres _ ((hC.valuation_ring_char k F P _).mpr (Or.inr (by rw [hz]; norm_num)))
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index, main_result_280, main_classification_result, secondary_classification_result, combined_symplectic_specialization_result, weight_bound_via_dp_holds⟩ := co k F X P z hz
  obtain ⟨hDz, hK⟩ := X.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula P hz
  have cp_log_q_times_H1_pi_le_q_times := ((la k F X).2.2.2 d a ha).2
  have shift : ∀ N : ℕ, P.upper_tail_sup (1 - N) (a z) → ∀ i h, P.upper_tail_sup i h → P.upper_tail_sup (i - N) (a h) := by
    intro N hN i h hh
    rw [shifted_cl_index]; intro l hl
    rw [(hC.h_derivation_coeff_formula k F P z a d hz ha).2 h l, (shifted_cl_index i h).mp hh l (by omega), map_zero, zero_add]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hj' : j < 1 - N
    · rw [(shifted_cl_index _ _).mp hN j hj', zero_mul, zero_mul]
    · rw [(shifted_cl_index i h).mp hh (l - j + 1) (by omega), mul_zero]
  have h_implication_formula : ∀ n h, twisted_derivation_apply_lattice_reduction_core X n a h = X.D z ^ n * a (h / X.D z ^ n) + n * (X.D (a z) / X.D z) * h := by
    intro n h
    have e := cp_log_q_times_H1_pi_le_q_times n z h hDz
    have hw : X.D z ^ n ≠ 0 := zpow_ne_zero _ hDz
    have h1 : twisted_derivation_apply_lattice_reduction_core X n a h = X.D z ^ n * (twisted_derivation_apply_lattice_reduction_core X n a h / X.D z ^ n) := by field_simp
    have e2 : X.D z ^ n * (h / X.D z ^ n) = h := by field_simp
    rw [h1, e, mul_add, mul_left_comm, e2]
  have h_exp_le_w : ∀ n : ℤ, P.upper_tail_sup (-(n * X.K P)) (X.D z ^ n) := fun n =>
    Or.inr (le_of_eq (by rw [P.valuation_int_pow_scales hM hDz, hK]; ring))
  refine ⟨fun N hN i h hh => ⟨shift N hN i h hh, fun n => ?_⟩, fun h0 h => ⟨fun hh => ?_, fun n hh => ?_⟩, ?_, ?_⟩
  · have det_nonzero_2 : P.upper_tail_sup (-N) (X.D (a z) / X.D z) := by
      rw [shifted_cl_index]; intro l hl; rw [main_result_280, (shifted_cl_index _ _).mp hN _ (by omega), mul_zero]
    have hg : P.upper_tail_sup (i + n * X.K P) (h / X.D z ^ n) := (combined_symplectic_specialization_result n (i + n * X.K P) h).mp (by simpa using hh)
    have t1 := P.field_valuation_mul hM (h_exp_le_w n) (shift N hN _ _ hg)
    have t2 := P.field_valuation_mul hM (P.field_valuation_mul hM (eval_zero_at_integer hC P n) det_nonzero_2) hh
    rw [h_implication_formula]
    exact hA k F P _ _ _ (P.val_mono_valuation_algebraic_properties_3 (by omega) t1) (P.val_mono_valuation_algebraic_properties_3 (by omega) t2)
  · have hp := ((hC.h_derivation_coeff_formula k F P z a d hz ha).1).mpr ((hC.valuation_ring_char k F P _).mpr h0)
    exact (hC.valuation_ring_char k F P _).mp (hp h ((hC.valuation_ring_char k F P _).mpr hh))
  · have hp := ((hC.h_derivation_coeff_formula k F P z a d hz ha).1).mpr ((hC.valuation_ring_char k F P _).mpr h0)
    have det_nonzero_2 : P.upper_tail_sup 0 (X.D (a z) / X.D z) := by
      rw [shifted_cl_index]; intro l hl; rw [main_result_280]
      by_cases h1 : l + 1 < 0
      · rw [(shifted_cl_index _ _).mp h0 _ h1, mul_zero]
      · have : l + 1 = 0 := by omega
        rw [this]; simp
    have hg : P.upper_tail_sup 0 (h / X.D z ^ n) := (combined_symplectic_specialization_result n 0 h).mp (by simpa using hh)
    have h_sum_le_tower : P.upper_tail_sup 0 (a (h / X.D z ^ n)) := (hC.valuation_ring_char k F P _).mp (hp _ ((hC.valuation_ring_char k F P _).mpr hg))
    have := (combined_symplectic_specialization_result n 0 (twisted_derivation_apply_lattice_reduction_core X n a h)).mpr (by
      rw [cp_log_q_times_H1_pi_le_q_times n z h hDz]
      exact hA k F P 0 _ _ h_sum_le_tower (by simpa using P.field_valuation_mul hM (P.field_valuation_mul hM (eval_zero_at_integer hC P n) det_nonzero_2) hg))
    simpa using this
  · intro z' hz'
    obtain ⟨h_frame_deriv_3, hK'⟩ := X.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula P hz'
    let a' : Derivation ℤ F F := a - node_image X (a z / X.D z)
    have hl' : ∀ c : k, a' (algebraMap k F c) = algebraMap k F (d c) := fun c => by
      simp only [a', Derivation.sub_apply, frame_derivative_formula, X.D.map_algebraMap, mul_zero, sub_zero]; exact ha c
    have relation_g_section_2 : a' z = 0 := by simp only [a', Derivation.sub_apply, frame_derivative_formula]; field_simp; ring
    have hp := ((hC.h_derivation_coeff_formula k F P z a' d hz hl').1).mpr (by rw [relation_g_section_2]; exact P.R.zero_mem)
    have h1 : P.upper_tail_sup 0 (a' z') := (hC.valuation_ring_char k F P _).mp (hp _ ((hC.valuation_ring_char k F P _).mpr (Or.inr (by rw [hz']; norm_num))))
    have h2 : P.upper_tail_sup (X.K P) (X.D z')⁻¹ := Or.inr (le_of_eq (by rw [P.valuation_inv_negates hM h_frame_deriv_3, hK']))
    have e : a z' / X.D z' - a z / X.D z = a' z' * (X.D z')⁻¹ := by
      simp only [a', Derivation.sub_apply, frame_derivative_formula]; field_simp
    rw [e]; simpa using P.field_valuation_mul hM h1 h2
  · intro n j l
    have z0 : z ≠ 0 := by rintro rfl; rw [P.valuation_alt_zero_maps_to_zero] at hz; exact absurd hz (by norm_num)
    have hw : X.D z ^ n ≠ 0 := zpow_ne_zero _ hDz
    have e1 : twisted_derivation_apply_lattice_reduction_core X n a (z ^ l * X.D z ^ n) / X.D z ^ n =
        (l : k) • (z ^ (l - 1) * a z) + (n : k) • (z ^ l * (X.D (a z) / X.D z)) := by
      rw [cp_log_q_times_H1_pi_le_q_times n z _ hDz, mul_div_cancel_right₀ _ hw, derivation_power_rule_frame_derivations a z0 l, zpow_sub_one₀ z0]
      simp only [Algebra.smul_def, map_intCast]
      field_simp
    unfold dual_coefficient_map
    rw [e1, c1, c2, c2, matrix_divisibility_implies_subspace_preservation, matrix_divisibility_implies_subspace_preservation, main_result_280]
    have e2 : j - (l - 1) = j - l + 1 := by ring
    rw [e2]
    push_cast
    ring
