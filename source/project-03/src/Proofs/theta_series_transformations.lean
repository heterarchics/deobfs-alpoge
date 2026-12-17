import Proofs.theta_series_derivative
import Proofs.theta_lattice_quasi_periodicity
import Proofs.pairing_cardinality_lattice

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem symmetry_data_matrix_quadratic_forms_2.phase_map_decomposition (T : symmetry_data_matrix_quadratic_forms_2 (Fin g)) : ∃ γ : equivalence_transform_data (Fin g),
    (∀ a, γ.map a = T.map a + scaled_lattice_vector_matrix_quadratic_forms_2 2 T.pair_of_fin2) ∧ ∀ a, γ.phase a = ex (sym (scaled_lattice_vector_matrix_quadratic_forms_2 2 T.pair_of_fin2) (T.map a)) := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (scaled_lattice_vector_matrix_quadratic_forms_2 n l) = scaled_lattice_vector_matrix_quadratic_forms_2 n l' := fun n l =>
    (T.h_energy_surjective l).imp fun l' e => by rw [scaled_lattice_vector_matrix_quadratic_forms_2, scaled_lattice_vector_matrix_quadratic_forms_2, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (scaled_lattice_vector_matrix_quadratic_forms_2 2 T.pair_of_fin2)),
    fun a => ex (sym (scaled_lattice_vector_matrix_quadratic_forms_2 2 T.pair_of_fin2) (T.map a)), fun n a a' => ?_, ⟨T.pair_of_fin2, by simp⟩,
    fun a => exp_norm_eq_one _, fun M l _ => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · simp only [congruent_mod_lattice_matrix_quadratic_forms_2, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.sym_inv_x l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, scaled_lattice_vector_matrix_quadratic_forms_2, scaled_lattice_vector_matrix_quadratic_forms_2, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, scaled_lattice_vector_matrix_quadratic_forms_2, scaled_lattice_vector_matrix_quadratic_forms_2, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_of_embed_pair_formula, ex, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.pair_of_fin2.1 ⬝ᵥ l'.2 - T.pair_of_fin2.2 ⬝ᵥ l'.1)]
    generalize T.pair_of_fin2.1 ⬝ᵥ l'.2 - T.pair_of_fin2.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring

theorem b_eq_b_of_equiv {b b' : connected_decomposition_group_action (Fin g) M} (h : congruent_mod_lattice_matrix_quadratic_forms_2 1 (scaled_base_point b) (scaled_base_point b')) : b = b' := by
  obtain ⟨l, hl⟩ := h
  have key (u v : Fin M) (k : ℤ) (e : (u : ℝ) / M - (v : ℝ) / M = k) : u = v := by
    have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 u.pos.ne'
    rw [← sub_div, div_eq_iff M0] at e
    have e' : ((u : ℕ) : ℤ) - (v : ℕ) = k * M := by exact_mod_cast e
    have := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left k e'.symm) (abs_lt.2 (by omega))
    omega
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (by simpa [scaled_base_point, scaled_lattice_vector_matrix_quadratic_forms_2, energy_vector] using congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (by simpa [scaled_base_point, scaled_lattice_vector_matrix_quadratic_forms_2, energy_vector] using congrFun (congrArg Prod.snd hl) i))

theorem ex_power_eq_one (hM : M ≠ 0) (b : connected_decomposition_group_action (Fin g) M) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym (scaled_base_point b) (energy_vector l)) ^ (2 * M) = 1 := by
  have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [approximation_hypotheses_valuation_definitions.eq_scaled_up, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_of_embed_pair_formula]
  generalize (approximation_hypotheses_valuation_definitions.up b).1 ⬝ᵥ l.2 - (approximation_hypotheses_valuation_definitions.up b).2 ⬝ᵥ l.1 = k
  generalize l.1 ⬝ᵥ l.2 = m
  rw [ex, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (M * m + k)]
  congr 1
  push_cast
  field_simp

theorem symmetry_data_matrix_quadratic_forms_2.refl_trans_gen_implies (T : symmetry_data_matrix_quadratic_forms_2 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : phase_map_structure_matrix_quadratic_forms_2 g M, ∀ Ω W κ, symmetric_positive_definite_imaginary Ω → symmetric_positive_definite_imaginary W → T.interchange_condition Ω W κ → s.perm_preserves_agreement_sets Ω W := by
  obtain ⟨γ, hγ, hφ⟩ := T.phase_map_decomposition
  have h₁ (b : connected_decomposition_group_action (Fin g) M) : ∃ (b' : connected_decomposition_group_action (Fin g) M) (l : _), γ.map (scaled_base_point b) = scaled_base_point b' + energy_vector l := by
    obtain ⟨b', l, e⟩ := (((γ.congruence_iff_mapped M _ _).2 (base_point_in_lattice hM dvd_rfl b)).trans
      (γ.map_zero.relation_even_power_from_two h₂ hM)).congruence_one_map_shift hM
    exact ⟨b', l, by simpa [scaled_lattice_vector_matrix_quadratic_forms_2, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : congruent_mod_lattice_matrix_quadratic_forms_2 1 (γ.map (scaled_base_point b)) (scaled_base_point (σ b)) := ⟨l b, by simp [hσ, scaled_lattice_vector_matrix_quadratic_forms_2]⟩
  have h₄ (b : connected_decomposition_group_action (Fin g) M) : bilinear_form_evaluation_matrix_quadratic_forms b ≠ 0 := approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier _
  refine ⟨⟨σ, fun b => bilinear_form_evaluation_matrix_quadratic_forms b * γ.phase (scaled_base_point b) * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (scaled_base_point (σ b)) (energy_vector (l b))) /
    bilinear_form_evaluation_matrix_quadratic_forms (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, fun Ω W κ sym_implies hW h => ?_⟩
  · obtain ⟨b', e⟩ := γ.congruence_even_map_quotient hM h₂ (base_point_in_lattice hM dvd_rfl b)
    exact ⟨b', b_eq_b_of_equiv ((h₃ b').symm.trans e)⟩
  · have k (b : connected_decomposition_group_action (Fin g) M) : bilinear_form_evaluation_matrix_quadratic_forms b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, root_of_unity_order_bound_matrix_quadratic_forms, one_pow]
    have k' : γ.phase (scaled_base_point b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, approximation_hypotheses_valuation_definitions.eq_scaled_up, ← scaled_lattice_vector_matrix_quadratic_forms_2, γ.root_of_unity_inner_product M _ h₂, one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, ex_power_eq_one hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ := hχ q ((γ.congruence_iff_mapped 4 _ _).1 (hq.trans (γ.map_zero.relation_even_power_from_two (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.action_relation_divisor two_ne_zero (one_dvd 2)).trans ((γ.congruence_iff_mapped 2 _ _).2 hc)⟩
  obtain ⟨B, hB, hj⟩ := h.determinant_matrix_theta_relation sym_implies hW
  refine ⟨κ, h.1, funext fun b => ?_, funext fun f => ?_⟩
  · have := h₄ (σ b)
    rw [Pi.smul_apply, phase_map_structure_matrix_quadratic_forms_2.null, twisted_eval_symmetric_case sym_implies.1, twisted_eval_symmetric_case hW.1,
      h.2.2, alg_ev_map, ofReal_one, one_mul, ← hφ, ← hγ, hσ, ← theta_series_none_equals_base hW.1, theta_series_lattice_shift_matrix_quadratic_forms_2, theta_series_none_equals_base hW.1,
      smul_eq_mul]
    field_simp
  · have e : (of fun i j => matrix_entry_with_option Ω (scaled_base_point (f i)) j) = of (fun i j => (κ * (γ.phase (scaled_base_point (f i)) *
        ex (((l (f i)).1 ⬝ᵥ (l (f i)).2 : ℤ) + sym (scaled_base_point (σ (f i))) (energy_vector (l (f i)))))) *
          ((of fun i j => matrix_entry_with_option W (scaled_base_point (σ (f i))) j) * B) i j) := by
      ext i j
      simp only [of_apply, hj, ← hφ, ← hγ, hσ, Pi.smul_apply, vecMul, dotProduct, mul_apply, theta_series_lattice_shift_matrix_quadratic_forms_2,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have k : ∏ i, bilinear_form_evaluation_matrix_quadratic_forms (σ (f i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h₄ _
    rw [Pi.smul_apply, phase_map_structure_matrix_quadratic_forms_2.eval_2, frame_measure_product_factorization sym_implies, frame_measure_product_factorization hW, determinant_of_option_matrix, e, det_mul_column,
      det_mul, determinant_of_option_matrix, smul_eq_mul]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_option, card_symm_pairs, Function.comp_apply, dimension_formula_g]
    rw [← mul_assoc (_ / _), div_mul_cancel₀ _ k, ← mul_assoc, ← mul_assoc, mul_pow _ B.det, hB]
    ring

theorem phase_map_structure_matrix_quadratic_forms_2.exists_special : ∃ s : phase_map_structure_matrix_quadratic_forms_2 g M, s.twist_surjectivity ∧ ∀ Ω, s.null Ω = theta_series_zero_linear_term M Ω ∧
    s.eval_2 Ω = fun f => extended_frame_determinant M Ω f ^ 4 := by
  let s : phase_map_structure_matrix_quadratic_forms_2 g M := ⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h (Ω) : s.null Ω = theta_series_zero_linear_term M Ω ∧ s.eval_2 Ω = fun f => extended_frame_determinant M Ω f ^ 4 :=
    ⟨funext fun b => one_mul _, funext fun f => by simp [phase_map_structure_matrix_quadratic_forms_2.eval_2, s]⟩
  have k (Ω) : s.perm_preserves_agreement_sets Ω Ω := ⟨1, one_ne_zero, by simp [h], by simp [h]⟩
  exact ⟨s, ⟨fun Ω sym_implies => ⟨Ω, sym_implies, k Ω⟩, fun Ω sym_implies => ⟨Ω, sym_implies, k Ω⟩⟩, h⟩

theorem phase_map_structure_matrix_quadratic_forms_2.composition_of_gamma_relations (r s : phase_map_structure_matrix_quadratic_forms_2 g M) :
    ∃ u : phase_map_structure_matrix_quadratic_forms_2 g M, ∀ Ω W Z, r.perm_preserves_agreement_sets Ω W → s.perm_preserves_agreement_sets W Z → u.perm_preserves_agreement_sets Ω Z := by
  refine ⟨⟨s.map ∘ r.map, fun b => r.phase b * s.phase (r.map b), s.surjective.comp r.surjective,
    fun b => by rw [mul_pow, r.root_of_unity_inner_product, s.root_of_unity_inner_product, one_mul], fun χ h => s.symmetric_approximation_existence _ (r.symmetric_approximation_existence χ h)⟩, ?_⟩
  rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, funext fun f => ?_⟩
  · simp only [h₁, Pi.smul_apply, phase_map_structure_matrix_quadratic_forms_2.null, k₁, smul_eq_mul, Function.comp_apply]
    ring
  · have k := congrFun k₂ (r.map ∘ f)
    rw [congrFun h₂ f]
    simp only [Pi.smul_apply, phase_map_structure_matrix_quadratic_forms_2.eval_2, smul_eq_mul, Function.comp_apply, mul_pow, Finset.prod_mul_distrib,
      Function.comp_assoc] at k ⊢
    rw [k]
    ring

theorem matrix_reduction_relation.exists_transform_from_relation {W : Matrix (Fin g) (Fin g) ℂ} (s : matrix_reduction_relation Ω W) :
    ∃ (T : symmetry_data_matrix_quadratic_forms_2 (Fin g)) (f : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ), f Ω = W ∧
      ∀ Z, symmetric_positive_definite_imaginary Z → symmetric_positive_definite_imaginary (f Z) ∧ (∃ Y, symmetric_positive_definite_imaginary Y ∧ f Y = Z) ∧ ∃ κ, T.interchange_condition Z (f Z) κ := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := hermitian_form_equiv_symm_shift hS
    exact ⟨T, fun Z => Z + S.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨positive_def_add_symm_integer k hS, decompose_positive_definite_plus_symm k hS, _, hT Z k⟩⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := hermitian_form_equiv_congruence hU
    exact ⟨T, fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨congruence_preserves_positive_definite k hU, decompose_positive_definite_congruence k hU, _, hT Z k⟩⟩
  | invert i =>
    exact ⟨_, matrix_invert_step i, rfl, fun Z k =>
      ⟨schur_complement_preserves_property k i, schur_complement_surjective k i, _, automorphic_factor_for_theta k i⟩⟩

theorem refl_trans_gen_implies (hM : M ≠ 0) (h₂ : Even M) (h : symmetric_positive_definite_imaginary Ω) {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen matrix_reduction_relation Ω W) : ∃ s : phase_map_structure_matrix_quadratic_forms_2 g M, s.twist_surjectivity ∧ s.perm_preserves_agreement_sets Ω W := by
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := phase_map_structure_matrix_quadratic_forms_2.exists_special (g := g) (M := M)
    exact ⟨s, hs, 1, one_ne_zero, by simp [k], by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.exists_transform_from_relation
    obtain ⟨s, hs⟩ := T.refl_trans_gen_implies hM h₂
    have k (Z) (morphism_evaluation_at_points : symmetric_positive_definite_imaginary Z) : s.perm_preserves_agreement_sets Z (f Z) := (hf Z morphism_evaluation_at_points).2.2.elim fun κ => hs _ _ κ morphism_evaluation_at_points (hf Z morphism_evaluation_at_points).1
    obtain ⟨u, hu⟩ := r.composition_of_gamma_relations s
    refine ⟨u, ⟨fun X hX => ?_, fun Z morphism_evaluation_at_points => ?_⟩, hu _ _ _ r₂ (k _ (transitive_closure_preserves_positive_definite c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, hu _ _ _ e (k Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z morphism_evaluation_at_points).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, hu _ _ _ e (k Y hY)⟩

end matrix_quadratic_forms
