import Proofs.theta_determinant_equiv
import Proofs.complex_exp_symmetry_2

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] [DecidableEq ν] in
theorem congruent_mod_lattice_matrix_quadratic_forms_2.Le_refl (n : ℕ) (a : V ν) : congruent_mod_lattice_matrix_quadratic_forms_2 n a a :=
  ⟨0, by rw [scaled_lattice_vector_matrix_quadratic_forms_2, approximation_hypotheses_valuation_definitions.zero_eq_zero_theta_exponential_symmetry, smul_zero, sub_self]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem congruent_mod_lattice_matrix_quadratic_forms_2.trans {n : ℕ} {a b c : V ν} (h : congruent_mod_lattice_matrix_quadratic_forms_2 n a b) (h' : congruent_mod_lattice_matrix_quadratic_forms_2 n b c) :
    congruent_mod_lattice_matrix_quadratic_forms_2 n a c := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  exact ⟨l + l', by rw [← sub_add_sub_cancel a b c, hl, hl', scaled_lattice_vector_matrix_quadratic_forms_2, scaled_lattice_vector_matrix_quadratic_forms_2, scaled_lattice_vector_matrix_quadratic_forms_2, approximation_hypotheses_valuation_definitions.embed_additive_theta_exponential_symmetry, smul_add]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem congruent_mod_lattice_matrix_quadratic_forms_2.relation_even_power_from_two {n : ℕ} {a b : V ν} (hn : Even n) (h0 : n ≠ 0) (h : congruent_mod_lattice_matrix_quadratic_forms_2 2 a b) :
    congruent_mod_lattice_matrix_quadratic_forms_2 n a b := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hn
  have drop_first_var_aeval : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, scaled_lattice_vector_matrix_quadratic_forms_2, scaled_lattice_vector_matrix_quadratic_forms_2, approximation_hypotheses_valuation_definitions.embed_int_smul, smul_smul]
  congr 1
  push_cast
  rw [← two_mul]
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem equivalence_transform_data.gamma_map_preserves_structure (γ : equivalence_transform_data ν) {M : ℕ} (hM : Even M) (h0 : M ≠ 0)
    (l : (ν → ℤ) × (ν → ℤ)) : ∃ l', γ.map (scaled_lattice_vector_matrix_quadratic_forms_2 M l) = scaled_lattice_vector_matrix_quadratic_forms_2 M l' := by
  obtain ⟨l', hl⟩ := ((γ.congruence_iff_mapped M (scaled_lattice_vector_matrix_quadratic_forms_2 M l) 0).2 ⟨l, sub_zero _⟩).trans (γ.map_zero.relation_even_power_from_two hM h0)
  exact ⟨l', by rwa [sub_zero] at hl⟩

theorem equivalence_transform_data.exists_special : ∃ γ : equivalence_transform_data ν, ∀ Ω, γ.perm_preserves_agreement_sets Ω Ω :=
  ⟨⟨Equiv.refl _, fun _ => 1, fun _ _ _ => Iff.rfl, congruent_mod_lattice_matrix_quadratic_forms_2.Le_refl _ _, fun _ => norm_one,
    fun _ _ _ => one_pow _⟩, fun Ω => ⟨1, one_ne_zero, fun a => by simp, fun A => by simp⟩⟩

theorem equivalence_transform_data.composition_of_gamma_relations (γ δ : equivalence_transform_data ν) :
    ∃ ε : equivalence_transform_data ν, ∀ Ω W Z, γ.perm_preserves_agreement_sets Ω W → δ.perm_preserves_agreement_sets W Z → ε.perm_preserves_agreement_sets Ω Z := by
  refine ⟨⟨γ.map.trans δ.map, fun a => γ.phase a * δ.phase (γ.map a),
    fun n a a' => (δ.congruence_iff_mapped n _ _).trans (γ.congruence_iff_mapped n a a'),
    ((δ.congruence_iff_mapped 2 _ _).2 γ.map_zero).trans δ.map_zero,
    fun a => by rw [norm_mul, γ.phase_norm_one, δ.phase_norm_one, one_mul], fun M l hM => ?_⟩, ?_⟩
  · obtain rfl | h0 := eq_or_ne M 0
    · exact pow_zero _
    · obtain ⟨l', hl⟩ := γ.gamma_map_preserves_structure hM h0 l
      rw [mul_pow, hl, γ.root_of_unity_inner_product M l hM, δ.root_of_unity_inner_product M l' hM, one_mul]
  · rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
    refine ⟨c * d, mul_ne_zero c0 d0, fun a => ?_, fun A => ?_⟩
    · rw [h₁, k₁]
      simp only [Equiv.trans_apply]
      ring
    · rw [h₂, mul_pow, k₂]
      simp only [Equiv.trans_apply, Finset.prod_mul_distrib]
      ring

end matrix_quadratic_forms
