import Proofs.special_eigenspace_defect

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework
open Matrix Complex almost_complex_lattice_automorphic
variable {n : ℕ}

def main_property_implies_jacobi_element : Prop := main_subgroup_property → almost_complex_lattice_automorphic.main_subgroup_property
def main_property_implies_congruent_subgroup_and_dimension_bound : Prop := main_subgroup_property → theta_series_lie_algebra.main_congruent_subgroup_property ∧ theta_series_lie_algebra.main_theorem_statement_theta_series_lie_algebra

theorem kernel_membership_iff_scalar_zero (L : structure_alt_jac n) (R : Type) [Field R] (k : ℕ) (x : Fin n → R) : x ∈ to_onnf_abbrev L 0 R k ↔ (k : R) • x = 0 := by
  simp [to_onnf_abbrev, bounded_of_le, ad, eq_comm]

def trivial_structure_from_L (L : structure_alt_jac n) : theta_structure_torus_fourier_theta_series n where
  L := L
  w := 0
  u := ⊥
  deg := by simp [ad]
  exists_commute := by
    intro x _ _ s hs
    have : s = 0 := by simpa using (kernel_membership_iff_scalar_zero L ℚ 2 s).1 hs
    simp [this]
  low := by
    intro x hx
    have : x = 0 := by simpa using hx
    exact (kernel_membership_iff_scalar_zero L ℚ 2 x).2 (by simp [this])

theorem imaginary_part_preserved (L : structure_alt_jac n) (J : Fin n → ℝ) (h : J ∈ almost_complex_lattice_automorphic.special_mu_set L) : (fun i => -I * J i) ∈ special_mu_set (trivial_structure_from_L L) := by
  refine ⟨J, 0, 0, ⟨(kernel_membership_iff_scalar_zero L ℝ 0 J).2 (by simp), fun x _ => ⟨?_, fun hx _ => ?_⟩, ⟨0, fun v boolean_component_weight => ?_⟩, fun s hs => ?_⟩,
    (kernel_membership_iff_scalar_zero L ℝ 1 0).2 (by simp), (kernel_membership_iff_scalar_zero L ℂ 2 0).2 (by simp), ?_⟩
  · show (ad L ℝ J ^ 3) *ᵥ x = -(ad L ℝ J *ᵥ x)
    rw [h.1, neg_mulVec]
  · have := h.2.dotProduct_mulVec_pos hx
    rw [neg_mulVec, dotProduct_neg, star_trivial] at this
    exact neg_pos.1 this
  · have : v = 0 := by simpa using (kernel_membership_iff_scalar_zero L ℝ 1 v).1 boolean_component_weight
    simp [this]
  · have : s = 0 := by simpa using (kernel_membership_iff_scalar_zero L ℝ 2 s).1 hs
    simp [this]
  · simp [trivial_structure_from_L, ad]

def explicit_5x5_matrix : structure_alt_jac 5 where
  c := ![!![0,0,0,0,0; 0,0,0,0,0; 0,0,1,0,0; 0,0,0,1,0; 0,0,0,0,2], !![0,0,0,0,0; 0,0,0,0,0; 0,0,0,-1,0; 0,0,1,0,0; 0,0,0,0,0],
    !![0,0,0,0,0; 0,0,0,0,0; -1,0,0,0,0; 0,-1,0,0,0; 0,0,0,1,0], !![0,0,0,0,0; 0,0,0,0,0; 0,1,0,0,0; -1,0,0,0,0; 0,0,-1,0,0],
    !![0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0; -2,0,0,0,0]]
  alt := by decide
  jac := by decide +kernel

theorem ad_action_formula_automorphic_transfer_framework (R : Type) [CommRing R] (x y : Fin 5 → R) : ad explicit_5x5_matrix R x *ᵥ y = ![0, 0, -x 2 * y 0 + x 3 * y 1 + x 0 * y 2 - x 1 * y 3,
    -x 3 * y 0 - x 2 * y 1 + x 1 * y 2 + x 0 * y 3, -2 * x 4 * y 0 - x 3 * y 2 + x 2 * y 3 + 2 * x 0 * y 4] := by
  ext i; fin_cases i <;> simp [ad, explicit_5x5_matrix, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem bilinear_form_evaluation_automorphic_transfer_framework (R : Type) [CommRing R] (x y : Fin 5 → R) : x ⬝ᵥ transpose_relation explicit_5x5_matrix R *ᵥ y = 6 * x 0 * y 0 - 2 * x 1 * y 1 := by
  have : ∀ i j : Fin 5, (explicit_5x5_matrix.c i * explicit_5x5_matrix.c j).trace = if i = 0 ∧ j = 0 then 6 else if i = 1 ∧ j = 1 then -2 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [explicit_5x5_matrix, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
  simp [transpose_relation, this, mulVec, dotProduct, Fin.sum_univ_succ]; ring

theorem kernel_membership_5x5 (R : Type) [Field R] (k : ℕ) (x : Fin 5 → R) : x ∈ to_onnf_abbrev explicit_5x5_matrix ![1,0,0,0,0] R k ↔
    0 = k * x 0 ∧ 0 = k * x 1 ∧ x 2 = k * x 2 ∧ x 3 = k * x 3 ∧ 2 * x 4 = k * x 4 := by
  simp [to_onnf_abbrev, ad_action_formula_automorphic_transfer_framework, bounded_of_le, funext_iff, Fin.forall_fin_succ]

def structure_from_5x5_matrix : theta_structure_torus_fourier_theta_series 5 where
  L := explicit_5x5_matrix
  w := ![1,0,0,0,0]
  u := ⊥
  deg := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have h2 : ∀ y : Fin 5 → ℚ, (2 : Matrix (Fin 5) (Fin 5) ℚ) *ᵥ y = y + y := fun y => by
      rw [← one_add_one_eq_two, add_mulVec, one_mulVec]
    generalize (Pi.single i 1 : Fin 5 → ℚ) = y
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, h2, ad_action_formula_automorphic_transfer_framework, zero_mulVec]
    ext k; fin_cases k <;> simp [vecHead, vecTail] <;> ring
  exists_commute := by
    intro x hx h0 s hs
    rw [kernel_membership_5x5] at hx hs; rw [bilinear_form_evaluation_automorphic_transfer_framework] at h0
    obtain ⟨-, -, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := hx; obtain ⟨index_three, bound_iterated, k_leq_R_bound, card_le_two_pow_T, -⟩ := hs
    have : x 0 = 0 := by simpa using h0
    have c0 : s 0 = 0 := by simpa using index_three
    have c1 : s 1 = 0 := by simpa using bound_iterated
    have c2 : s 2 = 0 := by push_cast at k_leq_R_bound; linarith
    have abs_le_one_cases : s 3 = 0 := by push_cast at card_le_two_pow_T; linarith
    simp [ad_action_formula_automorphic_transfer_framework, this, c0, c1, c2, abs_le_one_cases]
  low := by
    intro x hx
    have : x = 0 := by simpa using hx
    simp [this, to_onnf_abbrev]

theorem specific_vector_satisfies_eigenspace_conditions : is_admissible_sub structure_from_5x5_matrix ![0, 1 / 2, 0, 0, 0] := by
  refine ⟨(kernel_membership_5x5 ℝ 0 _).2 (by simp), fun x hx => ?_, ⟨![0,0,0,0,1], fun v boolean_component_weight => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨-, -, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := (kernel_membership_5x5 ℝ 0 x).1 hx
    simp only [Nat.cast_zero, zero_mul] at a2 a3 a_le_t_minus_invR_times_J_with_Q
    have h : ad explicit_5x5_matrix ℝ ![0, 1 / 2, 0, 0, 0] *ᵥ x = 0 := by simp [ad_action_formula_automorphic_transfer_framework, a2, a3]
    refine ⟨?_, fun kernel_nonzero h0 => ?_⟩
    · show (ad explicit_5x5_matrix ℝ _ ^ 3) *ᵥ x = -(ad explicit_5x5_matrix ℝ _ *ᵥ x)
      rw [pow_succ, ← mulVec_mulVec, h]; simp
    · show x ⬝ᵥ (transpose_relation explicit_5x5_matrix ℝ * (1 + (2 : ℝ) • ad explicit_5x5_matrix ℝ _ ^ 2)) *ᵥ x < 0
      have k_nonneg : x 0 = 0 := by
        have : x ⬝ᵥ transpose_relation explicit_5x5_matrix ℝ *ᵥ bounded_of_le ℝ ![1,0,0,0,0] = 0 := h0
        rw [bilinear_form_evaluation_automorphic_transfer_framework] at this; simpa [bounded_of_le] using this
      have h1 : x 1 ≠ 0 := fun h1 => kernel_nonzero (by ext k; fin_cases k <;> simp [*]; linarith)
      rw [← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_zero, smul_zero, add_zero,
        bilinear_form_evaluation_automorphic_transfer_framework, k_nonneg]
      have := mul_self_pos.2 h1
      nlinarith
  · obtain ⟨a0, a1, -, -, a_le_t_minus_invR_times_J_with_Q⟩ := (kernel_membership_5x5 ℝ 1 v).1 boolean_component_weight
    simp only [Nat.cast_one, one_mul] at a0 a1 a_le_t_minus_invR_times_J_with_Q
    have log_cubic_bound : v 4 = 0 := by linarith
    refine ⟨?_, fun kernel_nonzero => ?_⟩
    · show ((4 : ℝ) • ad explicit_5x5_matrix ℝ _ ^ 2) *ᵥ v = -v
      rw [smul_mulVec, pow_two, ← mulVec_mulVec, ad_action_formula_automorphic_transfer_framework, ad_action_formula_automorphic_transfer_framework]
      ext k; fin_cases k <;> simp [← a0, ← a1, log_cubic_bound] <;> ring
    · show 0 < _ ⬝ᵥ ad explicit_5x5_matrix ℝ v *ᵥ ad explicit_5x5_matrix ℝ _ *ᵥ v
      rw [ad_action_formula_automorphic_transfer_framework, ad_action_formula_automorphic_transfer_framework]
      have : v 2 ≠ 0 ∨ v 3 ≠ 0 := by
        by_contra hc; push_neg at hc
        exact kernel_nonzero (by ext k; fin_cases k <;> simp [← a0, ← a1, log_cubic_bound, hc.1, hc.2])
      simp [dotProduct, Fin.sum_univ_succ]
      rcases this with h | h <;> have := mul_self_pos.2 h <;> nlinarith [mul_self_nonneg (v 2), mul_self_nonneg (v 3)]
  · obtain ⟨-, -, k_leq_R_bound, card_le_two_pow_T, -⟩ := (kernel_membership_5x5 ℝ 2 s).1 hs
    have c2 : s 2 = 0 := by push_cast at k_leq_R_bound; linarith
    have abs_le_one_cases : s 3 = 0 := by push_cast at card_le_two_pow_T; linarith
    show ad explicit_5x5_matrix ℝ _ *ᵥ s = 0
    simp [ad_action_formula_automorphic_transfer_framework, c2, abs_le_one_cases]

theorem set_nonempty_automorphic_transfer_framework : (special_mu_set structure_from_5x5_matrix).Nonempty :=
  ⟨_, _, 0, 0, specific_vector_satisfies_eigenspace_conditions, by simp [to_onnf_abbrev], by simp [to_onnf_abbrev], rfl⟩

end automorphic_transfer_framework
