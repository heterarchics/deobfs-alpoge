import Mathlib
import Proofs.nonarchimedean_matrix_bounds

set_option autoImplicit false

namespace almost_complex_lattice_automorphic.weight_decomposition_proximity

section section_name_72
variable {Z : Type} [Group Z]

noncomputable def relative_index_ratio_of_subgroups (A B : Subgroup Z) : ℚ := (B.relIndex A : ℚ) / (A.relIndex B : ℚ)

def both_rel_indices_nonzero (A B : Subgroup Z) : Prop := B.relIndex A ≠ 0 ∧ A.relIndex B ≠ 0

theorem both_rel_indices_nonzero_symm {A B : Subgroup Z} (h : both_rel_indices_nonzero A B) : both_rel_indices_nonzero B A := ⟨h.2, h.1⟩

theorem both_rel_indices_nonzero_trans {A B C : Subgroup Z} (h : both_rel_indices_nonzero A B) (h' : both_rel_indices_nonzero B C) : both_rel_indices_nonzero A C :=
  ⟨Subgroup.relIndex_ne_zero_trans h'.1 h.1, Subgroup.relIndex_ne_zero_trans h.2 h'.2⟩

theorem rel_index_ratio_via_common_subgroup (D A B : Subgroup Z) (hA : D ≤ A) (hB : D ≤ B) (hDA : D.relIndex A ≠ 0) :
    relative_index_ratio_of_subgroups A B = (D.relIndex A : ℚ) / (D.relIndex B : ℚ) := by
  have e1 := Subgroup.relIndex_mul_relIndex D (A ⊓ B) A (le_inf hA hB) inf_le_left
  have e2 := Subgroup.relIndex_mul_relIndex D (A ⊓ B) B (le_inf hA hB) inf_le_right
  rw [Subgroup.inf_relIndex_left] at e1
  rw [Subgroup.inf_relIndex_right] at e2
  have hx : (D.relIndex (A ⊓ B) : ℚ) ≠ 0 := by
    intro h0
    apply hDA
    rw [← e1]
    simp only [Nat.cast_eq_zero] at h0
    simp [h0]
  unfold relative_index_ratio_of_subgroups
  rw [← e1, ← e2, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hx]

theorem rel_index_ratio_multiplicative {A B C : Subgroup Z} (h : both_rel_indices_nonzero A B) (h' : both_rel_indices_nonzero B C) :
    relative_index_ratio_of_subgroups A B * relative_index_ratio_of_subgroups B C = relative_index_ratio_of_subgroups A C := by
  have hAC := both_rel_indices_nonzero_trans h h'
  set D := A ⊓ B ⊓ C with hD
  have dA : D.relIndex A ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero (by simp [Subgroup.relIndex_self]) h.1) hAC.1
  have d_a_param : D.relIndex B ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero h.2 (by simp [Subgroup.relIndex_self])) h'.1
  have discriminant_of_z : D.relIndex C ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero hAC.2 h'.2) (by simp [Subgroup.relIndex_self])
  have lambda_slope : D ≤ A := inf_le_left.trans inf_le_left
  have h_lin_indep_8 : D ≤ B := inf_le_left.trans inf_le_right
  have h_c_bound : D ≤ C := inf_le_right
  rw [ rel_index_ratio_via_common_subgroup D A B lambda_slope h_lin_indep_8 dA, rel_index_ratio_via_common_subgroup D B C h_lin_indep_8 h_c_bound d_a_param, rel_index_ratio_via_common_subgroup D A C lambda_slope h_c_bound dA]
  have : (D.relIndex B : ℚ) ≠ 0 := by exact_mod_cast d_a_param
  field_simp

theorem rel_index_ratio_inverse {A B : Subgroup Z} (h : both_rel_indices_nonzero A B) : relative_index_ratio_of_subgroups A B * relative_index_ratio_of_subgroups B A = 1 := by
  unfold relative_index_ratio_of_subgroups
  have a : (B.relIndex A : ℚ) ≠ 0 := by exact_mod_cast h.1
  have b : (A.relIndex B : ℚ) ≠ 0 := by exact_mod_cast h.2
  field_simp

theorem subgroup_index_positive {A B : Subgroup Z} (h : both_rel_indices_nonzero A B) : 0 < relative_index_ratio_of_subgroups A B := by
  unfold relative_index_ratio_of_subgroups
  have a : (0 : ℚ) < B.relIndex A := by exact_mod_cast Nat.pos_of_ne_zero h.1
  have b : (0 : ℚ) < A.relIndex B := by exact_mod_cast Nat.pos_of_ne_zero h.2
  positivity

theorem subgroup_invariant_under_injective_map (f : Z →* Z) (hf : Function.Injective f) (A B : Subgroup Z) :
    relative_index_ratio_of_subgroups (A.map f) (B.map f) = relative_index_ratio_of_subgroups A B := by
  unfold relative_index_ratio_of_subgroups
  rw [Subgroup.relIndex_map_map_of_injective _ _ hf, Subgroup.relIndex_map_map_of_injective _ _ hf]

theorem relation_preserved_under_injective_map_weight_decomposition_proximity (f : Z →* Z) (hf : Function.Injective f) {A B : Subgroup Z} (h : both_rel_indices_nonzero A B) :
    both_rel_indices_nonzero (A.map f) (B.map f) := by
  unfold both_rel_indices_nonzero
  rw [Subgroup.relIndex_map_map_of_injective _ _ hf, Subgroup.relIndex_map_map_of_injective _ _ hf]
  exact h

abbrev conj_homomorphism (z : Z) : Z →* Z := (MulAut.conj z).toMonoidHom

theorem conj_homomorphism_injective (z : Z) : Function.Injective (conj_homomorphism z) := (MulAut.conj z).injective

theorem conj_homomorphism_comp (a b : Z) : (conj_homomorphism b).comp (conj_homomorphism a) = conj_homomorphism (b * a) := by
  ext x
  simp [MulAut.conj_apply, mul_assoc]

theorem map_conjugation_compose (K : Subgroup Z) (a b : Z) : (K.map (conj_homomorphism a)).map (conj_homomorphism b) = K.map (conj_homomorphism (b * a)) := by
  rw [Subgroup.map_map, conj_homomorphism_comp]

theorem map_conjugation_one (K : Subgroup Z) : K.map (conj_homomorphism 1) = K := by
  have : conj_homomorphism (1 : Z) = MonoidHom.id Z := by
    ext x
    simp [MulAut.conj_apply]
  rw [this, Subgroup.map_id]

end section_name_72

theorem relative_index_conjugation_identity_weight_decomposition_proximity_2 : relative_index_conjugation_identity_weight_decomposition_proximity_3 := by
  intro Z _ K S t w hw hK k_subset_s hSK
  intro K₂
  have h_rel_indices_nonzero : ∀ z : Z, both_rel_indices_nonzero K (K.map (conj_homomorphism z)) := by
    intro z
    refine ⟨?_, hK z⟩
    have h := Subgroup.relIndex_map_map_of_injective K (K.map (conj_homomorphism z⁻¹)) (conj_homomorphism_injective z)
    rw [ map_conjugation_compose, mul_inv_cancel, map_conjugation_one] at h
    rw [h]
    exact hK z⁻¹
  have cm2 : ∀ a b : Z, both_rel_indices_nonzero (K.map (conj_homomorphism a)) (K.map (conj_homomorphism b)) := fun a b =>
    both_rel_indices_nonzero_trans (both_rel_indices_nonzero_symm (h_rel_indices_nonzero a)) (h_rel_indices_nonzero b)
  have exists_skew_eigenspace : both_rel_indices_nonzero K S := ⟨hSK, k_subset_s⟩
  set δ := relative_index_ratio_of_subgroups (K.map (conj_homomorphism t)) K with hδ
  have s1 : relative_index_ratio_of_subgroups (K.map (conj_homomorphism t⁻¹)) K = relative_index_ratio_of_subgroups K (K.map (conj_homomorphism t)) := by
    rw [← subgroup_invariant_under_injective_map (conj_homomorphism t) (conj_homomorphism_injective t), map_conjugation_compose, mul_inv_cancel, map_conjugation_one]
  have s1' : δ * relative_index_ratio_of_subgroups (K.map (conj_homomorphism t⁻¹)) K = 1 := by
    rw [s1]; exact rel_index_ratio_inverse (both_rel_indices_nonzero_symm (h_rel_indices_nonzero t))
  have s2 : relative_index_ratio_of_subgroups (K.map (conj_homomorphism (w * t * w⁻¹))) K = δ := by
    rw [← subgroup_invariant_under_injective_map (conj_homomorphism w⁻¹) (conj_homomorphism_injective w⁻¹), map_conjugation_compose,
      show w⁻¹ * (w * t * w⁻¹) = t * w⁻¹ by group]
    have m1 := rel_index_ratio_multiplicative (cm2 (t * w⁻¹) t) (both_rel_indices_nonzero_symm (h_rel_indices_nonzero t))
    have double_poly_map := rel_index_ratio_multiplicative (both_rel_indices_nonzero_symm (h_rel_indices_nonzero (t * w⁻¹))) (h_rel_indices_nonzero w⁻¹)
    rw [← double_poly_map, ← m1]
    have e : relative_index_ratio_of_subgroups (K.map (conj_homomorphism (t * w⁻¹))) (K.map (conj_homomorphism t)) = relative_index_ratio_of_subgroups (K.map (conj_homomorphism w⁻¹)) K := by
      rw [← subgroup_invariant_under_injective_map (conj_homomorphism t) (conj_homomorphism_injective t) (K.map (conj_homomorphism w⁻¹)) K, map_conjugation_compose]
    rw [e, mul_comm (relative_index_ratio_of_subgroups _ K) δ, mul_assoc, rel_index_ratio_inverse (both_rel_indices_nonzero_symm (h_rel_indices_nonzero w⁻¹)), mul_one]
  rw [hw] at s2
  rw [s2] at s1'
  have finrank_pos_4 : 0 < δ := subgroup_index_positive (both_rel_indices_nonzero_symm (h_rel_indices_nonzero t))
  have d1 : δ = 1 := by nlinarith
  have h_nonzero_6 : both_rel_indices_nonzero K₂ S := both_rel_indices_nonzero_trans (both_rel_indices_nonzero_symm (h_rel_indices_nonzero t)) exists_skew_eigenspace
  refine ⟨h_nonzero_6.1, ?_⟩
  have key : relative_index_ratio_of_subgroups K₂ S = relative_index_ratio_of_subgroups K S := by
    rw [← rel_index_ratio_multiplicative (both_rel_indices_nonzero_symm (h_rel_indices_nonzero t)) exists_skew_eigenspace]
    show δ * _ = _
    rw [d1, one_mul]
  unfold relative_index_ratio_of_subgroups at key
  have a : (K₂.relIndex S : ℚ) ≠ 0 := by exact_mod_cast h_nonzero_6.2
  have b : (K.relIndex S : ℚ) ≠ 0 := by exact_mod_cast k_subset_s
  rw [div_eq_div_iff a b] at key
  exact_mod_cast key

end almost_complex_lattice_automorphic.weight_decomposition_proximity
