module
public import Proofs.gaussian_theta_galois_equivariance

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Complex

private lemma root_of_unity_formula_gaussian_theta_transformations_3 (M : ℕ) :
    root_of_unity_gaussian_theta_transformations M 1 = exp (2 * Real.pi * I / ((M ^ 2 : ℕ) : ℂ)) := by
  simp [root_of_unity_gaussian_theta_transformations]

private lemma root_of_unity_is_primitive {M : ℕ} (hM : 0 < M) :
    IsPrimitiveRoot (root_of_unity_gaussian_theta_transformations M 1) (M ^ 2) := by
  rw [root_of_unity_formula_gaussian_theta_transformations_3]
  exact isPrimitiveRoot_exp _ (pow_ne_zero 2 hM.ne')

private lemma exists_primitive_root_mapping_to_standard {M : ℕ} (hM : 0 < M) {L : Type} [Field L] (i : L →+* ℂ)
    {h_q_4 : L} (h_36 : IsPrimitiveRoot h_q_4 (M ^ 2)) :
    ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2) ∧ i ζ = root_of_unity_gaussian_theta_transformations M 1 := by
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have hi : IsPrimitiveRoot (i h_q_4) (M ^ 2) := h_36.map_of_injective i.injective
  obtain ⟨j, -, hj⟩ :=
    hi.eq_pow_of_pow_eq_one (root_of_unity_is_primitive hM).pow_eq_one
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : i (h_q_4 ^ j) = root_of_unity_gaussian_theta_transformations M 1 := by rw [map_pow, hj]
  refine ⟨h_q_4 ^ j, ?_, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions⟩
  refine IsPrimitiveRoot.of_map_of_injective (f := i) ?_ i.injective
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
  exact root_of_unity_is_primitive hM

private lemma complex_primitive_root_is_standard {M : ℕ} (hM : 0 < M) {z : ℂ}
    (hz : IsPrimitiveRoot z (M ^ 2)) :
    ∃ k : ℕ, Nat.Coprime k M ∧ z = root_of_unity_gaussian_theta_transformations M k := by
  obtain ⟨k, -, hk, h_k_lt_z⟩ := (isPrimitiveRoot_iff z (M ^ 2) (pow_ne_zero 2 hM.ne')).1 hz
  refine ⟨k, Nat.Coprime.coprime_dvd_right (dvd_pow_self M two_ne_zero) hk, ?_⟩
  rw [← h_k_lt_z, root_of_unity_gaussian_theta_transformations, mul_div_assoc]

theorem galois_embedding_factorization_gaussian_theta_transformations_2 : galois_embedding_factorization_gaussian_theta_transformations_3 := by
  intro M hM L _ i s ⟨h_q_4, h_36⟩
  obtain ⟨ζ, hζ, zeta_prop⟩ := exists_primitive_root_mapping_to_standard hM i h_36
  obtain ⟨k, hk, h_standard_root⟩ := complex_primitive_root_is_standard hM (hζ.map_of_injective s.injective)
  refine ⟨⟨ζ, zeta_prop⟩, k, hk, fun ζ' hζ' => ?_⟩
  rw [i.injective (hζ'.trans zeta_prop.symm), h_standard_root]

end bounded_height_framework_2.gaussian_theta_transformations
