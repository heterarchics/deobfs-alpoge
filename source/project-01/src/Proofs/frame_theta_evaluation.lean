module
public import Proofs.multi_level_vanishing_bounds
public import Proofs.gamma_root_of_unity_action
public import Proofs.residue_integral_transform

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.additive_pair_structure

open Matrix Complex bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

variable {g M : ℕ}

def frame_element_to_function (κ : data_tuple_type g M) (a : derivation_rank_kernel_structure g M) : localized_ring_gaussian_theta_transformations g :=
  root_of_unity_exponential M ^ (κ.2.1 a).val • theta_series_with_characteristic M (κ.1 a)

def vector_to_function (κ : data_tuple_type g M) (E : Fin g → derivation_rank_kernel_structure g M) : localized_ring_gaussian_theta_transformations g :=
  root_of_unity_exponential M ^ (κ.2.2.1 + ∑ i, κ.2.1 (E i)).val • frame_determinant_element M (κ.1 ∘ E)

def frame_to_function (κ : data_tuple_type g M) (f : Frame g M) : localized_ring_gaussian_theta_transformations g :=
  root_of_unity_exponential M ^ (κ.2.2.2 + ∑ s, κ.2.1 (f s)).val • frame_polynomial_gaussian_theta_transformations M (κ.1 ∘ f)

private theorem root_of_unity_order_gaussian_theta_transformations {M : ℕ} (hM : 0 < M) : root_of_unity_exponential M ^ (8 * M ^ 2) = 1 := by
  rw [root_of_unity_exponential, ← Complex.exp_nat_mul]
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private theorem root_of_unity_mod_reduction {M : ℕ} (hM : 0 < M) (k : ℕ) :
    root_of_unity_exponential M ^ (k : ZMod (8 * M ^ 2)).val = root_of_unity_exponential M ^ k := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod k (8 * M ^ 2), pow_add, pow_mul, root_of_unity_order_gaussian_theta_transformations hM, one_pow, one_mul]

private theorem product_smul_distributes (c : extended_domain_as_option g → ℂ) (F : extended_domain_as_option g → localized_ring_gaussian_theta_transformations g) :
    residue_integral_transform (fun s => c s • F s) = (∏ s, c s) • residue_integral_transform F := by
  have h : smooth_function_subalgebra_ring_localization_derivation.det_ratio_def (fun s => c s • F s) =
      algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (∏ s, c s) * smooth_function_subalgebra_ring_localization_derivation.det_ratio_def F := by
    unfold smooth_function_subalgebra_ring_localization_derivation.det_ratio_def
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold residue_integral_transform
  rw [h]
  simp only [Algebra.smul_def]
  ring

theorem character_evaluation_recovers_lattice (hM : 0 < M) (Γ : automorphism_data_structure g M) (a : derivation_rank_kernel_structure g M) :
    Γ.comap_alg_hom (frame_element_to_function Γ.gamma_to_reduced_data a) = theta_series_with_characteristic M a := by
  rw [frame_element_to_function, automorphism_data_structure.gamma_to_reduced_data, root_of_unity_mod_reduction hM, map_smul, ← Γ.eisenstein_series_perm_formula a]

theorem frame_eval_on_extension_eq (hM : 0 < M) (Γ : automorphism_data_structure g M) (E : Fin g → derivation_rank_kernel_structure g M) :
    Γ.comap_alg_hom (vector_to_function Γ.gamma_to_reduced_data E) = frame_determinant_element M E := by
  have hk : ((Γ.degree_3 : ZMod (8 * M ^ 2)) + ∑ i, (Γ.exponent (E i) : ZMod (8 * M ^ 2))) =
      ((Γ.degree_3 + ∑ i, Γ.exponent (E i) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rfl
  change Γ.comap_alg_hom (root_of_unity_exponential M ^ ((Γ.degree_3 : ZMod (8 * M ^ 2)) +
    ∑ i, (Γ.exponent (E i) : ZMod (8 * M ^ 2))).val • frame_determinant_element M (Γ.perm ∘ E)) = _
  rw [hk, root_of_unity_mod_reduction hM, map_smul, ← Γ.multi_eisenstein_perm_formula E]

theorem frame_eval_on_frame_map_eq (hM : 0 < M) (Γ : automorphism_data_structure g M) (f : Frame g M) :
    Γ.comap_alg_hom (frame_to_function Γ.gamma_to_reduced_data f) = frame_polynomial_gaussian_theta_transformations M f := by
  have key : frame_polynomial_gaussian_theta_transformations M f = root_of_unity_exponential M ^ (Γ.n_degree + ∑ s, Γ.exponent (f s)) •
      Γ.comap_alg_hom (frame_polynomial_gaussian_theta_transformations M (Γ.perm ∘ f)) := by
    have hθ : (fun s => theta_series_with_characteristic M (f s)) =
        fun s => root_of_unity_exponential M ^ Γ.exponent (f s) • Γ.comap_alg_hom (theta_series_with_characteristic M (Γ.perm (f s))) :=
      funext fun s => Γ.eisenstein_series_perm_formula (f s)
    rw [frame_polynomial_gaussian_theta_transformations, hθ, product_smul_distributes, Γ.residue_slash_commute, smul_smul,
      Finset.prod_pow_eq_pow_sum, ← pow_add, add_comm]
    rfl
  have hk : ((Γ.n_degree : ZMod (8 * M ^ 2)) + ∑ s, (Γ.exponent (f s) : ZMod (8 * M ^ 2))) =
      ((Γ.n_degree + ∑ s, Γ.exponent (f s) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rfl
  change Γ.comap_alg_hom (root_of_unity_exponential M ^ ((Γ.n_degree : ZMod (8 * M ^ 2)) +
    ∑ s, (Γ.exponent (f s) : ZMod (8 * M ^ 2))).val • frame_polynomial_gaussian_theta_transformations M (Γ.perm ∘ f)) = _
  rw [hk, root_of_unity_mod_reduction hM, map_smul, ← key]

end bounded_height_framework_2.gaussian_theta_transformations.additive_pair_structure
