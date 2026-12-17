module
public import Proofs.cyclotomic_twisted_eval

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

private theorem root_power_law (M k : ℕ) :
    root_of_unity_gaussian_theta_transformations M k = root_of_unity_gaussian_theta_transformations M 1 ^ k := by
  unfold root_of_unity_gaussian_theta_transformations
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem base_root_is_primitive {M : ℕ} (hM : 0 < M) :
    IsPrimitiveRoot (root_of_unity_gaussian_theta_transformations M 1) (M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (M ^ 2) (pow_ne_zero 2 hM.ne')
  unfold root_of_unity_gaussian_theta_transformations
  convert h using 2
  push_cast
  ring

private theorem base_root_in_group (M : ℕ) :
    root_of_unity_gaussian_theta_transformations M 1 ∈ cyclotomic_subfield M :=
  Subfield.subset_closure rfl

private theorem ring_hom_preserves_base_root {M : ℕ} (hM : 0 < M) (ψ : ℂ →+* ℂ) :
    ψ (root_of_unity_gaussian_theta_transformations M 1) ∈ cyclotomic_subfield M := by
  have hω := base_root_is_primitive hM
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have house_pow_le_pow_house : ψ (root_of_unity_gaussian_theta_transformations M 1) ^ (M ^ 2) = 1 := by
    rw [← map_pow, hω.pow_eq_one, map_one]
  obtain ⟨i, -, hi⟩ := hω.eq_pow_of_pow_eq_one house_pow_le_pow_house
  rw [← hi]
  exact Subfield.pow_mem _ (base_root_in_group M) i

private theorem ring_hom_preserves_cyclotomic_set {M : ℕ} (hM : 0 < M) (ψ : ℂ →+* ℂ) {x : ℂ}
    (hx : x ∈ cyclotomic_subfield M) : ψ x ∈ cyclotomic_subfield M := by
  have hle : cyclotomic_subfield M ≤ (cyclotomic_subfield M).comap ψ := by
    refine Subfield.closure_le.mpr ?_
    rintro y rfl
    exact ring_hom_preserves_base_root hM ψ
  exact hle hx

private theorem weight_decomposition_formula_gaussian_theta_transformations {g M : ℕ} (hM : 0 < M) (k : ℕ) (c : derivation_rank_kernel_structure g M) :
    twisting_factor M k c = root_of_unity_gaussian_theta_transformations M 1 ^
      (M * ∑ j, (c.1 j : ℕ) * (k * (c.2 j : ℕ) / M)) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold twisting_factor root_of_unity_gaussian_theta_transformations
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [← Finset.sum_div, Finset.mul_sum]
  field_simp
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem weight_decomposition_membership_gaussian_theta_transformations {g M : ℕ} (hM : 0 < M) (k : ℕ) (c : derivation_rank_kernel_structure g M) :
    twisting_factor M k c ∈ cyclotomic_subfield M := by
  rw [weight_decomposition_formula_gaussian_theta_transformations hM]
  exact Subfield.pow_mem _ (base_root_in_group M) _

theorem closure_under_ring_maps_and_twists_gaussian_theta_transformations_2 : closure_under_ring_maps_and_twists_gaussian_theta_transformations_3 := fun _ _ hM =>
  ⟨fun ψ _ hx => ring_hom_preserves_cyclotomic_set hM ψ hx, fun k c => weight_decomposition_membership_gaussian_theta_transformations hM k c⟩

end bounded_height_framework_2.gaussian_theta_transformations
