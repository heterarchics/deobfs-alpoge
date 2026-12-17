import Mathlib
import Background.kahler_differential_basis
import Background.differential_ideal_closure
import Background.kahler_derivation_etale

namespace ideal_sheaf_smooth_resolution
namespace integral_closure_kahler_differential

variable (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S₁ : Type*) [CommRing S₁] [Algebra k S₁] [Algebra (MvPolynomial ι k) S₁]
  [IsScalarTower k (MvPolynomial ι k) S₁] [Algebra.FormallyEtale (MvPolynomial ι k) S₁]
  (φ : S →ₐ[k] S₁) (T : Finset ι) (s : ι)

theorem derivation_coefficient_in_T
    (opaque_X_property_from_group_data : ∀ i ∈ T, i ≠ s → φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i * mv_polynomial_var_image k ι S₁ s)
    (hs : φ (mv_polynomial_var_image k ι S s) = mv_polynomial_var_image k ι S₁ s)
    (hout : ∀ i ∉ T, φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i)
    (i : ι) (h_mem_subring : i ∈ T) (his : i ≠ s) (f : S) :
    kaehler_differential_derivation k ι S₁ i (φ f)
      = mv_polynomial_var_image k ι S₁ s * φ (kaehler_differential_derivation k ι S i f) := by
  let _ : Algebra S S₁ := φ.toRingHom.toAlgebra
  have : IsScalarTower k S S₁ := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    show algebraMap k S₁ x = φ (algebraMap k S x)
    exact (φ.commutes x).symm
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (a : S) (z : S₁), a • z = φ a * z := fun _ _ => rfl
  let L₁ : S →ₗ[k] S₁ := (kaehler_differential_derivation k ι S₁ i).toLinearMap.comp φ.toLinearMap
  let L₂ : S →ₗ[k] S₁ :=
    (LinearMap.mulLeft k (mv_polynomial_var_image k ι S₁ s)).comp
      (φ.toLinearMap.comp (kaehler_differential_derivation k ι S i).toLinearMap)
  have h₁ : ∀ a b : S, L₁ (a * b) = a • L₁ b + b • L₁ a := by
    intro a b
    show kaehler_differential_derivation k ι S₁ i (φ (a * b))
        = a • kaehler_differential_derivation k ι S₁ i (φ b) + b • kaehler_differential_derivation k ι S₁ i (φ a)
    simp only [aeval_scaling_homogeneous_norm_and_integral_dependence, map_mul, (kaehler_differential_derivation k ι S₁ i).leibniz, smul_eq_mul]
  have h₂ : ∀ a b : S, L₂ (a * b) = a • L₂ b + b • L₂ a := by
    intro a b
    show mv_polynomial_var_image k ι S₁ s * φ (kaehler_differential_derivation k ι S i (a * b))
        = a • (mv_polynomial_var_image k ι S₁ s * φ (kaehler_differential_derivation k ι S i b))
          + b • (mv_polynomial_var_image k ι S₁ s * φ (kaehler_differential_derivation k ι S i a))
    simp only [aeval_scaling_homogeneous_norm_and_integral_dependence, (kaehler_differential_derivation k ι S i).leibniz, smul_eq_mul, map_add, map_mul]
    ring
  have hD : Derivation.mk' L₁ h₁ = Derivation.mk' L₂ h₂ := by
    refine derivation_unique_formally_etale k ι S S₁ _ _ ?_
    intro j
    show kaehler_differential_derivation k ι S₁ i (φ (mv_polynomial_var_image k ι S j))
        = mv_polynomial_var_image k ι S₁ s * φ (kaehler_differential_derivation k ι S i (mv_polynomial_var_image k ι S j))
    by_cases h_j_not_mem_t : j ∈ T
    · by_cases hjs : j = s
      · subst hjs
        rw [hs]
        simp only [kaehler_differential_derivation_on_generators, if_neg his, map_zero, mul_zero]
      · rw [opaque_X_property_from_group_data j h_j_not_mem_t hjs, (kaehler_differential_derivation k ι S₁ i).leibniz]
        simp only [smul_eq_mul, kaehler_differential_derivation_on_generators, if_neg his, mul_zero, zero_add]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij]
    · rw [hout j h_j_not_mem_t]
      have hij : i ≠ j := by rintro rfl; exact h_j_not_mem_t h_mem_subring
      simp only [kaehler_differential_derivation_on_generators, if_neg hij, map_zero, mul_zero]
  exact DFunLike.congr_fun hD f

theorem derivation_coefficient_outside_T
    (opaque_X_property_from_group_data : ∀ i ∈ T, i ≠ s → φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i * mv_polynomial_var_image k ι S₁ s)
    (hs : φ (mv_polynomial_var_image k ι S s) = mv_polynomial_var_image k ι S₁ s)
    (hout : ∀ i ∉ T, φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i)
    (h_mul_le_19 : s ∈ T) (i : ι) (h_mem_subring : i ∉ T) (f : S) :
    kaehler_differential_derivation k ι S₁ i (φ f) = φ (kaehler_differential_derivation k ι S i f) := by
  let _ : Algebra S S₁ := φ.toRingHom.toAlgebra
  have halg : ∀ x : S, algebraMap S S₁ x = φ x := fun x => rfl
  have : IsScalarTower k S S₁ :=
    IsScalarTower.of_algebraMap_eq fun x => by rw [halg]; exact (φ.commutes x).symm
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (a : S) (x : S₁), a • x = φ a * x := by
    intro a x
    rw [Algebra.smul_def, halg]
  have his : i ≠ s := fun h => h_mem_subring (by rw [h]; exact h_mul_le_19)
  have h₁ : ∀ a b : S,
      ((kaehler_differential_derivation k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) (a * b)
        = a • ((kaehler_differential_derivation k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) b
          + b • ((kaehler_differential_derivation k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) a := by
    intro a b
    show kaehler_differential_derivation k ι S₁ i (φ (a * b))
        = a • kaehler_differential_derivation k ι S₁ i (φ b) + b • kaehler_differential_derivation k ι S₁ i (φ a)
    rw [map_mul, Derivation.leibniz]
    simp only [aeval_scaling_homogeneous_norm_and_integral_dependence, smul_eq_mul]
  have h₂ : ∀ a b : S,
      ((φ.toLinearMap : S →ₗ[k] S₁).comp (kaehler_differential_derivation k ι S i).toLinearMap) (a * b)
        = a • ((φ.toLinearMap : S →ₗ[k] S₁).comp (kaehler_differential_derivation k ι S i).toLinearMap) b
          + b • ((φ.toLinearMap : S →ₗ[k] S₁).comp (kaehler_differential_derivation k ι S i).toLinearMap) a := by
    intro a b
    show φ (kaehler_differential_derivation k ι S i (a * b))
        = a • φ (kaehler_differential_derivation k ι S i b) + b • φ (kaehler_differential_derivation k ι S i a)
    rw [Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, aeval_scaling_homogeneous_norm_and_integral_dependence]
  have key :
      Derivation.mk' ((kaehler_differential_derivation k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) h₁
        = Derivation.mk' ((φ.toLinearMap : S →ₗ[k] S₁).comp
            (kaehler_differential_derivation k ι S i).toLinearMap) h₂ := by
    refine derivation_unique_formally_etale k ι S S₁ _ _ ?_
    intro j
    show kaehler_differential_derivation k ι S₁ i (φ (mv_polynomial_var_image k ι S j)) = φ (kaehler_differential_derivation k ι S i (mv_polynomial_var_image k ι S j))
    by_cases hj : j ∈ T
    · by_cases hjs : j = s
      · rw [hjs, hs, kaehler_differential_derivation_off_diagonal k ι S₁ i s his,
          kaehler_differential_derivation_off_diagonal k ι S i s his, map_zero]
      · have hij : i ≠ j := fun h => h_mem_subring (by rw [h]; exact hj)
        rw [opaque_X_property_from_group_data j hj hjs, Derivation.leibniz, kaehler_differential_derivation_off_diagonal k ι S₁ i s his,
          kaehler_differential_derivation_off_diagonal k ι S₁ i j hij, kaehler_differential_derivation_off_diagonal k ι S i j hij,
          smul_zero, smul_zero, add_zero, map_zero]
    · rw [hout j hj, kaehler_differential_derivation_on_generators, kaehler_differential_derivation_on_generators]
      split_ifs with h
      · exact (map_one φ).symm
      · exact (map_zero φ).symm
  exact DFunLike.congr_fun key f

theorem derivation_sum_in_T_identity
    (opaque_X_property_from_group_data : ∀ i ∈ T, i ≠ s → φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i * mv_polynomial_var_image k ι S₁ s)
    (hs : φ (mv_polynomial_var_image k ι S s) = mv_polynomial_var_image k ι S₁ s)
    (hout : ∀ i ∉ T, φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i)
    (h_mul_le_19 : s ∈ T) (f : S) :
    mv_polynomial_var_image k ι S₁ s * kaehler_differential_derivation k ι S₁ s (φ f)
      = φ (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i f) := by
  let _ : Algebra S S₁ := φ.toRingHom.toAlgebra
  have : IsScalarTower k S S₁ :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (a : S) (z : S₁), a • z = φ a * z := fun a z => Algebra.smul_def a z
  have weighted_comb_additive : ∀ x y : S,
      (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i (x + y))
        = (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i x)
          + (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i y) := by
    intro x y
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, mul_add]
  have weighted_comb_smul : ∀ (c : k) (x : S),
      (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i (c • x))
        = c • (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i x) := by
    intro c x
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.map_smul, mul_smul_comm]
  have h_all_pairs : ∀ a b : S,
      (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i (a * b))
        = a * (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i b)
          + b * (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i a) := by
    intro a b
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  let L₁ : S →ₗ[k] S₁ :=
    { toFun := fun x => mv_polynomial_var_image k ι S₁ s * kaehler_differential_derivation k ι S₁ s (φ x)
      map_add' := by
        intro x y
        show mv_polynomial_var_image k ι S₁ s * kaehler_differential_derivation k ι S₁ s (φ (x + y))
          = mv_polynomial_var_image k ι S₁ s * kaehler_differential_derivation k ι S₁ s (φ x)
            + mv_polynomial_var_image k ι S₁ s * kaehler_differential_derivation k ι S₁ s (φ y)
        rw [map_add, map_add, mul_add]
      map_smul' := by
        intro c x
        show mv_polynomial_var_image k ι S₁ s * kaehler_differential_derivation k ι S₁ s (φ (c • x))
          = c • (mv_polynomial_var_image k ι S₁ s * kaehler_differential_derivation k ι S₁ s (φ x))
        rw [map_smul, Derivation.map_smul, mul_smul_comm] }
  let L₂ : S →ₗ[k] S₁ :=
    { toFun := fun x => φ (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i x)
      map_add' := by
        intro x y
        show φ (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i (x + y))
          = φ (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i x)
            + φ (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i y)
        rw [weighted_comb_additive, map_add]
      map_smul' := by
        intro c x
        show φ (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i (c • x))
          = c • φ (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i x)
        rw [weighted_comb_smul, map_smul] }
  have h_derivation_rule : ∀ a b : S, L₁ (a * b) = a • L₁ b + b • L₁ a := by
    intro a b
    show mv_polynomial_var_image k ι S₁ s * kaehler_differential_derivation k ι S₁ s (φ (a * b))
      = a • (mv_polynomial_var_image k ι S₁ s * kaehler_differential_derivation k ι S₁ s (φ b))
        + b • (mv_polynomial_var_image k ι S₁ s * kaehler_differential_derivation k ι S₁ s (φ a))
    rw [map_mul, Derivation.leibniz, aeval_scaling_homogeneous_norm_and_integral_dependence a, aeval_scaling_homogeneous_norm_and_integral_dependence b]
    simp only [smul_eq_mul]
    ring
  have h_derivation : ∀ a b : S, L₂ (a * b) = a • L₂ b + b • L₂ a := by
    intro a b
    show φ (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i (a * b))
      = a • φ (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i b)
        + b • φ (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i a)
    rw [h_all_pairs, map_add, map_mul, map_mul, aeval_scaling_homogeneous_norm_and_integral_dependence a, aeval_scaling_homogeneous_norm_and_integral_dependence b]
  have hD : Derivation.mk' L₁ h_derivation_rule = Derivation.mk' L₂ h_derivation := by
    refine derivation_unique_formally_etale k ι S S₁ _ _ fun j => ?_
    show mv_polynomial_var_image k ι S₁ s * kaehler_differential_derivation k ι S₁ s (φ (mv_polynomial_var_image k ι S j))
      = φ (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i (mv_polynomial_var_image k ι S j))
    have hsum : (∑ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i (mv_polynomial_var_image k ι S j))
        = if j ∈ T then mv_polynomial_var_image k ι S j else 0 := by
      have log_height_bound : ∀ i ∈ T, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i (mv_polynomial_var_image k ι S j)
          = if i = j then mv_polynomial_var_image k ι S j else 0 := by
        intro i _
        rw [kaehler_differential_derivation_on_generators]
        by_cases h : i = j
        · subst h
          simp
        · simp [h]
      rw [Finset.sum_congr rfl log_height_bound]
      by_cases hj : j ∈ T
      · rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro i _ hij
          rw [if_neg hij]
        · intro h
          exact absurd hj h
      · rw [if_neg hj]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hij : i ≠ j := by
          rintro rfl
          exact hj hi
        rw [if_neg hij]
    rw [hsum]
    by_cases hjs : j = s
    · subst hjs
      rw [hs, if_pos h_mul_le_19, hs, kaehler_differential_derivation_diagonal, mul_one]
    · by_cases h_j_not_mem_t : j ∈ T
      · have h1 : kaehler_differential_derivation k ι S₁ s (mv_polynomial_var_image k ι S₁ s) = 1 :=
          kaehler_differential_derivation_diagonal k ι S₁ s
        have h2 : kaehler_differential_derivation k ι S₁ s (mv_polynomial_var_image k ι S₁ j) = 0 :=
          kaehler_differential_derivation_off_diagonal k ι S₁ s j (Ne.symm hjs)
        rw [if_pos h_j_not_mem_t, opaque_X_property_from_group_data j h_j_not_mem_t hjs, Derivation.leibniz, h1, h2]
        simp only [smul_eq_mul]
        ring
      · have kernel_nonzero : s ≠ j := by
          rintro rfl
          exact h_j_not_mem_t h_mul_le_19
        rw [if_neg h_j_not_mem_t, map_zero, hout j h_j_not_mem_t,
          kaehler_differential_derivation_off_diagonal k ι S₁ s j kernel_nonzero, mul_zero]
  exact DFunLike.congr_fun hD f

theorem derivation_sum_split_at_s
    (opaque_X_property_from_group_data : ∀ i ∈ T, i ≠ s → φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i * mv_polynomial_var_image k ι S₁ s)
    (hs : φ (mv_polynomial_var_image k ι S s) = mv_polynomial_var_image k ι S₁ s)
    (hout : ∀ i ∉ T, φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i)
    (h_mul_le_19 : s ∈ T) (f : S) :
    mv_polynomial_var_image k ι S₁ s * kaehler_differential_derivation k ι S₁ s (φ f)
      = φ (mv_polynomial_var_image k ι S s * kaehler_differential_derivation k ι S s f
          + ∑ i ∈ T.erase s, mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i f) := by
  rw [derivation_sum_in_T_identity k ι S S₁ φ T s opaque_X_property_from_group_data hs hout h_mul_le_19 f]
  refine congrArg φ ?_
  exact (Finset.add_sum_erase T (fun i => mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i f) h_mul_le_19).symm

theorem derivation_power_factor_in_T
    (opaque_X_property_from_group_data : ∀ i ∈ T, i ≠ s → φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i * mv_polynomial_var_image k ι S₁ s)
    (hs : φ (mv_polynomial_var_image k ι S s) = mv_polynomial_var_image k ι S₁ s)
    (hout : ∀ i ∉ T, φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i)
    (hnzd : mv_polynomial_var_image k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (h_mem_subring : i ∈ T) (his : i ≠ s)
    (f : S) (g : S₁) (e : ℕ) (hfg : φ f = mv_polynomial_var_image k ι S₁ s ^ (e + 1) * g) :
    φ (kaehler_differential_derivation k ι S i f) = mv_polynomial_var_image k ι S₁ s ^ e * kaehler_differential_derivation k ι S₁ i g := by
  have h1 : kaehler_differential_derivation k ι S₁ i (φ f)
      = mv_polynomial_var_image k ι S₁ s * φ (kaehler_differential_derivation k ι S i f) :=
    derivation_coefficient_in_T k ι S S₁ φ T s opaque_X_property_from_group_data hs hout i h_mem_subring his f
  have hy : kaehler_differential_derivation k ι S₁ i (mv_polynomial_var_image k ι S₁ s) = 0 :=
    kaehler_differential_derivation_off_diagonal k ι S₁ i s his
  have house_pow_le_pow_house : kaehler_differential_derivation k ι S₁ i (mv_polynomial_var_image k ι S₁ s ^ (e + 1)) = 0 := by
    rw [Derivation.leibniz_pow, hy, smul_zero, smul_zero]
  rw [hfg, Derivation.leibniz, house_pow_le_pow_house, smul_zero, add_zero, smul_eq_mul] at h1
  have key : (φ (kaehler_differential_derivation k ι S i f)
      - mv_polynomial_var_image k ι S₁ s ^ e * kaehler_differential_derivation k ι S₁ i g) * mv_polynomial_var_image k ι S₁ s = 0 := by
    linear_combination -h1
  have h3 : φ (kaehler_differential_derivation k ι S i f)
      - mv_polynomial_var_image k ι S₁ s ^ e * kaehler_differential_derivation k ι S₁ i g = 0 :=
    (mem_nonZeroDivisors_iff.mp hnzd).2 _ key
  linear_combination h3

theorem derivation_power_factor_outside_T
    (opaque_X_property_from_group_data : ∀ i ∈ T, i ≠ s → φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i * mv_polynomial_var_image k ι S₁ s)
    (hs : φ (mv_polynomial_var_image k ι S s) = mv_polynomial_var_image k ι S₁ s)
    (hout : ∀ i ∉ T, φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i)
    (h_mul_le_19 : s ∈ T) (i : ι) (h_mem_subring : i ∉ T)
    (f : S) (g : S₁) (e : ℕ) (hfg : φ f = mv_polynomial_var_image k ι S₁ s ^ (e + 1) * g) :
    φ (kaehler_differential_derivation k ι S i f) = mv_polynomial_var_image k ι S₁ s ^ (e + 1) * kaehler_differential_derivation k ι S₁ i g := by
  have his : i ≠ s := fun h => h_mem_subring (by rw [h]; exact h_mul_le_19)
  have hz : kaehler_differential_derivation k ι S₁ i (mv_polynomial_var_image k ι S₁ s) = 0 :=
    kaehler_differential_derivation_off_diagonal k ι S₁ i s his
  have house_pow_le_pow_house : kaehler_differential_derivation k ι S₁ i (mv_polynomial_var_image k ι S₁ s ^ (e + 1)) = 0 := by
    rw [Derivation.leibniz_pow, hz, smul_zero, smul_zero]
  rw [← derivation_coefficient_outside_T k ι S S₁ φ T s opaque_X_property_from_group_data hs hout h_mul_le_19 i h_mem_subring f, hfg,
    Derivation.leibniz, house_pow_le_pow_house, smul_zero, add_zero, smul_eq_mul]

theorem derivation_power_factor_at_s
    (opaque_X_property_from_group_data : ∀ i ∈ T, i ≠ s → φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i * mv_polynomial_var_image k ι S₁ s)
    (hs : φ (mv_polynomial_var_image k ι S s) = mv_polynomial_var_image k ι S₁ s)
    (hout : ∀ i ∉ T, φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i)
    (h_mul_le_19 : s ∈ T) (hnzd : mv_polynomial_var_image k ι S₁ s ∈ nonZeroDivisors S₁)
    (f : S) (g : S₁) (e : ℕ) (hfg : φ f = mv_polynomial_var_image k ι S₁ s ^ (e + 1) * g) :
    φ (kaehler_differential_derivation k ι S s f)
      = mv_polynomial_var_image k ι S₁ s ^ e
        * (mv_polynomial_var_image k ι S₁ s * kaehler_differential_derivation k ι S₁ s g + ((e + 1 : ℕ) : S₁) * g
            - ∑ i ∈ T.erase s, mv_polynomial_var_image k ι S₁ i * kaehler_differential_derivation k ι S₁ i g) := by
  have house_pow_le_pow_house : kaehler_differential_derivation k ι S₁ s (mv_polynomial_var_image k ι S₁ s ^ (e + 1))
      = ((e + 1 : ℕ) : S₁) * mv_polynomial_var_image k ι S₁ s ^ e := by
    rw [Derivation.leibniz_pow, kaehler_differential_derivation_diagonal, Nat.add_sub_cancel]
    simp only [smul_eq_mul, mul_one, nsmul_eq_mul]
  have h2 : kaehler_differential_derivation k ι S₁ s (φ f)
      = mv_polynomial_var_image k ι S₁ s ^ (e + 1) * kaehler_differential_derivation k ι S₁ s g
        + ((e + 1 : ℕ) : S₁) * mv_polynomial_var_image k ι S₁ s ^ e * g := by
    rw [hfg, Derivation.leibniz, house_pow_le_pow_house]
    simp only [smul_eq_mul]
    ring
  have h_sum_eq_4 : ∑ i ∈ T.erase s, φ (mv_polynomial_var_image k ι S i * kaehler_differential_derivation k ι S i f)
      = mv_polynomial_var_image k ι S₁ s ^ (e + 1)
        * ∑ i ∈ T.erase s, mv_polynomial_var_image k ι S₁ i * kaehler_differential_derivation k ι S₁ i g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h_mem_subring : i ∈ T := Finset.mem_of_mem_erase hi
    have his : i ≠ s := Finset.ne_of_mem_erase hi
    rw [map_mul, opaque_X_property_from_group_data i h_mem_subring his,
      derivation_power_factor_in_T k ι S S₁ φ T s opaque_X_property_from_group_data hs hout hnzd i h_mem_subring his f g e hfg]
    ring
  have h1 : mv_polynomial_var_image k ι S₁ s * kaehler_differential_derivation k ι S₁ s (φ f)
      = mv_polynomial_var_image k ι S₁ s * φ (kaehler_differential_derivation k ι S s f)
        + mv_polynomial_var_image k ι S₁ s ^ (e + 1)
          * ∑ i ∈ T.erase s, mv_polynomial_var_image k ι S₁ i * kaehler_differential_derivation k ι S₁ i g := by
    rw [derivation_sum_split_at_s k ι S S₁ φ T s opaque_X_property_from_group_data hs hout h_mul_le_19 f, map_add, map_mul, hs, map_sum, h_sum_eq_4]
  rw [h2] at h1
  have h0 : (φ (kaehler_differential_derivation k ι S s f)
      - mv_polynomial_var_image k ι S₁ s ^ e
        * (mv_polynomial_var_image k ι S₁ s * kaehler_differential_derivation k ι S₁ s g + ((e + 1 : ℕ) : S₁) * g
            - ∑ i ∈ T.erase s, mv_polynomial_var_image k ι S₁ i * kaehler_differential_derivation k ι S₁ i g))
      * mv_polynomial_var_image k ι S₁ s = 0 := by
    linear_combination -h1
  have h3 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  linear_combination h3

private theorem mem_span_mul_smul_mem {R : Type*} [CommRing R] (a : R) (I : Ideal R)
    {g : R} (hg : g ∈ I) : a * g ∈ Ideal.span ({a} : Set R) * I :=
  Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton_iff.mpr rfl)) hg

private theorem sum_smul_deriv_apply {k : Type*} [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] {ι : Type*} (t : Finset ι) (c : ι → S) (D : ι → Derivation k S S) (x : S) :
    (∑ i ∈ t, c i • D i) x = ∑ i ∈ t, c i * D i x := by
  refine Finset.cons_induction_on t ?_ ?_
  · simp
  · intro a u ha ih
    rw [Finset.sum_cons, Finset.sum_cons]
    simp [ih]

theorem differential_ideal_map_one_step [Fintype ι]
    (opaque_X_property_from_group_data : ∀ i ∈ T, i ≠ s → φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i * mv_polynomial_var_image k ι S₁ s)
    (hs : φ (mv_polynomial_var_image k ι S s) = mv_polynomial_var_image k ι S₁ s)
    (hout : ∀ i ∉ T, φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i)
    (h_mul_le_19 : s ∈ T) (hnzd : mv_polynomial_var_image k ι S₁ s ∈ nonZeroDivisors S₁)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ) (hm : 1 ≤ m)
    (left_kernel_of_one_minus_eps : Ideal.map φ J ≤ Ideal.span {mv_polynomial_var_image k ι S₁ s ^ m} * J₁) :
    Ideal.map φ (derivation_closure_ideal k J)
      ≤ Ideal.span {mv_polynomial_var_image k ι S₁ s ^ (m - 1)} * derivation_closure_ideal k J₁ := by
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, m = e + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hmem : ∀ x ∈ J, ∃ g ∈ J₁, φ x = mv_polynomial_var_image k ι S₁ s ^ (e + 1) * g := by
    intro x hx
    obtain ⟨g, hg, hgx⟩ := Ideal.mem_span_singleton_mul.1 (left_kernel_of_one_minus_eps (Ideal.mem_map_of_mem φ hx))
    exact ⟨g, hg, hgx.symm⟩
  have v_le_bound_expr : ∀ x ∈ J, ∀ i : ι,
      φ (kaehler_differential_derivation k ι S i x) ∈ Ideal.span {mv_polynomial_var_image k ι S₁ s ^ e} * derivation_closure_ideal k J₁ := by
    intro x hx i
    obtain ⟨g, hg, hgx⟩ := hmem x hx
    by_cases h_mem_subring : i ∈ T
    · by_cases his : i = s
      · have commutator_in_r : mv_polynomial_var_image k ι S₁ s * kaehler_differential_derivation k ι S₁ s g + ((e + 1 : ℕ) : S₁) * g
            - ∑ j ∈ T.erase s, mv_polynomial_var_image k ι S₁ j * kaehler_differential_derivation k ι S₁ j g
              ∈ derivation_closure_ideal k J₁ := by
          refine sub_mem (add_mem ?_ ?_) ?_
          · exact Ideal.mul_mem_left _ _
              (derivation_maps_into_differential_ideal k J₁ (kaehler_differential_derivation k ι S₁ s) hg)
          · exact Ideal.mul_mem_left _ _ (differential_ideal_contains_original k J₁ hg)
          · refine sum_mem fun j _ => ?_
            exact Ideal.mul_mem_left _ _
              (derivation_maps_into_differential_ideal k J₁ (kaehler_differential_derivation k ι S₁ j) hg)
        rw [his, derivation_power_factor_at_s k ι S S₁ φ T s opaque_X_property_from_group_data hs hout h_mul_le_19 hnzd x g e hgx]
        exact mem_span_mul_smul_mem _ _ commutator_in_r
      · rw [derivation_power_factor_in_T k ι S S₁ φ T s opaque_X_property_from_group_data hs hout hnzd i h_mem_subring his x g e hgx]
        exact mem_span_mul_smul_mem _ _
          (derivation_maps_into_differential_ideal k J₁ (kaehler_differential_derivation k ι S₁ i) hg)
    · rw [derivation_power_factor_outside_T k ι S S₁ φ T s opaque_X_property_from_group_data hs hout h_mul_le_19 i h_mem_subring x g e hgx,
        pow_succ, mul_assoc]
      exact mem_span_mul_smul_mem _ _
        (Ideal.mul_mem_left _ _
          (derivation_maps_into_differential_ideal k J₁ (kaehler_differential_derivation k ι S₁ i) hg))
  rw [Ideal.map_le_iff_le_comap, differential_ideal_le_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨g, hg, hgx⟩ := hmem x hx
    refine Ideal.mem_comap.mpr ?_
    rw [hgx, pow_succ, mul_assoc]
    exact mem_span_mul_smul_mem _ _
      (Ideal.mul_mem_left _ _ (differential_ideal_contains_original k J₁ hg))
  · intro D x hx
    refine Ideal.mem_comap.mpr ?_
    have h1 : D x = (∑ i : ι, D (mv_polynomial_var_image k ι S i) • kaehler_differential_derivation k ι S i) x :=
      congrArg (fun E : Derivation k S S => E x) (derivation_basis_expansion_integral_closure_kahler_differential k ι S D)
    have rep_zero_witness : D x = ∑ i : ι, D (mv_polynomial_var_image k ι S i) * kaehler_differential_derivation k ι S i x := by
      rw [h1]
      exact sum_smul_deriv_apply Finset.univ (fun i => D (mv_polynomial_var_image k ι S i))
        (fun i => kaehler_differential_derivation k ι S i) x
    rw [rep_zero_witness, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (v_le_bound_expr x hx i)

theorem differential_ideal_map_iterated [Fintype ι]
    (opaque_X_property_from_group_data : ∀ i ∈ T, i ≠ s → φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i * mv_polynomial_var_image k ι S₁ s)
    (hs : φ (mv_polynomial_var_image k ι S s) = mv_polynomial_var_image k ι S₁ s)
    (hout : ∀ i ∉ T, φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i)
    (h_mul_le_19 : s ∈ T) (hnzd : mv_polynomial_var_image k ι S₁ s ∈ nonZeroDivisors S₁)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ)
    (left_kernel_of_one_minus_eps : Ideal.map φ J ≤ Ideal.span {mv_polynomial_var_image k ι S₁ s ^ m} * J₁)
    (j : ℕ) (hj : j ≤ m) :
    Ideal.map φ (jacobic_iterate k j J)
      ≤ Ideal.span {mv_polynomial_var_image k ι S₁ s ^ (m - j)} * jacobic_iterate k j J₁ := by
  have key : ∀ r : ℕ, r ≤ m → Ideal.map φ (jacobic_iterate k r J)
      ≤ Ideal.span {mv_polynomial_var_image k ι S₁ s ^ (m - r)} * jacobic_iterate k r J₁ := by
    intro r
    induction r with
    | zero =>
        intro _
        rw [jacobic_iterate_zero k J, jacobic_iterate_zero k J₁, Nat.sub_zero]
        exact left_kernel_of_one_minus_eps
    | succ r ih =>
        intro hr
        have hrm : r ≤ m := Nat.le_of_succ_le hr
        have h1 : 1 ≤ m - r := by omega
        have reduce_polynomial_identity_to_S := differential_ideal_map_one_step k ι S S₁ φ T s opaque_X_property_from_group_data hs hout h_mul_le_19 hnzd
          (jacobic_iterate k r J) (jacobic_iterate k r J₁) (m - r) h1 (ih hrm)
        have hmm : m - r - 1 = m - (r + 1) := by omega
        rw [hmm] at reduce_polynomial_identity_to_S
        rw [jacobic_iterate_succ k r J, jacobic_iterate_succ k r J₁]
        exact reduce_polynomial_identity_to_S
  exact key j hj

end integral_closure_kahler_differential
end ideal_sheaf_smooth_resolution
