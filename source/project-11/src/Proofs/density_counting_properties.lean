import Proofs.number_field_counting_bounds
import Proofs.different_ideal_discriminant
import Proofs.radical_divisibility
import Proofs.number_field_discriminant
import Proofs.galois_discriminant_divisibility
import Proofs.discriminant_prime_bound

section

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.bounded_model_framework
open malle_conjecture_number_field_counting
open _root_.NumberField Module

theorem density_monotone_subset {S T : Set finite_dim_number_field} {x y : ℝ} (hT : bounded_finite_set T x) (hsub : S ⊆ T)
    (hxy : x ≤ y) : bounded_finite_set S y :=
  ⟨hT.1.subset hsub, ((Nat.cast_le.2 (Set.ncard_le_ncard hsub hT.1)).trans hT.2).trans hxy⟩

theorem union_density_bound {S : Set finite_dim_number_field} {T : ℕ → Set finite_dim_number_field} {C ε X Y : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hT : ∀ m : ℕ, 0 < m → bounded_finite_set (T m) (C * (m : ℝ) ^ ε)) (hY : 0 ≤ Y) (hYX : Y ≤ X)
    (hsub : S ⊆ ⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m) : bounded_finite_set S (Y * (C * X ^ ε)) := by
  have hX : 0 ≤ X := hY.trans hYX
  have hfin : (⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m).Finite :=
    (Finset.Icc 1 ⌊Y⌋₊).finite_toSet.biUnion fun m hm => (hT m (Finset.mem_Icc.1 hm).1).1
  have log_height_bound : ∀ m ∈ Finset.Icc 1 ⌊Y⌋₊, ((T m).ncard : ℝ) ≤ C * X ^ ε := fun m hm => by
    have h_dvd_count : (m : ℝ) ≤ X := ((Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans
        (Nat.floor_le hY)).trans hYX
    exact (hT m (Finset.mem_Icc.1 hm).1).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) h_dvd_count hε) hC)
  refine density_monotone_subset ⟨hfin, le_rfl⟩ hsub ?_
  calc ((⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m).ncard : ℝ) ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, ((T m).ncard : ℝ) := by
        exact_mod_cast Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 ⌊Y⌋₊, C * X ^ ε := Finset.sum_le_sum log_height_bound
    _ = (⌊Y⌋₊ : ℝ) * (C * X ^ ε) := by simp
    _ ≤ Y * (C * X ^ ε) := mul_le_mul_of_nonneg_right (Nat.floor_le hY)
        (mul_nonneg hC (by positivity))

theorem core_implies_transformed_property {C : ℕ → ℕ} (core : bounded_discriminant_counting C) : ramification_counting
    (cubed_degree_constant C) := by
  intro g d hd m hm
  have hg : g ≤ (g + 1) ^ 3 := (Nat.le_succ g).trans (Nat.le_self_pow (by norm_num) _)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine density_monotone_subset (core ((g + 1) ^ 3) d (hd.trans hg) m (m ^ (g ^ 2 + 1)) hm
    (Nat.le_self_pow (Nat.succ_ne_zero _) m)) ?_ ?_
  · rintro K ⟨hK, hp⟩
    refine ⟨hK, (valuation_radical_condition.galois_discriminant_divisibility.discriminant_prime_bound.discriminant_natAbs_bound
        valuation_radical_condition.galois_discriminant_divisibility.main_theorem_8 K.1 m hm hp).trans ?_, hp⟩
    exact Nat.pow_le_pow_right hm (Nat.succ_le_succ (Nat.pow_le_pow_left (hK.le.trans hd) 2))
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Nat.cast_pow m, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
    have h0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [sq_nonneg (g : ℝ)]

theorem property_implies_density_counting_properties_2 {C : ℕ → ℕ} (h : ramification_counting C) :
    fixed_discriminant_counting C :=
  fun g d hd D hD => density_monotone_subset (h g d hd D hD)
      (valuation_radical_condition.galois_discriminant_divisibility.bounded_ramification_sets.fixed_disc_subset_bounded_ram d D) le_rfl

theorem property_implies_density_counting_properties_3 {C : ℕ → ℕ} (h : ramification_counting C) : discriminant_bound_counting C := by
  intro g d hd X hX
  have h_log_height_nonneg_3 : 0 < X := by linarith
  refine density_monotone_subset (union_density_bound (T := valuation_radical_condition.galois_discriminant_divisibility.bounded_ramification_sets.number_fields_fixed_discriminant d)
      (Nat.cast_nonneg (C g))
      (by positivity)
    (property_implies_density_counting_properties_2 h g d hd) h_log_height_nonneg_3.le le_rfl
        (valuation_radical_condition.galois_discriminant_divisibility.bounded_ramification_sets.bounded_disc_union_finite d X))
        subset_rfl (le_of_eq ?_)
  rw [Real.rpow_add h_log_height_nonneg_3, Real.rpow_one]
  ring

theorem property_implies_density_counting_properties_4 {C : ℕ → ℕ} (index : valuation_radical_condition.galois_discriminant_divisibility.discr_bound_via_index) (h :
    ramification_counting C) :
    index_restricted_counting C := by
  intro g d a hd ha X hX
  have h_log_height_nonneg_3 : 0 < X := by linarith
  have hY : X ^ (1 / (a : ℝ)) ≤ X := by
    calc X ^ (1 / (a : ℝ)) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by
          rw [div_le_one (by exact_mod_cast ha)]; exact_mod_cast ha)
      _ = X := Real.rpow_one X
  refine density_monotone_subset (union_density_bound (T :=
      valuation_radical_condition.galois_discriminant_divisibility.bounded_ramification_sets.core_implies_transformed_property d)
      (Nat.cast_nonneg (C g))
    (by positivity) (h g d hd) (by positivity) hY subset_rfl) ?_ (le_of_eq ?_)
  · rintro K ⟨hK, effective_field_structure_holds, hidx⟩
    obtain ⟨hm0, h_mul_bound, hprimes⟩ := valuation_radical_condition.galois_discriminant_divisibility.radical_divisibility_bounds.discriminant_radical_bound_radical_divisibility_bounds index
        K hidx
    refine Set.mem_iUnion₂.mpr ⟨_, Finset.mem_Icc.mpr ⟨hm0, Nat.le_floor ?_⟩, hK, hprimes⟩
    refine valuation_radical_condition.galois_discriminant_divisibility.radical_divisibility_bounds.real_power_inequality_radical_divisibility_bounds ha (le_trans ?_ effective_field_structure_holds)
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h_mul_bound
  · rw [Real.rpow_add h_log_height_nonneg_3]
    ring

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.bounded_model_framework
