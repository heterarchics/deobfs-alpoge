import Proofs.principal_divisor_class
import Proofs.laurent_uniformizer_coeff

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

namespace laurent_coefficient_valuation.truncation_endomorphism_coefficients

open laurent_coefficient_valuation.laurent_uniformizer_coefficients

variable {k F : Type} [Field k] [Field F] [Algebra k F] (P : valuation_subring_data_reduced_basis_valuation k F)

noncomputable def coeff_linear_map_truncation_endomorphism_coefficients (φ : F →ₐ[k] LaurentSeries k) (i : ℤ) : F →ₗ[k] k where
  toFun x := (φ x).coeff i
  map_add' x y := by rw [map_add, HahnSeries.coeff_add]
  map_smul' c x := by
    rw [laurent_map_smul_coeff, RingHom.id_apply, smul_eq_mul]

noncomputable def wit_ring_trunc_comp (φ : F →ₐ[k] LaurentSeries k) (z : F) (n : ℕ) : F →ₗ[k] F :=
  LinearMap.id - ∑ j ∈ Finset.range n, (coeff_linear_map_truncation_endomorphism_coefficients φ (-((j : ℤ) + 1))).smulRight (z ^ (-((j : ℤ) + 1)))

private theorem truncation_endomorphism_expanded (φ : F →ₐ[k] LaurentSeries k) (z : F) (n : ℕ)
    (x : F) : wit_ring_trunc_comp φ z n x =
      x - ∑ j ∈ Finset.range n, (φ x).coeff (-((j : ℤ) + 1)) • z ^ (-((j : ℤ) + 1)) := by
  simp [wit_ring_trunc_comp, coeff_linear_map_truncation_endomorphism_coefficients, LinearMap.sum_apply]

private theorem truncation_coeff_formula (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (n : ℕ) (x : F) (i : ℤ) :
    (φ (wit_ring_trunc_comp φ z n x)).coeff i = (φ x).coeff i -
      ∑ j ∈ Finset.range n, if i = -((j : ℤ) + 1) then (φ x).coeff (-((j : ℤ) + 1)) else 0 := by
  rw [truncation_endomorphism_expanded, map_sub, HahnSeries.coeff_sub, map_sum, HahnSeries.coeff_sum]
  simp only [laurent_map_smul_coeff, laurent_uniformizer_pow_coeff_int φ hz, mul_ite, mul_one, mul_zero]

private theorem truncation_preserves_nonneg_coeff (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (n : ℕ) (x : F) {i : ℤ} (hi : 0 ≤ i) :
    (φ (wit_ring_trunc_comp φ z n x)).coeff i = (φ x).coeff i := by
  rw [truncation_coeff_formula φ hz, Finset.sum_eq_zero (fun j _ => ite_eq_right_iff.2 (fun _ => by omega)), sub_zero]

theorem truncation_maps_to_valuation_ring (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (n : ℕ) {x : F} (hx : ∀ i < -(n : ℤ), (φ x).coeff i = 0) : wit_ring_trunc_comp φ z n x ∈ P.R := by
  rw [hR]
  intro i hi
  rw [truncation_coeff_formula φ hz]
  by_cases opaque_X_property_from_group_data : i < -(n : ℤ)
  · rw [hx i opaque_X_property_from_group_data, Finset.sum_eq_zero (fun j hj => ite_eq_right_iff.2 (fun _ => by simp at hj; omega)), sub_zero]
  · have hmem : (-i - 1).toNat ∈ Finset.range n := Finset.mem_range.2 (by omega)
    rw [Finset.sum_eq_single_of_mem _ hmem (fun b _ hb => ite_eq_right_iff.2 (fun _ => by omega)), ite_eq_left_iff.2 (fun h => absurd (by omega) h)]
    have : -(((-i - 1).toNat : ℤ) + 1) = i := by omega
    rw [this, sub_self]

theorem truncation_idempotent_on_val_ring (φ : F →ₐ[k] LaurentSeries k) (z : F)
    (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (n : ℕ) {x : F} (hx : x ∈ P.R) : wit_ring_trunc_comp φ z n x = x := by
  rw [truncation_endomorphism_expanded, Finset.sum_eq_zero (fun j _ => by rw [(hR x).1 hx _ (by omega), zero_smul]),
    sub_zero]

private theorem truncation_mul_coeff_formula (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (n : ℕ) (a y : F) (i : ℤ) :
    (φ (a * wit_ring_trunc_comp φ z n y)).coeff i = (φ (a * y)).coeff i -
      ∑ j ∈ Finset.range n, (φ y).coeff (-((j : ℤ) + 1)) * (φ a).coeff (i + ((j : ℤ) + 1)) := by
  rw [truncation_endomorphism_expanded, mul_sub, Finset.mul_sum, map_sub, HahnSeries.coeff_sub, map_sum,
    HahnSeries.coeff_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, laurent_map_smul_coeff, laurent_uniformizer_mul_pow_coeff φ hz, sub_neg_eq_add]

private theorem double_sum_reindex_as_weighted_sum (H : ℕ → k) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n - i), H (i + j + 1) =
      ∑ t ∈ Finset.range n, ((t : k) + 1) * H (t + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∀ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i), H (i + j + 1) =
        ∑ j ∈ Finset.range (n - i), H (i + j + 1) + H (n + 1) := by
      intro i hi
      have hi' : i ≤ n := by simp at hi; omega
      rw [show n + 1 - i = (n - i) + 1 by omega, Finset.sum_range_succ,
        show i + (n - i) + 1 = n + 1 by omega]
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range (n - i), H (i + j + 1)), Nat.sub_self,
      Finset.sum_range_zero, add_zero, ih, Finset.sum_const, Finset.card_range,
      Finset.sum_range_succ, nsmul_eq_mul]
    push_cast
    ring

private theorem double_sum_reindex_with_vanishing_tail (H : ℕ → k) (n : ℕ) (hH : ∀ t, n < t → H t = 0) :
    ∑ i ∈ Finset.range (2 * n), ∑ j ∈ Finset.range n, H (i + j + 1) =
      ∑ t ∈ Finset.range n, ((t : k) + 1) * H (t + 1) := by
  rw [two_mul, Finset.sum_range_add, ← double_sum_reindex_as_weighted_sum H n]
  rw [Finset.sum_eq_zero (s := Finset.range n) (f := fun x => ∑ j ∈ Finset.range n, H (n + x + j + 1))
    (fun x _ => Finset.sum_eq_zero fun j _ => hH _ (by omega)), add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  conv_lhs => rw [show n = (n - i) + i by omega]
  rw [Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range i, H (i + (n - i + x) + 1) = 0 :=
    Finset.sum_eq_zero fun j _ => hH _ (by omega)
  rw [h0, add_zero]

theorem laurent_coefficient_commutator_identity (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (n : ℕ) {f g : F} (hf : z ^ n * f ∈ P.R) (hg : z ^ n * g ∈ P.R) :
    ∑ i ∈ Finset.range (2 * n), (φ ((wit_ring_trunc_comp φ z n ∘ₗ LinearMap.mulLeft k f ∘ₗ
      wit_ring_trunc_comp φ z n ∘ₗ LinearMap.mulLeft k g - wit_ring_trunc_comp φ z n ∘ₗ LinearMap.mulLeft k g ∘ₗ
      wit_ring_trunc_comp φ z n ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
    ∑ t ∈ Finset.range n, ((t : k) + 1) * ((φ f).coeff (-((t : ℤ) + 1)) * (φ g).coeff ((t : ℤ) + 1) -
      (φ g).coeff (-((t : ℤ) + 1)) * (φ f).coeff ((t : ℤ) + 1)) := by
  have h_homogeneous_in_set : ∀ {h : F}, z ^ n * h ∈ P.R → ∀ m : ℤ, m < -(n : ℤ) → (φ h).coeff m = 0 := by
    intro h hh m hm
    have := (hR _).1 hh (m + n) (by omega)
    rwa [laurent_uniformizer_pow_mul_coeff_nat φ hz, add_sub_cancel_right] at this
  set H : ℕ → k := fun t => (φ f).coeff (-(t : ℤ)) * (φ g).coeff (t : ℤ) -
    (φ g).coeff (-(t : ℤ)) * (φ f).coeff (t : ℤ) with h_height_def
  have hH : ∀ t, n < t → H t = 0 := by
    intro t ht
    simp only [h_height_def, h_homogeneous_in_set hf (-(t : ℤ)) (by omega), h_homogeneous_in_set hg (-(t : ℤ)) (by omega), zero_mul, sub_zero]
  have log_height_bound : ∀ i : ℕ, (φ ((wit_ring_trunc_comp φ z n ∘ₗ LinearMap.mulLeft k f ∘ₗ
      wit_ring_trunc_comp φ z n ∘ₗ LinearMap.mulLeft k g - wit_ring_trunc_comp φ z n ∘ₗ LinearMap.mulLeft k g ∘ₗ
      wit_ring_trunc_comp φ z n ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
      ∑ j ∈ Finset.range n, H (i + j + 1) := by
    intro i
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, map_sub,
      HahnSeries.coeff_sub]
    rw [truncation_preserves_nonneg_coeff φ hz _ _ (by omega), truncation_preserves_nonneg_coeff φ hz _ _ (by omega),
      truncation_mul_coeff_formula φ hz, truncation_mul_coeff_formula φ hz,
      show f * (g * z ^ i) = g * (f * z ^ i) by ring, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h_height_def, ← zpow_natCast, laurent_uniformizer_mul_pow_coeff φ hz]
    push_cast
    rw [show -((j : ℤ) + 1) - i = -((i : ℤ) + j + 1) by ring,
      show (i : ℤ) + ((j : ℤ) + 1) = (i : ℤ) + j + 1 by ring]
  rw [Finset.sum_congr rfl fun i _ => log_height_bound i, double_sum_reindex_with_vanishing_tail H n hH]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [h_height_def]
  push_cast
  ring

end laurent_coefficient_valuation.truncation_endomorphism_coefficients

end bounded_height_framework.reduced_basis_valuation
