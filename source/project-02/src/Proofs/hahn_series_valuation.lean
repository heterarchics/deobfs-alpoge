import Proofs.hahn_series_algebra_map
import Proofs.laurent_pole_approximation

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace main_theorem_18

lemma hahn_smul_eq_single_mul (c : ℂ) (x : ℂ⸨X⸩) : c • x = HahnSeries.single 0 c * x := by
  ext n; rw [HahnSeries.coeff_smul, HahnSeries.coeff_single_zero_mul, smul_eq_mul]

lemma hahn_algebra_map_eq_single (c : ℂ) : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply]

lemma smul_mul' (c : ℂ) (x y : ℂ⸨X⸩) : (c • x) * y = c • (x * y) := by
  rw [hahn_smul_eq_single_mul, hahn_smul_eq_single_mul, mul_assoc]

def mf_from_group_finset (n : ℤ) (y : ℂ⸨X⸩) : Prop := ∀ m < n, y.coeff m = 0

lemma hahn_vanishing_iff_order {n : ℤ} {y : ℂ⸨X⸩} : mf_from_group_finset n y ↔ (n : WithTop ℤ) ≤ y.orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  exact ⟨fun h j hj => h j (WithTop.coe_lt_coe.1 hj), fun h m hm => h m (WithTop.coe_lt_coe.2 hm)⟩

lemma hahn_vanishing_mul {a b : ℤ} {x y : ℂ⸨X⸩} (hx : mf_from_group_finset a x) (hy : mf_from_group_finset b y) : mf_from_group_finset (a + b) (x * y) := by
  rw [hahn_vanishing_iff_order] at *
  calc ((a + b : ℤ) : WithTop ℤ) = (a : WithTop ℤ) + b := WithTop.coe_add a b
    _ ≤ x.orderTop + y.orderTop := add_le_add hx hy
    _ ≤ (x * y).orderTop := HahnSeries.orderTop_add_le_mul

lemma valuation_sub_hahn_series_derivations {n : ℤ} {x y : ℂ⸨X⸩} (hx : mf_from_group_finset n x) (hy : mf_from_group_finset n y) : mf_from_group_finset n (x - y) := fun m hm => by
  rw [HahnSeries.coeff_sub, hx m hm, hy m hm, sub_zero]

lemma valuation_single_hahn_series_derivations (k : ℤ) (c : ℂ) : mf_from_group_finset k (HahnSeries.single k c) := fun _ hm =>
  HahnSeries.coeff_single_of_ne hm.ne

lemma antiderivative_coeff (y : ℂ⸨X⸩) (n : ℤ) : (shift_deriv y).coeff n = ((n : ℂ) + 1) * y.coeff (n + 1) := by
  simp only [shift_deriv, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]
  push_cast; ring

lemma valuation_antiderivative_decrease {n : ℤ} {y : ℂ⸨X⸩} (h : mf_from_group_finset n y) : mf_from_group_finset (n - 1) (shift_deriv y) := fun m hm => by
  rw [antiderivative_coeff, h (m + 1) (by omega), mul_zero]

lemma valuation_antiderivative_nonneg {y : ℂ⸨X⸩} (h : mf_from_group_finset 0 y) : mf_from_group_finset 0 (shift_deriv y) := fun m hm => by
  rw [antiderivative_coeff]
  rcases eq_or_lt_of_le (show m + 1 ≤ 0 by omega) with h1 | h1
  · rw [show (m : ℂ) + 1 = ((m + 1 : ℤ) : ℂ) by push_cast; ring, h1]; simp
  · rw [h (m + 1) h1, mul_zero]

lemma antiderivative_single (k : ℤ) (c : ℂ) :
    shift_deriv (HahnSeries.single k c) = HahnSeries.single (k - 1) ((k : ℂ) * c) := by
  ext n
  rw [antiderivative_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases h : n = k - 1
  · subst h; simp
  · rw [if_neg (by omega), if_neg h, mul_zero]

def coefficient_true_branch (y : ℂ⸨X⸩) : ℂ⸨X⸩ := HahnSeries.single 1 1 * shift_deriv y

lemma derivative_coeff_hahn_series_derivations (y : ℂ⸨X⸩) (n : ℤ) : (coefficient_true_branch y).coeff n = (n : ℂ) * y.coeff n := by
  rw [coefficient_true_branch, HahnSeries.coeff_single_mul, antiderivative_coeff, one_mul, sub_add_cancel]; push_cast; ring

lemma derivative_support_subset (y : ℂ⸨X⸩) : (coefficient_true_branch y).support ⊆ y.support := fun n hn => by
  rw [HahnSeries.mem_support] at *; rw [derivative_coeff_hahn_series_derivations] at hn; exact right_ne_zero_of_mul hn

lemma derivative_mul_hahn_series_derivations (x y : ℂ⸨X⸩) : coefficient_true_branch (x * y) = coefficient_true_branch x * y + x * coefficient_true_branch y := by
  ext m
  rw [HahnSeries.coeff_add, derivative_coeff_hahn_series_derivations, HahnSeries.coeff_mul (x := x) (y := y),
    HahnSeries.coeff_mul_left' x.isPWO_support (derivative_support_subset x),
    HahnSeries.coeff_mul_right' y.isPWO_support (derivative_support_subset y), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun nat_log_eval hij => ?_
  rw [Finset.mem_addAntidiagonal] at hij
  rw [derivative_coeff_hahn_series_derivations, derivative_coeff_hahn_series_derivations, ← hij.2.2]; push_cast; ring

lemma antiderivative_eq_single_neg_one_mul_derivative (y : ℂ⸨X⸩) : shift_deriv y = HahnSeries.single (-1) 1 * coefficient_true_branch y := by
  rw [coefficient_true_branch, ← mul_assoc, HahnSeries.single_mul_single]; simp

lemma antiderivative_mul (x y : ℂ⸨X⸩) : shift_deriv (x * y) = shift_deriv x * y + x * shift_deriv y := by
  rw [antiderivative_eq_single_neg_one_mul_derivative (x * y), antiderivative_eq_single_neg_one_mul_derivative x, antiderivative_eq_single_neg_one_mul_derivative y, derivative_mul_hahn_series_derivations]; ring

lemma single_eq_smul_single_one_hahn_series_derivations (k : ℤ) (c : ℂ) :
    HahnSeries.single k c = c • HahnSeries.single k (1 : ℂ) := by
  ext m
  rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

lemma single_one_mul_single_neg_one_eq_one : HahnSeries.single (1 : ℤ) (1 : ℂ) * HahnSeries.single (-1) 1 = 1 := by
  rw [HahnSeries.single_mul_single]; simp

lemma single_neg_one_mul_single_one_eq_one : HahnSeries.single (-1 : ℤ) (1 : ℂ) * HahnSeries.single 1 1 = 1 := by
  rw [HahnSeries.single_mul_single]; simp

lemma antiderivative_single_one_eq_one : shift_deriv (HahnSeries.single (1 : ℤ) (1 : ℂ)) = 1 := by
  rw [antiderivative_single]; simp

lemma derivation_vanishes_at_one : shift_deriv (1 : ℂ⸨X⸩) = 0 := by
  rw [← HahnSeries.single_zero_one, antiderivative_single]; simp

lemma mv_poly_decompose_const_and_var0 (z : ℂ⸨X⸩) (N : ℤ) : ∃ (s : Finset ℤ) (t : ℂ⸨X⸩),
    z = ∑ k ∈ s, HahnSeries.single k (z.coeff k) + t ∧ mf_from_group_finset N t := by
  refine ⟨Finset.Ico z.order N, z - ∑ k ∈ Finset.Ico z.order N, HahnSeries.single k (z.coeff k),
    by abel, fun m hm => ?_⟩
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  by_cases h : m ∈ Finset.Ico z.order N
  · rw [Finset.sum_eq_single_of_mem m h
      (fun k _ hk => HahnSeries.coeff_single_of_ne (Ne.symm hk)), HahnSeries.coeff_single_same,
      sub_self]
  · rw [Finset.sum_eq_zero (fun k hk => HahnSeries.coeff_single_of_ne
      (fun e => h (by rw [e]; exact hk)))]
    rw [Finset.mem_Ico] at h
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), sub_zero]

section change
variable {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}

lemma phi_commutes_with_scalar_mult (c : ℂ) (y : ℂ⸨X⸩) : Φ (c • y) = c • Φ y := by
  have e := Φ.commutes c
  rw [hahn_algebra_map_eq_single] at e
  rw [hahn_smul_eq_single_mul, hahn_smul_eq_single_mul, map_mul Φ, e]

def derivation_def (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) : ℂ⸨X⸩ →ₗ[ℂ] ℂ⸨X⸩ where
  toFun y := shift_deriv (Φ y) - Φ (shift_deriv y) * shift_deriv (Φ (HahnSeries.single 1 1))
  map_add' x y := by simp only [map_add, add_mul]; abel
  map_smul' c y := by simp only [phi_commutes_with_scalar_mult, map_smul, smul_mul', smul_sub, RingHom.id_apply]

lemma derivation_def_unfold (y : ℂ⸨X⸩) :
    derivation_def Φ y = shift_deriv (Φ y) - Φ (shift_deriv y) * shift_deriv (Φ (HahnSeries.single 1 1)) := rfl

lemma derivation_levi_property (y z : ℂ⸨X⸩) : derivation_def Φ (y * z) = derivation_def Φ y * Φ z + Φ y * derivation_def Φ z := by
  simp only [derivation_def_unfold, map_mul, antiderivative_mul, map_add]; ring

lemma derivation_sends_one_to_zero : derivation_def Φ 1 = 0 := by
  rw [derivation_def_unfold, map_one Φ, derivation_vanishes_at_one, map_zero Φ, zero_mul, sub_zero]

lemma derivation_sends_X_to_zero : derivation_def Φ (HahnSeries.single 1 1) = 0 := by
  rw [derivation_def_unfold, antiderivative_single_one_eq_one, map_one Φ, one_mul, sub_self]

lemma phi_X_has_positive_order (h : graded_automorphism μ Φ) : mf_from_group_finset 1 (Φ (HahnSeries.single 1 1)) :=
  (h 1 _ (valuation_single_hahn_series_derivations 1 1)).1

lemma derivation_of_phi_X_has_nonneg_order (h : graded_automorphism μ Φ) : mf_from_group_finset 0 (shift_deriv (Φ (HahnSeries.single 1 1))) := by
  have := valuation_antiderivative_decrease (phi_X_has_positive_order h); rwa [sub_self] at this

lemma phi_X_nonzero (h : graded_automorphism μ Φ) : Φ (HahnSeries.single 1 1) ≠ 0 := by
  intro h0
  have h1 := (h 1 (HahnSeries.single 1 1) (valuation_single_hahn_series_derivations 1 1)).2
  rw [h0, HahnSeries.coeff_single_same, mul_one, HahnSeries.coeff_zero] at h1
  exact (μ ^ (1 : ℤ)).ne_zero h1.symm

lemma derivation_sends_X_inv_to_zero (h : graded_automorphism μ Φ) : derivation_def Φ (HahnSeries.single (-1) 1) = 0 := by
  have e := derivation_sends_one_to_zero (Φ := Φ)
  rw [← single_neg_one_mul_single_one_eq_one, derivation_levi_property, derivation_sends_X_to_zero, mul_zero, add_zero] at e
  exact (mul_eq_zero.1 e).resolve_right (phi_X_nonzero h)

lemma derivation_power_vanishes {y : ℂ⸨X⸩} (hy : derivation_def Φ y = 0) (n : ℕ) : derivation_def Φ (y ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact derivation_sends_one_to_zero
  | succ n ih => rw [pow_succ, derivation_levi_property, ih, hy]; simp

lemma derivation_vanishes_on_single_terms (h : graded_automorphism μ Φ) (k : ℤ) (c : ℂ) : derivation_def Φ (HahnSeries.single k c) = 0 := by
  rw [single_eq_smul_single_one_hahn_series_derivations, map_smul]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have e : HahnSeries.single (n : ℤ) (1 : ℂ) = HahnSeries.single 1 1 ^ n := by
      rw [HahnSeries.single_pow]; simp
    rw [e, derivation_power_vanishes derivation_sends_X_to_zero, smul_zero]
  · have e : HahnSeries.single (-(n : ℤ)) (1 : ℂ) = HahnSeries.single (-1) 1 ^ n := by
      rw [HahnSeries.single_pow]; simp
    rw [e, derivation_power_vanishes (derivation_sends_X_inv_to_zero h), smul_zero]

lemma derivation_drops_order_by_one (h : graded_automorphism μ Φ) {N : ℤ} {t : ℂ⸨X⸩} (ht : mf_from_group_finset N t) : mf_from_group_finset (N - 1) (derivation_def Φ t) := by
  rw [derivation_def_unfold]
  have h1 : mf_from_group_finset (N - 1) (shift_deriv (Φ t)) := valuation_antiderivative_decrease (h N t ht).1
  have h2 : mf_from_group_finset (N - 1) (Φ (shift_deriv t)) := (h (N - 1) _ (valuation_antiderivative_decrease ht)).1
  have h3 := hahn_vanishing_mul h2 (derivation_of_phi_X_has_nonneg_order h)
  rw [add_zero] at h3
  exact valuation_sub_hahn_series_derivations h1 h3

lemma chain_property (h : graded_automorphism μ Φ) (y : ℂ⸨X⸩) :
    shift_deriv (Φ y) = Φ (shift_deriv y) * shift_deriv (Φ (HahnSeries.single 1 1)) := by
  have e : derivation_def Φ y = 0 := by
    refine HahnSeries.ext (funext fun m => ?_)
    obtain ⟨s, t, hz, ht⟩ := mv_poly_decompose_const_and_var0 y (m + 2)
    rw [hz, map_add, map_sum]
    simp only [derivation_vanishes_on_single_terms h, Finset.sum_const_zero, zero_add]
    exact derivation_drops_order_by_one h ht m (by omega)
  rw [derivation_def_unfold, sub_eq_zero] at e; exact e

lemma coeff_neg_one_of_inverse_pair (σ τ : ℂ⸨X⸩) (h1 : mf_from_group_finset 1 σ) (h2 : mf_from_group_finset (-1) τ) (h3 : τ * σ = 1) :
    (τ * shift_deriv σ).coeff (-1) = 1 := by
  have hσ : σ = HahnSeries.single 1 1 * (HahnSeries.single (-1) 1 * σ) := by
    rw [← mul_assoc, single_one_mul_single_neg_one_eq_one, one_mul]
  have huv : (HahnSeries.single 1 1 * τ) * (HahnSeries.single (-1) 1 * σ) = 1 := by
    calc (HahnSeries.single 1 1 * τ) * (HahnSeries.single (-1) 1 * σ)
        = (HahnSeries.single 1 1 * HahnSeries.single (-1) 1) * (τ * σ) := by ring
      _ = 1 := by rw [single_one_mul_single_neg_one_eq_one, h3, one_mul]
  have hd : shift_deriv σ = HahnSeries.single (-1) 1 * σ +
      HahnSeries.single 1 1 * shift_deriv (HahnSeries.single (-1) 1 * σ) := by
    conv_lhs => rw [hσ]
    rw [antiderivative_mul, antiderivative_single_one_eq_one, one_mul]
  have hu : mf_from_group_finset 0 (HahnSeries.single 1 1 * τ) := by
    have := hahn_vanishing_mul (valuation_single_hahn_series_derivations 1 1) h2; rwa [add_neg_cancel] at this
  have frame_derivative_formula : mf_from_group_finset 0 (HahnSeries.single (-1) 1 * σ) := by
    have := hahn_vanishing_mul (valuation_single_hahn_series_derivations (-1) 1) h1; rwa [neg_add_cancel] at this
  have hw := hahn_vanishing_mul hu (valuation_antiderivative_nonneg frame_derivative_formula)
  rw [add_zero] at hw
  have key : τ * shift_deriv σ = HahnSeries.single (-1) 1 +
      (HahnSeries.single 1 1 * τ) * shift_deriv (HahnSeries.single (-1) 1 * σ) := by
    calc τ * shift_deriv σ = (HahnSeries.single (-1) 1 * HahnSeries.single 1 1) *
          (τ * (HahnSeries.single (-1) 1 * σ)) + (HahnSeries.single (-1) 1 *
          HahnSeries.single 1 1) * (τ * HahnSeries.single 1 1 *
          shift_deriv (HahnSeries.single (-1) 1 * σ)) := by rw [single_neg_one_mul_single_one_eq_one, hd]; ring
      _ = HahnSeries.single (-1) 1 * ((HahnSeries.single 1 1 * τ) *
          (HahnSeries.single (-1) 1 * σ)) + (HahnSeries.single (-1) 1 *
          HahnSeries.single 1 1) * ((HahnSeries.single 1 1 * τ) *
          shift_deriv (HahnSeries.single (-1) 1 * σ)) := by ring
      _ = _ := by rw [huv, single_neg_one_mul_single_one_eq_one]; ring
  rw [key, HahnSeries.coeff_add, HahnSeries.coeff_single_same, hw (-1) (by norm_num), add_zero]

lemma coeff_neg_one_ring_hom_single (h : graded_automorphism μ Φ) :
    (Φ (HahnSeries.single (-1) 1) * shift_deriv (Φ (HahnSeries.single 1 1))).coeff (-1) = 1 :=
  coeff_neg_one_of_inverse_pair _ _ (phi_X_has_positive_order h) (h (-1) _ (valuation_single_hahn_series_derivations (-1) 1)).1
    (by rw [← map_mul Φ, single_neg_one_mul_single_one_eq_one, map_one Φ])

lemma coeff_neg_one_ring_hom_single_other (h : graded_automorphism μ Φ) {k : ℤ} (hk : k ≠ -1) :
    (Φ (HahnSeries.single k 1) * shift_deriv (Φ (HahnSeries.single 1 1))).coeff (-1) = 0 := by
  have hk' : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
  have e : HahnSeries.single k (1 : ℂ) =
      shift_deriv (HahnSeries.single (k + 1) (((k : ℂ) + 1)⁻¹)) := by
    rw [antiderivative_single, add_sub_cancel_right]; push_cast; rw [mul_inv_cancel₀ hk']
  rw [e, ← chain_property h, antiderivative_coeff]; norm_num

lemma extend_residue_map_inverse (h : graded_automorphism μ Φ) (z : ℂ⸨X⸩) :
    (Φ z * shift_deriv (Φ (HahnSeries.single 1 1))).coeff (-1) = z.coeff (-1) := by
  obtain ⟨s, t, hz, ht⟩ := mv_poly_decompose_const_and_var0 z 0
  have hst : ∀ k ∈ s, (Φ (HahnSeries.single k (z.coeff k)) *
      shift_deriv (Φ (HahnSeries.single 1 1))).coeff (-1) =
      (HahnSeries.single k (z.coeff k)).coeff (-1) := by
    intro k _
    rw [single_eq_smul_single_one_hahn_series_derivations k (z.coeff k), phi_commutes_with_scalar_mult, smul_mul', HahnSeries.coeff_smul,
      HahnSeries.coeff_smul]
    by_cases hk : k = -1
    · subst hk; rw [coeff_neg_one_ring_hom_single h, HahnSeries.coeff_single_same]
    · rw [coeff_neg_one_ring_hom_single_other h hk, HahnSeries.coeff_single_of_ne (Ne.symm hk)]
  have htv := hahn_vanishing_mul (h 0 t ht).1 (derivation_of_phi_X_has_nonneg_order h)
  rw [add_zero] at htv
  rw [hz, map_add, map_sum, add_mul, Finset.sum_mul, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    HahnSeries.coeff_add, HahnSeries.coeff_sum, Finset.sum_congr rfl hst, htv (-1) (by norm_num),
    ht (-1) (by norm_num)]

lemma mul_inverse_maps_ring {g : ℕ} {C C' : step_function_structure_matrix_step_filtration_foundations ℂ g} (hI : C.matroid_isomorphism C' μ Φ) {ω : ℂ⸨X⸩}
    (hω : ω ∈ triple_from_pair C.ring) : Φ ω * shift_deriv (Φ (HahnSeries.single 1 1)) ∈ triple_from_pair C'.ring := by
  refine ⟨?_, fun y hy => ?_⟩
  · have := hahn_vanishing_mul (hI.1 0 ω hω.1).1 (derivation_of_phi_X_has_nonneg_order hI.1)
    rw [add_zero] at this; exact this
  · rw [← hI.2] at hy
    obtain ⟨residual_vector, hy0, rfl⟩ := Subalgebra.mem_map.1 hy
    have e : ((Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩) residual_vector) = Φ residual_vector := rfl
    rw [e, ← mul_assoc, ← map_mul Φ, extend_residue_map_inverse hI.1]
    exact hω.2 residual_vector hy0

end change

section def_X
variable {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations ℂ g}

lemma curve_exponents_finite (C : step_function_structure_matrix_step_filtration_foundations ℂ g) : (Set.ofPred (· ∈ C.cardinality_delta_norm_bounds)).Finite := C.cardinality_delta_norm_bounds.finite_toSet

lemma index_card_equality (hV : C.good_hypotheses) : (curve_exponents_finite C).toFinset.card = g := by
  have e : (curve_exponents_finite C).toFinset = C.cardinality_delta_norm_bounds := by ext; simp [Set.ofPred]
  rw [e, hV.card]

lemma curve_exponent_index_lt_card (hV : C.good_hypotheses) (a : Fin g) : a.1 < (curve_exponents_finite C).toFinset.card := by
  rw [index_card_equality hV]; exact a.2

lemma pos_values_in_set (hV : C.good_hypotheses) (a : Fin g) : to_nat_primrec C a ∈ C.cardinality_delta_norm_bounds :=
  Nat.nth_mem_of_lt_card (curve_exponents_finite C) (curve_exponent_index_lt_card hV a)

lemma curve_exponent_enumeration_strict_mono (hV : C.good_hypotheses) : StrictMono (to_nat_primrec C) := fun _ b hab =>
  Nat.nth_lt_nth_of_lt_card (curve_exponents_finite C) hab (curve_exponent_index_lt_card hV b)

lemma curve_exponent_enumeration_injective (hV : C.good_hypotheses) {a b : Fin g} (h : to_nat_primrec C a = to_nat_primrec C b) : a = b :=
  (curve_exponent_enumeration_strict_mono hV).injective h

lemma curve_exponent_enumeration_range_eq_set (hV : C.good_hypotheses) : Set.range (to_nat_primrec C) = C.cardinality_delta_norm_bounds := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, rfl⟩; exact pos_values_in_set hV a
  · intro i hi
    have : i ∈ Nat.nth (· ∈ C.cardinality_delta_norm_bounds) '' Set.Iio (curve_exponents_finite C).toFinset.card := by
      rw [Nat.image_nth_Iio_card]; exact hi
    obtain ⟨n, hn, rfl⟩ := this
    exact ⟨⟨n, by rw [← index_card_equality hV]; exact hn⟩, rfl⟩

lemma curve_exponent_positive (hV : C.good_hypotheses) (a : Fin g) : 1 ≤ to_nat_primrec C a := (hV.range _ (pos_values_in_set hV a)).1

lemma curve_exponent_sum_eq (hV : C.good_hypotheses) : ∑ a, to_nat_primrec C a = ∑ i ∈ C.cardinality_delta_norm_bounds, i := by
  have h_zero_locus_prop : Finset.univ.image (to_nat_primrec C) = C.cardinality_delta_norm_bounds := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, curve_exponent_enumeration_range_eq_set hV]
  rw [← h_zero_locus_prop, Finset.sum_image (fun a _ b _ h => curve_exponent_enumeration_injective hV h)]

lemma curve_f_coeff_formula (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (a : Fin g) (n : ℕ) : (inv_sq C a).coeff (n : ℤ) =
    (if n + 1 = to_nat_primrec C a then 1 else 0) - (C.f (n + 1)).coeff (-(to_nat_primrec C a : ℤ)) := by
  rw [inv_sq, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]

lemma curve_auxiliary_series_valuation_zero (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (a : Fin g) : mf_from_group_finset 0 (inv_sq C a) := fun m hm => by
  rw [inv_sq, PowerSeries.coeff_coe, if_pos hm]

lemma coeff_at_shifted_index (hV : C.good_hypotheses) (a b : Fin g) :
    (inv_sq C a).coeff ((to_nat_primrec C b : ℤ) - 1) = if a = b then 1 else 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, to_nat_primrec C b = n + 1 := ⟨to_nat_primrec C b - 1, by have := curve_exponent_positive hV b; omega⟩
  have hz := hV.zero _ (pos_values_in_set hV b)
  rw [hn, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, curve_f_coeff_formula, ← hn, hz,
    HahnSeries.coeff_zero, sub_zero]
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg (fun h => hab (curve_exponent_enumeration_injective hV h.symm)), if_neg hab]

lemma reindex_f_eq (hV : C.good_hypotheses) {ω : ℂ⸨X⸩} (hω : mf_from_group_finset 0 ω) {j : ℕ} (hj : j ∉ C.cardinality_delta_norm_bounds) :
    (C.f j * ω).coeff (-1) = ω.coeff ((j : ℤ) - 1) +
      ∑ a, ω.coeff ((to_nat_primrec C a : ℤ) - 1) * (C.f j).coeff (-(to_nat_primrec C a : ℤ)) := by
  have ht : mf_from_group_finset 1 (C.f j - (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(to_nat_primrec C a : ℤ)) ((C.f j).coeff (-(to_nat_primrec C a : ℤ))))) := by
    intro m hm
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = -(i : ℤ) := ⟨(-m).toNat, by omega⟩
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_sum]
    by_cases hi : i ∈ C.cardinality_delta_norm_bounds
    · obtain ⟨b, rfl⟩ : ∃ b, to_nat_primrec C b = i := by
        rw [← Set.mem_range, curve_exponent_enumeration_range_eq_set hV]; exact hi
      have h1 : (HahnSeries.single (-(j : ℤ)) (1 : ℂ)).coeff (-(to_nat_primrec C b : ℤ)) = 0 :=
        HahnSeries.coeff_single_of_ne (by
          intro e; apply hj; have : to_nat_primrec C b = j := by omega
          rw [← this]; exact hi)
      rw [h1, Finset.sum_eq_single b (fun a _ hab => HahnSeries.coeff_single_of_ne (by
          intro e; apply hab; apply curve_exponent_enumeration_injective hV; omega)) (by simp),
        HahnSeries.coeff_single_same]
      ring
    · rw [hV.valuation_subring_span_decomposition j hj i hi, Finset.sum_eq_zero (fun a _ => HahnSeries.coeff_single_of_ne (by
          intro e; apply hi; have : i = to_nat_primrec C a := by omega
          rw [this]; exact pos_values_in_set hV a))]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, HahnSeries.coeff_single_same]; ring
      · rw [if_neg hij, HahnSeries.coeff_single_of_ne (by omega)]; ring
  have hsplit : C.f j * ω = (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(to_nat_primrec C a : ℤ)) ((C.f j).coeff (-(to_nat_primrec C a : ℤ)))) * ω +
      (C.f j - (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(to_nat_primrec C a : ℤ)) ((C.f j).coeff (-(to_nat_primrec C a : ℤ))))) * ω := by ring
  have h_const_apply := hahn_vanishing_mul ht hω
  rw [hsplit, HahnSeries.coeff_add, h_const_apply (-1) (by norm_num), add_zero, add_mul, Finset.sum_mul,
    HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_single_mul, one_mul,
    show (-1 : ℤ) - -(j : ℤ) = (j : ℤ) - 1 by ring]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [HahnSeries.coeff_single_mul, mul_comm,
    show (-1 : ℤ) - -(to_nat_primrec C a : ℤ) = (to_nat_primrec C a : ℤ) - 1 by ring]

lemma span_f_closed_under_mul (hV : C.good_hypotheses) {x y : ℂ⸨X⸩} (hx : x ∈ Submodule.span ℂ (Set.range C.f))
    (hy : y ∈ Submodule.span ℂ (Set.range C.f)) : x * y ∈ Submodule.span ℂ (Set.range C.f) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hV.mul i j
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_comm, smul_mul', mul_comm]; exact Submodule.smul_mem _ c hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx => rw [smul_mul']; exact Submodule.smul_mem _ c hx

lemma ring_subset_span_f (hV : C.good_hypotheses) {y : ℂ⸨X⸩} (hy : y ∈ C.ring) :
    y ∈ Submodule.span ℂ (Set.range C.f) := by
  have hy' : y ∈ Algebra.adjoin ℂ (Set.range C.f) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    have e : HahnSeries.single 0 r = r • C.f 0 := by rw [hV.one, hahn_smul_eq_single_mul, mul_one]
    rw [hahn_algebra_map_eq_single, e]
    exact Submodule.smul_mem (Submodule.span ℂ (Set.range C.f)) r
      (Submodule.subset_span (Set.mem_range_self (f := C.f) 0))
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact span_f_closed_under_mul hV hx hy

lemma frame_map_zero (hV : C.good_hypotheses) {ω : ℂ⸨X⸩} (hω : mf_from_group_finset 0 ω) (hc : ∀ j ∉ C.cardinality_delta_norm_bounds, ω.coeff ((j : ℤ) - 1) +
    ∑ a, ω.coeff ((to_nat_primrec C a : ℤ) - 1) * (C.f j).coeff (-(to_nat_primrec C a : ℤ)) = 0) {y : ℂ⸨X⸩}
    (hy : y ∈ C.ring) : (y * ω).coeff (-1) = 0 := by
  have hs := ring_subset_span_f hV hy
  clear hy
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    by_cases hj : j ∈ C.cardinality_delta_norm_bounds
    · rw [hV.zero j hj, zero_mul]; rfl
    · rw [reindex_f_eq hV hω hj]; exact hc j hj
  | zero => rw [zero_mul]; rfl
  | add x y _ _ hx hy => rw [add_mul, HahnSeries.coeff_add, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_mul', HahnSeries.coeff_smul, hx, smul_zero]

lemma coeff_sum_smoke (hV : C.good_hypotheses) (ω : ℂ⸨X⸩) (m : ℕ) :
    (∑ a, ω.coeff ((to_nat_primrec C a : ℤ) - 1) • inv_sq C a).coeff (m : ℤ) =
      if m + 1 ∈ C.cardinality_delta_norm_bounds then ω.coeff (m : ℤ)
      else -∑ a, ω.coeff ((to_nat_primrec C a : ℤ) - 1) * (C.f (m + 1)).coeff (-(to_nat_primrec C a : ℤ)) := by
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, curve_f_coeff_formula]
  split_ifs with h
  · obtain ⟨b, hb⟩ : ∃ b, to_nat_primrec C b = m + 1 := by
      rw [← Set.mem_range, curve_exponent_enumeration_range_eq_set hV]; exact h
    rw [hV.zero _ h, Finset.sum_eq_single b]
    · rw [if_pos hb.symm, hb]; simp
    · intro a _ hab
      rw [if_neg (fun h' => hab (curve_exponent_enumeration_injective hV (h'.symm.trans hb.symm)))]; simp
    · simp
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [if_neg (fun h' => h (by rw [h']; exact pos_values_in_set hV a))]; ring

lemma mem_ring_iff_sum_decomposition (hV : C.good_hypotheses) (ω : ℂ⸨X⸩) :
    ω ∈ triple_from_pair C.ring ↔ ω = ∑ a, ω.coeff ((to_nat_primrec C a : ℤ) - 1) • inv_sq C a := by
  have hvb : mf_from_group_finset 0 (∑ a, ω.coeff ((to_nat_primrec C a : ℤ) - 1) • inv_sq C a) := fun m hm => by
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [HahnSeries.coeff_smul, curve_auxiliary_series_valuation_zero C a m hm, smul_zero]
  constructor
  · rintro ⟨h0, h1⟩
    refine HahnSeries.ext (funext fun n => ?_)
    rcases lt_or_ge n 0 with hn | hn
    · rw [h0 n hn, hvb n hn]
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [coeff_sum_smoke hV]
      split_ifs with h
      · rfl
      · have e := reindex_f_eq hV h0 h
        rw [h1 _ (Algebra.subset_adjoin ⟨m + 1, rfl⟩)] at e
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at e
        linear_combination -e
  · intro h
    have hc : ∀ n, ω.coeff n = (∑ a, ω.coeff ((to_nat_primrec C a : ℤ) - 1) • inv_sq C a).coeff n :=
      fun n => congrArg (fun x : ℂ⸨X⸩ => x.coeff n) h
    have h0 : mf_from_group_finset 0 ω := fun m hm => (hc m).trans (hvb m hm)
    refine ⟨h0, fun y hy => frame_map_zero hV h0 ?_ hy⟩
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | j_pos
    · have e1 : ∀ a, (C.f 0).coeff (-(to_nat_primrec C a : ℤ)) = 0 := fun a => by
        rw [hV.one, HahnSeries.coeff_one, if_neg]; have := curve_exponent_positive hV a; omega
      simp only [e1, mul_zero, Finset.sum_const_zero, add_zero]
      exact h0 _ (by norm_num)
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have e := hc m
      rw [coeff_sum_smoke hV, if_neg hj] at e
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [e, neg_add_cancel]

end def_X

end main_theorem_18


theorem main_theorem_18 : prop_c_cone_bound_implication_chain := by
  intro _ g C hV
  refine ⟨fun a b => main_theorem_18.coeff_at_shifted_index hV a b, fun ω => main_theorem_18.mem_ring_iff_sum_decomposition hV ω,
    ⟨main_theorem_18.curve_exponent_sum_eq hV, main_theorem_18.curve_exponent_enumeration_strict_mono hV, main_theorem_18.curve_exponent_enumeration_range_eq_set hV⟩,
    fun C' μ Φ hI => ⟨main_theorem_18.chain_property hI.1, fun ω hω => main_theorem_18.mul_inverse_maps_ring hI hω⟩⟩

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
