module
public import Proofs.theta_element_zmod_lift
public import Proofs.field_sieve_parametric
public import Proofs.galois_entropy_invariance
public import Proofs.lattice_house_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.house_coefficient_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ}

theorem denominator_positive_house_coefficient_bounds [NeZero Y] : 0 < w.root_threshold Y := by
  unfold main_construction_data_additive_combinatorics_sieve.root_threshold
  exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Y)) _

theorem house_inverse_bound (T : w.bounded_ideal_data ω Y ζ) [NeZero Y] (hc : 0 < w.supported_by_K_only) :
    house ((T.H : L)⁻¹) ≤ w.supported_by_K_only / w.root_threshold Y ∧ (T.H : L) ≠ 0 := by
  have hr : 0 < w.root_threshold Y := denominator_positive_house_coefficient_bounds
  have hH : ∀ φ : L →+* ℂ, w.root_threshold Y / w.supported_by_K_only ≤ ‖φ (T.H : L)‖ := fun φ => by
    rw [div_le_iff₀ hc]
    linarith [(T.emb φ).1]
  refine ⟨?_, ?_⟩
  · rw [additive_combinatorics_sieve.house_bound_iff_embedding_bound (div_nonneg hc.le hr.le)]
    intro φ
    have hpos : 0 < ‖φ (T.H : L)‖ := lt_of_lt_of_le (div_pos hr hc) (hH φ)
    rw [map_inv₀, norm_inv, inv_le_comm₀ hpos (div_pos hc hr), inv_div]
    exact hH φ
  · intro h0
    have h1 := hH (Classical.arbitrary (InfinitePlace L)).embedding
    rw [h0, map_zero, norm_zero] at h1
    linarith [div_pos hr hc]

theorem house_U_prime_bound (T : w.bounded_ideal_data ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : saturation_set) :
    house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L) ≤ w.supported_by_K_only ^ 2 * ((Y : ℝ) * N') := by
  have hb := w.entropy_admissible.galois_invariance_of_property β
  have hj : ∀ j, (|(w.ext_galois_basis β).repr (T.U' β N' o - T.U β N' o) j| : ℝ) ≤ (Y : ℝ) * N' := by
    intro j
    have e1 : (w.ext_galois_basis β).repr (T.U' β N' o) j = ((T.crt_index_second β N' o j).val : ℤ) := repr_component_eq_val _ _ _
    have e2 : (w.ext_galois_basis β).repr (T.U β N' o) j = ((T.crt_index_first β N' o j).val : ℤ) := repr_component_eq_val _ _ _
    have h1 : ((T.crt_index_second β N' o j).val : ℝ) < (Y : ℝ) * N' := by
      exact_mod_cast ZMod.val_lt (T.crt_index_second β N' o j)
    have h2 : ((T.crt_index_first β N' o j).val : ℝ) < (Y : ℝ) * N' := by
      exact_mod_cast ZMod.val_lt (T.crt_index_first β N' o j)
    have h3 : (0 : ℝ) ≤ ((T.crt_index_second β N' o j).val : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ ((T.crt_index_first β N' o j).val : ℝ) := Nat.cast_nonneg _
    rw [map_sub, Finsupp.sub_apply, e1, e2]
    push_cast
    rw [abs_le]
    constructor <;> linarith
  refine (hb.abs_le_mul_height_one _).trans ?_
  calc w.supported_by_K_only * ∑ j, (|(w.ext_galois_basis β).repr (T.U' β N' o - T.U β N' o) j| : ℝ)
      ≤ w.supported_by_K_only * ∑ _j : w.D, ((Y : ℝ) * N') :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hj j) (by linarith [hb.one_le])
    _ = w.supported_by_K_only * ((Fintype.card w.D : ℝ) * ((Y : ℝ) * N')) := by simp
    _ ≤ w.supported_by_K_only * (w.supported_by_K_only * ((Y : ℝ) * N')) := by
        gcongr
        · linarith [hb.one_le]
        · exact hb.card_le
    _ = w.supported_by_K_only ^ 2 * ((Y : ℝ) * N') := by ring

theorem house_U_prime_fourth_power_bound (T : w.bounded_ideal_data ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : saturation_set) :
    house ((T.local_index_type β N' o : 𝓞 L) : L) ≤ w.supported_by_K_only ^ 4 * ((Y : ℝ) * N') / w.root_threshold Y := by
  classical
  have hb := w.entropy_admissible.galois_invariance_of_property β
  have hc : 0 < w.supported_by_K_only := lt_of_lt_of_le one_pos hb.one_le
  have hr : 0 < w.root_threshold Y := denominator_positive_house_coefficient_bounds
  have hq : 0 ≤ (Y : ℝ) * N' := by positivity
  have hrhs : 0 ≤ w.supported_by_K_only ^ 4 * ((Y : ℝ) * N') / w.root_threshold Y := div_nonneg (mul_nonneg (by positivity) hq) hr.le
  obtain ⟨inv_aeval_in_adjoin, h_alg_indep_apply⟩ := house_inverse_bound T hc
  unfold main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.local_index_type
  split_ifs with h_forall_k_j
  · have hspec := h_forall_k_j.choose_spec
    have hcoe : (((T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) : 𝓞 L) : L) =
        (T.H : L) * ((h_forall_k_j.choose : 𝓞 L) : L) := by
      exact (congrArg (fun x : 𝓞 L => (x : L)) hspec).trans rfl
    have ht : ((h_forall_k_j.choose : 𝓞 L) : L) =
        (T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) := by
      rw [← inv_mul_cancel_left₀ h_alg_indep_apply ((h_forall_k_j.choose : 𝓞 L) : L), ← hcoe]
      congr 1
    rw [ht]
    have opaque_X_property_from_group_data : (T.m₀ : ℝ) * house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L) ≤
        w.supported_by_K_only * (w.supported_by_K_only ^ 2 * ((Y : ℝ) * N')) :=
      mul_le_mul T.bound_by_k (house_U_prime_bound T β o) (house_nonneg _) hc.le
    calc house ((T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)))
        ≤ house ((T.H : L)⁻¹) * house ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) :=
          house_mul_le _ _
      _ = house ((T.H : L)⁻¹) * ((T.m₀ : ℝ) * house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L)) := by
          rw [house_nat_mul]
      _ ≤ (w.supported_by_K_only / w.root_threshold Y) * (w.supported_by_K_only * (w.supported_by_K_only ^ 2 * ((Y : ℝ) * N'))) :=
          mul_le_mul inv_aeval_in_adjoin opaque_X_property_from_group_data (mul_nonneg (Nat.cast_nonneg _) (house_nonneg _)) (div_nonneg hc.le hr.le)
      _ = w.supported_by_K_only ^ 4 * ((Y : ℝ) * N') / w.root_threshold Y := by field_simp
  · have h0 : ((0 : 𝓞 L) : L) = 0 := rfl
    rw [h0]
    simpa [house] using hrhs

theorem coefficient_bounds_under_house_hypothesis (T : w.bounded_ideal_data ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ}
    {P : Nat.Primes} (hP : P ∈ ω.S) (hY : 2 ≤ Y) (hN : 2 ≤ N') (hS : 100 ≤ S) (hζ : ζ ≤ S⁻¹ ^ 300) {u : 𝓞 L}
    (hu : NumberField.house (u : L) ≤ 3 * w.supported_by_K_only ^ 2 * w.floor_scaled_power_field_sieve_construction Y S) (o : saturation_set) (j : w.D) :
    (|(w.ext_galois_basis β).repr (u * T.local_index_type β N' o) j| : ℝ) ≤ 4 * w.supported_by_K_only ^ 7 * S⁻¹ ^ 200 * ((Y : ℝ) * N') ∧
      (|(w.ext_galois_basis β).repr ((u + T.u P) * T.local_index_type β N' o) j| : ℝ) ≤ 4 * w.supported_by_K_only ^ 7 * S⁻¹ ^ 200 * ((Y : ℝ) * N') := by
  have hb := w.entropy_admissible.galois_invariance_of_property β
  have hc1 : 1 ≤ w.supported_by_K_only := hb.one_le
  have hc : 0 < w.supported_by_K_only := lt_of_lt_of_le one_pos hc1
  have hr : 0 < w.root_threshold Y := denominator_positive_house_coefficient_bounds
  have hq : 0 ≤ (Y : ℝ) * N' := by positivity
  have hS0 : 0 < S := by linarith
  have hs0 : 0 ≤ S⁻¹ ^ 200 := by positivity
  have hs' : S⁻¹ ^ 300 ≤ S⁻¹ ^ 200 :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have h_apply_11 : (w.floor_scaled_power_field_sieve_construction Y S : ℝ) ≤ w.root_threshold Y * S⁻¹ ^ 200 := by
    unfold main_construction_data_additive_combinatorics_sieve.floor_scaled_power_field_sieve_construction
    exact Nat.floor_le (mul_nonneg hr.le hs0)
  have h_aeval_eq_y := house_U_prime_fourth_power_bound T β (N' := N') o
  have key : ∀ (x : 𝓞 L) (K : ℝ), 0 ≤ K → house (x : L) ≤ K * w.root_threshold Y →
      (|(w.ext_galois_basis β).repr (x * T.local_index_type β N' o) j| : ℝ) ≤ w.supported_by_K_only ^ 5 * K * ((Y : ℝ) * N') := by
    intro x K hK hx
    refine (hb.coordinate_bound_by_quadratic_form_poincare_series_automorphic _ j).trans ?_
    have hm : ((x * T.local_index_type β N' o : 𝓞 L) : L) = (x : L) * ((T.local_index_type β N' o : 𝓞 L) : L) := rfl
    have h1 : house ((x * T.local_index_type β N' o : 𝓞 L) : L) ≤ (K * w.root_threshold Y) * (w.supported_by_K_only ^ 4 * ((Y : ℝ) * N') / w.root_threshold Y) := by
      rw [hm]
      exact (house_mul_le _ _).trans (mul_le_mul hx h_aeval_eq_y (house_nonneg _) (mul_nonneg hK hr.le))
    have h2 : (K * w.root_threshold Y) * (w.supported_by_K_only ^ 4 * ((Y : ℝ) * N') / w.root_threshold Y) = w.supported_by_K_only ^ 4 * K * ((Y : ℝ) * N') := by
      field_simp
    calc w.supported_by_K_only * house ((x * T.local_index_type β N' o : 𝓞 L) : L) ≤ w.supported_by_K_only * (w.supported_by_K_only ^ 4 * K * ((Y : ℝ) * N')) :=
          mul_le_mul_of_nonneg_left (h1.trans h2.le) hc.le
      _ = w.supported_by_K_only ^ 5 * K * ((Y : ℝ) * N') := by ring
  have hu' : house (u : L) ≤ (3 * w.supported_by_K_only ^ 2 * S⁻¹ ^ 200) * w.root_threshold Y := by
    calc house (u : L) ≤ 3 * w.supported_by_K_only ^ 2 * w.floor_scaled_power_field_sieve_construction Y S := hu
      _ ≤ 3 * w.supported_by_K_only ^ 2 * (w.root_threshold Y * S⁻¹ ^ 200) := by gcongr
      _ = (3 * w.supported_by_K_only ^ 2 * S⁻¹ ^ 200) * w.root_threshold Y := by ring
  have h_pow_le_pow_22 : w.supported_by_K_only ^ 5 ≤ w.supported_by_K_only ^ 7 := pow_le_pow_right₀ hc1 (by norm_num)
  have h_applied_10 : 0 ≤ w.supported_by_K_only ^ 5 := by positivity
  constructor
  · refine (key u _ (by positivity) hu').trans ?_
    have : w.supported_by_K_only ^ 5 * (3 * w.supported_by_K_only ^ 2 * S⁻¹ ^ 200) = 3 * w.supported_by_K_only ^ 7 * S⁻¹ ^ 200 := by ring
    rw [this]
    have h7 : 0 ≤ w.supported_by_K_only ^ 7 * S⁻¹ ^ 200 := by positivity
    nlinarith
  · have hsum : house ((u + T.u P : 𝓞 L) : L) ≤ (3 * w.supported_by_K_only ^ 2 * S⁻¹ ^ 200 + S⁻¹ ^ 300) * w.root_threshold Y := by
      have ha : ((u + T.u P : 𝓞 L) : L) = (u : L) + (T.u P : L) := rfl
      rw [ha]
      have bound_monotone_exponent : house (T.u P : L) ≤ S⁻¹ ^ 300 * w.root_threshold Y :=
        (T.house_bound_4 P hP).trans (mul_le_mul_of_nonneg_right hζ hr.le)
      calc house ((u : L) + (T.u P : L)) ≤ house (u : L) + house (T.u P : L) := house_add_le _ _
        _ ≤ (3 * w.supported_by_K_only ^ 2 * S⁻¹ ^ 200) * w.root_threshold Y + S⁻¹ ^ 300 * w.root_threshold Y := add_le_add hu' bound_monotone_exponent
        _ = _ := by ring
    refine (key _ _ (by positivity) hsum).trans ?_
    have iterate_product_le : w.supported_by_K_only ^ 5 * S⁻¹ ^ 300 ≤ w.supported_by_K_only ^ 7 * S⁻¹ ^ 200 := mul_le_mul h_pow_le_pow_22 hs' (by positivity) (by positivity)
    have : w.supported_by_K_only ^ 5 * (3 * w.supported_by_K_only ^ 2 * S⁻¹ ^ 200 + S⁻¹ ^ 300) =
        3 * w.supported_by_K_only ^ 7 * S⁻¹ ^ 200 + w.supported_by_K_only ^ 5 * S⁻¹ ^ 300 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) hq

end additive_combinatorics_sieve.Field.field_galois_approximation.house_coefficient_bounds
