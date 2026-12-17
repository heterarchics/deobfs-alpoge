module
public import Proofs.galois_index_mod_p_subset
public import Proofs.automorphism_vector_independence
public import Proofs.gauss_sum_measure_construction
public import Proofs.lattice_embedding_injective

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.galois_house_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ}
  (T : w.bounded_ideal_data ω Y ζ)


theorem repr_of (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (c : w.D) :
    (w.ext_galois_basis β).repr (w.element_from_galois_index β j) c = (((j c : ℕ) + 1 : ℕ) : ℤ) := by
  rw [main_construction_data_additive_combinatorics_sieve.element_from_galois_index, Module.Basis.repr_sum_self]

theorem house_bound_indexed (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (hc : 0 ≤ w.supported_by_K_only) :
    NumberField.house ((w.element_from_galois_index β j : 𝓞 L) : L) ≤ w.supported_by_K_only * (Fintype.card w.D * H') := by
  refine (w.entropy_admissible.house β (w.element_from_galois_index β j)).2.trans ?_
  gcongr
  calc ∑ c, (|((w.ext_galois_basis β).repr (w.element_from_galois_index β j) c : ℝ)|) ≤ ∑ _c : w.D, (H' : ℝ) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [repr_of]
        have hj : (j c : ℕ) + 1 ≤ H' := (j c).isLt
        push_cast
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hj
    _ = Fintype.card w.D * H' := by simp

theorem house_bound_scaled (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (hc : 0 ≤ w.supported_by_K_only)
    (hd : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only) :
    NumberField.house ((T.m₀ : L) * (w.element_from_galois_index β j : L)) ≤ w.supported_by_K_only ^ 3 * H' := by
  rw [NumberField.house_nat_mul]
  have hu := house_bound_indexed (w := w) β j hc
  have hH : (0 : ℝ) ≤ H' := Nat.cast_nonneg _
  calc (T.m₀ : ℝ) * NumberField.house ((w.element_from_galois_index β j : 𝓞 L) : L)
        ≤ w.supported_by_K_only * (w.supported_by_K_only * (Fintype.card w.D * H')) := mul_le_mul T.bound_by_k hu (NumberField.house_nonneg _) hc
    _ ≤ w.supported_by_K_only * (w.supported_by_K_only * (w.supported_by_K_only * H')) := by gcongr
    _ = w.supported_by_K_only ^ 3 * H' := by ring

theorem house_bound_H : NumberField.house ((T.H : 𝓞 L) : L) ≤ w.supported_by_K_only * w.root_threshold Y := by
  unfold NumberField.house
  exact (NumberField.canonicalEmbedding.norm_le_iff _ _).2 fun φ => (T.emb φ).2

theorem decomposition_galois_house_bounds (β : L ≃ₐ[ℚ] L) {H' : ℕ} (b : Bool × (w.D → Fin H')) :
    ((T.negated_fin_embedding (w.lipschitz_selection_map β b) : 𝓞 L) : L) =
      (if b.1 then (T.H : L) else 0) + (T.m₀ : L) * (w.element_from_galois_index β b.2 : L) := by
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := b
  cases bound_iterated <;> simp [main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.negated_fin_embedding, main_construction_data_additive_combinatorics_sieve.lipschitz_selection_map]

theorem house_bound_Y_squared (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.supported_by_K_only) (hd : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only)
    (hζ : ζ ≤ S⁻¹ ^ 300) (hS : 100 ≤ S) (h3 : 3 * w.supported_by_K_only ^ 2 * w.floor_scaled_power_field_sieve_construction Y S ≤ w.root_threshold Y)
    (h2 : 2 * w.supported_by_K_only * w.root_threshold Y ≤ (Y : ℝ) ^ 2) (b : Bool × (w.D → Fin (w.floor_scaled_power_field_sieve_construction Y S))) :
    NumberField.house ((T.negated_fin_embedding (w.lipschitz_selection_map β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2 := by
  have hc : 0 ≤ w.supported_by_K_only := by linarith
  have hr : 0 ≤ w.root_threshold Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h_basis_ext : 0 ≤ w.supported_by_K_only * w.root_threshold Y := mul_nonneg hc hr
  have hm := house_bound_scaled T β b.2 hc hd
  have h_g3_fixed : w.supported_by_K_only * (3 * w.supported_by_K_only ^ 2 * w.floor_scaled_power_field_sieve_construction Y S) ≤ w.supported_by_K_only * w.root_threshold Y := mul_le_mul_of_nonneg_left h3 hc
  have hm' : w.supported_by_K_only ^ 3 * (w.floor_scaled_power_field_sieve_construction Y S : ℝ) ≤ w.supported_by_K_only * w.root_threshold Y / 3 := by nlinarith
  rw [decomposition_galois_house_bounds]
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := b
  cases bound_iterated
  · simp only [Bool.false_eq_true, if_false, zero_add]
    linarith
  · simp only [if_true]
    have hH := house_bound_H T
    have bound_add_diophantine_approximation_bounds_7 := NumberField.house_add_le ((T.H : 𝓞 L) : L) ((T.m₀ : L) * (w.element_from_galois_index β k_leq_R_bound : L))
    linarith

theorem nonzero_galois_house_bounds (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.supported_by_K_only) (hd : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only)
    (hS : 100 ≤ S) (hc : w.supported_by_K_only ^ 10 ≤ S) (h3 : 3 * w.supported_by_K_only ^ 2 * w.floor_scaled_power_field_sieve_construction Y S ≤ w.root_threshold Y)
    (b : Bool × (w.D → Fin (w.floor_scaled_power_field_sieve_construction Y S))) :
    T.negated_fin_embedding (w.lipschitz_selection_map β b) ≠ 0 := by
  have hc0 : 0 ≤ w.supported_by_K_only := by linarith
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := b
  obtain ⟨c0⟩ := (w.ext_galois_basis β).index_nonempty
  have hn : 1 ≤ w.floor_scaled_power_field_sieve_construction Y S := by
    have := (k_leq_R_bound c0).isLt
    omega
  have hu0 : w.element_from_galois_index β k_leq_R_bound ≠ 0 := by
    intro h
    have h' := repr_of β k_leq_R_bound c0
    rw [h, map_zero, Finsupp.zero_apply] at h'
    omega
  have hm0 : (T.m₀ : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 T.m0_pos.ne'
  cases bound_iterated
  · simpa [main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.negated_fin_embedding, main_construction_data_additive_combinatorics_sieve.lipschitz_selection_map] using mul_ne_zero hm0 hu0
  · intro h0
    have hz := congrArg (fun x : 𝓞 L => (x : L)) h0
    rw [decomposition_galois_house_bounds] at hz
    have norm_nonneg_z : (T.H : L) + (T.m₀ : L) * (w.element_from_galois_index β k_leq_R_bound : L) = 0 := by simpa using hz
    obtain ⟨φ⟩ := (inferInstance : Nonempty (L →+* ℂ))
    have h_log_height_bound_5 : (T.H : L) = -((T.m₀ : L) * (w.element_from_galois_index β k_leq_R_bound : L)) := by linear_combination norm_nonneg_z
    have h1 := (T.emb φ).1
    have h2 : ‖φ (T.H : L)‖ ≤ w.supported_by_K_only ^ 3 * w.floor_scaled_power_field_sieve_construction Y S := by
      rw [h_log_height_bound_5, map_neg, norm_neg]
      exact (NumberField.norm_embedding_le_house _ φ).trans (house_bound_scaled T β k_leq_R_bound hc0 hd)
    have hr : 0 ≤ w.root_threshold Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hnl : (w.floor_scaled_power_field_sieve_construction Y S : ℝ) ≤ w.root_threshold Y * S⁻¹ ^ 200 :=
      Nat.floor_le (mul_nonneg hr (pow_nonneg (inv_nonneg.2 (by linarith)) _))
    have hn' : (1 : ℝ) ≤ w.floor_scaled_power_field_sieve_construction Y S := by exact_mod_cast hn
    have finrank_pos_6 : 0 < w.root_threshold Y := by nlinarith
    have h_u_pos : 0 < S := by linarith
    have height_of_finite_family_nonneg : 0 ≤ S⁻¹ := inv_nonneg.2 h_u_pos.le
    have ht : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hp : S⁻¹ ^ 200 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one height_of_finite_family_nonneg ht (by norm_num)
    have h_c_sq_bound : w.supported_by_K_only ^ 4 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 4 ≤ 10)).trans hc
    have hSt : S * S⁻¹ ^ 2 = S⁻¹ := by field_simp
    have hinv : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hq : w.supported_by_K_only ^ 4 * S⁻¹ ^ 200 < 1 := by
      calc w.supported_by_K_only ^ 4 * S⁻¹ ^ 200 ≤ S * S⁻¹ ^ 2 := by gcongr
        _ = S⁻¹ := hSt
        _ < 1 := hinv
    have e1 : w.supported_by_K_only * ‖φ (T.H : L)‖ ≤ w.supported_by_K_only * (w.supported_by_K_only ^ 3 * w.floor_scaled_power_field_sieve_construction Y S) := mul_le_mul_of_nonneg_left h2 hc0
    have e2 : w.supported_by_K_only ^ 4 * (w.floor_scaled_power_field_sieve_construction Y S : ℝ) ≤ w.supported_by_K_only ^ 4 * (w.root_threshold Y * S⁻¹ ^ 200) :=
      mul_le_mul_of_nonneg_left hnl (by positivity)
    have g_inverse_lipschitz : w.supported_by_K_only ^ 4 * S⁻¹ ^ 200 * w.root_threshold Y < 1 * w.root_threshold Y := mul_lt_mul_of_pos_right hq finrank_pos_6
    have eventually_property_c_at_top : w.supported_by_K_only * (w.supported_by_K_only ^ 3 * w.floor_scaled_power_field_sieve_construction Y S) = w.supported_by_K_only ^ 4 * (w.floor_scaled_power_field_sieve_construction Y S : ℝ) := by ring
    have bounded_height_and_index_main_implication : w.supported_by_K_only ^ 4 * (w.root_threshold Y * S⁻¹ ^ 200) = w.supported_by_K_only ^ 4 * S⁻¹ ^ 200 * w.root_threshold Y := by ring
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.galois_house_bounds
