import Proofs.iterated_homogenization
import Proofs.graded_polynomial_condition
import Proofs.adjoin_root_matrix_norm

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open NumberField Polynomial system_height_transfer

namespace resultant_degree_bounds

theorem resultant_as_aeval_of_divided_difference {R : Type} [CommRing R] [Nontrivial R] {a N : ℕ} {G H : R[X][X]} (hG : weighted_shape_condition a N G)
    (hH : H.natDegree ≤ N) (hc : ∀ i, (H.coeff i).natDegree ≤ a * (N - i)) :
    poly_resultant G H = MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (D.resultant_norm_root_height_bounds_3 (system_height_transfer.scaled_polynomial a N G) (system_height_transfer.scaled_polynomial a N H)) := by
  have h := D.norm_commutes_with_ring_hom_root_height_bounds_3 (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom (homogeneous_construction_is_monic hG).monic
    (system_height_transfer.scaled_polynomial a N H)
  have gb_result : (system_height_transfer.scaled_polynomial a N G).map (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom = G :=
    homogeneous_construction_inverse hG.deg.le hG.wt
  have d_n_times_sum_squared_plus_one : (system_height_transfer.scaled_polynomial a N H).map (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom = H := homogeneous_construction_inverse hH hc
  rw [gb_result, d_n_times_sum_squared_plus_one] at h
  exact h.symm

theorem divided_difference_is_homogeneous {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (𝓞 F)[X][X]} (hG : weighted_shape_condition a N G)
    (H : (𝓞 F)[X][X]) : (D.resultant_norm_root_height_bounds_3 (system_height_transfer.scaled_polynomial a N G) (system_height_transfer.scaled_polynomial a N H)).IsHomogeneous (a * N ^ 2) := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have is_unit_preserved_under_ring_map := D.norm_commutes_with_ring_hom_root_height_bounds_3 (MvPolynomial.map (algebraMap (𝓞 F) F)) (homogeneous_construction_is_monic hG).monic (system_height_transfer.scaled_polynomial a N H)
  rw [weighted_eval_homomorphism, weighted_eval_homomorphism] at is_unit_preserved_under_ring_map
  have h_option_equiv_eq := homogeneous_construction_is_monic (hG.map (algebraMap (𝓞 F) F))
  have hres := D.resultant_is_homogeneous_root_height_bounds_3 (w := a * N) (⟨h_option_equiv_eq.monic, h_option_equiv_eq.deg, h_option_equiv_eq.hom⟩ : D.monic_homogeneous_degree_condition a N _)
    (H := system_height_transfer.scaled_polynomial a N (H.map (mapRingHom (algebraMap (𝓞 F) F))))
    (fun i => by rw [← mul_tsub]; exact coeff_of_homogeneous_construction_is_homogeneous a N _ i)
    (fun i hi => by
      rw [iterated_homogenization_coeff]
      split_ifs with epsilon_bound_v2
      · exact absurd (Nat.mul_le_mul_left a epsilon_bound_v2) (Nat.not_le.mpr hi)
      · rfl)
  rw [show a * N ^ 2 = N * (a * N) by ring]
  intro m hm
  apply hres
  have h2 : (MvPolynomial.map (algebraMap (𝓞 F) F) (D.resultant_norm_root_height_bounds_3 (system_height_transfer.scaled_polynomial a N G) (system_height_transfer.scaled_polynomial a N H))).coeff m ≠ 0 := by
    rw [MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ hinj).mpr hm
  rw [D.resultant_norm_root_height_bounds_3, is_unit_preserved_under_ring_map] at h2
  exact h2

def degree_bound_formula_resultant_degree_bounds_4 (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)

theorem degree_bound_le_fourth_power {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    (degree_bound_formula_resultant_degree_bounds_4 a N d : ℝ) ≤ lift_to_extended_index a N 1 ^ 4 := by
  have hw : 1 ≤ a * N ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  have h_beta_nat_multiple : N ≤ a * N ^ 2 := hNN.trans (Nat.le_mul_of_pos_left _ (by omega))
  have haN : a * N ≤ a * N ^ 2 := Nat.mul_le_mul_left a hNN
  have h : degree_bound_formula_resultant_degree_bounds_4 a N d ≤ (30 * a * N ^ 2 * 1) ^ 4 := by
    calc degree_bound_formula_resultant_degree_bounds_4 a N d = 2 * (N + 1) ^ 2 * (a * N + N + 1) := rfl
      _ ≤ 2 * (2 * (a * N ^ 2)) ^ 2 * (3 * (a * N ^ 2)) := by
          gcongr <;> linarith
      _ = 24 * (a * N ^ 2) ^ 3 := by ring
      _ ≤ 30 ^ 4 * (a * N ^ 2) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hw (by norm_num))
      _ = (30 * a * N ^ 2 * 1) ^ 4 := by ring
  unfold lift_to_extended_index
  exact_mod_cast h

end resultant_degree_bounds

open resultant_degree_bounds in
theorem main_result_via_degree_bound (hres : D.resultant_height_bound_statement degree_bound_formula_resultant_degree_bounds_4) : resultant_degree_bounds := by
  intro a N F _ _ index_type_b_index_type_construction H Λ ha hN coeff_zero_ne hH hc h_bound_ge b_lt_h
  have hΛ : 0 ≤ Λ := h_bound_ge.nonneg_s
  have hP := divided_difference_is_homogeneous coeff_zero_ne H
  have hcoeff : ∀ j, (poly_resultant index_type_b_index_type_construction H).coeff j = (D.resultant_norm_root_height_bounds_3 (system_height_transfer.scaled_polynomial a N index_type_b_index_type_construction) (system_height_transfer.scaled_polynomial a N H)).coeff
      (Finsupp.single 0 (a * N ^ 2 - j) + Finsupp.single 1 j) := fun j => by
    rw [resultant_as_aeval_of_divided_difference coeff_zero_ne hH hc]
    exact coeff_aeval_homogeneous hP j
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun j => ?_⟩
  · rw [hcoeff]
    by_contra kernel_nonzero
    have hw := hP kernel_nonzero
    rw [bounded_height_framework.D.finsupp_weight_fin2_eq_sum_root_height_bounds_3_3] at hw
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hw
    generalize a * N ^ 2 = t at hw hj
    simp at hw
    omega
  · rw [hcoeff]
    have hs := hres a N (Module.finrank ℚ F) F rfl (system_height_transfer.scaled_polynomial a N index_type_b_index_type_construction) (system_height_transfer.scaled_polynomial a N H) Λ hΛ
      (homogeneous_construction_is_monic coeff_zero_ne) (natDegree_of_homogeneous_construction_le_N a N H)
      (fun i => (coeff_of_homogeneous_construction_is_homogeneous a N H i).totalDegree_le.trans (Nat.mul_le_mul_left a (Nat.sub_le N i)))
      (h_bound_ge.scaled_polynomial a N) (b_lt_h.scaled_polynomial a N) (Finsupp.single 0 (a * N ^ 2 - j) + Finsupp.single 1 j)
    exact le_trans (b := (degree_bound_formula_resultant_degree_bounds_4 a N (Module.finrank ℚ F) : ℝ) * (1 + Λ)) hs
      (mul_le_mul_of_nonneg_right (degree_bound_le_fourth_power ha hN) (by linarith))

end bounded_height_framework.irreducibility_height_bounds
