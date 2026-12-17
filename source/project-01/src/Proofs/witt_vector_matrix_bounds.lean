import Proofs.witt_vector_filtration_3
import Proofs.witt_vector_norm_level_sets

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball witt_filtration_axioms_witt_vector_valuation_filtration_2)
open bounded_height_framework_2.witt_vector_valuation_filtration.witt_vector_norm_level_sets

namespace main_theorem_part3_statement

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S] [Algebra K S]

theorem witt_vector_product_condition {ι : Type} [Fintype ι] (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i, witt_vector_is_unit p m K w c (f i)) :
    witt_vector_is_unit p m K w (Fintype.card ι * c) (∏ i, f i) := by
  choose hf f' hff' hf' using h
  have e : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  refine ⟨?_, ∏ i, f' i, ?_, ?_⟩
  · rw [← e]
    exact norm_finset_prod_uniform hL w Finset.univ fun i _ => hf i
  · rw [← Finset.prod_mul_distrib]
    simp [hff']
  · rw [← e]
    exact norm_finset_prod_uniform hL w Finset.univ fun i _ => hf' i

theorem block_triangular_matrix_inverse_existence {N : ℕ} (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {c : ℕ}
    (a : Matrix (Fin N) (Fin N) (WittVector p S)) (ht : a.BlockTriangular id)
    (h : ∀ i k, derivation_in_unit_ball p K (m + 1) w c (a i k)) (hd : ∀ i, witt_vector_is_unit p m K w c (a i i)) :
    ∃ M : Matrix (Fin N) (Fin N) (WittVector p S), a * M = 1 ∧ M.BlockTriangular id ∧
      ∀ i k, derivation_in_unit_ball p K (m + 1) w (N * c + N * c : ℕ) (M i k) := by
  have det_bound_divisibility : witt_vector_is_unit p m K w (N * c) a.det := by
    rw [Matrix.det_of_isUpperTriangular (M := a) ht]
    have hp := witt_vector_product_condition hL w hd
    rwa [Fintype.card_fin] at hp
  obtain ⟨M, haM, -, hM⟩ := matrix_inverse_congruence_bound hL w a h det_bound_divisibility
  have : Invertible a := invertibleOfRightInverse a M haM
  refine ⟨M, haM, ?_, fun i k => ?_⟩
  · rw [← Matrix.inv_eq_right_inv haM]
    exact Matrix.blockTriangular_inv_of_blockTriangular ht
  · have hk := hM i k
    rwa [Fintype.card_fin] at hk

theorem eta_l_combined_bound {s r g θ' k : ℕ} (hg : s + r ≤ g) (hk : θ' + 1 ≤ k) :
    ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : s + r ≤ g + k + 2 := by omega
  have h2 : g + g * g ≤ (g + k + 2) * (g + k + 2) := by nlinarith
  have h3 : θ' + 1 ≤ g + k + 2 := by omega
  have h4 : 2 ≤ g + k + 2 := by omega
  calc ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) = 2 * (s + r) * (g + g * g) * (θ' + 1) := by ring
    _ ≤ (g + k + 2) * (g + k + 2) * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h1) h2) h3
    _ = (g + k + 2) ^ 5 := by ring

end main_theorem_part3_statement

open main_theorem_part3_statement in
theorem main_result_172 : main_theorem_part3_statement := by
  intro hL lin fourier_coefficient p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f hC hΓ hk _ hB I hI total_coeff_degree
  obtain ⟨-, -, -, -, hσ, -⟩ := hC.main_conjunction_of_bounds
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨-, -, hE⟩ := hC.elements
  obtain ⟨-, h_good_regime⟩ := hC.structure_property_gamma
  obtain ⟨-, -, h_filter_cond⟩ := h_good_regime f
  obtain ⟨-, house_zero_eq_zero_house_function_and_theta_polynomials, hfr, -⟩ := h_filter_cond j
  obtain ⟨⟨-, u', huu', -⟩, ⟨ratio_le_sum_cross, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have h_witt_vector_unit : witt_vector_is_unit p m K w g v' := ⟨hv', _, by rw [mul_comm]; exact hvv', ratio_le_sum_cross⟩
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, derivation_in_unit_ball p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have h_deformation : ∀ i k, derivation_in_unit_ball p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact predicate_monotone_real_bound hL w (by exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (predicate_multiplicative_bound hL w (hb (i, k)) (predicate_power_bound hL w hv' (P.σ j k)))
  have hdiag : ∀ i, witt_vector_is_unit p m K w (g + g * g) (a i i) := fun i => by
    rw [ha]
    exact congruence_monotone_exponent hL w (Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 i)) g)
      (congruence_mul_adds_exponent hL w ((hU j).2 f i) (congruence_pow_scales_exponent hL w h_witt_vector_unit (P.σ j i)))
  have distance_triangle_ineq : a.BlockTriangular id := fun i k hki => by
    rw [ha, house_zero_eq_zero_house_function_and_theta_polynomials (i, k) hki, zero_mul]
  obtain ⟨M, haM, m_eq_n_mul_two_t, hM⟩ := block_triangular_matrix_inverse_existence hL w a distance_triangle_ineq h_deformation hdiag
  have zv_pow_eq_one : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by rw [← mul_pow, hvv', one_pow]
  have hcol : P.std_index_map z j = P.fin2_decompose z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [elimination_data_witt_vector_valuation_filtration_3.std_index_map, elimination_data_witt_vector_valuation_filtration_3.fin2_decompose, Matrix.mul_apply, ha]
    calc z.x l * P.extend_derivations_to_adjoin z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.extend_derivations_to_adjoin z j l k) := by
          linear_combination (-(z.x l * P.extend_derivations_to_adjoin z j l k * (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.extend_derivations_to_adjoin z j l k * zv_pow_eq_one (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have eventually_near_zero : P.fin2_decompose z j f = P.std_index_map z j * M := by rw [hcol, Matrix.mul_assoc, haM, Matrix.mul_one]
  have hA : (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j)ᶜ =
      Finset.univ.filter fun i : Fin (s + r) => (j : ℕ) ≤ i := by
    ext i
    simp [not_lt]
  have key := fourier_coefficient hL lin p m Γ (θ' + 1) ((s + r) * (g + g * g) + (s + r) * (g + g * g))
    ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S _ _ η Q z.x (P.std_index_map z j) M
    (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j) w 𝔅 hΓ hM
    (fun i k hi hk => m_eq_n_mul_two_t (show k < i by simp at hi hk; exact Fin.lt_def.2 (by omega)))
    (fun I hI hd => hB I hI (by rw [hA] at hd; exact Nat.lt_sub_iff_add_lt.1 hd))
    I hI (by rw [hA]; exact Nat.lt_sub_iff_add_lt.2 total_coeff_degree)
  rw [eventually_near_zero]
  have hsize := hC.size
  have hpos : 0 < (g + 1) ^ 3 := by positivity
  refine mul_le_mul' le_rfl (set_monotone_in_radius_gauss_norm_submodule hL w ?_) key
  exact_mod_cast eta_l_combined_bound (s := s) (r := r) (by omega) (by omega)

end bounded_height_framework_2.witt_vector_valuation_filtration
