module
public import Proofs.bounded_finsupp_coefficients
public import Proofs.integer_matrix_independence
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.bounded_integral_presentation
open MvPolynomial bounded_height_framework_2.V.primcodable_structure Matrix Fintype
open scoped Nat

theorem totalDegree_bound_under_hom {Λ σ : Type} [CommRing Λ] (p : MvPolynomial σ ℤ) :
    (int_to_ring_map Λ p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem tower_iterate_bound_bounded_integral_presentation {G : ℕ → ℕ} (hG : good_basis_data G) {g n a b β : ℕ} (hn : n ≤ g) (ha : a ≤ g) (hb
    : b ≤ g)
    (hβ : β ≤ G g) :
    n + b + b * (β + 1) ^ n ≤ G^[6] g ∧
      (b * (β + 1) ^ n + 1)! * (a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^ (b * (β + 1) ^ n + 1)
          ≤ G^[9] g ∧
      (b * (β + 1) ^ n + 1)! * (a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^ (b * (β + 1) ^ n + 1)
          + n * β +
        (β + 1) ^ n ≤ G^[11] g := by
  have g1 : g ≤ G^[1] g := hG.iterate_G_ge_b 1 g
  have h_beta_le_iterate : β ≤ G^[1] g := by simpa using hβ
  have unit_witt_vector : 1 ≤ G^[1] g := by have := hG.B_lt_C g; simp only [Function.iterate_one]; omega
  have s2 : β + g ≤ G^[2] g := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h_beta_le_iterate g1
  have beta_plus_one_le_iter : β + 1 ≤ G^[2] g := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h_beta_le_iterate unit_witt_vector
  have main_theorem_chain_2_main_implication_chains : β + g + 1 ≤ G^[3] g := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings s2 (hG.up unit_witt_vector (by norm_num))
  have primrec2_pair_fst : (β + g + 1) ^ n ≤ G^[4] g := hG.two_pow_q_le_C main_theorem_chain_2_main_implication_chains (hG.up (hn.trans g1) (by norm_num))
  have existence_of_z_v_t_pi : (β + 1) ^ n ≤ G^[4] g := hG.two_pow_q_le_C (hG.up beta_plus_one_le_iter (by norm_num)) (hG.up (hn.trans g1) (by
      norm_num))
  have slice_height_bound : a * (β + g + 1) ^ n ≤ G^[5] g := hG.valuation_mul_mono (hG.up (ha.trans g1) (by norm_num)) primrec2_pair_fst
  have pigeonhole_height_bound_height_comparison_framework : b * (β + 1) ^ n ≤ G^[5] g := hG.valuation_mul_mono (hG.up (hb.trans g1) (by norm_num)) existence_of_z_v_t_pi
  have t2 : 2 ^ g ≤ G^[2] g := hG.two_pow_le_V_pow g1
  have bound_on_bind_one_pow_height_bound_parameters : 2 ^ g * 2 ^ g ≤ G^[3] g := hG.valuation_mul_mono t2 t2
  have existence_of_A_with_combined_property : a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) ≤ G^[6] g := hG.valuation_mul_mono slice_height_bound (hG.up bound_on_bind_one_pow_height_bound_parameters (by norm_num))
  have ratio_bound_step : a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1 ≤ G^[7] g := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings existence_of_A_with_combined_property (hG.up unit_witt_vector (by
      norm_num))
  have existence_of_good_step : b * (β + 1) ^ n + 1 ≤ G^[6] g := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings pigeonhole_height_bound_height_comparison_framework (hG.up unit_witt_vector (by norm_num))
  have clifford_algebra_representations : (b * (β + 1) ^ n + 1)! ≤ G^[7] g := hG.factorial_le_iterate_succ_iterate_growth_coefficient existence_of_good_step
  have discriminant_log_bound_with_theta := hG.two_pow_q_le_C ratio_bound_step (hG.up existence_of_good_step (by norm_num : 6 ≤ 7))
  have ackermann_lower_bound_9 := hG.valuation_mul_mono (hG.up clifford_algebra_representations (by norm_num : 7 ≤ 8)) discriminant_log_bound_with_theta
  have nβ : n * β ≤ G^[2] g := hG.valuation_mul_mono (hn.trans g1) h_beta_le_iterate
  have ackermann_lower_bound_10 := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings ackermann_lower_bound_9 (hG.up nβ (by norm_num : 2 ≤ 9))
  have h_c_plus_8_bound := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings ackermann_lower_bound_10 (hG.up existence_of_z_v_t_pi (by norm_num : 4 ≤ 10))
  have N2 : n + b ≤ G^[2] g := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hn.trans g1) (hb.trans g1)
  exact ⟨hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up N2 (by norm_num)) pigeonhole_height_bound_height_comparison_framework, ackermann_lower_bound_9, h_c_plus_8_bound⟩

theorem lift_preserves_field_property_bounded_integral_presentation : nullstellensatz_lift_preserves_field_property := by
  intro hH G G' hL hD g σ μ ι _ _ _ A hA
  classical
  obtain ⟨hcard, prod_in_weight_submodule⟩ := hA
  have hG := hL.1
  set n := card σ with hn
  set β := total_degree_bound_gaussian_theta_transformations_2 n g with h_degree_bound_39
  have hβ : β ≤ G g := hD n g (by omega)
  have total_coeff_degree : ∀ m i, (A m i).totalDegree ≤ g := fun m i => (prod_in_weight_submodule m i).1
  obtain ⟨d, v, moller_character_formula, h_moller_cond, moller_remainder, h_moller_condition, h_deformation⟩ :=
    integer_matrix_independence.integral_kernel_decomposition (bounded_coefficient_extraction.mv_polynomial_matrix_coefficient_extraction A β (β + g)) (H := 2 ^ g)
      (fun p q => bounded_coefficient_extraction.matrix_entry_abs_bounded prod_in_weight_submodule p q)
  obtain ⟨hS1, hS2, det_diophantine⟩ := tower_iterate_bound_bounded_integral_presentation hG (n := n) (a := card μ) (b := card ι) (by omega)
      (by omega)
    (by omega) hβ
  set K := (card ι * (β + 1) ^ n + 1)! * (card μ * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^
    (card ι * (β + 1) ^ n + 1) with hK
  have hbound : integer_matrix_independence.bound (μ × bounded_coefficient_extraction.bounded_finsupp_set σ (β + g)) (ι × bounded_coefficient_extraction.bounded_finsupp_set σ β) (2 ^
      g) = (K : ℤ) := by
    simp only [integer_matrix_independence.bound, Fintype.card_prod, Fintype.card_coe, bounded_coefficient_extraction.card_bounded_finsupp_set, hK]
    push_cast
    ring
  rw [hbound] at h_moller_cond moller_remainder
  have nat_abs_bound : ∀ j c, (v j c).natAbs ≤ 2 ^ K := by
    intro j c
    have h1 : ((v j c).natAbs : ℤ) ≤ K := by rw [← Int.abs_eq_natAbs]; exact moller_remainder j c
    have h2 : K < 2 ^ K := Nat.lt_two_pow_self
    omega
  set e := Fintype.equivFin (ι × bounded_coefficient_extraction.bounded_finsupp_set σ β)
  refine ⟨card (ι × bounded_coefficient_extraction.bounded_finsupp_set σ β), Matrix.of fun i k => bounded_coefficient_extraction.mv_to_poly_equiv β (v (e.symm k)) i,
      ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, bounded_coefficient_extraction.card_bounded_finsupp_set]
    exact hL.le hS1 (by norm_num)
  · intro i k
    exact (bounded_poly_closure_properties_holds σ σ _ _ _ 0).1 (hL.le det_diophantine (by norm_num)) (bounded_coefficient_extraction.lifted_poly_height_bound_bounded_coefficient_extraction _ (nat_abs_bound _) i)
  · refine Matrix.ext fun m k => ?_
    have := congrFun (bounded_coefficient_extraction.matrix_vector_kernel_transfer total_coeff_degree (h_moller_condition (e.symm k))) m
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  · intro Λ _ hF hu x hx
    have d_hyp : d.natAbs ≤ G' g := by
      have h1 : (d.natAbs : ℤ) ≤ K := by rw [← Int.abs_eq_natAbs]; exact h_moller_cond
      have h2 : K ≤ G' g := hL.le hS2 (by norm_num)
      omega
    have h_is_unit_10 : IsUnit ((d : ℤ) : Λ) := by
      have hdvd : d ∣ ((G' g)! : ℤ) :=
        Int.natAbs_dvd.mp (by exact_mod_cast Nat.dvd_factorial (Int.natAbs_pos.mpr moller_character_formula) d_hyp)
      obtain ⟨c, hc⟩ := hdvd
      have hc' : ((G' g)! : Λ) = (d : Λ) * (c : Λ) := by
        exact_mod_cast congrArg (Int.cast : ℤ → Λ) hc
      rw [hc'] at hu
      exact isUnit_of_mul_isUnit_left hu
    let _ : Field Λ := hF.toField
    have h_solution_exists := hH g Λ σ μ ι (A.map (int_to_ring_map Λ)) (by omega)
      (fun m i => (totalDegree_bound_under_hom (A m i)).trans (total_coeff_degree m i))
    have hx' := h_solution_exists.1 x hx
    set B : Matrix ι (Fin (card (ι × bounded_coefficient_extraction.bounded_finsupp_set σ β))) (MvPolynomial σ ℤ) :=
      Matrix.of fun i k => bounded_coefficient_extraction.mv_to_poly_equiv β (v (e.symm k)) i with hB
    have hcols : Submodule.span (MvPolynomial σ Λ)
        {y | A.map (int_to_ring_map Λ) *ᵥ y = 0 ∧ ∀ i, (y i).totalDegree ≤ total_degree_bound_gaussian_theta_transformations_2 (card σ) g} ≤
        LinearMap.range (B.map (int_to_ring_map Λ)).mulVecLin := by
      rw [Submodule.span_le]
      rintro y ⟨hy0, h_directed⟩
      obtain ⟨a, ha⟩ := h_deformation Λ h_is_unit_10 (bounded_coefficient_extraction.coeff_matrix_extract β y)
        (by simpa using bounded_coefficient_extraction.matrix_kernel_ring_map h_directed hy0 (β + g))
      have second_component_3 : y = ∑ j, (C (a j) : MvPolynomial σ Λ) • bounded_coefficient_extraction.mv_to_poly_equiv β (fun q => (v j q : Λ)) :=
          by
        rw [← bounded_coefficient_extraction.reconstruct_is_linear, ← ha, bounded_coefficient_extraction.reconstruct_from_extracted_coeffs h_directed]
      rw [SetLike.mem_coe, second_component_3]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ⟨Pi.single (e j) 1, ?_⟩
      funext i
      simp [hB, bounded_coefficient_extraction.reconstruct_commutes_with_ring_map]
    obtain ⟨z, hz⟩ := hcols hx'
    exact ⟨z, hz⟩

end bounded_height_framework_2.bounded_integral_presentation
