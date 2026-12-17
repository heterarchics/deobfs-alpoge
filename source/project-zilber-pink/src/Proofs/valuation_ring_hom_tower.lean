import Proofs.height_factorization_bounds
import Proofs.filtration_null_space
import Proofs.filtration_height_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3.filtration_height_bounds
open entropy_decomposition_determinant MvPolynomial NumberField height_bound_monomial_system

private theorem ring_hom_commutes_with_tower_exponent_height_bounds_2 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ} (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (triple_sum_elim z U V l)) = triple_sum_elim (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem ring_hom_commutes_with_tower_exponent_height_bounds_3 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (quadratic_aux_polynomial ρ u m i)) = quadratic_aux_polynomial (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [quadratic_aux_polynomial, map_rename]
  · simp [quadratic_aux_polynomial]

private theorem unit_product_implies_unit_factor {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S) (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

theorem valuation_ring_result (hP : factorization_with_height_control) (hN : height_inequality_chain) (h_intro_97 : height_bound_property_filtration_height_bounds) (h_smooth_number_bound : auxiliary_polynomial_construction_filtration_height_bounds)
    (hSt : auxiliary_construction_property_filtration_height_bounds_2) (hK : null_space_halving_reduction) : implies_final_bound := by
  intro B hB F _ _ ι κ _ _ n s k J hι hκ hn hnk hs left_kernel_of_one_minus_eps
  intro z ρ u g τ γ M hz hρ hu hM h_main_3
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, j_squared_eq_neg_one, h_height_error_eq, hB', algebra_map_mem_2, galois_gl_finite_fiber_4⟩ := hN F B k J hk left_kernel_of_one_minus_eps
  have approx_z_exists : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ local_height_weight (z (u j)) ≤ local_height_weight U ∧
      log_house U ≤ log_house (z (u j)) + Real.log (9 * number_field_height_bound_filtration_height_bounds F) ∧ log_house V ≤ log_house (z (u j)) + Real.log (9 * number_field_height_bound_filtration_height_bounds F) ∧
      log_house m ≤ Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) ∧ local_height_weight m ≤ Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) :=
    fun j => hP F (z (u j)) (hu j j.2).2.1
  choose U V m choose_property_x using approx_z_exists
  have h_log_le_sub_one_2 : k ≤ degree_bound_sq_filtration_height_bounds k := by unfold degree_bound_sq_filtration_height_bounds; nlinarith
  have three_k_le_deg_bound : 3 * k ≤ degree_bound_sq_filtration_height_bounds k := by unfold degree_bound_sq_filtration_height_bounds; nlinarith
  have triple_sum_card_le : Fintype.card (triple_sum_type ι s) ≤ degree_bound_sq_filtration_height_bounds k := by
    simp only [triple_sum_type, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_card_pair_sum : Fintype.card (pair_sum_type κ s) ≤ degree_bound_sq_filtration_height_bounds k := by
    simp only [pair_sum_type, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (degree_bound_sq_filtration_height_bounds k) ≤ explicit_growth_bound B k := by
    unfold explicit_growth_bound degree_bound_sq_filtration_height_bounds
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have log_height_upper_bound_height_bounds_and_monotonicity := h_intro_97 F ι s J z u τ U V j_squared_eq_neg_one galois_gl_finite_fiber_4 hz fun j => ⟨(choose_property_x j).2.2.2.2.1, (choose_property_x j).2.2.2.2.2.1⟩
  have group_action_jet_smoothness := h_smooth_number_bound F ι κ s k (explicit_growth_bound B k) (B (degree_bound_sq_filtration_height_bounds k)) J z ρ u U V m hk hQ j_squared_eq_neg_one hρ fun j =>
    ⟨(choose_property_x j).1, (mul_le_mul_of_nonneg_left (choose_property_x j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', h_height_bound_29⟩ := hSt F ι s k J z u g γ M U V m hk hs j_squared_eq_neg_one algebra_map_mem_2
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM h_main_3
    fun j => ⟨(choose_property_x j).2.1, (choose_property_x j).2.2.1, (choose_property_x j).2.2.2.1, (choose_property_x j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, h_forall_b_y⟩ := hB F (triple_sum_type ι s) (pair_sum_type κ s) n s (degree_bound_sq_filtration_height_bounds k) (2 * J) triple_sum_card_le h_card_pair_sum hn
    (hnk.trans h_log_le_sub_one_2) (hs.trans h_log_le_sub_one_2) h_height_error_eq (triple_sum_elim z U V) (quadratic_aux_polynomial ρ u m) (variable_index_map_filtration_height_bounds u s) g (weight_function_triple τ)
    (fun j => γ j / 2) (M * ∏ j, m j) log_height_upper_bound_height_bounds_and_monotonicity group_action_jet_smoothness hst hM' h_height_bound_29
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt h_log_le_sub_one_2 hkp, ?_⟩
  rw [ring_hom_commutes_with_tower_exponent_height_bounds_2, ring_hom_commutes_with_tower_exponent_height_bounds_3] at h_forall_b_y
  refine hK p ι κ n s k (degree_bound_sq_filtration_height_bounds k) (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn three_k_le_deg_bound ?_ (fun j hj => (hu j hj).1) h_forall_b_y
  have H_product_rule : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact unit_product_implies_unit_factor _ H_product_rule

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3.filtration_height_bounds
