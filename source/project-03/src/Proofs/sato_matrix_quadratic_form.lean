module
public import Proofs.ball_containment_degree
public import Proofs.rational_nullstellensatz_lifting
public import Proofs.smooth_adjoin_criterion
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Fintype Matrix
open scoped Nat

namespace smooth_algebra_and_nullstellensatz

def sato_matrix_construction {R κ σ μ ν : Type} [CommRing R] [DecidableEq μ] (F : μ → MvPolynomial σ R)
    (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R) :
    Matrix μ ((κ × μ) ⊕ (μ × μ × μ) ⊕ (μ × ν)) (MvPolynomial σ R) :=
  Matrix.of fun j x => match x with
    | .inl (t, k) => D t j * F k
    | .inr (.inl (j', l, k)) => if j' = j then F l * F k else 0
    | .inr (.inr (j', i)) => if j' = j then H i else 0

variable {R S κ σ μ ν : Type} [CommRing R] [CommRing S] [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq μ]

theorem quadratic_form_apply_coefficient (F : μ → MvPolynomial σ R) (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R)
    (x : (κ × μ) ⊕ (μ × μ × μ) ⊕ (μ × ν) → MvPolynomial σ R) (j : μ) :
    (sato_matrix_construction F H D *ᵥ x) j = ∑ t, D t j * ∑ k, x (.inl (t, k)) * F k +
      ∑ l, ∑ k, x (.inr (.inl (j, l, k))) * (F l * F k) + ∑ i, x (.inr (.inr (j, i))) * H i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, sato_matrix_construction,
    Matrix.of_apply]
  rw [add_assoc]
  congr 1
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
  · congr 1
    · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by simp only [↓reduceIte]; ring
    · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      exact Finset.sum_congr rfl fun i _ => by simp only [↓reduceIte]; ring

omit [Fintype κ] [Fintype μ] [Fintype ν] in
theorem quadratic_form_map_ring_hom_smooth_algebra_and_nullstellensatz (f : MvPolynomial σ R →+* MvPolynomial σ S) (F : μ → MvPolynomial σ R)
    (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R) :
    (sato_matrix_construction F H D).map f = sato_matrix_construction (fun j => f (F j)) (fun i => f (H i)) fun t j => f (D t j) := by
  ext j x
  rcases x with ⟨t, k⟩ | ⟨j', l, k⟩ | ⟨j', i⟩ <;> simp [sato_matrix_construction, apply_ite f]

end smooth_algebra_and_nullstellensatz

open smooth_algebra_and_nullstellensatz in
theorem lift_preserves_smoothness_transfer_instance : lift_preserves_bounded_integral_presentation_6 := by
  intro G G' hGG' h_linear_map_3 hrel E g ι κ _ _ w z hw hz hs N hN hdvd
  classical
  have h_bounded_3 : good_function_structure_probabilistic_independence_bounds G := hGG'.1
  have h_result_12 : rational_solvability_integral_bound G := h_linear_map_3.2.2.1
  obtain ⟨h, hh, h_ideal_power⟩ := hrel E g ι w hw
  have boolean_component_weight : E.good_tuple_structure_truncated_gauge_approximation (2 * g) (Sum.elim z w) := by
    refine ⟨by have := hw.1; omega, by rw [Fintype.card_sum]; have := hw.2.1; have := hz.2.1; omega, ?_⟩
    rintro (t | i)
    · obtain ⟨P, hP0, hPb, hPz⟩ := hz.2.2 t
      exact ⟨P, hP0, poly_degree_monotone_algebraic_independence_bounding (by omega) hPb, hPz⟩
    · obtain ⟨P, hP0, hPb, hPz⟩ := hw.2.2 i
      exact ⟨P, hP0, poly_degree_monotone_algebraic_independence_bounding (by omega) hPb, hPz⟩
  obtain ⟨F, hF, eval_map_span_condition⟩ := hrel E (2 * g) (κ ⊕ ι) (Sum.elim z w) boolean_component_weight
  obtain ⟨e, c, d, hq⟩ := mixed_ideal_decomposition w z F h (G (2 * g))! (G g)! (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _) (fun j => (hF j).1) eval_map_span_condition h_ideal_power hs
  have h2g : 2 * g ≤ G^[1] g := by
    have := h_bounded_3.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 0) (b := g) (x := g) (y := g) le_rfl le_rfl
    simpa [two_mul] using this
  have exponential_inverse_for_level_two : G (2 * g) ≤ G^[2] g := h_bounded_3.apply_G_le_next_iterate h2g
  have hgm : 2 * g < G (2 * g) := h_bounded_3.lower_tail_sup _
  have h_g_le_two_g : G g ≤ G (2 * g) := h_bounded_3.1 (by omega)
  have h_three_le_iterate : 3 ≤ G^[2] g := le_trans (by norm_num) (h_bounded_3.thousand_le_double_iterate g)
  have iterate_lower_bound : 5 ≤ G^[3] g := h_bounded_3.up (le_trans (by norm_num) (h_bounded_3.thousand_le_double_iterate g)) (by norm_num)
  have m_ge_three : G (2 * g) ^ 3 ≤ G^[3] g := h_bounded_3.two_pow_q_le_C exponential_inverse_for_level_two h_three_le_iterate
  have hsize : 5 * G (2 * g) ^ 3 ≤ G^[4] g := h_bounded_3.dual_scalar_mul_le iterate_lower_bound m_ge_three
  have implication_chain_2 : G (5 * G (2 * g) ^ 3) ≤ G^[5] g := h_bounded_3.apply_G_le_next_iterate hsize
  have floor_log_pos : 1 ≤ G (2 * g) := by omega
  have hmM : G (2 * g) ≤ G (2 * g) ^ 3 := Nat.le_self_pow (by norm_num) (G (2 * g))
  have hmm : G (2 * g) * G (2 * g) ≤ G (2 * g) ^ 3 := by rw [pow_three]; exact Nat.le_mul_of_pos_left _ floor_log_pos
  have place_log_nonpos : G (2 * g) ≤ 5 * G (2 * g) ^ 3 := by omega
  have hκ : card κ ≤ g := hz.2.1
  have hι : card ι ≤ g := hw.2.1
  let H : Fin (G g) → MvPolynomial (κ ⊕ ι) ℤ := fun i => rename Sum.inr (h i)
  let A := sato_matrix_construction F H fun t j => pderiv (Sum.inl t) (F j)
  have h_j_bound_2 : choice_admissibility (5 * G (2 * g) ^ 3) A := by
    refine ⟨?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have h1 : card κ * G (2 * g) ≤ G (2 * g) * G (2 * g) := Nat.mul_le_mul_right _ (by omega)
      have h2 : G (2 * g) * G g ≤ G (2 * g) * G (2 * g) := Nat.mul_le_mul_left _ h_g_le_two_g
      have h3 : G (2 * g) * G (2 * g) * G (2 * g) = G (2 * g) ^ 3 := by ring
      linarith
    · rintro j (⟨t, k⟩ | ⟨j', l, k⟩ | ⟨j', i⟩)
      · have hA : A j (.inl (t, k)) = pderiv (Sum.inl t) (F j) * F k := rfl
        rw [hA]
        exact poly_degree_monotone_algebraic_independence_bounding (by omega) (coeff_bound_mul_coefficient_bound_shift (pderiv_height (hF j).2 (Sum.inl t)) (hF k).2)
      · have hA : A j (.inr (.inl (j', l, k))) = if j' = j then F l * F k else 0 := rfl
        rw [hA]
        split_ifs
        · exact poly_degree_monotone_algebraic_independence_bounding (g := G (2 * g) + G (2 * g)) (by omega) (coeff_bound_mul_coefficient_bound_shift (hF l).2 (hF k).2)
        · exact coeff_bound_zero_coefficient_bound_shift _
      · have hA : A j (.inr (.inr (j', i))) = if j' = j then H i else 0 := rfl
        rw [hA]
        split_ifs
        · exact poly_degree_monotone_algebraic_independence_bounding (g := G g) (by omega) (rename_preserves_bound_admissible_structure_main_existence _ (hh i).2)
        · exact coeff_bound_zero_coefficient_bound_shift _
  have hb : ∀ j, main_estimates_and_descent (5 * G (2 * g) ^ 3) (F j) := fun j => poly_degree_monotone_algebraic_independence_bounding place_log_nonpos (hF j).2
  have hex : ∃ x, A.map (int_to_ring_map ℚ) *ᵥ x = int_to_ring_map ℚ ∘ F := by
    refine ⟨fun x => match x with
      | .inl (t, k) => e t k
      | .inr (.inl (j, l, k)) => c j l k
      | .inr (.inr (j, i)) => d j i, ?_⟩
    funext j
    rw [quadratic_form_map_ring_hom_smooth_algebra_and_nullstellensatz, quadratic_form_apply_coefficient, Function.comp_apply, hq j]
    simp only [H, pderiv_map]
  obtain ⟨N₀, x, product_positive, n0_le_n, -, hx⟩ := h_result_12 (5 * G (2 * g) ^ 3) (κ ⊕ ι) (Fin (G (2 * g))) _ A F h_j_bound_2 hb hex
  have hN₀ : N₀ ∣ N :=
    (Nat.dvd_factorial product_positive ((n0_le_n.trans implication_chain_2).trans (hGG'.le le_rfl (by norm_num)))).trans hdvd
  have hn₁ : (G (2 * g))! ∣ N :=
    (Nat.factorial_dvd_factorial (hGG'.le exponential_inverse_for_level_two (by norm_num))).trans hdvd
  refine smooth_algebra_adjoin_criterion w z F h N (G (2 * g))! N₀ hN hn₁ hN₀ (fun j => (hF j).1) eval_map_span_condition (fun i => (hh i).1)
    (fun t k => x (.inl (t, k))) (fun j l k => x (.inr (.inl (j, l, k)))) (fun j i => x (.inr (.inr (j, i)))) ?_
  intro j
  have := congrFun hx j
  rw [quadratic_form_apply_coefficient, Pi.smul_apply] at this
  exact this.symm

end bounded_height_framework.bounded_integral_presentation
