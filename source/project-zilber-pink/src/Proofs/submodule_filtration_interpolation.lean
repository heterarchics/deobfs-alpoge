module
public import Proofs.filtration_step_membership

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.submodule_step_entropy_bounds.filtration_interpolation
open entropy_decomposition_determinant Polynomial
open additive_combinatorics_sieve.basis_polynomial_construction (basis_polynomial complementary_degree_offset degree_sum_identity basis_polynomial_nat_degree_bound basis_polynomial_reflect linear_poly_coeff_zero linear_poly_coeff_succ linear_poly_pow_natDegree product_linear_poly_natDegree reflect_linear_poly_swap reflect_linear_poly_pow reflect_product_linear_poly_powers coprime_linear_forms_nonvanishing_cross_product linear_form_not_divides_constant multivariate_polynomial_identity_vanishing)

section Values
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ} (E : h.matrix_family_structure k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}

theorem membership_iff_all_valuations_filtration_interpolation {n : ℤ} {e : ℕ} {x : Fin e → h.W.M.W} :
    x ∈ (sub_infimum E s n e).1 ↔ ∀ v, x ∈ (sub_step E v (n * s v) e).1 := by
  rw [sub_infimum, ← Finset.inf_univ_eq_iInf, matroid_structure_entropy_decomposition_determinant_4.Sub.finset_inf_carrier, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]

theorem step_operator_advances (h₀ : E.bounded_prime_predicate (0, 1)) (hW : h.antitone_word_structure E s W) (n : ℤ) {e : ℕ}
    (he : 2 * ∑ v, s v + 1 ≤ e) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.map (block_matrix E s e) (matroid_structure_entropy_decomposition_determinant_4.Sub.sum_submodule (sub_infimum E s n e)
      (matrix_step_filtration_foundations.singletons_iInf fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) =
      sub_infimum E s (n + 1) (e + ∑ v, s v) := by
  have hle := filtration_index_inequality E hW n he
  have existence_of_differentiable_determinant_function : ∀ S : h.W.M.Sub (Fin e ⊕ (Σ v, Fin (s v))),
      S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (block_matrix E s e) ⊥ = ⊥ := by
    intro S
    refine eq_bot_iff.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun x hx => ?_)
    have h2 : multiplicative_action_instance h.W.M.W (block_matrix E s e) x = 0 := by
      have := (Submodule.mem_inf.1 hx).2
      rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x] at this
      simpa using this
    rw [reduced_mulvec_injective E h₀ he h2]
    exact Submodule.zero_mem _
  have hlg : finite_strict_complete_distance.theta_log_map (sub_infimum E s (n + 1) (e + ∑ v, s v)) ≤ finite_strict_complete_distance.theta_log_map (matroid_structure_entropy_decomposition_determinant_4.Sub.map (block_matrix E s e)
      (matroid_structure_entropy_decomposition_determinant_4.Sub.sum_submodule (sub_infimum E s n e)
        (matrix_step_filtration_foundations.singletons_iInf fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)))) := by
    refine (valuation_degree_subadditivity E s n e).trans (le_of_eq ?_)
    have is_unit_preserved_under_ring_map := finite_strict_complete_distance.rank_map_decomposition (block_matrix E s e) (matroid_structure_entropy_decomposition_determinant_4.Sub.sum_submodule (sub_infimum E s n e)
      (matrix_step_filtration_foundations.singletons_iInf fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)))
    rw [existence_of_differentiable_determinant_function, finite_strict_complete_distance.rank_bot_zero, add_zero] at is_unit_preserved_under_ring_map
    rw [← is_unit_preserved_under_ring_map, finite_strict_complete_distance.rank_direct_sum_additive, matrix_step_filtration_foundations.card_pi_unit_eq_sum, Fintype.sum_sigma]
    congr 1
    exact Finset.sum_congr rfl fun v _ =>
      (Fin.sum_univ_eq_sum_range (fun i => finite_strict_complete_distance.theta_log_map ((E.z v).step (((n + 1 : ℤ) : ℝ) * s v - i))) (s v)).symm
  exact hle.lt_or_eq.resolve_left fun hlt => absurd (finite_strict_complete_distance.val_strictMono_x hlt) (not_lt.2 hlg)

theorem pair_eval_at_zero {e : ℕ} (he : 0 < e) (x : Fin e → h.W.M.W) :
    multiplicative_action_instance h.W.M.W (matrix_step_filtration_foundations.row_vector_from_pair ((0 : L), (1 : L)) e) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [mulVec_apply_x, Finset.sum_eq_single ⟨0, he⟩]
  · simp [matrix_step_filtration_foundations.row_vector_from_pair]
  · intro j _ hj
    have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [matrix_step_filtration_foundations.row_vector_from_pair, zero_pow this]
  · simp

theorem polynomial_map_evaluation_at_zero (Q : L[X]) {e N : ℕ} (he : 0 < e) (hN : 0 < N) (x : Fin e → h.W.M.W) :
    multiplicative_action_instance h.W.M.W (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations Q e N) x ⟨0, hN⟩ = Q.coeff 0 • x ⟨0, he⟩ := by
  rw [mulVec_apply_x, Finset.sum_eq_single ⟨0, he⟩]
  · simp [matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations]
  · intro j _ hj
    have hj0 : (0 : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
    simp [matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations, hj0]
  · simp

theorem constructed_poly_coeff_zero_ne_zero (h₀ : E.bounded_prime_predicate (0, 1)) : (product_polynomial_from_edges E s).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, product_polynomial_from_edges, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun v _ => by
    rw [eval_pow]
    exact pow_ne_zero _ (by simpa using nonvanishing_entry E h₀ v)

theorem squared_poly_in_submodule (hW : h.antitone_word_structure E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) {y : h.W.M.W}
    (hy : (fun _ : Unit => y) ∈ (W (n - 1)).1) : coeff_scalar_family e (product_polynomial_from_edges E s ^ 2) y ∈ (sub_infimum E s n e).1 := by
  rw [membership_iff_all_valuations_filtration_interpolation]
  intro w
  have moller_column_decomposition : (1 : L[X]).natDegree < 1 := by simp
  have hw : w ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ w
  have h0 := base_case_step_membership E w (filtration_step_forward E hW n w hy)
  have h1 := step_degree_increment_product E w moller_column_decomposition h0 (Finset.univ.erase w) (fun u => pair_eval E u 0) (fun u => s u * 2)
  set T := ∑ u ∈ Finset.univ.erase w, s u * 2 with hT
  set P := (∏ u ∈ Finset.univ.erase w, linear_poly_from_pair (pair_eval E u 0) ^ (s u * 2)) * 1 with hP
  have hdP : P.natDegree < 1 + T := by
    rw [hP, mul_one]
    exact (product_linear_poly_natDegree _ _ _).trans_lt (by omega)
  have h2 := step_degree_increment_power_specific E w hdP h1 (s w * 2)
  have h_poly_expr : (linear_poly_from_pair (E.g w 0 0, E.g w 0 1) ^ (s w * 2) * P).natDegree < 1 + T + s w * 2 :=
    natDegree_mul_le.trans_lt (by have := linear_poly_pow_natDegree (E.g w 0 0, E.g w 0 1) (s w * 2); omega)
  have hT' : T + s w * 2 = (∑ v, s v) * 2 := by
    rw [hT, Finset.sum_erase_add _ (fun u => s u * 2) hw, Finset.sum_mul]
  have h3 := eval_pair_pow_j_preserves_membership E w h_poly_expr h2 ((0 : L), (1 : L)) (e - 1 - 2 * ∑ v, s v)
  have hQ : linear_poly_from_pair ((0 : L), (1 : L)) ^ (e - 1 - 2 * ∑ v, s v) * (linear_poly_from_pair (E.g w 0 0, E.g w 0 1) ^ (s w * 2) * P) =
      product_polynomial_from_edges E s ^ 2 := by
    have e1 : linear_poly_from_pair ((0 : L), (1 : L)) = 1 := by simp [linear_poly_from_pair]
    rw [e1, one_pow, one_mul, hP, mul_one, product_formula_filtration_interpolation,
      ← Finset.mul_prod_erase Finset.univ (fun u => linear_poly_from_pair (pair_eval E u 0) ^ s u) hw, mul_pow, ← Finset.prod_pow]
    simp only [← pow_mul]
    rfl
  rw [hQ, show (n - 2) * (s w : ℤ) + ((s w * 2 : ℕ) : ℤ) = n * s w by push_cast; ring] at h3
  exact (eval_membership_respects_exponent_equality E w (by omega)).1 h3

theorem submodule_containment (h₀ : E.bounded_prime_predicate (0, 1)) (hW : h.antitone_word_structure E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    W (n - 1) ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.row_vector_from_pair ((0 : L), (1 : L)) e) (sub_infimum E s n e) := by
  have he0 : 0 < e := by omega
  have hc : (product_polynomial_from_edges E s ^ 2).coeff 0 ≠ 0 := by
    rw [pow_two, mul_coeff_zero]
    exact mul_ne_zero (constructed_poly_coeff_zero_ne_zero E h₀) (constructed_poly_coeff_zero_ne_zero E h₀)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro y hy
  have hy' : (fun _ : Unit => y ()) ∈ (W (n - 1)).1 := hy
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨((product_polynomial_from_edges E s ^ 2).coeff 0)⁻¹ • coeff_scalar_family e (product_polynomial_from_edges E s ^ 2) (y ()),
    Submodule.smul_mem _ _ (squared_poly_in_submodule E hW n he hy'), ?_⟩
  rw [map_smul, pair_eval_at_zero he0]
  funext u
  simp [coeff_scalar_family, smul_smul, inv_mul_cancel₀ hc]

end Values

end additive_combinatorics_sieve.Field.submodule_step_entropy_bounds.filtration_interpolation
