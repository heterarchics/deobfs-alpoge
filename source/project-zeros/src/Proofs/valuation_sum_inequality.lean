module

public import Proofs.submodule_dimension_delta
public import Proofs.submodule_height_error_bound
public import Proofs.incidence_matrix_rank
public import Proofs.node_separation_polynomial
public import Proofs.iterative_submodule_telescoping
public import Proofs.polynomial_truncation_lift
public import Proofs.prime_level_map_bound

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space
open scoped ENNReal NNReal

namespace iterative_intersection_lifted_coefficients

theorem map_zero_matrix_is_bot (T : ring_like_structure_on_relation) {ι κ : Type} [Fintype ι] [Fintype κ] (S : T.Sub ι) :
    S.map (0 : Matrix κ ι ℤ) = ⊥ := by
  have h0 : (0 : Matrix κ ι ℤ) = (0 : Matrix κ (Fin 0) ℤ) * (0 : Matrix (Fin 0) ι ℤ) := by simp
  have h1 : S.map (0 : Matrix (Fin 0) ι ℤ) = ⊥ := by
    apply Subtype.ext
    exact Subsingleton.elim _ _
  rw [h0, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, h1, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3]

theorem sum_reindex_arithmetic {M : Type} [AddCommMonoid M] {pair_relation_def b : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * pair_relation_def)
    (f : ℕ → M) :
    ∑ i ∈ multiples_up_to_bound pair_relation_def b, f i = ∑ t ∈ Finset.range (2 * pair_relation_def / b), f (2 * pair_relation_def - t * b) := by
  unfold multiples_up_to_bound
  rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hb h)]
  have hnb : 2 * pair_relation_def / b * b = 2 * pair_relation_def := Nat.div_mul_cancel h_ceil_bound_13
  refine Finset.sum_nbij' (fun s => 2 * pair_relation_def / b - s) (fun t => 2 * pair_relation_def / b - t) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢
    omega
  · intro t ht
    simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢
    omega
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    omega
  · intro t ht
    simp only [Finset.mem_range] at ht
    omega
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    have h1 : s * b ≤ 2 * pair_relation_def / b * b := Nat.mul_le_mul_right _ hs.2
    rw [Nat.sub_mul, hnb]
    congr 1
    rw [hnb] at h1
    generalize s * b = u at *
    omega

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

theorem arithmetic_progression_membership_iterative_intersection_lifted_coefficients {b t : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * F.pair_relation_def) (ht : t < 2 * F.pair_relation_def / b) :
    t * b + b ≤ 2 * F.pair_relation_def ∧ 2 * F.pair_relation_def - t * b ∈ multiples_up_to_bound F.pair_relation_def b := by
  have hnb : 2 * F.pair_relation_def / b * b = 2 * F.pair_relation_def := Nat.div_mul_cancel h_ceil_bound_13
  have h1 : (t + 1) * b ≤ 2 * F.pair_relation_def / b * b := Nat.mul_le_mul_right _ ht
  rw [hnb, add_mul, one_mul] at h1
  refine ⟨h1, ?_⟩
  unfold multiples_up_to_bound
  refine Finset.mem_image.2 ⟨2 * F.pair_relation_def / b - t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  rw [Nat.sub_mul, hnb]

theorem valuation_inequality_step_iterative_intersection_lifted_coefficients (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * F.pair_relation_def)
    (B : ℕ → integral_element_structure A.M) {t : ℕ} (ht : t < 2 * F.pair_relation_def / b) (e : ℕ) :
    (A.stab_preserved_under ℓ ((B (2 * F.pair_relation_def - t * b)).b e)).map (F.binomial_matrix_step_function_and_node_energy b e) ≤
      (Z_F_property (A.pl ℓ).T (A.stab_preserved_under ℓ ((F.product_submodule_step_function_and_node_energy b B).map (matrix_map_int_to_ring ℚ F.interpolation_matrix))) (fun s => eval_shift_matrix F b (s * b)) t).map
        (eval_shift_matrix F b (t * b)) := by
  obtain ⟨hR, hi⟩ := arithmetic_progression_membership_iterative_intersection_lifted_coefficients F hb h_ceil_bound_13 ht
  rw [← eval_lift_product_eq_target F (m := t * b) hR e, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  apply matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono
  have hsub : 2 * F.pair_relation_def - (2 * F.pair_relation_def - t * b) = t * b := by
    generalize t * b = u at hR ⊢
    omega
  have hq := lifted_coefficient_norm_bound F hb h_ceil_bound_13 B hi e
  rw [hsub] at hq
  suffices h : ∀ s ≤ t, (A.stab_preserved_under ℓ ((B (2 * F.pair_relation_def - t * b)).b e)).map (lift F (t * b) e) ≤
      Z_F_property (A.pl ℓ).T (A.stab_preserved_under ℓ ((F.product_submodule_step_function_and_node_energy b B).map (matrix_map_int_to_ring ℚ F.interpolation_matrix))) (fun s => eval_shift_matrix F b (s * b)) s from
    h t le_rfl
  intro s
  induction s with
  | zero => intro _; exact (A.homomorphism_commutes_with_map ℓ _ _).trans ((A.stab_preserved_under ℓ).monotone hq)
  | succ s ih =>
    intro hs
    refine le_inf (ih (by omega)) ?_
    have quadratic_form_bound_by_rank : s * b + b ≤ t * b := by
      have := Nat.mul_le_mul_right b (show s + 1 ≤ t by omega)
      rwa [add_mul, one_mul] at this
    have h0 : ((A.stab_preserved_under ℓ ((B (2 * F.pair_relation_def - t * b)).b e)).map (lift F (t * b) e)).map
        (eval_shift_matrix F b (s * b)) = ⊥ := by
      rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, eval_lift_product_zero F quadratic_form_bound_by_rank e, map_zero_matrix_is_bot]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff.1 h0.le

theorem ennreal_ofReal_sum_le_sum (u : Finset ℕ) (f : ℕ → ℝ) :
    ENNReal.ofReal (∑ t ∈ u, f t) ≤ ∑ t ∈ u, ENNReal.ofReal (f t) := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

end iterative_intersection_lifted_coefficients

namespace labeled_edge_structure

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

open iterative_intersection_lifted_coefficients in
theorem main_inequality_antitone (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * F.pair_relation_def) {B : ℕ → integral_element_structure A.M}
    (hB : Antitone B) (hfin : ∀ i, (B i).bdd_above_condition) :
    ENNReal.ofReal (1 / 2 * weighted_sum_of_multiples F.pair_relation_def b B * ∑ v, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ)) ≤
      A.prime_local_relation_measure ℓ F.interpolation_matrix (F.product_submodule_step_function_and_node_energy b B) +
        ENNReal.ofReal (∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * ∑ i ∈ multiples_up_to_bound F.pair_relation_def b, additive_combinatorics_sieve.valuation_at_height_one ℓ (B i) (F.node v : ZMod ℓ) b) := by
  classical
  have prod_in_weight_submodule : A.stab_preserved_under ℓ ((F.product_submodule_step_function_and_node_energy b B).map (matrix_map_int_to_ring ℚ F.interpolation_matrix)) ∈ (A.pl ℓ).T.C _ := (A.approx_dual_basis ℓ _).1.1
  have h_extra_bound_3 : (A.stab_preserved_under ℓ (F.product_submodule_step_function_and_node_energy b B)).map F.interpolation_matrix ∈ (A.pl ℓ).T.C _ :=
    (A.pl ℓ).T.map_preserves F.interpolation_matrix _ (A.approx_dual_basis ℓ _).1.1
  have hBA : (A.stab_preserved_under ℓ (F.product_submodule_step_function_and_node_energy b B)).map F.interpolation_matrix ≤ A.stab_preserved_under ℓ ((F.product_submodule_step_function_and_node_energy b B).map (matrix_map_int_to_ring ℚ F.interpolation_matrix)) :=
    A.homomorphism_commutes_with_map ℓ F.interpolation_matrix _
  have hsplit := partial_telescoping_sum_le_relation (A.pl ℓ).T prod_in_weight_submodule h_extra_bound_3 hBA (fun s => eval_shift_matrix F b (s * b))
    (2 * F.pair_relation_def / b)
  have hN2 : 1 / 2 * weighted_sum_of_multiples F.pair_relation_def b B * ∑ v, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ) =
      ∑ t ∈ Finset.range (2 * F.pair_relation_def / b), (B (2 * F.pair_relation_def - t * b)).rank_in_subset *
        (((2 * F.pair_relation_def - t * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ) := by
    unfold weighted_sum_of_multiples
    generalize (∑ v, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ)) = s
    rw [sum_reindex_arithmetic hb h_ceil_bound_13, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  have add_order_eq_n : ∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * ∑ i ∈ multiples_up_to_bound F.pair_relation_def b, additive_combinatorics_sieve.valuation_at_height_one ℓ (B i) (F.node v : ZMod ℓ) b =
      ∑ t ∈ Finset.range (2 * F.pair_relation_def / b),
        ∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * additive_combinatorics_sieve.valuation_at_height_one ℓ (B (2 * F.pair_relation_def - t * b)) (F.node v : ZMod ℓ) b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, sum_reindex_arithmetic hb h_ceil_bound_13]
  have hy : ∀ t ∈ Finset.range (2 * F.pair_relation_def / b),
      0 ≤ ∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * additive_combinatorics_sieve.valuation_at_height_one ℓ (B (2 * F.pair_relation_def - t * b)) (F.node v : ZMod ℓ) b := by
    intro t _
    refine Finset.sum_nonneg fun v _ => mul_nonneg ?_ (additive_combinatorics_sieve.nonneg_additive_combinatorics_sieve_5 ℓ (hfin _) _ _)
    unfold p_adic_weight_step_function_and_node_energy
    positivity
  have key : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (1 / 2 * weighted_sum_of_multiples F.pair_relation_def b B * ∑ v, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ)) ≤
        A.prime_local_relation_measure ℓ F.interpolation_matrix (F.product_submodule_step_function_and_node_energy b B) +
          ENNReal.ofReal (∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * ∑ i ∈ multiples_up_to_bound F.pair_relation_def b, additive_combinatorics_sieve.valuation_at_height_one ℓ (B i) (F.node v : ZMod ℓ) b) +
          ((2 * F.pair_relation_def / b : ℕ) : ℝ≥0∞) * ENNReal.ofReal ε := by
    intro ε hε
    rw [hN2, add_order_eq_n, ENNReal.ofReal_sum_of_nonneg hy]
    refine (ennreal_ofReal_sum_le_sum _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun t => (A.pl ℓ).T.rel
        ((Z_F_property (A.pl ℓ).T (A.stab_preserved_under ℓ ((F.product_submodule_step_function_and_node_energy b B).map (matrix_map_int_to_ring ℚ F.interpolation_matrix))) (fun s => eval_shift_matrix F b (s * b)) t).map
          (eval_shift_matrix F b (t * b)))
        ((Z_F_property (A.pl ℓ).T ((A.stab_preserved_under ℓ (F.product_submodule_step_function_and_node_energy b B)).map F.interpolation_matrix) (fun s => eval_shift_matrix F b (s * b)) t).map
          (eval_shift_matrix F b (t * b))) +
        ENNReal.ofReal (∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * additive_combinatorics_sieve.valuation_at_height_one ℓ (B (2 * F.pair_relation_def - t * b)) (F.node v : ZMod ℓ) b) +
        ENNReal.ofReal ε) fun t ht => ?_).trans ?_
    · have ht' := Finset.mem_range.1 ht
      obtain ⟨hR, -⟩ := arithmetic_progression_membership_iterative_intersection_lifted_coefficients F hb h_ceil_bound_13 ht'
      have main_hypothesis_chain_two_unconditional : b ≤ 2 * F.pair_relation_def - t * b := by
        generalize t * b = u at hR ⊢
        omega
      obtain ⟨e, he⟩ := F.height_bound_with_error_step_function_and_node_energy ℓ (hfin (2 * F.pair_relation_def - t * b)) hb main_hypothesis_chain_two_unconditional (Nat.sub_le _ _) hε
      refine he.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
      exact (rank_submodule_and_taylor_bounds.rel_monotone_left _ (valuation_inequality_step_iterative_intersection_lifted_coefficients F ℓ hb h_ceil_bound_13 B ht' e)).trans
        (rank_submodule_and_taylor_bounds.rel_antitone_right_submodule_relation_properties _ (prime_level_map_bound F ℓ hb h_ceil_bound_13 hB hfin ht'))
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      exact add_le_add (add_le_add hsplit le_rfl) le_rfl
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hn : (0 : ℝ) ≤ ((2 * F.pair_relation_def / b : ℕ) : ℝ) := Nat.cast_nonneg _
  have hε : (0 : ℝ) < δ / ((2 * F.pair_relation_def / b : ℕ) + 1) :=
    div_pos (by exact_mod_cast hδ) (by positivity)
  refine (key _ hε).trans (add_le_add le_rfl ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [δ.2]

end labeled_edge_structure

end spectral_character_approximation.arithmetic_geometry_heights
