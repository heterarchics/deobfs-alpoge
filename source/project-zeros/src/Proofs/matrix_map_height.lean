module
public import Proofs.submodule_rank_invariance
public import Proofs.basis_matrix_lift_properties
public import Proofs.matrix_submodule_rank_2
public import Proofs.entropy_degree_bounds
public import Proofs.matrix_map_submodule_elimination
public import Proofs.submodule_coloring_predicate
public import Proofs.matrix_vector_submodule_actions
public import Proofs.subspace_sup_rank
public import Proofs.coproduct_index_decomposition

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

section Cut
variable {R O : Type} [CommRing R] [CommRing O] [Module R O] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D R O) (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem matrix_map_submatrix_identity : basis_matrix_lift b ((left_inclusion_matrix κ κ').map (Int.castRingHom O)) =
    ((left_inclusion_matrix (κ × D) (κ' × D)).map (Int.castRingHom R)).submatrix id (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j
  · by_cases hk : j = k <;> by_cases hc : c = a <;> simp [basis_matrix_lift, left_inclusion_matrix, hk, hc, Finsupp.single_apply]
  · simp [basis_matrix_lift, left_inclusion_matrix]

theorem matrix_map_mul_identity : basis_matrix_lift b ((left_inclusion_matrix κ κ').map (Int.castRingHom O)) =
    (left_inclusion_matrix (κ × D) (κ' × D)).map (Int.castRingHom R) * equivalence_permutation_matrix R (Equiv.sumProdDistrib κ κ' D) := by
  rw [matrix_map_submatrix_identity]
  ext x y
  simp [Matrix.mul_apply, equivalence_permutation_matrix]

theorem matrix_map_mul_identity_symm : basis_matrix_lift b ((right_inclusion_matrix κ κ').map (Int.castRingHom O)) =
    equivalence_permutation_matrix R (Equiv.sumProdDistrib κ κ' D).symm * (right_inclusion_matrix (κ × D) (κ' × D)).map (Int.castRingHom R) := by
  ext ⟨j, a⟩ ⟨k, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, c))]
  · rcases j with j | j
    · simp [basis_matrix_lift, right_inclusion_matrix, equivalence_permutation_matrix]
    · by_cases hk : j = k <;> by_cases hc : c = a <;>
        simp [basis_matrix_lift, right_inclusion_matrix, equivalence_permutation_matrix, hk, hc, Finsupp.single_apply, @eq_comm _ k]
  · intro m _ hm
    simp [right_inclusion_matrix, hm]
  · simp

end Cut

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem card_D_positive_measure_house_bounds : (0 : ℝ) < Fintype.card h.D := by
  haveI : Nonempty h.D := h.b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem entropy_multiplicative_identity (n : ℕ) :
    entropy_bound_m (n * Fintype.card h.D) = Fintype.card h.D * (entropy_bound_m n + n * Real.log (Fintype.card h.D)) := by
  have hd := h.card_D_positive_measure_house_bounds
  unfold entropy_bound_m
  push_cast
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show (2 : ℝ) * (n * Fintype.card h.D) = (2 * n) * Fintype.card h.D by ring,
      Real.log_mul (by positivity) hd.ne']
    ring

theorem discriminant_toF_rational {m n : Type} (t : Matrix m n (𝓞 L)) : basis_matrix_lift h.b (toF t) = matrix_map_int_to_ring ℚ (basis_matrix_lift h.ω t) :=
  field_matrix_toF_int_cast_map h.ω h.b h.b_eq t

theorem height_extension_submodule (U : h.A.M.Sub κ) (hU : h.A.sub_module_closure_inductive U) : h.normalized_degree (h.ext κ U) = h.deg.deg U := by
  have hd := h.card_D_positive_measure_house_bounds
  unfold normalized_degree
  rw [h.poly_eq_of_sum_type, h.deg.degree_subprod_eq_sum (fun _ => hU), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem height_top_submodule_zero : h.normalized_degree (⊤ : h.W.M.Sub κ) = 0 := by
  unfold normalized_degree
  rw [map_top, h.deg.degree_top_eq_zero_height_and_prime_bounds_2, zero_div]

theorem height_bot_submodule_zero : h.normalized_degree (⊥ : h.W.M.Sub κ) = 0 := by
  unfold normalized_degree
  rw [map_bot, h.deg.degree_bot_eq_zero_height_and_prime_bounds_2, zero_div]

theorem height_sup_additivity_supremum_rank_additivity (U : κ → h.W.M.Sub Unit) (hU : ∀ j, h.W.sub_module_closure_inductive (U j)) :
    h.normalized_degree (matrix_step_filtration_foundations.singletons_iInf U) = ∑ j, h.normalized_degree (U j) :=
  supremum_rank_additivity.height_sup_additivity_supremum_rank_additivity h U hU

theorem height_summation_inequality (S : h.W.M.Sub (κ ⊕ κ')) (hS : h.W.sub_module_closure_inductive S) :
    h.normalized_degree S + h.A.delta_i (basis_matrix_lift h.ω (tocomputable_with_exp_bound (left_inclusion_matrix κ κ'))) (h.e (κ ⊕ κ') S) / Fintype.card h.D -
        Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.normalized_degree (S.preimage_2 ((right_inclusion_matrix κ κ').map (Int.castRingHom L))) +
        h.normalized_degree (S.map ((left_inclusion_matrix κ κ').map (Int.castRingHom L))) := by
  have hd := h.card_D_positive_measure_house_bounds
  have hw := h.e_of_wide_module_is_full S hS
  have hpq : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β),
      equivalence_permutation_matrix ℚ f * equivalence_permutation_matrix ℚ f.symm = 1 := by
    intro α β _ _ _ _ f
    ext k k'
    simp only [Matrix.mul_apply, equivalence_permutation_matrix, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (f.symm k')]
    · simp [eq_comm]
    · intro i _ hi
      have : f.symm k' ≠ i := fun e => hi e.symm
      simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
    · simp
  set σ := Equiv.sumProdDistrib κ κ' h.D
  set T : h.A.M.Sub (κ × h.D ⊕ κ' × h.D) := matroid_structure_entropy_decomposition_determinant_3.equiv_index σ (h.e (κ ⊕ κ') S) with ht_def
  have hT : h.A.sub_module_closure_inductive T := matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map _ hw
  have key := h.deg.cut T hT
  have e1 : h.deg.deg T = h.deg.deg (h.e (κ ⊕ κ') S) := h.deg.reindex σ _ hw
  have h_continuous_3 : T = (h.e (κ ⊕ κ') S).preimage_2 (equivalence_permutation_matrix ℚ σ.symm) :=
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (hpq σ) (by simpa using hpq σ.symm) _
  have e2 : h.A.delta_i (left_inclusion_matrix (κ × h.D) (κ' × h.D)) T = h.A.delta_i (basis_matrix_lift h.ω (tocomputable_with_exp_bound (left_inclusion_matrix κ κ'))) (h.e (κ ⊕ κ') S) := by
    rw [matrix_map_submatrix_identity h.ω κ κ', ← matrix_word_quotient_entropy.height_submatrix_equiv σ (Equiv.refl _)]
    congr 1
    ext x y
    simp [Matrix.submatrix_apply, σ]
  have eval_rename_sum_inr_eq_aeval_map : h.e κ' (S.preimage_2 ((right_inclusion_matrix κ κ').map (Int.castRingHom L))) = matroid_structure_entropy_decomposition_determinant_3.flat T := by
    rw [h.filter_extension, matrix_map_mul_identity_symm h.b κ κ', h_continuous_3]
    show _ = matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ (right_inclusion_matrix (κ × h.D) (κ' × h.D))) (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (equivalence_permutation_matrix ℚ σ.symm) _)
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose]
    rfl
  have bounded_rational_projection_from_linear_map : h.e κ (S.map ((left_inclusion_matrix κ κ').map (Int.castRingHom L))) = matroid_structure_entropy_decomposition_determinant_3.submodule_map_sum_elim_zero T := by
    rw [h.e_map, matrix_map_mul_identity h.b κ κ', ht_def]
    show _ = matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ (left_inclusion_matrix (κ × h.D) (κ' × h.D))) (matroid_structure_entropy_decomposition_determinant_4.Sub.map (equivalence_permutation_matrix ℚ σ) _)
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
    rfl
  rw [e1, e2] at key
  simp only [Fintype.card_sum, Fintype.card_prod] at key ⊢
  unfold normalized_degree
  rw [eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map]
  rw [show ((Fintype.card κ + Fintype.card κ' : ℕ) : ℝ) * Real.log 2 =
    ((Fintype.card κ * Fintype.card h.D + Fintype.card κ' * Fintype.card h.D : ℕ) : ℝ) * Real.log 2 /
      Fintype.card h.D by push_cast; field_simp]
  rw [← add_div, ← sub_div, ← add_div, div_le_div_iff_of_pos_right hd]
  exact key

theorem height_intersection_inequality (S : h.W.M.Sub κ) (hS : h.W.sub_module_closure_inductive S) (t : Matrix κ' κ (𝓞 L)) {N : ℝ} (hN : 0 < N)
    (ht : matrix_bounded_by_entropy_decomposition_determinant (basis_matrix_lift h.b (toF t)) N) :
    h.normalized_degree S - h.normalized_degree (S ⊓ (⊥ : h.W.M.Sub κ').preimage_2 (toF t)) - h.normalized_degree (S.map (toF t)) +
        h.A.delta_i (basis_matrix_lift h.ω t) (h.e κ S) / Fintype.card h.D ≤
      finite_strict_complete_distance.is_pow_of_succ (S.map (toF t)) * Real.log N + 2 * entropy_bound_m (Fintype.card κ + Fintype.card κ') +
        2 * (Fintype.card κ + Fintype.card κ') * Real.log (Fintype.card h.D) := by
  have hd := h.card_D_positive_measure_house_bounds
  have hw := h.e_of_wide_module_is_full S hS
  have e1 : h.e κ (S ⊓ (⊥ : h.W.M.Sub κ').preimage_2 (toF t)) =
      h.e κ S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ (basis_matrix_lift h.ω t)) ⊥ := by
    rw [map_inf, h.filter_extension, map_bot, h.discriminant_toF_rational]
  have e2 : h.e κ' (S.map (toF t)) = matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ (basis_matrix_lift h.ω t)) (h.e κ S) := by
    rw [h.e_map, h.discriminant_toF_rational]
  have key := h.deg.height_upper_bound_height_and_prime_bounds hw hN ht
  rw [h.discriminant_toF_rational t, h.deg.height_coe_integer_matrix hw] at key
  unfold entropy_structure.lub_value at key
  simp only [matroid_structure_entropy_decomposition_determinant_3.g_S_bound, matroid_structure_entropy_decomposition_determinant_3.psi_bot_comap] at key
  rw [← e1, ← e2, h.log_cubed_map, Fintype.card_prod, Fintype.card_prod, ← add_mul, h.entropy_multiplicative_identity] at key
  unfold normalized_degree
  rw [div_sub_div_same, div_sub_div_same, ← add_div, div_le_iff₀ hd]
  refine key.trans (le_of_eq (by push_cast; ring))

theorem height_sublattice_sum_inequality (S S' : h.W.M.Sub κ) (hS : h.W.sub_module_closure_inductive S) (hS' : h.W.sub_module_closure_inductive S') :
    h.normalized_degree S + h.normalized_degree S' +
        (∑' ℓ : Nat.Primes, Real.log ℓ * h.A.prime_join_defect ℓ (h.e κ S) (h.e κ S')) / Fintype.card h.D -
        4 * Fintype.card κ ≤
      h.normalized_degree (S ⊔ S') + h.normalized_degree (S ⊓ S') := by
  have hd := h.card_D_positive_measure_house_bounds
  have key := h.deg.sup_subspace_bound (h.e_of_wide_module_is_full S hS) (h.e_of_wide_module_is_full S' hS')
  rw [← map_sup, ← map_inf, Fintype.card_prod] at key
  push_cast at key
  unfold normalized_degree
  have F_a_relation := div_le_div_of_nonneg_right key hd.le
  calc _ = (h.deg.deg (h.e κ S) + h.deg.deg (h.e κ S') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * h.A.prime_join_defect ℓ (h.e κ S) (h.e κ S') -
          4 * (Fintype.card κ * Fintype.card h.D)) / Fintype.card h.D := by
        rw [eq_div_iff hd.ne']
        simp only [sub_mul, add_mul, div_mul_cancel₀ _ hd.ne']
        ring
    _ ≤ _ := F_a_relation
    _ = _ := by rw [add_div]

theorem height_image_matrix_lower_bound (alternating_form_structure : h.W.M.Sub κ') (h_analytic_on_ball : h.W.sub_module_closure_inductive alternating_form_structure) (t : Matrix κ' κ (𝓞 L)) {N : ℝ} (hN : 1 ≤ N)
    (ht : matrix_bounded_by_entropy_decomposition_determinant (basis_matrix_lift h.b (toF t)) N) :
    h.normalized_degree alternating_form_structure - (Fintype.card κ' * Real.log N + 3 * entropy_bound_m (Fintype.card κ + 2 * Fintype.card κ') +
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) ≤
      h.normalized_degree (alternating_form_structure.preimage_2 (toF t)) := by
  have hd := h.card_D_positive_measure_house_bounds
  have hw := h.e_of_wide_module_is_full alternating_form_structure h_analytic_on_ball
  have ht' : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (basis_matrix_lift h.ω t)) N := by rw [← h.discriminant_toF_rational]; exact ht
  have hc : h.e κ (alternating_form_structure.preimage_2 (toF t)) = (h.e κ' alternating_form_structure).preimage_2 (matrix_map_int_to_ring ℚ (basis_matrix_lift h.ω t)) := by
    rw [h.filter_extension, h.discriminant_toF_rational]
  have h_zero_locus_prop := h.deg.nonpos _ (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map (matrix_map_int_to_ring ℚ (matrix_submodule_construction.matrix_row_entry (basis_matrix_lift h.ω t)))
    (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_sum_type (matroid_structure_entropy_decomposition_determinant_3.top_submodule_is_good (A := h.A) (ι := κ × h.D)) hw))
  have hm : entropy_bound_m (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      Fintype.card h.D * (entropy_bound_m (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ' : ℕ) * Real.log (Fintype.card h.D)) := by
    rw [show Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
      (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D by ring, h.entropy_multiplicative_identity]
  have key := matrix_submodule_construction.valuation_inequality_with_prime_sum (t := basis_matrix_lift h.ω t) (d := h.deg) (ν := matroid_structure_entropy_decomposition_determinant_3.geometric_data.triv h.A) hw hN ht' ∅
    (Finset.disjoint_empty_left _)
  simp only [h.deg.trivial_degree_equals_deg, matrix_submodule_construction.error_term_def, Finset.sum_empty, matroid_structure_entropy_decomposition_determinant_3.g_S_bound, matroid_structure_entropy_decomposition_determinant_3.add_bounded_sub_properties,
    Fintype.card_prod] at key h_zero_locus_prop
  rw [hm] at key
  push_cast at key
  unfold normalized_degree
  rw [hc, le_div_iff₀ hd, sub_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith [key, h_zero_locus_prop]

theorem prime_sum_height_upper_bound (alternating_form_structure : h.W.M.Sub κ') (h_analytic_on_ball : h.W.sub_module_closure_inductive alternating_form_structure) (t : Matrix κ' κ (𝓞 L)) {N : ℝ}
    (hN : 1 ≤ N) (ht : matrix_bounded_by_entropy_decomposition_determinant (basis_matrix_lift h.b (toF t)) N) (s : Finset Nat.Primes) :
    (∑ ℓ ∈ s, Real.log ℓ * h.A.local_relative_measure ℓ (matrix_submodule_construction.matrix_row_entry (basis_matrix_lift h.ω t)) (matroid_structure_entropy_decomposition_determinant_4.Sub.sum_submodule ⊤ (h.e κ' alternating_form_structure))) /
        Fintype.card h.D ≤
      -h.normalized_degree alternating_form_structure + (Fintype.card κ' * Real.log N + 3 * entropy_bound_m (Fintype.card κ + 2 * Fintype.card κ') +
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) := by
  have hd := h.card_D_positive_measure_house_bounds
  have hw := h.e_of_wide_module_is_full alternating_form_structure h_analytic_on_ball
  have ht' : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (basis_matrix_lift h.ω t)) N := by rw [← h.discriminant_toF_rational]; exact ht
  have hc : h.e κ (alternating_form_structure.preimage_2 (toF t)) = (h.e κ' alternating_form_structure).preimage_2 (matrix_map_int_to_ring ℚ (basis_matrix_lift h.ω t)) := by
    rw [h.filter_extension, h.discriminant_toF_rational]
  have h_zero_locus_prop := h.deg.nonpos _ (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map (matrix_map_int_to_ring ℚ (matrix_submodule_construction.matrix_row_entry (basis_matrix_lift h.ω t)))
    (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_sum_type (matroid_structure_entropy_decomposition_determinant_3.top_submodule_is_good (A := h.A) (ι := κ × h.D)) hw))
  have hm : entropy_bound_m (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      Fintype.card h.D * (entropy_bound_m (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ' : ℕ) * Real.log (Fintype.card h.D)) := by
    rw [show Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
      (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D by ring, h.entropy_multiplicative_identity]
  have h_aeval_eq_submodule := h.deg.nonpos _ (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_preimage (matrix_map_int_to_ring ℚ (basis_matrix_lift h.ω t)) hw)
  have key := matrix_submodule_construction.valuation_inequality_with_prime_sum (t := basis_matrix_lift h.ω t) (d := h.deg) (ν := matroid_structure_entropy_decomposition_determinant_3.geometric_data.triv h.A) hw hN ht' s
    (Finset.disjoint_empty_right _)
  simp only [h.deg.trivial_degree_equals_deg, matrix_submodule_construction.error_term_def, matroid_structure_entropy_decomposition_determinant_3.g_S_bound, matroid_structure_entropy_decomposition_determinant_3.add_bounded_sub_properties, Fintype.card_prod] at key h_zero_locus_prop
  rw [hm] at key
  push_cast at key
  unfold normalized_degree
  rw [div_le_iff₀ hd, add_mul, neg_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith [key, h_zero_locus_prop, h_aeval_eq_submodule]

end Ext

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L) {κ : Type} [Fintype κ]
  [DecidableEq κ]

theorem height_sublattice_sum_inequality_general (S S' : h.W.M.Sub κ) (hS : h.W.sub_module_closure_inductive S) (hS' : h.W.sub_module_closure_inductive S') (s : Finset (place_type_measure_minkowski_constructions L)) :
    h.normalized_degree S + h.normalized_degree S' + ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * ((h.block_diagonal_matrix_house_bound_infrastructure p).prime_join_defect S S').toReal - 4 * Fintype.card κ ≤
      h.normalized_degree (S ⊔ S') + h.normalized_degree (S ⊓ S') := by
  have ceiling_quotient_formula := h.toExt.height_sublattice_sum_inequality S S' hS hS'
  have degree_formula_local_embedding_approximation := basis_equiv_sup_decomposition.weighted_sum_log_bound_basis_equiv_sup_decomposition h S S' hS hS' s
  linarith

end masking_structure

end additive_combinatorics_sieve.Field
