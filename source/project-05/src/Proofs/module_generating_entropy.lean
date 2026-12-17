module

public import Proofs.block_matrix_distance_bounds
public import Proofs.modular_law_relations

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace entropy_decomposition_determinant
namespace entropy_matrix_height_bounds
open adelic_structure matroid_structure_entropy_decomposition_determinant_2.Sub Matrix
variable {A : adelic_structure} (d : entropy_structure A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀ : A.M.Sub ι} {S' : A.M.Sub ι'} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}

theorem is_gen_inter_with_span (h₀ : A.sub_module_closure_inductive S₀) (hU : A.sub_module_closure_inductive U) : A.sub_module_closure_inductive (S₀ ⊓ U.reindex_T t) := vanishing_inter h₀ (vanishing_map_backward t hU)

theorem inter_map_eq (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) : (S₀ ⊓ U.reindex_T t).map t = U := by
  rw [sub_map_inf_comap, ht, top_inf_eq]

theorem distance_bound_with_log_correction (h₀ : A.sub_module_closure_inductive S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.sub_module_closure_inductive U) {q : ℚ} (hq : 0 < q)
    (hn : matrix_bounded_by_entropy_decomposition_determinant t q) : |d.entropy_with_trivial_index S₀ t U - (d.entropy_adjusted_by_matrix S₀ t - d.entropy_adjusted_by_matrix (sub_equiv_congr S₀ U) (fromCols t (q • 1)) +
      finite_strict_complete_distance.log_cubed_bound U * Real.log q)| ≤ 3 * entropy_bound_m (2 * Fintype.card ι + 1) := by
  classical
  set K := sub_equiv_congr S₀ U ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (fromCols t (q • (1 : Matrix Unit Unit ℚ))) ⊥ with h_k_def_2
  have hK : A.sub_module_closure_inductive K := meet_column_space_preserves_property (vanishing_product h₀ hU) _
  have hq' : (0 : ℝ) < q := Rat.cast_pos.2 hq
  have mem_iff_zero_ht : ∀ {x}, x ∈ K.1 ↔ ((fun i => x (.inl i)) ∈ S₀.1 ∧ (fun k => x (.inr k)) ∈ U.1) ∧
      base_tag_true A.M.W t (fun i => x (.inl i)) = -q • fun k => x (.inr k) := by
    intro x
    simp only [h_k_def_2, mem_submodule_inf_iff, mem_sub_sup, mem_sub_comap, mem_submodule_bot_iff, matrix_toLin_fromCols, matrix_toLin_smul_apply, mulVec_one_x, neg_smul,
      eq_neg_iff_add_eq_zero]
  have fst : K.map (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ)) ≤ S₀ ⊓ U.reindex_T t := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨ha, hu⟩, e⟩ := mem_iff_zero_ht.1 hx
    rw [matrix_toLin_fromCols, mulVec_one_x, mulVec_zero_2, add_zero]
    exact ⟨ha, mem_sub_comap.2 (e ▸ U.1.smul_mem _ hu)⟩
  have graph : (S₀ ⊓ U.reindex_T t).map (fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t)) ≤ K := by
    rintro _ ⟨a, ha, rfl⟩
    rw [matrix_toLin_fromRows, mulVec_one_x, matrix_toLin_smul_apply]
    refine mem_iff_zero_ht.2 ⟨⟨ha.1, U.1.smul_mem _ ha.2⟩, ?_⟩
    exact (smul_inv_smul₀ (neg_ne_zero.2 hq.ne') (base_tag_true A.M.W t a)).symm
  have e₁ : fromCols t (0 : Matrix Unit Unit ℚ) = t * fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ) := by
    rw [mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
  have e₂ : t = fromCols t (0 : Matrix Unit Unit ℚ) * fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t) := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.zero_mul, add_zero]
  have image : K.map (fromCols t (0 : Matrix Unit Unit ℚ)) = (S₀ ⊓ U.reindex_T t).map t := by
    refine le_antisymm ?_ ?_
    · rw [e₁, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map]; exact sub_map_mono t fst
    · exact (congrArg (matroid_structure_entropy_decomposition_determinant_2.Sub.map · _) e₂).trans_le ((matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map _ _ _).symm.trans_le (sub_map_mono _ graph))
  have up := fin_to_finsupp_bounded_degree_polynomial_finiteness_3 d (is_gen_inter_with_span h₀ hU) hK one_pos
    (show matrix_bounded_by_entropy_decomposition_determinant (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ)) 1 by
      rintro k (i | i)
      exacts [identity_matrix_height_bound_entropy_matrix_height_bounds k i, zero_matrix_height_bound k i])
    fst (by rw [← e₁, sub_self, sub_comap_zero]; exact le_top) image
  have down := fin_to_finsupp_bounded_degree_polynomial_finiteness_3 d hK (is_gen_inter_with_span h₀ hU) one_pos
    (show matrix_bounded_by_entropy_decomposition_determinant (fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t)) 1 by
      rintro (k | k) i
      · exact identity_matrix_height_bound_entropy_matrix_height_bounds k i
      · refine height_bound_monotone_entropy_matrix_height_bounds (scalar_mul_height_bound hn _) (le_of_eq ?_) k i
        rw [Rat.cast_inv, abs_inv, Rat.cast_neg, abs_neg, abs_of_pos hq', inv_mul_cancel₀ hq'.ne'])
    graph (by rw [← e₂, sub_self, sub_comap_zero]; exact le_top) image.symm
  have agree : K ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (fromCols t 0 - (-q) • fromCols (0 : Matrix Unit ι ℚ) 1) ⊥ := fun x hx => by
    rw [mem_sub_comap, mem_submodule_bot_iff, matrix_toLin_sub_apply, matrix_toLin_smul_apply, matrix_toLin_fromCols, matrix_toLin_fromCols, mulVec_zero_2, mulVec_zero_2, mulVec_one_x, add_zero,
      zero_add, (mem_iff_zero_ht.1 hx).2, sub_self]
  have snd : K.map (fromCols (0 : Matrix Unit ι ℚ) 1) = U := by
    rw [← submodule_map_smul_matrix_eq (neg_ne_zero.2 hq.ne').isUnit, ← inter_map_eq ht U, ← image]
    refine sub_ext_iff_mem fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := mem_submodule_bot_iff.1 (mem_sub_comap.1 (agree hx))
    rw [matrix_toLin_sub_apply, sub_eq_zero] at this
    rw [this]
  have scale := d.d_congruence_mod_kernel hK agree
  have plus := d.d_column_concatenation_formula h₀ hU t (q • 1) (ht ▸ le_top)
  rw [d.degree_rational_scaling hK _ (neg_ne_zero.2 hq.ne'), snd, Rat.cast_neg, abs_neg, abs_of_pos hq'] at scale
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, Fintype.card_unit] at up down
  rw [← add_assoc, ← two_mul] at up
  rw [add_right_comm (Fintype.card ι), ← two_mul] at down
  rw [entropy_structure.entropy_with_trivial_index, abs_le, plus]
  constructor <;> linarith

theorem height_comparison_with_map (h₀ : A.sub_module_closure_inductive S₀) (hS' : A.sub_module_closure_inductive S') {t' : Matrix Unit ι' ℚ} {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : matrix_bounded_by_entropy_decomposition_determinant g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀) (h₂ : S' ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (t' - q • (t * g)) ⊥) :
    d.entropy_adjusted_by_matrix S' t' ≤ d.entropy_with_trivial_index S₀ t (S'.map t') + finite_strict_complete_distance.log_cubed_bound (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * entropy_bound_m (Fintype.card ι + Fintype.card ι') := by
  have image : (S'.map g).map t = S'.map t' := by
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ← submodule_map_smul_matrix_eq hq.isUnit]
    refine sub_ext_iff_mem fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := mem_submodule_bot_iff.1 (mem_sub_comap.1 (h₂ hx))
    rw [matrix_toLin_sub_apply, sub_eq_zero] at this
    rw [this]
  have le : S'.map g ≤ S₀ ⊓ (S'.map t').reindex_T t := le_inf h₁ (submodule_map_le_comap_iff.1 image.le)
  have image' : (S₀ ⊓ (S'.map t').reindex_T t).map t = S'.map t' :=
    le_antisymm (submodule_map_le_comap_iff.2 inf_le_right) (image.ge.trans (sub_map_mono t le))
  have hX := is_gen_inter_with_span (t := t) h₀ (vanishing_map_forward t' hS')
  have := fin_to_finsupp_bounded_degree_polynomial_finiteness_3 d hX hS' (t := q • t) (t' := t') one_pos hg le (by rwa [Matrix.smul_mul])
    (by rw [submodule_map_smul_matrix_eq hq.isUnit, image'])
  rwa [d.degree_rational_scaling hX t hq, image', Real.log_one, mul_zero, add_zero] at this

theorem prime_level_join_relation [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.prime_local_relation_measure ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (sub_equiv_congr X X') =
      (A.pl ℓ).T.rel (A.map_stab ℓ (X ⊔ X')) (A.map_stab ℓ X ⊔ A.map_stab ℓ X') := by
  have cast : matrix_map_int_to_ring ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = fromCols 1 1 := by
    ext k (i | i) <;> simp [one_apply]
  rw [prime_local_relation_measure, cast, A.sub_module_cond, sub_map_fromCols, sub_map_fromCols, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one,
    matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

theorem submodular_inequality_with_prime_weighted_term [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (h : mapped_sub s (X ⊓ X') = mapped_sub s X ⊓ mapped_sub s X') :
    A.prime_local_relation_measure ℓ s X + A.prime_local_relation_measure ℓ s X' + A.prime_local_relation_measure ℓ (fromCols (1 : Matrix κ κ ℤ) 1) (sub_equiv_congr (mapped_sub s X) (mapped_sub s X')) ≤
      A.prime_local_relation_measure ℓ s (X ⊔ X') + A.prime_local_relation_measure ℓ s (X ⊓ X') + A.prime_local_relation_measure ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (sub_equiv_congr X X') := by
  set T := (A.pl ℓ).T.todistance_structure_entropy_decomposition_determinant
  have val_add_lattice := T.rel_modular_law_pair (A.base_change_map_commute ℓ s X) (A.base_change_map_commute ℓ s X')
  have meet : T.rel (A.map_stab ℓ (mapped_sub s X) ⊓ A.map_stab ℓ (mapped_sub s X')) ((A.map_stab ℓ X).map s ⊓ (A.map_stab ℓ X').map s) ≤
      A.prime_local_relation_measure ℓ s (X ⊓ X') := by
    rw [← lattice_map_inf, ← h, prime_local_relation_measure, lattice_map_inf ℓ X X']
    exact T.rel_antimono_right _ (sub_map_inf_le _ _ _)
  have join : T.rel (A.map_stab ℓ (mapped_sub s X ⊔ mapped_sub s X')) (A.map_stab ℓ (mapped_sub s X) ⊔ A.map_stab ℓ (mapped_sub s X')) +
      T.rel (A.map_stab ℓ (mapped_sub s X) ⊔ A.map_stab ℓ (mapped_sub s X')) ((A.map_stab ℓ X).map s ⊔ (A.map_stab ℓ X').map s) ≤
      A.prime_local_relation_measure ℓ s (X ⊔ X') + T.rel (A.map_stab ℓ (X ⊔ X')) (A.map_stab ℓ X ⊔ A.map_stab ℓ X') := by
    rw [← T.rel_add (sup_le_sup (A.base_change_map_commute ℓ s X) (A.base_change_map_commute ℓ s X'))
      (sup_le ((A.map_stab ℓ).mono le_sup_left) ((A.map_stab ℓ).mono le_sup_right)), ← matroid_structure_entropy_decomposition_determinant_2.Sub.map_sup_2, ← matroid_structure_entropy_decomposition_determinant_2.Sub.map_sup_2]
    exact (T.rel_triangle_inequality_modular_lattice_metric_3 _ ((A.map_stab ℓ (X ⊔ X')).map s) _).trans (add_le_add_right (T.rel_le_of_monotone_val_preserving _ _ _) _)
  rw [prime_level_join_relation, prime_level_join_relation, show A.prime_local_relation_measure ℓ s X + A.prime_local_relation_measure ℓ s X' = _ from val_add_lattice, add_right_comm,
    add_right_comm (A.prime_local_relation_measure _ _ _)]
  exact add_le_add ((add_comm _ _).trans_le join) meet

include d in
theorem submodular_inequality_with_prime_sum [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι} (hX : A.sub_module_closure_inductive X)
    (hX' : A.sub_module_closure_inductive X') (h : mapped_sub s (X ⊓ X') = mapped_sub s X ⊓ mapped_sub s X') :
    A.galois_action_hom s X + A.galois_action_hom s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_join_defect ℓ (mapped_sub s X) (mapped_sub s X') ≤
      A.galois_action_hom s (X ⊔ X') + A.galois_action_hom s (X ⊓ X') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_join_defect ℓ X X' := by
  have sum : A.total_log_prime_weighted_measure s X + A.total_log_prime_weighted_measure s X' + A.total_log_prime_weighted_measure (fromCols (1 : Matrix κ κ ℤ) 1) (sub_equiv_congr (mapped_sub s X) (mapped_sub s X')) ≤
      A.total_log_prime_weighted_measure s (X ⊔ X') + A.total_log_prime_weighted_measure s (X ⊓ X') + A.total_log_prime_weighted_measure (fromCols (1 : Matrix ι ι ℤ) 1) (sub_equiv_congr X X') := by
    simp only [total_log_prime_weighted_measure, ← ENNReal.tsum_add, ← mul_add]
    exact ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right (submodular_inequality_with_prime_weighted_term ℓ s h) _
  have f₁ := d.summable s X hX
  have f₂ := d.summable s X' hX'
  have f₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) 1) _
    (vanishing_product (vanishing_map_forward (matrix_map_int_to_ring ℚ s) hX) (vanishing_map_forward (matrix_map_int_to_ring ℚ s) hX'))
  have f₄ := d.summable s _ (vanishing_sup hX hX')
  have f₅ := d.summable s _ (vanishing_inter hX hX')
  have f₆ := d.summable (fromCols (1 : Matrix ι ι ℤ) 1) _ (vanishing_product hX hX')
  have := ENNReal.toReal_mono (by finiteness) sum
  rw [ENNReal.toReal_add (by finiteness) f₃, ENNReal.toReal_add f₁ f₂, ENNReal.toReal_add (by finiteness) f₆,
    ENNReal.toReal_add f₄ f₅, ← volume_to_real_of_finite f₁, ← volume_to_real_of_finite f₂, ← volume_to_real_of_finite f₃, ← volume_to_real_of_finite f₄, ← volume_to_real_of_finite f₅, ← volume_to_real_of_finite f₆] at this
  simpa only [adic_val_eq_smith_invariant_identity, galois_action_hom] using this

theorem pushforward_map_identity (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : mapped_sub (clear_denominators_matrix t) X = X.map t := by
  rw [mapped_sub, scale_by_denominator, submodule_map_smul_matrix_eq (IsUnit.mk0 _ (by exact_mod_cast (denom_positive t).ne'))]

theorem degree_and_height_decomposition (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.entropy_with_trivial_index S₀ t U + d.deg U = d.deg (S₀ ⊓ U.reindex_T t) - d.deg (S₀ ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥) +
      A.galois_action_hom (clear_denominators_matrix t) (S₀ ⊓ U.reindex_T t) - finite_strict_complete_distance.log_cubed_bound U * Real.log (product_of_denominators_entropy_decomposition_determinant t) := by
  have existence_of_differentiable_determinant_function : psi_bot_comap (clear_denominators_matrix t) (S₀ ⊓ U.reindex_T t) = S₀ ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥ := by
    rw [psi_bot_comap, scale_by_denominator, submodule_comap_smul_matrix_eq (IsUnit.mk0 _ (by exact_mod_cast (denom_positive t).ne')), inf_assoc,
      ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_inf, inf_bot_eq]
  rw [entropy_structure.entropy_with_trivial_index, entropy_structure.entropy_adjusted_by_matrix, entropy_structure.atom_2, existence_of_differentiable_determinant_function, pushforward_map_identity, inter_map_eq ht]
  ring

theorem height_submodularity (h₀ : A.sub_module_closure_inductive S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.sub_module_closure_inductive U) (hU' : A.sub_module_closure_inductive U') :
    (d.entropy_with_trivial_index S₀ t U + d.deg U) + (d.entropy_with_trivial_index S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_join_defect ℓ U U' -
      4 * Fintype.card ι ≤ (d.entropy_with_trivial_index S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.entropy_with_trivial_index S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have meet : S₀ ⊓ (U ⊓ U').reindex_T t = (S₀ ⊓ U.reindex_T t) ⊓ (S₀ ⊓ U'.reindex_T t) := by
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_inf, inf_inf_distrib_left]
  have join : S₀ ⊓ (U ⊔ U').reindex_T t = (S₀ ⊓ U.reindex_T t) ⊔ (S₀ ⊓ U'.reindex_T t) := by
    have hle : (S₀ ⊓ U.reindex_T t) ⊔ (S₀ ⊓ U'.reindex_T t) ≤ S₀ := sup_le inf_le_left inf_le_left
    have hK : matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥ ⊓ S₀ ≤ (S₀ ⊓ U.reindex_T t) ⊔ (S₀ ⊓ U'.reindex_T t) :=
      le_sup_of_le_left (le_inf inf_le_right (inf_le_of_left_le (sub_comap_mono t bot_le)))
    conv_lhs => rw [← inter_map_eq ht U, ← inter_map_eq ht U', ← matroid_structure_entropy_decomposition_determinant_2.Sub.map_sup_2, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_map, inf_comm,
      sup_inf_assoc_of_le _ hle, sup_eq_left.2 hK]
  have val_add_lattice := submodular_inequality_with_prime_sum d (clear_denominators_matrix t) (is_gen_inter_with_span (t := t) h₀ hU) (is_gen_inter_with_span (t := t) h₀ hU')
    (by rw [← meet, pushforward_map_identity, pushforward_map_identity, pushforward_map_identity, inter_map_eq ht, inter_map_eq ht, inter_map_eq ht])
  have sup := d.deg_submodular_inequality (is_gen_inter_with_span (t := t) h₀ hU) (is_gen_inter_with_span (t := t) h₀ hU')
  have log_cubed_bound := congrArg (· * Real.log (product_of_denominators_entropy_decomposition_determinant t)) (finite_strict_complete_distance.modular_law U U')
  rw [pushforward_map_identity, pushforward_map_identity, inter_map_eq ht, inter_map_eq ht] at val_add_lattice
  simp only [degree_and_height_decomposition d ht, meet, join]
  linarith

end entropy_matrix_height_bounds
end entropy_decomposition_determinant
