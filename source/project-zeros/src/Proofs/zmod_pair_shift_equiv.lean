module

public import Proofs.threshold_sieve_construction
public import Proofs.shear_matrix_equidistribution
public import Proofs.tower_map_additivity
public import Proofs.approximation_transfer_2
public import Proofs.product_metric_decomp
public import Proofs.cone_tendsto_product_dist
public import Proofs.pairwise_independence_sum
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.convex_cone_partial_sums
public import Proofs.equidistribution_relabeling
public import Proofs.projection_renaming_subgroup
public import Proofs.normed_cone_structure
public import Proofs.good_regime_eventual_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.approximation_structure_and_tower_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

def up {κ m k : ℕ} (final_assembly_result : k ≤ m) (β : is_norm_on_R2 κ k) : is_norm_on_R2 κ m :=
  (β.1, ⟨β.2, Nat.lt_of_lt_of_le β.2.isLt (Nat.succ_le_succ final_assembly_result)⟩)

section Helpers

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {κ m k Q q' : ℕ} [NeZero Q] [NeZero q']

private def submodule_fst_comap (α : is_norm_on_R2 κ m) (h : (α.2 : ℕ) ≤ k) : is_norm_on_R2 κ k := (α.1, ⟨α.2, Nat.lt_succ_of_le h⟩)

private theorem embedding_up_injective (final_assembly_result : k ≤ m) : Function.Injective (up (κ := κ) final_assembly_result) := by
  intro i j hij
  simp only [up, Prod.mk.injEq, Fin.mk.injEq] at hij
  exact Prod.ext hij.1 (Fin.ext hij.2)

private def bounded_subtype_equiv_smaller (final_assembly_result : k ≤ m) : {α : is_norm_on_R2 κ m // (α.2 : ℕ) ≤ k} ≃ is_norm_on_R2 κ k where
  toFun a := submodule_fst_comap a.1 a.2
  invFun β := ⟨up final_assembly_result β, Nat.lt_succ_iff.mp β.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem injective_reindexing_preserves_property_embedding_reindexing_and_numerical_bounds (final_assembly_result : k ≤ m) {R : product_finite_type → (is_norm_on_R2 κ m → ZMod q')} (hR : uniform_random_variable R) :
    uniform_random_variable fun o β => R o (up final_assembly_result β) := by
  have h := indep_equiv_map hR ((Equiv.piEquivPiSubtypeProd (fun α : is_norm_on_R2 κ m => (α.2 : ℕ) ≤ k)
    fun _ => ZMod q').trans (Equiv.prodCongr (Equiv.arrowCongr (bounded_subtype_equiv_smaller final_assembly_result) (Equiv.refl _)) (Equiv.refl _)))
  exact indep_fst (E' := fun o (a : {α : is_norm_on_R2 κ m // ¬ (α.2 : ℕ) ≤ k}) => R o a.1) h

private def cross_modular_projection (n m : ℕ) (p : ZMod n × ZMod m) : ZMod n := p.1 - ((p.2.val : ℕ) : ZMod n)

private theorem cross_modular_surjective (n m : ℕ) [NeZero n] [NeZero m] : uniform_fiber_cardinality (cross_modular_projection n m) := by
  intro c
  have e : {p : ZMod n × ZMod m // cross_modular_projection n m p = c} ≃ ZMod m :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod n), x), by simp [cross_modular_projection]⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        simp only [cross_modular_projection] at h
        apply Subtype.ext
        apply Prod.ext
        · show c + ((b.val : ℕ) : ZMod n) = a
          rw [← h]; ring
        · rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private def shear_equiv_zmod (n m : ℕ) : ZMod n × ZMod m ≃ ZMod n × ZMod m where
  toFun p := (p.1 - ((p.2.val : ℕ) : ZMod n), p.2)
  invFun p := (p.1 + ((p.2.val : ℕ) : ZMod n), p.2)
  left_inv p := Prod.ext (sub_add_cancel _ _) rfl
  right_inv p := Prod.ext (add_sub_cancel_right _ _) rfl

private theorem mfs_homogeneity {Γ : Type} (Z : product_finite_type → Γ) (c : ℝ≥0) (z : w.A.M.F) : preserves_truncation Z (c • z) = c • preserves_truncation Z z := by
  have hp := projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed Z).1 (fixed_set_of_cocycle_nonempty_closed Z).2 z
  have hp1 : stabilizer_of_coloring Z (preserves_truncation Z z) := hp.1
  have hp2 : inner_product_form z (preserves_truncation Z z) = norm_from_origin (preserves_truncation Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, stabilizer_of_coloring Z u → inner_product_form z u ≤ inner_product_form (preserves_truncation Z z) u := fun u hu => hp.2.2.1 u hu
  refine renaming_stabilizer_and_projections.projection_uniqueness (fixed_set_of_cocycle_nonempty_closed Z).1 (fixed_set_of_cocycle_nonempty_closed Z).2 ((fixed_set_of_cocycle_nonempty_closed Z).1.smul c _ hp1)
    (fun v boolean_component_weight => ?_) ?_
  · rw [normed_smul_metric_space.inner_smul_left_nnreal, normed_smul_metric_space.inner_smul_left_nnreal]
    exact mul_le_mul_of_nonneg_left (hp3 v boolean_component_weight) (NNReal.coe_nonneg c)
  · rw [normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.smul_invariant_dist, hp2]
    exact le_of_eq (by ring)

private theorem mfs_additivity_independent {Γ Δ : Type} {L : product_finite_type → Γ} {L' : product_finite_type → Δ} (existence_n_tau : Indep L L')
    {x y y' : w.A.M.F} (hx : x.step_mean = 0) (hxL : stabilizer_of_coloring L x) (hy : stabilizer_of_coloring L' y) (hy' : stabilizer_of_coloring L' y') :
    (x ⊞₂ y) ⊞₂ y' = x ⊞₂ (y ⊞₂ y') := by
  have i0 : is_nonpositive_on_special_set (0 : w.A.M.F) := zero_norm_implies_special_property (by rw [step_function_structure_entropy_decomposition_determinant.F_map_mean_zero])
  have h_nonpos_midpoint : is_nonpositive_on_special_set (x ⊞₂ 0) := by rw [op_zero_right]; exact zero_norm_implies_special_property hx
  have h := (pythagorean_indep_families (W := w.A.toadmissible_structure_entropy_decomposition_determinant) existence_n_tau (zero_norm_implies_special_property hx) i0 h_nonpos_midpoint hxL (probabilistic_independence_bounds.filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds L) hy hy').2.2
  simpa only [midpoint_zero_left, op_zero_right] using h

private def combine_families_with_correction (lam c' : ℝ≥0) (F : is_norm_on_R2 κ m → approximation_data_field_sieve_construction w (ZMod Q)) (G : is_norm_on_R2 κ k → approximation_data_field_sieve_construction w (ZMod q'))
    (α : is_norm_on_R2 κ m) : approximation_data_field_sieve_construction w (ZMod Q × ZMod q') :=
  if h : (α.2 : ℕ) ≤ k then
    matrix_word_data.add (matrix_word_data.preimage_2 (cross_modular_projection Q q') (cross_modular_surjective Q q') (F α))
      (matrix_word_data.add (matrix_word_data.preimage_2 Prod.snd matrix_word_data.prod_snd_is_valid (approximation_data_field_sieve_construction.scaled_cycle lam))
        (matrix_word_data.preimage_2 Prod.snd matrix_word_data.prod_snd_is_valid (approximation_data_field_sieve_construction.smul c' (G (submodule_fst_comap α h)))))
  else matrix_word_data.preimage_2 Prod.fst matrix_word_data.prod_fst_is_valid (F α)

private theorem approximation_bound_combined (final_assembly_result : k ≤ m) (lam c' : ℝ≥0) {F H : is_norm_on_R2 κ m → approximation_data_field_sieve_construction w (ZMod Q)}
    {G : is_norm_on_R2 κ k → approximation_data_field_sieve_construction w (ZMod q')} {e : is_norm_on_R2 κ m → ℝ}
    (ideal_restriction_norm_bound : ∀ (β : is_norm_on_R2 κ k) (Z : product_finite_type → ZMod Q) (X' : product_finite_type → ZMod q'), uniform_random_variable (fun o => (Z o, X' o)) →
      dist (preserves_truncation Z (((F (up final_assembly_result β)).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G β).Y X') ⊞₂
        lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X')) ((H (up final_assembly_result β)).Y Z) ≤ e (up final_assembly_result β))
    (h_pow_bound_20 : ∀ α : is_norm_on_R2 κ m, k < (α.2 : ℕ) → matrix_word_data.corner_distance_structure (F α) (H α) (e α)) (α : is_norm_on_R2 κ m) :
    matrix_word_data.corner_distance_structure (matrix_word_data.push (combine_families_with_correction lam c' F G α)) (H α) (e α) := by
  intro Z one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨X', hX', h_ae_linear⟩ := exists_independent_rename (ZMod q') one_point_weighted_sum_probabilistic_independence_bounds.1
  have h_subset_4 : uniform_random_variable (shifted_pair Z X') := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨one_point_weighted_sum_probabilistic_independence_bounds, hX', h_ae_linear.symm⟩
  rw [matrix_word_data.push_y_evaluates_component _ Z X' h_subset_4]
  by_cases h : (α.2 : ℕ) ≤ k
  · have hL : uniform_random_variable (shifted_pair (fun o => Z o - ((X' o).val : ZMod Q)) X') := indep_equiv_map h_subset_4 (shear_equiv_zmod Q q')
    obtain ⟨h_lo, -, h_one_le_pow_13⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hL
    have complex_sign_to_zmod2 : (combine_families_with_correction lam c' F G α).Y (shifted_pair Z X') =
        ((F α).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G (submodule_fst_comap α h)).Y X') ⊞₂
          lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' := by
      unfold combine_families_with_correction
      rw [dif_pos h]
      show (F α).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂
        (lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' ⊞₂ c' • (G (submodule_fst_comap α h)).Y X') = _
      rw [op_commutativity (lam • _) (c' • _)]
      exact (mfs_additivity_independent h_one_le_pow_13 ((F α).mean _ h_lo) ((F α).fix _ h_lo)
        ((approximation_data_field_sieve_construction.smul c' (G (submodule_fst_comap α h))).fix X' hX') ((approximation_data_field_sieve_construction.scaled_cycle lam).fix X' hX')).symm
    rw [complex_sign_to_zmod2]
    exact ideal_restriction_norm_bound (submodule_fst_comap α h) Z X' h_subset_4
  · have complex_sign_to_zmod2 : (combine_families_with_correction lam c' F G α).Y (shifted_pair Z X') = (F α).Y Z := by
      unfold combine_families_with_correction
      rw [dif_neg h]
      rfl
    rw [complex_sign_to_zmod2, iterated_step.fixed_point_implies_projection_identity ((F α).fix Z one_point_weighted_sum_probabilistic_independence_bounds)]
    exact h_pow_bound_20 α (by omega) Z one_point_weighted_sum_probabilistic_independence_bounds

private def mfs_y_component_with_correction (final_assembly_result : k ≤ m) (F : is_norm_on_R2 κ m → approximation_data_field_sieve_construction w (ZMod Q)) (X : product_finite_type → is_norm_on_R2 κ m → ZMod Q)
    (R : product_finite_type → is_norm_on_R2 κ m → ZMod q') (α : is_norm_on_R2 κ m) : w.A.M.F :=
  if (α.2 : ℕ) ≤ k then (F α).Y (fun o => X o α - (((R o α).val : ℕ) : ZMod Q)) else (F α).Y fun o => X o α

private def mfs_correction_term (final_assembly_result : k ≤ m) (lam c' : ℝ≥0) (G : is_norm_on_R2 κ k → approximation_data_field_sieve_construction w (ZMod q')) (R : product_finite_type → is_norm_on_R2 κ m → ZMod q')
    (β : is_norm_on_R2 κ k) : w.A.M.F :=
  lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => R o (up final_assembly_result β)) ⊞₂ c' • (G β).Y fun o => R o (up final_assembly_result β)

private def mfs_correction_by_index (final_assembly_result : k ≤ m) (lam c' : ℝ≥0) (G : is_norm_on_R2 κ k → approximation_data_field_sieve_construction w (ZMod q')) (R : product_finite_type → is_norm_on_R2 κ m → ZMod q')
    (α : is_norm_on_R2 κ m) : w.A.M.F :=
  if h : (α.2 : ℕ) ≤ k then mfs_correction_term final_assembly_result lam c' G R (submodule_fst_comap α h) else 0

private theorem block_2 (final_assembly_result : k ≤ m) (c a b lam c' : ℝ≥0) (ha : a = c * lam) (hb : b = c * c')
    (F : is_norm_on_R2 κ m → approximation_data_field_sieve_construction w (ZMod Q)) (G : is_norm_on_R2 κ k → approximation_data_field_sieve_construction w (ZMod q'))
    (X : product_finite_type → is_norm_on_R2 κ m → ZMod Q) (R : product_finite_type → is_norm_on_R2 κ m → ZMod q') (hV : uniform_random_variable fun o α => (X o α, R o α))
    (hU : uniform_random_variable fun o β => R o (up final_assembly_result β)) :
    (matrix_word_data.preimage_2 (product_shift_equiv (κ := κ) (m := m) (k := k) Q q') (matrix_word_data.equiv_is_valid _)
      (pair_module_construction (approximation_data_field_sieve_construction.smul c (approximation_data_field_sieve_construction.iInf_mem_x F)) (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle a) (approximation_data_field_sieve_construction.smul b (approximation_data_field_sieve_construction.iInf_mem_x G))))).Y
        (shifted_pair X fun o β => R o (up final_assembly_result β)) =
      c • (approximation_data_field_sieve_construction.iInf_mem_x (combine_families_with_correction lam c' F G)).Y fun o α => (X o α, R o α) := by
  obtain ⟨deriv_u_eq_one, v_continuous_on⟩ := (indep_pi_iff (E := fun α o => (X o α, R o α))).1 hV
  obtain ⟨map_cast_mul, h_indep_subset⟩ := (indep_pi_iff (E := fun β o => R o (up final_assembly_result β))).1 hU
  have hC := fun α : is_norm_on_R2 κ m => admissible_set_property w.A (fun o => (X o α, R o α))
  have h_galois_scaling : ∀ α, uniform_random_variable fun o => R o α := fun α => pair_independent_snd (deriv_u_eq_one α)
  have h_det_unit : ∀ α, uniform_random_variable fun o => X o α := fun α => indep_fst (deriv_u_eq_one α)
  have h_next_component : ∀ α o, ((((extend_index_set (m := m) k fun β => (((R o (up final_assembly_result β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q) =
      if (α.2 : ℕ) ≤ k then (((R o α).val : ℕ) : ZMod Q) else 0 := by
    intro α o
    unfold extend_index_set
    split_ifs with h
    · exact Int.cast_natCast _
    · exact Int.cast_zero
  have hf : (fun α => (F α).Y fun o => X o α -
      ((((extend_index_set (m := m) k fun β => (((R o (up final_assembly_result β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q)) = mfs_y_component_with_correction final_assembly_result F X R := by
    funext α
    unfold mfs_y_component_with_correction
    split_ifs with h
    · congr 1; funext o; rw [h_next_component, if_pos h]
    · congr 1; funext o; rw [h_next_component, if_neg h, sub_zero]
  have h_f_in_ring : ∀ α, mfs_y_component_with_correction final_assembly_result F X R α ∈ zero_valued_set w.A (fun o => (X o α, R o α)) := by
    intro α
    unfold mfs_y_component_with_correction
    split_ifs with h
    · have hS : uniform_random_variable fun o => cross_modular_projection Q q' (X o α, R o α) :=
        matrix_word_data.composition_preserves_property_predicate_height_bounds (cross_modular_surjective Q q') _ (deriv_u_eq_one α)
      exact ⟨stabilizer_of_coloring.mono ((F α).fix _ hS) (fun ω ω' h => congrArg (cross_modular_projection Q q') h), (F α).mean _ hS⟩
    · exact ⟨stabilizer_of_coloring.mono ((F α).fix _ (h_det_unit α)) (fun ω ω' h => congrArg Prod.fst h), (F α).mean _ (h_det_unit α)⟩
  have h_zero_valued : ∀ α, mfs_correction_by_index final_assembly_result lam c' G R α ∈ zero_valued_set w.A (fun o => (X o α, R o α)) := by
    intro α
    unfold mfs_correction_by_index
    split_ifs with h
    · have h_kernel_bound_2 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => R o α) ∈ zero_valued_set w.A (fun o => (X o α, R o α)) :=
        ⟨stabilizer_of_coloring.mono (W_Z_satisfies_predicate (h_galois_scaling α).1) (fun ω ω' h => congrArg Prod.snd h), matrix_word_data.tow_mean_of_local_zero _ (h_galois_scaling α).1⟩
      have hG : (G (submodule_fst_comap α h)).Y (fun o => R o α) ∈ zero_valued_set w.A (fun o => (X o α, R o α)) :=
        ⟨stabilizer_of_coloring.mono ((G _).fix _ (h_galois_scaling α)) (fun ω ω' h => congrArg Prod.snd h), (G _).mean _ (h_galois_scaling α)⟩
      exact (hC α).box _ ((hC α).smul lam _ h_kernel_bound_2) _ ((hC α).smul c' _ hG)
    · exact ⟨matrix_word_data.zero_fixes_every_X _, matrix_word_data.zero_mean_is_zero⟩
  have h1 : span_of_finset_pairwise Finset.univ (mfs_correction_term final_assembly_result lam c' G R) = span_of_finset_pairwise Finset.univ (mfs_correction_by_index final_assembly_result lam c' G R) := by
    obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family v_continuous_on (x := mfs_correction_by_index final_assembly_result lam c' G R)
      fun α => ⟨zero_norm_implies_special_property (h_zero_valued α).2, (h_zero_valued α).1⟩
    have e1 := injective_reindex_sum hK (mfs_correction_by_index final_assembly_result lam c' G R) hmem (up final_assembly_result) Finset.univ
      fun i _ j _ hij => embedding_up_injective final_assembly_result hij
    have e2 := finset_sum_invariant_on_zero_complement hK (mfs_correction_by_index final_assembly_result lam c' G R) hmem _ Finset.univ (Finset.univ.image (up final_assembly_result)) rfl
      (Finset.subset_univ _) fun α _ hα => by
        unfold mfs_correction_by_index
        rw [dif_neg]
        intro h
        exact hα (Finset.mem_image.2 ⟨submodule_fst_comap α h, Finset.mem_univ _, rfl⟩)
    rw [e2, ← e1]
    congr 1
    funext β
    unfold mfs_correction_by_index
    rw [dif_pos (show ((up final_assembly_result β).2 : ℕ) ≤ k from Nat.lt_succ_iff.mp β.2.isLt)]
    rfl
  have h2 : lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o β => R o (up final_assembly_result β)) ⊞₂
      c' • span_of_finset_pairwise Finset.univ (fun β => (G β).Y fun o => R o (up final_assembly_result β)) = span_of_finset_pairwise Finset.univ (mfs_correction_term final_assembly_result lam c' G R) := by
    have h_main_8 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o β => R o (up final_assembly_result β)) =
        span_of_finset_pairwise Finset.univ fun β => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => R o (up final_assembly_result β) :=
      (product_of_local_spaces w.A h_indep_subset fun β => (map_cast_mul β).1).symm
    rw [h_main_8, probabilistic_independence_bounds.scalar_mul_sum_commutes, probabilistic_independence_bounds.scalar_mul_sum_commutes]
    exact (product_dist_and_shift w.A h_indep_subset
      (fun β => (admissible_set_property w.A _).smul lam _ ⟨W_Z_satisfies_predicate (map_cast_mul β).1, matrix_word_data.tow_mean_of_local_zero _ (map_cast_mul β).1⟩)
      (fun β => (admissible_set_property w.A _).smul c' _ ⟨(G β).fix _ (map_cast_mul β), (G β).mean _ (map_cast_mul β)⟩)).2
  have h3 := (product_dist_and_shift w.A v_continuous_on h_f_in_ring h_zero_valued).2
  have h4 : (fun α => mfs_y_component_with_correction final_assembly_result F X R α ⊞₂ mfs_correction_by_index final_assembly_result lam c' G R α) =
      fun α => (combine_families_with_correction lam c' F G α).Y fun o => (X o α, R o α) := by
    funext α
    unfold mfs_y_component_with_correction mfs_correction_by_index combine_families_with_correction
    split_ifs with h
    · rfl
    · rw [op_zero_right]; rfl
  show c • span_of_finset_pairwise Finset.univ (fun α => (F α).Y fun o => X o α -
      ((((extend_index_set (m := m) k fun β => (((R o (up final_assembly_result β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q)) ⊞₂
      (a • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o β => R o (up final_assembly_result β)) ⊞₂
        b • span_of_finset_pairwise Finset.univ (fun β => (G β).Y fun o => R o (up final_assembly_result β))) = _
  rw [hf, ha, hb, mul_smul, mul_smul, ← smul_dist_add, ← smul_dist_add, h2, h1, h3, h4]
  rfl

end Helpers

theorem main_approximation_theorem_approximation_structure_and_tower_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (final_assembly_result : k ≤ m)
    (c a b lam c' : ℝ≥0) (ha : a = c * lam) (hb : b = c * c')
    {F H : is_norm_on_R2 κ m → approximation_data_field_sieve_construction w (ZMod Q)} {G : is_norm_on_R2 κ k → approximation_data_field_sieve_construction w (ZMod q')} {e : is_norm_on_R2 κ m → ℝ} (he : ∀ α, 0 ≤ e α)
    (ideal_restriction_norm_bound : ∀ (β : is_norm_on_R2 κ k) (Z : product_finite_type → ZMod Q) (X' : product_finite_type → ZMod q'), uniform_random_variable (fun o => (Z o, X' o)) →
      dist (preserves_truncation Z (((F (up final_assembly_result β)).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G β).Y X') ⊞₂
        lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X')) ((H (up final_assembly_result β)).Y Z) ≤ e (up final_assembly_result β))
    (h_pow_bound_20 : ∀ α : is_norm_on_R2 κ m, k < (α.2 : ℕ) → matrix_word_data.corner_distance_structure (F α) (H α) (e α)) :
    matrix_word_data.corner_distance_structure (pushforward_via_equiv (approximation_data_field_sieve_construction.smul c (approximation_data_field_sieve_construction.iInf_mem_x F)) (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle a) (approximation_data_field_sieve_construction.smul b (approximation_data_field_sieve_construction.iInf_mem_x G))))
      (approximation_data_field_sieve_construction.smul c (approximation_data_field_sieve_construction.iInf_mem_x H)) (c * √(∑ α, e α ^ 2)) := by
  have hN := matrix_word_data.corner_distance_structure.smul c (matrix_word_data.corner_distance_structure.iInf_mem_x fun α => approximation_bound_combined (F := F) (H := H) (G := G) final_assembly_result lam c' ideal_restriction_norm_bound h_pow_bound_20 α)
  intro X hX
  obtain ⟨R, hR, h_ae_linear⟩ := exists_independent_rename (is_norm_on_R2 κ m → ZMod q') hX.1
  have hXR : uniform_random_variable (shifted_pair X R) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hR, h_ae_linear.symm⟩
  have hV : uniform_random_variable fun o α => (X o α, R o α) := indep_equiv_map hXR matrix_word_data.pi_prod_distrib
  have hU := injective_reindexing_preserves_property_embedding_reindexing_and_numerical_bounds final_assembly_result hR
  have h_x_le_u : uniform_random_variable (shifted_pair X fun o β => R o (up final_assembly_result β)) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hU, Indep.mono h_ae_linear.symm (fun _ _ h => h) fun ω ω' h => by simp only [h]⟩
  have complex_sign_to_zmod2 : (pushforward_via_equiv (approximation_data_field_sieve_construction.smul c (approximation_data_field_sieve_construction.iInf_mem_x F)) (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle a) (approximation_data_field_sieve_construction.smul b (approximation_data_field_sieve_construction.iInf_mem_x G)))).Y X =
      ((approximation_data_field_sieve_construction.iInf_mem_x fun α => matrix_word_data.push (combine_families_with_correction lam c' F G α)).smul c).Y X := by
    show (matrix_word_data.push _).Y X = c • (approximation_data_field_sieve_construction.iInf_mem_x fun α => matrix_word_data.push (combine_families_with_correction lam c' F G α)).Y X
    rw [matrix_word_data.push_y_evaluates_component _ X _ h_x_le_u, block_2 final_assembly_result c a b lam c' ha hb F G X R hV hU, mfs_homogeneity,
      ← matrix_word_data.push_product_commutes (combine_families_with_correction lam c' F G) X hX, matrix_word_data.push_y_evaluates_component _ X R hXR]
    rfl
  rw [complex_sign_to_zmod2]
  exact hN X hX

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.approximation_structure_and_tower_bounds
