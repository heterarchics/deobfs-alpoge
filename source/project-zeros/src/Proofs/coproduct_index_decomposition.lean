module
public import Proofs.galois_filtration_extension
public import Proofs.basis_matrix_lift_properties
public import Proofs.submodule_pow_filtration
public import Proofs.matrix_map_submodule_elimination
public import Proofs.submodule_coloring_predicate

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace basis_equiv_sup_decomposition

theorem map_sup_from_cols_one {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : M.Sub ι) : (A.sum_submodule B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) = A ⊔ B := by
  rw [filtration_submodule_transfer.coproduct_map_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, Matrix.fromCols_mul_fromRows,
    Matrix.fromCols_mul_fromRows]
  simp

theorem toF_to_from_cols_one {𝔽 O : Type} [Field 𝔽] [CommRing O] [Algebra O 𝔽] {κ : Type} [DecidableEq κ] :
    (toF (tocomputable_with_exp_bound (O := O) (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) : Matrix κ (κ ⊕ κ) 𝔽) =
      Matrix.fromCols (1 : Matrix κ κ 𝔽) 1 := by
  ext i j
  rcases j with j | j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem basis_equiv_sup_via_to {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : finite_strict_complete_distance.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S S' : M.Sub κ) :
    B.prime_join_defect S S' = B.delta_i (tocomputable_with_exp_bound (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.sum_submodule S') := by
  unfold field_bridge_data.prime_join_defect field_bridge_data.delta_i field_bridge_data.entropy_dual_of
  rw [toF_to_from_cols_one, map_sup_from_cols_one, B.sub_module_cond, B.iso_map, OrderIso.apply_symm_apply,
    map_sup_from_cols_one]

theorem equiv_index_product_is_one {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β) :
    equivalence_permutation_matrix ℚ f * equivalence_permutation_matrix ℚ f.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, equivalence_permutation_matrix, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (f.symm k')]
  · simp [eq_comm]
  · intro i _ hi
    have : f.symm k' ≠ i := fun e => hi e.symm
    simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
  · simp

section lifted_state
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem index_sum_inl_prod_distrib : basis_matrix_lift b (ite_choice L (Sum.inl : κ → κ ⊕ κ')) =
    ite_choice ℚ (Sum.inl : κ × D → κ × D ⊕ κ' × D) * equivalence_permutation_matrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl (k, a))]
  · rcases j with j | j
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply]
    · simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix]
  · intro x _ hx
    simp [ite_choice, hx]
  · simp

theorem index_sum_inr_prod_distrib : basis_matrix_lift b (ite_choice L (Sum.inr : κ' → κ ⊕ κ')) =
    ite_choice ℚ (Sum.inr : κ' × D → κ × D ⊕ κ' × D) * equivalence_permutation_matrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, a))]
  · rcases j with j | j
    · simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix]
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply]
  · intro x _ hx
    simp [ite_choice, hx]
  · simp

end lifted_state

theorem basis_change_from_cols_one {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (ω : Module.Basis D ℤ (𝓞 L)) {κ : Type} [Fintype κ] [DecidableEq κ] :
    basis_matrix_lift ω (tocomputable_with_exp_bound (Matrix.fromCols (1 : Matrix κ κ ℤ) 1) : Matrix κ (κ ⊕ κ) (𝓞 L)) =
      (Matrix.fromCols (1 : Matrix (κ × D) (κ × D) ℤ) 1).submatrix id (Equiv.sumProdDistrib κ κ D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j <;> rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
    first
          | simp [basis_matrix_lift, Matrix.one_apply, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [basis_matrix_lift, Matrix.one_apply, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [basis_matrix_lift, Matrix.one_apply, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [basis_matrix_lift, Matrix.one_apply, Finsupp.single_apply]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem equiv_sup_decomposition (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.sum_submodule S') =
      matroid_structure_entropy_decomposition_determinant_3.equiv_index (Equiv.sumProdDistrib κ κ' h.D).symm (matroid_structure_entropy_decomposition_determinant_3.add_bounded_sub_properties (h.e κ S) (h.e κ' S')) := by
  dsimp only [matroid_structure_entropy_decomposition_determinant_3.equiv_index, matroid_structure_entropy_decomposition_determinant_3.add_bounded_sub_properties]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (s := equivalence_permutation_matrix ℚ (Equiv.sumProdDistrib κ κ' h.D))
      (by simpa using equiv_index_product_is_one (Equiv.sumProdDistrib κ κ' h.D).symm)
      (equiv_index_product_is_one (Equiv.sumProdDistrib κ κ' h.D)),
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr, map_inf, h.filter_extension, h.filter_extension, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, index_sum_inl_prod_distrib, index_sum_inr_prod_distrib]

variable (h : masking_structure L) {κ : Type} [Fintype κ] [DecidableEq κ]

theorem weighted_sum_log_bound_basis_equiv_sup_decomposition (S S' : h.W.M.Sub κ) (hS : h.W.sub_module_closure_inductive S) (hS' : h.W.sub_module_closure_inductive S') (s : Finset (place_type_measure_minkowski_constructions L)) :
    ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * ((h.block_diagonal_matrix_house_bound_infrastructure p).prime_join_defect S S').toReal ≤
      (∑' ℓ : Nat.Primes, Real.log ℓ * h.A.prime_join_defect ℓ (h.e κ S) (h.e κ S')) / Fintype.card h.D := by
  classical
  have hd : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have hX : h.A.sub_module_closure_inductive (matroid_structure_entropy_decomposition_determinant_3.add_bounded_sub_properties (h.e κ S) (h.e κ S')) := matroid_structure_entropy_decomposition_determinant_3.good_closed_under_sum_type (h.e_of_wide_module_is_full S hS) (h.e_of_wide_module_is_full S' hS')
  have hfin : h.A.total_log_prime_weighted_measure (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
      (matroid_structure_entropy_decomposition_determinant_3.add_bounded_sub_properties (h.e κ S) (h.e κ S')) ≠ ∞ := h.deg.summable _ _ hX
  have hA : ∀ ℓ : Nat.Primes, h.A.prime_local_relation_measure ℓ (basis_matrix_lift h.ω (tocomputable_with_exp_bound (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)))
      (h.e (κ ⊕ κ) (S.sum_submodule S')) =
        h.A.prime_local_relation_measure ℓ (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1) (matroid_structure_entropy_decomposition_determinant_3.add_bounded_sub_properties (h.e κ S) (h.e κ S')) := by
    intro ℓ
    rw [equiv_sup_decomposition, basis_change_from_cols_one]
    exact matroid_structure_entropy_decomposition_determinant_3.measure_submatrix_equiv_invariant ℓ (Equiv.sumProdDistrib κ κ h.D).symm (Equiv.refl _) _ _
  have hsup : ∀ ℓ : Nat.Primes, h.A.prime_join_defect ℓ (h.e κ S) (h.e κ S') =
      (h.A.prime_local_relation_measure ℓ (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
        (matroid_structure_entropy_decomposition_determinant_3.add_bounded_sub_properties (h.e κ S) (h.e κ S'))).toReal := by
    intro ℓ
    rw [matroid_structure_entropy_decomposition_determinant_3.eq_identity_cols, matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal]
  have last_component_7 : ∀ P : Nat.Primes, ∑ p ∈ s with p.1.P = P, ((h.block_diagonal_matrix_house_bound_infrastructure p).prime_join_defect S S').toReal ≤
      h.A.prime_join_defect P (h.e κ S) (h.e κ S') := by
    intro P
    have hle := h.quadratic_form_expansion_commutator_idempotent_and_matrix_bounds P (s.filter fun p => p.1.P = P) (fun p hp => (Finset.mem_filter.1 hp).2)
      (tocomputable_with_exp_bound (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.sum_submodule S')
    rw [hA] at hle
    have kernel_nonzero_2 := matroid_structure_entropy_decomposition_determinant_3.finite_implies_measure_finite P hfin
    simp only [basis_equiv_sup_via_to]
    rw [hsup, ← ENNReal.toReal_sum]
    · exact ENNReal.toReal_mono kernel_nonzero_2 hle
    · intro p hp
      exact ne_top_of_le_ne_top (ne_top_of_le_ne_top kernel_nonzero_2 hle)
        (Finset.single_le_sum (f := fun p => (h.block_diagonal_matrix_house_bound_infrastructure p).delta_i (tocomputable_with_exp_bound (Matrix.fromCols (1 : Matrix κ κ ℤ) 1))
          (S.sum_submodule S')) (fun _ _ => zero_le) hp)
  have hnn : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * h.A.prime_join_defect ℓ (h.e κ S) (h.e κ S') := fun ℓ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have hsum : Summable fun ℓ : Nat.Primes => Real.log ℓ * h.A.prime_join_defect ℓ (h.e κ S) (h.e κ S') := by
    simpa only [matroid_structure_entropy_decomposition_determinant_3.eq_identity_cols] using matroid_structure_entropy_decomposition_determinant_3.summable_log_primes_times hfin
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : place_type_measure_minkowski_constructions L => p.1.P) (t := s.image fun p => p.1.P)
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  calc _ = ∑ P ∈ s.image (fun p : place_type_measure_minkowski_constructions L => p.1.P),
        Real.log P / Fintype.card h.D * ∑ p ∈ s with p.1.P = P, ((h.block_diagonal_matrix_house_bound_infrastructure p).prime_join_defect S S').toReal := by
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Ext.normalized_log_norm_field_ext_galois_submodule, show Real.log ((p.1.P : ℕ) : ℝ) = Real.log ((P : ℕ) : ℝ) by rw [(Finset.mem_filter.1 hp).2]]
    _ ≤ ∑ P ∈ s.image (fun p : place_type_measure_minkowski_constructions L => p.1.P),
        Real.log P / Fintype.card h.D * h.A.prime_join_defect P (h.e κ S) (h.e κ S') :=
        Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (last_component_7 P)
          (div_nonneg (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)) hd)
    _ = (∑ P ∈ s.image (fun p : place_type_measure_minkowski_constructions L => p.1.P), Real.log P * h.A.prime_join_defect P (h.e κ S) (h.e κ S')) /
        Fintype.card h.D := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ _ := div_le_div_of_nonneg_right (hsum.sum_le_tsum _ fun ℓ _ => hnn ℓ) hd

end basis_equiv_sup_decomposition
end additive_combinatorics_sieve.Field
