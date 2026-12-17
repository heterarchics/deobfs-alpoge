import Proofs.ennreal_cardinality_normalization

open Filter Topology
open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant matroid_structure_entropy_decomposition_determinant_4

section Closed
variable (T : ring_like_structure_on_relation) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

theorem ring_like_structure_on_relation.flat_equiv_preserves_C {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {X : T.Sub κ}
    (hX : X ∈ T.C κ) : X.preimage_2 (ite_choice ℤ e) ∈ T.C ι := by
  classical
  rw [← Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (reindex_matrix_mul_symm e) (by simpa using reindex_matrix_mul_symm e.symm)]
  exact T.map_preserves _ X hX

def flat_preimage_sublattice (ι : Type) [Fintype ι] : Sublattice ((T.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) where
  carrier := {A | flat A ∈ T.C (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (T.C _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (T.C _).infClosed hA hB

def flat_symm_composition (t : ℝ) {ι : Type} [Fintype ι] (A : (T.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) : (T.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι :=
  flat.symm (T.nat_poly_bound_growth_bound_predicates t (flat A))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem mem_iff_flat_mem_algebraic_number_theory_minkowski_2 {A : (T.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι} : A ∈ flat_preimage_sublattice T n ι ↔ flat A ∈ T.C (ι × n) := Iff.rfl

omit [DecidableEq n] [Nonempty n] in
theorem flat_of_smul_eq_smul_flat (t : ℝ) (A : (T.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) : flat (flat_symm_composition T n t A) = T.nat_poly_bound_growth_bound_predicates t (flat A) :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem flat_pow_eq_smul_pow (t : ℝ) (ι : Type) [Fintype ι] :
    flat (flat_symm_composition T n t ((flat_sub_lift n T.o).pow ι)) = T.nat_poly_bound_growth_bound_predicates t (T.o.pow (ι × n)) := by
  rw [flat_of_smul_eq_smul_flat, flat_pow_eq_pow]

omit [DecidableEq n] [Nonempty n] in
theorem le_closure_of_mem (ι : Type) [Fintype ι] : flat_lattice_sublattice T.toadmissible_lattice_structure_entropy_decomposition_determinant_3 n ι ≤ flat_preimage_sublattice T n ι :=
  fun _ hA => T.pointwise_bound _ hA

omit [DecidableEq n] [Nonempty n] in
theorem bot_mem_collection (ι : Type) [Fintype ι] : ⊥ ∈ flat_preimage_sublattice T n ι := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_2, OrderIso.map_bot]
  exact T.bot_mem' _

omit [DecidableEq n] [Nonempty n] in
theorem map_mem_of_mem_x (t : Matrix κ ι ℤ) (A : (T.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) (hA : A ∈ flat_preimage_sublattice T n ι) :
    A.map t ∈ flat_preimage_sublattice T n κ := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_2, flat_map_eq]
  exact T.map_preserves _ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem inf_comap_mem (t : Matrix κ ι ℤ) (A : (T.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) (hA : A ∈ flat_preimage_sublattice T n ι)
    (B : (T.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub κ) (hB : B ∈ flat_preimage_sublattice T n κ) : A ⊓ B.preimage_2 t ∈ flat_preimage_sublattice T n ι := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_2, OrderIso.map_inf, flat_comap_eq]
  exact T.inf_map_2 _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem coprod_mem (A : (T.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) (hA : A ∈ flat_preimage_sublattice T n ι) (B : (T.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub κ)
    (hB : B ∈ flat_preimage_sublattice T n κ) : A.sum_submodule B ∈ flat_preimage_sublattice T n (ι ⊕ κ) := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_2, flat_tensor_commutes]
  exact ring_like_structure_on_relation.flat_equiv_preserves_C T _ (T.sum_submodule_mem_2 _ hA _ hB)

omit [DecidableEq n] [Nonempty n] in
theorem smul_mem_algebraic_number_theory_minkowski (t : ℝ) (A : (T.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) (hA : A ∈ flat_preimage_sublattice T n ι) :
    flat_symm_composition T n t A ∈ flat_preimage_sublattice T n ι := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_2, flat_of_smul_eq_smul_flat]
  exact T.power_in_span t _ hA

omit [DecidableEq n] [Nonempty n] in
theorem smul_neg_symm (t : ℝ) (A : flat_lattice_sublattice T.toadmissible_lattice_structure_entropy_decomposition_determinant_3 n ι) :
    flat_symm_composition T n t A.1 = (shift_action_algebraic_number_theory_minkowski T.toadmissible_lattice_structure_entropy_decomposition_determinant_3 n (-t) ι A).1 := flat.injective <| by
  rw [flat_of_smul_eq_smul_flat, shift_action_flat_eq]
  exact T.h_power_shift t ⟨flat A.1, A.2⟩

omit [DecidableEq n] [Nonempty n] in
theorem smul_le_self (t : ℝ) (ht : 0 ≤ t) (A : (T.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) (hA : A ∈ flat_preimage_sublattice T n ι) :
    flat_symm_composition T n t A ≤ A := by
  rw [← flat.le_iff_le, flat_of_smul_eq_smul_flat]
  exact T.infl_bound_via t ht _ hA

omit [DecidableEq n] [Nonempty n] in
theorem smul_sup_pow_identity (t φ : ℝ) (A : (T.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) (hA : A ∈ flat_preimage_sublattice T n ι) :
    flat_symm_composition T n t A ⊔ flat_symm_composition T n φ ((flat_sub_lift n T.o).pow ι) =
      flat_symm_composition T n t (A ⊔ flat_symm_composition T n (φ - t) ((flat_sub_lift n T.o).pow ι)) := flat.injective <| by
  rw [OrderIso.map_sup, flat_of_smul_eq_smul_flat, flat_pow_eq_smul_pow, flat_of_smul_eq_smul_flat, OrderIso.map_sup, flat_pow_eq_smul_pow]
  exact T.join_shift t φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem sup_smul_pow_in_closure (φ : ℝ) (A : (T.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) (hA : A ∈ flat_preimage_sublattice T n ι) :
    A ⊔ flat_symm_composition T n φ ((flat_sub_lift n T.o).pow ι) ∈ flat_lattice_sublattice T.toadmissible_lattice_structure_entropy_decomposition_determinant_3 n ι := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_3, OrderIso.map_sup, flat_pow_eq_smul_pow]
  exact T.sup_power_mem φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem distance_sup_iSup (A : (T.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) (hA : A ∈ flat_preimage_sublattice T n ι) (B : (T.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι)
    (hB : B ∈ flat_preimage_sublattice T n ι) : normalized_flat_relation T.tostrict_complete_distance n A B = ⨆ φ : ℕ, normalized_flat_relation T.tostrict_complete_distance n
      (A ⊔ B ⊔ flat_symm_composition T n φ ((flat_sub_lift n T.o).pow ι)) (B ⊔ flat_symm_composition T n φ ((flat_sub_lift n T.o).pow ι)) := by
  simp only [normalized_flat_relation, OrderIso.map_sup, flat_pow_eq_smul_pow]
  rw [← ENNReal.iSup_div, T.rel_pow_join_formula _ hA _ hB]

omit [DecidableEq n] [Nonempty n] in
theorem exists_limit_of_chain (A : ℕ → (T.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) (hA : ∀ k, A k ∈ flat_lattice_sublattice T.toadmissible_lattice_structure_entropy_decomposition_determinant_3 n ι)
    (h : ∀ k, A k = A (k + 1) ⊔ flat_symm_composition T n k ((flat_sub_lift n T.o).pow ι)) :
    ∃ B ∈ flat_preimage_sublattice T n ι, ∀ k : ℕ, B ⊔ flat_symm_composition T n k ((flat_sub_lift n T.o).pow ι) = A k := by
  obtain ⟨B, hB, hk⟩ := T.limit (fun k => flat (A k)) hA fun k => by
    rw [h k, OrderIso.map_sup, flat_pow_eq_smul_pow]
  refine ⟨flat.symm B, by rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_2, OrderIso.apply_symm_apply]; exact hB, fun k => flat.injective ?_⟩
  rw [OrderIso.map_sup, OrderIso.apply_symm_apply, flat_pow_eq_smul_pow]
  exact hk k

omit [DecidableEq n] in
theorem distance_symm_tendsto_zero (A : (T.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) (hA : A ∈ flat_lattice_sublattice T.toadmissible_lattice_structure_entropy_decomposition_determinant_3 n ι) :
    Tendsto (fun φ : ℝ => normalized_flat_relation T.tostrict_complete_distance n A (flat_symm_composition T n (-φ) ((flat_sub_lift n T.o).pow ι)) +
      normalized_flat_relation T.tostrict_complete_distance n (flat_symm_composition T n φ ((flat_sub_lift n T.o).pow ι)) A) atTop (𝓝 0) := by
  simp only [normalized_flat_relation, flat_pow_eq_smul_pow, ← ENNReal.add_div]
  exact (div_card_D_tendsto_zero (n := n)).2 (T.tails _ hA)

def ring_like_structure_on_relation.exists_homomorphism_with_evaluation_property : ring_like_structure_on_relation where
  toadmissible_lattice_structure_entropy_decomposition_determinant_3 := admissible_lattice_structure_entropy_decomposition_determinant_3.exists_homomorphism_with_evaluation_property T.toadmissible_lattice_structure_entropy_decomposition_determinant_3 n
  C := flat_preimage_sublattice T n
  pointwise_bound := le_closure_of_mem T n
  bot_mem' := bot_mem_collection T n
  map_preserves := fun {_ _} [_] [_] t A hA => map_mem_of_mem_x T n t A hA
  inf_map_2 := fun {_ _} [_] [_] t A hA B hB => inf_comap_mem T n t A hA B hB
  sum_submodule_mem_2 := fun {_ _} [_] [_] A hA B hB => coprod_mem T n A hA B hB
  nat_poly_bound_growth_bound_predicates := flat_symm_composition T n
  power_in_span := fun t {_} [_] A hA => smul_mem_algebraic_number_theory_minkowski T n t A hA
  h_power_shift := fun t {_} [_] A => smul_neg_symm T n t A
  infl_bound_via := fun t ht {_} [_] A hA => smul_le_self T n t ht A hA
  join_shift := fun t φ {_} [_] A hA => smul_sup_pow_identity T n t φ A hA
  sup_power_mem := fun φ {_} [_] A hA => sup_smul_pow_in_closure T n φ A hA
  rel_pow_join_formula := fun {_} [_] A hA B hB => distance_sup_iSup T n A hA B hB
  limit := fun {_} [_] A hA h => exists_limit_of_chain T n A hA h
  tails := fun {_} [_] A hA => distance_symm_tendsto_zero T n A hA

def ring_like_structure_on_relation.construct_adic_completion_instance : tensor_extension_data T (ring_like_structure_on_relation.exists_homomorphism_with_evaluation_property T n) n where
  e _ _ := flat
  map t S := by rw [kron_map_equals_block_diagonal]; exact flat_map_eq t S
  comap t S := by rw [kron_map_equals_block_diagonal]; exact flat_comap_eq t S
  rel S S' := ennreal_mul_div_card_cancel _
  o ι _ := flat_pow_eq_pow ι
  mem _ := Iff.rfl
  nat_poly_bound_growth_bound_predicates t _ _ S := flat_of_smul_eq_smul_flat T n t S
end Closed

theorem existence_of_equivariant_transfer_algebraic_number_theory_minkowski_2 : existence_of_equivariant_transfer_algebraic_number_theory_minkowski_3 := fun T n _ _ _ => ⟨ring_like_structure_on_relation.exists_homomorphism_with_evaluation_property T n, ⟨ring_like_structure_on_relation.construct_adic_completion_instance T n⟩⟩

end bounded_height_framework.algebraic_number_theory_minkowski
