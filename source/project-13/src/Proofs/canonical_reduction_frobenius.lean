import Proofs.lattice_galois_extension
import Proofs.minkowski_scalar_tower
import Proofs.block_diagonal_determinant
import Proofs.ideal_power_principal
import Proofs.valuation_product_formula

namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant

theorem matrix_power_invariance (A : adelic_structure) (P : Nat.Primes) :
    ∃ r : reduction_map_structure A.toadmissible_structure_entropy_decomposition_determinant (A.T_structure_bundle P) (algebraic_closure_zmod P), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι (algebraic_closure_zmod P)) (S : A.M.Sub ι),
      finite_strict_complete_distance.log_cubed_bound (M := r.res.M) ((r.red S).map (t.map fun x => x ^ (P : ℕ))) =
          finite_strict_complete_distance.log_cubed_bound (M := r.res.M) ((r.red S).map t) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r, hr⟩ := base_change_frobenius_invariant_reduction (K' := algebraic_closure_zmod P)
      (base_change_reduction (ZMod P) (extract_prime_component A P))
  exact ⟨r, fun t S => by simpa only [ZMod.card] using hr t S⟩

noncomputable def choose_reduction_algebraic_number_theory_minkowski_3 (A : adelic_structure) (P : Nat.Primes) :
    reduction_map_structure A.toadmissible_structure_entropy_decomposition_determinant (A.T_structure_bundle P) (algebraic_closure_zmod P) :=
  (matrix_power_invariance A P).choose

noncomputable def _root_.entropy_decomposition_determinant.adelic_structure.mk_canonical_reduction (A : adelic_structure) : adelic_structure :=
  { A with
    res := fun P => (choose_reduction_algebraic_number_theory_minkowski_3 A P).res
    red := fun P => (choose_reduction_algebraic_number_theory_minkowski_3 A P).red
    sub_module_map_compat := fun P => (choose_reduction_algebraic_number_theory_minkowski_3 A P).sub_module_map_compat
    projection_commutes_with_F_embedding := fun P => (choose_reduction_algebraic_number_theory_minkowski_3 A P).projection_commutes_with_F_embedding
    group_action_submodule_compat := fun P => (choose_reduction_algebraic_number_theory_minkowski_3 A P).group_action_submodule_compat
    preserves_sum_submodule := fun P => (choose_reduction_algebraic_number_theory_minkowski_3 A P).preserves_sum_submodule
    transfer_map_matrix_compatibility := fun P => (choose_reduction_algebraic_number_theory_minkowski_3 A P).transfer_map_matrix_compatibility }

theorem canonical_reduction_satisfies_property (A : adelic_structure) : frobenius_map_preserves_rank A.mk_canonical_reduction :=
  fun P _ _ _ _ t S => (matrix_power_invariance A P).choose_spec t S

def _root_.entropy_decomposition_determinant.entropy_structure.mk_canonical_reduction {A : adelic_structure} (d : entropy_structure A) : entropy_structure A.mk_canonical_reduction :=
  { d with }

theorem frobenius_rank_preservation_exists : exists_frobenius_map_preserves_rank_algebraic_number_theory_minkowski_2 :=
  fun ⟨A⟩ => ⟨A.mk_canonical_reduction, canonical_reduction_satisfies_property A⟩

end bounded_height_framework.algebraic_number_theory_minkowski

section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant matroid_structure_entropy_decomposition_determinant_2

section Closed
variable (T : ring_like_structure_on_relation) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

theorem ring_like_structure_on_relation.flat_equiv_preserves_C {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {X : T.Sub κ}
    (hX : X ∈ T.C κ) : X.reindex_T (if_then_pick ℤ e) ∈ T.C ι := by
  classical
  rw [← Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 (reindex_matrix_mul_symm e) (by simpa using reindex_matrix_mul_symm e.symm)]
  exact T.map_preserves _ X hX

def flat_preimage_sublattice (ι : Type) [Fintype ι] : Sublattice ((T.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) where
  carrier := {A | flat A ∈ T.C (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (T.C _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (T.C _).infClosed hA hB

def flat_symm_composition (t : ℝ) {ι : Type} [Fintype ι] (A : (T.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) : (T.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι :=
  flat.symm (T.power_2 t (flat A))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem mem_iff_flat_mem_algebraic_number_theory_minkowski_2 {A : (T.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι} : A ∈ flat_preimage_sublattice T n ι ↔ flat A ∈ T.C (ι × n) := Iff.rfl

omit [DecidableEq n] [Nonempty n] in
theorem flat_commutes_with_shift (t : ℝ) (A : (T.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) : flat (flat_symm_composition T n t A) =
    T.power_2 t (flat A) :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem flat_pow_eq_smul_pow (t : ℝ) (ι : Type) [Fintype ι] :
    flat (flat_symm_composition T n t ((submodule_unit_lift n T.o).pow ι)) = T.power_2 t (T.o.pow (ι × n)) := by
  rw [flat_commutes_with_shift, flat_pow_eq_pow]

omit [DecidableEq n] [Nonempty n] in
theorem le_closure_of_mem (ι : Type) [Fintype ι] : flat_lattice_sublattice T.tonorm_structure_entropy_decomposition_determinant n ι ≤ flat_preimage_sublattice T n ι :=
  fun _ hA => T.pointwise_bound _ hA

omit [DecidableEq n] [Nonempty n] in
theorem bot_mem_collection (ι : Type) [Fintype ι] : ⊥ ∈ flat_preimage_sublattice T n ι := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_2, OrderIso.map_bot]
  exact T.bot_mem' _

omit [DecidableEq n] [Nonempty n] in
theorem map_mem_of_mem_x (t : Matrix κ ι ℤ) (A : (T.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) (hA : A ∈ flat_preimage_sublattice T n ι) :
    A.map t ∈ flat_preimage_sublattice T n κ := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_2, flat_map_compat]
  exact T.map_preserves _ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem inf_comap_mem (t : Matrix κ ι ℤ) (A : (T.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) (hA : A ∈ flat_preimage_sublattice T n ι)
    (B : (T.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub κ) (hB : B ∈ flat_preimage_sublattice T n κ) : A ⊓ B.reindex_T t ∈ flat_preimage_sublattice T n ι := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_2, OrderIso.map_inf, flat_comap_compat]
  exact T.inf_map_2 _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem product_of_members_in_sum_type (A : (T.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) (hA : A ∈ flat_preimage_sublattice T n ι)
    (B : (T.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub κ)
    (hB : B ∈ flat_preimage_sublattice T n κ) : A.Sub_sum B ∈ flat_preimage_sublattice T n (ι ⊕ κ) := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_2, flat_preserves_join]
  exact ring_like_structure_on_relation.flat_equiv_preserves_C T _ (T.sum_submodule_mem_2 _ hA _ hB)

omit [DecidableEq n] [Nonempty n] in
theorem smul_mem_algebraic_number_theory_minkowski (t : ℝ) (A : (T.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) (hA : A ∈ flat_preimage_sublattice T n ι) :
    flat_symm_composition T n t A ∈ flat_preimage_sublattice T n ι := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_2, flat_commutes_with_shift]
  exact T.power_in_span t _ hA

omit [DecidableEq n] [Nonempty n] in
theorem smul_neg_symm (t : ℝ) (A : flat_lattice_sublattice T.tonorm_structure_entropy_decomposition_determinant n ι) :
    flat_symm_composition T n t A.1 = (shift_action_algebraic_number_theory_minkowski T.tonorm_structure_entropy_decomposition_determinant n (-t) ι A).1 := flat.injective <| by
  rw [flat_commutes_with_shift, shift_action_flat_eq]
  exact T.h_power_shift t ⟨flat A.1, A.2⟩

omit [DecidableEq n] [Nonempty n] in
theorem smul_le_self (t : ℝ) (ht : 0 ≤ t) (A : (T.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) (hA : A ∈ flat_preimage_sublattice T n ι) :
    flat_symm_composition T n t A ≤ A := by
  rw [← flat.le_iff_le, flat_commutes_with_shift]
  exact T.infl_bound_via t ht _ hA

omit [DecidableEq n] [Nonempty n] in
theorem shift_sup_decomposition_algebraic_number_theory_minkowski (t φ : ℝ) (A : (T.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) (hA : A ∈ flat_preimage_sublattice T n ι) :
    flat_symm_composition T n t A ⊔ flat_symm_composition T n φ ((submodule_unit_lift n T.o).pow ι) =
      flat_symm_composition T n t (A ⊔ flat_symm_composition T n (φ - t) ((submodule_unit_lift n T.o).pow ι)) := flat.injective <| by
  rw [OrderIso.map_sup, flat_commutes_with_shift, flat_pow_eq_smul_pow, flat_commutes_with_shift, OrderIso.map_sup,
      flat_pow_eq_smul_pow]
  exact T.shift_sup_decomposition_filtration_submodule_transfer_2 t φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem sup_smul_pow_in_closure (φ : ℝ) (A : (T.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) (hA : A ∈ flat_preimage_sublattice T n ι) :
    A ⊔ flat_symm_composition T n φ ((submodule_unit_lift n T.o).pow ι) ∈ flat_lattice_sublattice T.tonorm_structure_entropy_decomposition_determinant n ι := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_3, OrderIso.map_sup, flat_pow_eq_smul_pow]
  exact T.sup_power_mem φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem pairing_as_supremum_of_shifted_joins (A : (T.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) (hA : A ∈ flat_preimage_sublattice T n ι)
    (B : (T.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι)
    (hB : B ∈ flat_preimage_sublattice T n ι) : normalized_flat_relation T.tostrict_complete_distance n A B = ⨆ φ : ℕ, normalized_flat_relation T.tostrict_complete_distance n
      (A ⊔ B ⊔ flat_symm_composition T n φ ((submodule_unit_lift n T.o).pow ι))
          (B ⊔ flat_symm_composition T n φ ((submodule_unit_lift n T.o).pow ι)) := by
  simp only [normalized_flat_relation, OrderIso.map_sup, flat_pow_eq_smul_pow]
  rw [← ENNReal.iSup_div, T.relation_power_formula _ hA _ hB]

omit [DecidableEq n] [Nonempty n] in
theorem existence_of_limit_member (A : ℕ → (T.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) (hA : ∀ k, A k ∈ flat_lattice_sublattice T.tonorm_structure_entropy_decomposition_determinant n ι)
    (h : ∀ k, A k = A (k + 1) ⊔ flat_symm_composition T n k ((submodule_unit_lift n T.o).pow ι)) :
    ∃ B ∈ flat_preimage_sublattice T n ι, ∀ k : ℕ, B ⊔ flat_symm_composition T n k ((submodule_unit_lift n T.o).pow ι) = A k := by
  obtain ⟨B, hB, hk⟩ := T.limit (fun k => flat (A k)) hA fun k => by
    rw [h k, OrderIso.map_sup, flat_pow_eq_smul_pow]
  refine ⟨flat.symm B, by rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_2, OrderIso.apply_symm_apply]; exact hB, fun k =>
      flat.injective ?_⟩
  rw [OrderIso.map_sup, OrderIso.apply_symm_apply, flat_pow_eq_smul_pow]
  exact hk k

omit [DecidableEq n] in
theorem distance_symm_tendsto_zero (A : (T.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) (hA : A ∈ flat_lattice_sublattice T.tonorm_structure_entropy_decomposition_determinant n ι) :
    Tendsto (fun φ : ℝ => normalized_flat_relation T.tostrict_complete_distance n A (flat_symm_composition T n (-φ) ((submodule_unit_lift n T.o).pow ι)) +
      normalized_flat_relation T.tostrict_complete_distance n (flat_symm_composition T n φ ((submodule_unit_lift n T.o).pow ι)) A) atTop (𝓝 0) := by
  simp only [normalized_flat_relation, flat_pow_eq_smul_pow, ← ENNReal.add_div]
  exact (tendsto_div_card_iff_tendsto_zero (n := n)).2 (T.tails _ hA)

def ring_like_structure_on_relation.column_weight : ring_like_structure_on_relation where
  tonorm_structure_entropy_decomposition_determinant := norm_structure_entropy_decomposition_determinant.column_weight T.tonorm_structure_entropy_decomposition_determinant n
  C := flat_preimage_sublattice T n
  pointwise_bound := le_closure_of_mem T n
  bot_mem' := bot_mem_collection T n
  map_preserves := fun {_ _} [_] [_] t A hA => map_mem_of_mem_x T n t A hA
  inf_map_2 := fun {_ _} [_] [_] t A hA B hB => inf_comap_mem T n t A hA B hB
  sum_submodule_mem_2 := fun {_ _} [_] [_] A hA B hB => product_of_members_in_sum_type T n A hA B hB
  power_2 := flat_symm_composition T n
  power_in_span := fun t {_} [_] A hA => smul_mem_algebraic_number_theory_minkowski T n t A hA
  h_power_shift := fun t {_} [_] A => smul_neg_symm T n t A
  infl_bound_via := fun t ht {_} [_] A hA => smul_le_self T n t ht A hA
  shift_sup_decomposition_filtration_submodule_transfer_2 := fun t φ {_} [_] A hA => shift_sup_decomposition_algebraic_number_theory_minkowski T n t φ A hA
  sup_power_mem := fun φ {_} [_] A hA => sup_smul_pow_in_closure T n φ A hA
  relation_power_formula := fun {_} [_] A hA B hB => pairing_as_supremum_of_shifted_joins T n A hA B hB
  limit := fun {_} [_] A hA h => existence_of_limit_member T n A hA h
  tails := fun {_} [_] A hA => distance_symm_tendsto_zero T n A hA

def ring_like_structure_on_relation.construct_adic_completion_instance : lattice_homomorphism_data T (ring_like_structure_on_relation.column_weight T n) n where
  e _ _ := flat
  map t S := by rw [kron_map_equals_block_diagonal]; exact flat_map_compat t S
  comap t S := by rw [kron_map_equals_block_diagonal]; exact flat_comap_compat t S
  rel S S' := ennreal_mul_div_card_cancel _
  o ι _ := flat_pow_eq_pow ι
  mem _ := Iff.rfl
  power_2 t _ _ S := flat_commutes_with_shift T n t S
end Closed

theorem existence_of_equivariant_transfer_algebraic_number_theory_minkowski_2 : existence_of_equivariant_transfer_algebraic_number_theory_minkowski_3 := fun T n _ _ _ => ⟨ring_like_structure_on_relation.column_weight T n, ⟨ring_like_structure_on_relation.construct_adic_completion_instance T n⟩⟩

end bounded_height_framework.algebraic_number_theory_minkowski

end

end

section

open entropy_decomposition_determinant
open scoped ENNReal

namespace bounded_height_framework.algebraic_number_theory_minkowski

private theorem block_matrix_map_f {ι κ : Type} (n : Type) [DecidableEq n] (f : κ → ι) :
    scalar_block_matrix_algebraic_number_theory_minkowski_3 n (if_then_pick ℤ f) = if_then_pick ℤ (Prod.map f id : κ × n → ι × n) := by
  classical
  ext k i
  obtain ⟨k, j⟩ := k
  obtain ⟨i, j'⟩ := i
  by_cases hj : j = j' <;> by_cases hi : i =
      f k <;> simp [scalar_block_matrix_algebraic_number_theory_minkowski_3, if_then_pick, Prod.ext_iff, hj, hi, eq_comm]

private theorem meet_of_inl_inr_via_sum_prod_distrib {M : matroid_structure_entropy_decomposition_determinant_2 ℤ} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) :
    X.reindex_T (scalar_block_matrix_algebraic_number_theory_minkowski_3 n (if_then_pick ℤ Sum.inl)) ⊓ Y.reindex_T (scalar_block_matrix_algebraic_number_theory_minkowski_3 n (if_then_pick ℤ Sum.inr)) =
      (X.Sub_sum Y).map (if_then_pick ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [block_matrix_map_f, block_matrix_map_f]
  ext y
  simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_inf_carrier, Submodule.mem_inf, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_of_linearMap_mem,
      matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y ∘ (Equiv.sumProdDistrib ι κ n).symm, ⟨h1, h2⟩, funext fun p => by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩

section Power
variable {T T' : ring_like_structure_on_relation} {n : Type} [Fintype n] [DecidableEq n] (h : lattice_homomorphism_data T T' n)
  (a : T.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant))

private def equiv_submodule_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {ι : Type} [Fintype ι] (S : T'.Sub ι) : T'.Sub ι :=
  (h.e ι).symm (a.app g (h.e ι S))

private theorem equiv_submodule_action_roundtrip (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {ι : Type} [Fintype ι] (S : T'.Sub ι) :
    h.e ι (equiv_submodule_action h a g S) = a.app g (h.e ι S) :=
  (h.e ι).apply_symm_apply _

private theorem e_decompose_sum {ι κ : Type} [Fintype ι] [Fintype κ] (S : T'.Sub ι) (B : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.Sub_sum B) = ((h.e ι S).Sub_sum (h.e κ B)).map
        (if_then_pick ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_prod_eq_inf_map, OrderIso.map_inf, h.comap, h.comap, meet_of_inl_inr_via_sum_prod_distrib]

end Power

theorem main_theorem_4 : lattice_homomorphism_galois_compatible := by
  intro T T' n _ _ _ h a
  have card : (Fintype.card n : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hC : ∀ {ι : Type} [Fintype ι] {S : T'.Sub ι}, S ∈ T'.C ι → h.e ι S ∈ T.C (ι × n) :=
    fun hS => (h.mem _).1 hS
  refine ⟨{
    app := equiv_submodule_action h a
    mem := ?_, one := ?_, mul := ?_, rel := ?_, o := ?_, sup := ?_, map := ?_, inf_map_2 := ?_,
    Sub_sum := ?_, power_2 := ?_ }, fun g ι _ S => equiv_submodule_action_roundtrip h a g S⟩
  · intro g ι _ S hS
    exact (h.mem _).2 (by rw [equiv_submodule_action_roundtrip]; exact a.mem g _ (hC hS))
  · intro ι _ S hS
    apply (h.e ι).injective
    rw [equiv_submodule_action_roundtrip, a.one _ (hC hS)]
  · intro g k ι _ S hS
    apply (h.e ι).injective
    simp only [equiv_submodule_action_roundtrip]
    exact a.mul g k _ (hC hS)
  · intro g ι _ S hS S' hS'
    have e := h.rel (equiv_submodule_action h a g S) (equiv_submodule_action h a g S')
    rw [equiv_submodule_action_roundtrip, equiv_submodule_action_roundtrip, a.rel g _ (hC hS) _ (hC hS'), ← h.rel S S'] at e
    exact (ENNReal.mul_right_inj card (ENNReal.natCast_ne_top _)).1 e
  · intro g ι _
    apply (h.e ι).injective
    rw [equiv_submodule_action_roundtrip, h.o, a.o]
  · intro g ι _ S hS S' hS'
    apply (h.e ι).injective
    simp only [equiv_submodule_action_roundtrip, OrderIso.map_sup]
    exact a.sup g _ (hC hS) _ (hC hS')
  · intro g ι κ _ _ t S hS
    apply (h.e κ).injective
    simp only [equiv_submodule_action_roundtrip, h.map]
    exact a.map g _ _ (hC hS)
  · intro g ι κ _ _ t S hS B hB
    apply (h.e ι).injective
    simp only [equiv_submodule_action_roundtrip, OrderIso.map_inf, h.comap]
    exact a.inf_map_2 g _ _ (hC hS) _ (hC hB)
  · intro g ι κ _ _ S hS B hB
    apply (h.e (ι ⊕ κ)).injective
    simp only [equiv_submodule_action_roundtrip, e_decompose_sum]
    rw [a.map g _ _ (T.sum_submodule_mem_2 _ (hC hS) _ (hC hB)), a.Sub_sum g _ (hC hS) _ (hC hB)]
  · intro g t ι _ S hS
    apply (h.e ι).injective
    simp only [equiv_submodule_action_roundtrip, h.power_2]
    exact a.power_2 g t _ (hC hS)

end bounded_height_framework.algebraic_number_theory_minkowski

end

namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

section
variable {A : adelic_structure} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : number_field_lattice_compatibility A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

private theorem valuation_vanishes_when_not_divisible (p : Nat.Primes) {x : 𝓞 𝔽} {m : ℤ} (hx : x ≠ 0) (hm : m ≠ 0)
    (pm_intertwining : ¬ ((p : ℕ) : ℤ) ∣ m) (hxm : x ∣ (m : 𝓞 𝔽)) :
        A.local_relation_at_prime p (integer_matrix_rep_of_integral_element ω ι x) (E.st.e ι S) = 0 := by
  obtain ⟨y, hy⟩ := hxm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hy
    exact hm hy
  have h := valuation_additive_on_products_algebraic_number_theory_minkowski E S p hx hy0
  rw [← hy, valuation_of_integer_embedding_algebraic_number_theory_minkowski E S p hm, padicValInt.eq_zero_of_not_dvd pm_intertwining] at h
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
  exact (add_eq_zero.1 h.symm).1

private theorem valuation_of_power_is_linear (p : Nat.Primes) {x : 𝓞 𝔽} (hx : x ≠ 0) (k : ℕ) :
    A.local_relation_at_prime p (integer_matrix_rep_of_integral_element ω ι (x ^ k)) (E.st.e ι S) =
        k * A.local_relation_at_prime p (integer_matrix_rep_of_integral_element ω ι x) (E.st.e ι S) := by
  induction k with
  | zero =>
    have h := valuation_of_integer_embedding_algebraic_number_theory_minkowski E S p (q := 1) one_ne_zero
    simpa using h
  | succ k ih =>
    rw [pow_succ, valuation_additive_on_products_algebraic_number_theory_minkowski E S p (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
end

theorem reduction_preserves_generating_set_algebraic_number_theory_minkowski_2 : reduction_preserves_generating_set_algebraic_number_theory_minkowski_3 := by
  intro char feasible_set_def A 𝔽 _ _ ω E ℓ ι _ _ S a hS ha
  show A.local_relation_at_prime ℓ (integer_matrix_rep_of_integral_element ω ι a) (E.st.e ι S) = _
  have hw : A.sub_module_closure_inductive (E.st.e ι S) := (feasible_set_def A 𝔽 ω E).1 ι S hS
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have moller_character_formula : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  have h_log_pos_2 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨h, M, α, β, m, hh, hab, hα, hm, h_p_adic_exp, hβ⟩ := prime_factorization_decomposition (ℓ : ℕ) hℓ ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, zero_mul])
  have beta_ne_zero : β ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, mul_zero])
  have tβ := valuation_vanishes_when_not_divisible E S ℓ beta_ne_zero hm h_p_adic_exp hβ
  have h_pow_ne_zero : ((ℓ : ℕ) : ℤ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have h_dvd : α ∣ ((((ℓ : ℕ) : ℤ) ^ M : ℤ) : 𝓞 𝔽) := by
    push_cast
    exact hα
  have tα : ∀ p : Nat.Primes, p ≠ ℓ → A.local_relation_at_prime p (integer_matrix_rep_of_integral_element ω ι α) (E.st.e ι S) = 0 := by
    intro p hp
    refine valuation_vanishes_when_not_divisible E S p hα0 h_pow_ne_zero ?_ h_dvd
    intro hdvd
    have h' : (p : ℕ) ∣ (ℓ : ℕ) ^ M := by exact_mod_cast hdvd
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).1 (p.2.dvd_of_dvd_pow h')))
  have norm_dives_pow : Algebra.norm ℤ α ∣ ((ℓ : ℕ) : ℤ) ^ (M * finrank ℚ 𝔽) := by
    obtain ⟨γ, hγ⟩ := h_dvd
    refine ⟨Algebra.norm ℤ γ, ?_⟩
    rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
        RingOfIntegers.rank,
      pow_mul]
  have h_norm_dvd : (Algebra.norm ℤ α).natAbs ∣ (ℓ : ℕ) ^ (M * finrank ℚ 𝔽) := by
    have := Int.natAbs_dvd_natAbs.2 norm_dives_pow
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 h_norm_dvd
  have h_padic_val : padicValInt (ℓ : ℕ) (Algebra.norm ℤ α) = j := by
    rw [padicValInt, hj, padicValNat.prime_pow]
  have h_norm_abs_eq : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ((ℓ : ℕ) : ℝ) ^ j := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hj]
    push_cast
    rfl
  have h_log_norm_split : normalized_norm α = j * Real.log (ℓ : ℕ) / finrank ℚ 𝔽 := by
    rw [normalized_norm, negation_vector, h_norm_abs_eq, max_eq_right (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)),
        Real.log_pow]
  have hτ := product_formula_valuation E S char hw hα0
  rw [adelic_structure.galois_action_hom, tsum_eq_single ℓ (fun p
      hp => by rw [adelic_structure.smith_invariant_to_real, tα p hp, ENNReal.toReal_zero, mul_zero]),
    adelic_structure.smith_invariant_to_real, h_log_norm_split] at hτ
  have hα' : (A.local_relation_at_prime ℓ (integer_matrix_rep_of_integral_element ω ι α) (E.st.e ι S)).toReal = j * finite_strict_complete_distance.log_cubed_bound S := by
    field_simp at hτ
    nlinarith [hτ]
  have house_pow_le_pow_house := valuation_of_power_is_linear E S ℓ ha h
  rw [hab, valuation_additive_on_products_algebraic_number_theory_minkowski E S ℓ hα0 beta_ne_zero, tβ, add_zero] at house_pow_le_pow_house
  have finrank_eq_2 : (h : ℝ) * (A.local_relation_at_prime ℓ (integer_matrix_rep_of_integral_element ω ι a) (E.st.e ι S)).toReal = j * finite_strict_complete_distance.log_cubed_bound S := by
    rw [← hα', house_pow_le_pow_house, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have h_norm_not_dvd : ¬ ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ β := by
    intro hdvd
    obtain ⟨γ, hγ⟩ := hβ
    have h1 : Algebra.norm ℤ β ∣ m ^ finrank ℚ 𝔽 := by
      refine ⟨Algebra.norm ℤ γ, ?_⟩
      rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
          RingOfIntegers.rank]
    exact h_p_adic_exp ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (hdvd.trans h1))
  have norm_a_ne_zero : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have boolean_component_weight : h * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by
    have e := congrArg (fun z => padicValInt (ℓ : ℕ) (Algebra.norm ℤ z)) hab
    simp only [map_mul, map_pow] at e
    rw [padicValInt.mul (Algebra.norm_ne_zero_iff.2 hα0) (Algebra.norm_ne_zero_iff.2 beta_ne_zero), h_padic_val,
      padicValInt.eq_zero_of_not_dvd h_norm_not_dvd, add_zero, padicValInt, Int.natAbs_pow,
      padicValNat.pow] at e
    rw [← e]
    rfl
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key : (A.local_relation_at_prime ℓ (integer_matrix_rep_of_integral_element ω ι a) (E.st.e ι S)).toReal =
      padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) * finite_strict_complete_distance.log_cubed_bound S := by
    have hv' : (h : ℝ) * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by exact_mod_cast boolean_component_weight
    apply mul_left_cancel₀ hh'.ne'
    rw [finrank_eq_2, ← hv']
    ring
  rw [← key, ENNReal.ofReal_toReal (valuation_finite E S hw ℓ a)]

end bounded_height_framework.algebraic_number_theory_minkowski
