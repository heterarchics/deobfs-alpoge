module
public import Proofs.empty_module_placeholder_4
public import Proofs.pow_submodule_relation

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_4.Sub
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem sub_module_scalar_map (q : R) (U : M.Sub Unit) : U.vec_single_of_vanishing (fun _ : Unit => q) = U.map (q • (1 : Matrix Unit Unit R)) := by
  show U.map _ = _
  congr 1
  ext
  simp
theorem one_is_id (U : M.Sub Unit) : U.vec_single_of_vanishing (fun _ : Unit => 1) = U := by rw [sub_module_scalar_map, one_smul, map_one_eq_self]
theorem bool_indexed_sup_decomposition (v : Matrix ρ Bool R) (U : Bool → M.Sub Unit) :
    matrix_image v U = (U false).vec_single_of_vanishing (fun j => v j false) ⊔ (U true).vec_single_of_vanishing fun j => v j true := by
  simp only [matrix_image, Fintype.univ_bool, Finset.sup_insert, Finset.sup_singleton, sup_comm]
theorem one_matrix_is_id (U : M.Sub Unit) : matrix_image (1 : Matrix Unit Unit R) (fun _ => U) = U := by
  simpa [matrix_image] using one_is_id U
theorem from_cols_span_eq_sup (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    matrix_image (fromCols v v') (Sum.elim U U') = matrix_image v U ⊔ matrix_image v' U' := by
  rw [matrix_image, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
theorem span_identity_matrix [DecidableEq ρ] (U : M.Sub Unit) : matrix_image (1 : Matrix ρ ρ R) (fun _ => U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) fun x hx => ?_
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_smul_map_unit.1 hx
    refine mem_sub_pow.2 fun j => ?_
    rcases eq_or_ne j i with rfl | h
    · simpa using hw
    · convert U.1.zero_mem using 1
      funext
      simp [h]
  · have e : x = ∑ i, fun j => (1 : Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Finset.sum_apply, Matrix.one_apply]
    exact e ▸ Submodule.sum_mem _ fun i _ =>
      Finset.le_sup (f := fun i => vec_single_of_vanishing (fun j => (1 : Matrix ρ ρ R) j i) U) (Finset.mem_univ i)
        (mem_smul_map_unit.2 ⟨x i, mem_sub_pow.1 hx i, rfl⟩)
end matroid_structure_entropy_decomposition_determinant_4.Sub

theorem FullRankSubmoduleExpression.transfer_eval_across_family {R : Type} [CommRing R] {A B : Type} {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {U : A → M.Sub Unit}
    {V : B → M.Sub Unit} (h : ∀ a, ∃ e : FullRankSubmoduleExpression R B Unit, e.eval V = U a) {ι : Type} [Fintype ι] (e : FullRankSubmoduleExpression R A ι) :
    ∃ e' : FullRankSubmoduleExpression R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | sum_submodule _ _ ih₁ ih₂ =>
    exact ⟨.sum_submodule ih₁.choose ih₂.choose, by simp only [FullRankSubmoduleExpression.eval, ih₁.choose_spec, ih₂.choose_spec]⟩
  | map t ht _ ih => exact ⟨.map t ht ih.choose, by simp only [FullRankSubmoduleExpression.eval, ih.choose_spec]⟩
  | mixed_transform t _ _ ih₁ ih₂ =>
    exact ⟨.mixed_transform t ih₁.choose ih₂.choose,
      by simp only [FullRankSubmoduleExpression.eval, ih₁.choose_spec, ih₂.choose_spec]⟩

theorem FullRankSubmoduleExpression.exists_eval_eq_sup {R : Type} [CommRing R] {A : Type} {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} (U : A → M.Sub Unit) (a b : A) :
    ∃ e : FullRankSubmoduleExpression R A Unit, e.eval U = U a ⊔ U b := by
  have surj_onto_image : surjective_pair_condition (Matrix.fromCols (1 : Matrix Unit Unit R) (1 : Matrix Unit Unit R)) :=
    ⟨Matrix.fromRows (1 : Matrix Unit Unit R) (0 : Matrix Unit Unit R),
      fun _ _ => by simp [Matrix.fromCols_mul_fromRows]⟩
  refine ⟨.map _ surj_onto_image
     (FullRankSubmoduleExpression.sum_submodule (ι := Unit) (κ := Unit) (.gen a) (.gen b)), ?_⟩
  simp only [FullRankSubmoduleExpression.eval, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]

namespace ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem relation_finite_on_levels (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  admissible_lattice_structure_entropy_decomposition_determinant_3.rel_C_L_finite (N := T.toadmissible_lattice_structure_entropy_decomposition_determinant_3) ⟨S, hS⟩ ⟨S', hS'⟩
theorem rel_toReal_eq_rel (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (S ⊔ S') - T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 S' := by
  rw [admissible_lattice_structure_entropy_decomposition_determinant_3.height_diff_eq_rel_diff_unfolded (N := T.toadmissible_lattice_structure_entropy_decomposition_determinant_3) ⟨S ⊔ S', (T.L ι).sup_mem hS hS'⟩ ⟨S', hS'⟩,
    T.todistance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties, T.rel_zero_of_le le_sup_right, ENNReal.toReal_zero, sub_zero]
theorem weight_antisymm_on_levels (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 S' ≤ T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 S) : S = S' := by
  by_contra ne
  exact not_le.2 (T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.height_strictMono_x ι (lt_of_le_of_ne (a := (⟨S, hS⟩ : T.L ι)) (b := ⟨S', hS'⟩) le
    (ne <| congrArg Subtype.val ·))) h
theorem shift_maps_into_level_set (φ : ℝ) (hS : S ∈ T.C ι) : T.holds_for_small_eta φ S ∈ T.L ι := T.sup_power_mem φ S hS
theorem shift_maps_into_C (φ : ℝ) (hS : S ∈ T.C ι) : T.holds_for_small_eta φ S ∈ T.C ι := T.pointwise_bound ι (shift_maps_into_level_set φ hS)
theorem shift_zero_le_id (φ : ℝ) (S : T.Sub ι) : S ≤ T.holds_for_small_eta φ S := le_sup_left
theorem weight_antitone_in_threshold {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.holds_for_small_eta φ' S ≤ T.holds_for_small_eta φ S :=
  sup_le_sup_left (antitone_in_time h pow_in_class) S
theorem uniform_lower_bound_implies_level (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (T.holds_for_small_eta φ S)) : S ∈ T.L ι := by
  have ho : T.o.pow ι ∈ T.L ι := T.o_in_C_unit ι
  rw [le_iff_rel_pow_ne_infinity hS, T.rel_pow_join_formula _ pow_in_class _ hS]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (T.o.pow ι ⊔ T.holds_for_small_eta 0 S) - c))
    (iSup_le fun n => ?_)
  rw [sup_assoc, T.todistance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties]
  change T.rel _ (T.holds_for_small_eta n S) ≤ _
  rw [← ENNReal.ofReal_toReal (relation_finite_on_levels ho (shift_maps_into_level_set n hS)), rel_toReal_eq_rel ho (shift_maps_into_level_set n hS)]
  refine ENNReal.ofReal_le_ofReal (sub_le_sub ?_ (h n))
  exact (T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.height_strictMono_x ι).monotone (a := ⟨_, (T.L ι).sup_mem ho (shift_maps_into_level_set n hS)⟩)
    (b := ⟨_, (T.L ι).sup_mem ho (shift_maps_into_level_set 0 hS)⟩) (sup_le_sup_left (weight_antitone_in_threshold (Nat.cast_nonneg n) S) _)
end ring_like_structure_on_relation

end entropy_decomposition_determinant
