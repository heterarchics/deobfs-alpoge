module

public import Proofs.empty_module_placeholder_6
public import Proofs.submodule_pow_relations

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_2.Sub
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem smul_one_matrix_eq_map (q : R) (U : M.Sub Unit) : U.mod_index (fun _ : Unit => q) = U.map (q • (1 : Matrix Unit Unit R)) := by
  rw [mod_index]
  congr 1
  ext
  simp
theorem one_is_id (U : M.Sub Unit) : U.mod_index (fun _ : Unit => 1) = U := by rw [smul_one_matrix_eq_map, one_smul, sub_map_one]
theorem bool_matrix_decomposition (v : Matrix ρ Bool R) (U : Bool → M.Sub Unit) :
    matrix_image v U = (U false).mod_index (fun j => v j false) ⊔ (U true).mod_index fun j => v j true := by
  simp [matrix_image, sup_comm]
theorem one_matrix_is_id (U : M.Sub Unit) : matrix_image (1 : Matrix Unit Unit R) (fun _ => U) = U := by
  simpa [matrix_image] using one_is_id U
theorem from_cols_decomp (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    matrix_image (fromCols v v') (Sum.elim U U') = matrix_image v U ⊔ matrix_image v' U' := by
  simp only [matrix_image, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
theorem one_matrix_pow [DecidableEq ρ] (U : M.Sub Unit) : matrix_image (1 : Matrix ρ ρ R) (fun _ => U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) fun x hx => ?_
  · exact (sub_map_mono _ (sub_pow_unit_eq_id U).ge).trans (sub_pow_map_le _ U)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine (Finset.le_sup (f := fun i => mod_index (fun j => (1 : Matrix ρ ρ R) j i) U) (Finset.mem_univ i) :) ?_
    refine mem_vector_image_iff.2 ⟨x i, mem_sub_pow.1 hx i, funext fun j => ?_⟩
    simp [one_apply, Pi.single_apply]
end matroid_structure_entropy_decomposition_determinant_2.Sub

theorem FullRankSubmoduleExpression.alg_hom_evaluation_formula {R : Type} [CommRing R] {A B : Type} {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {U : A → M.Sub Unit}
    {V : B → M.Sub Unit} (h : ∀ a, ∃ e : FullRankSubmoduleExpression R B Unit, e.eval V = U a) {ι : Type} [Fintype ι] (e : FullRankSubmoduleExpression R A ι) :
    ∃ e' : FullRankSubmoduleExpression R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | Sub_sum _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.Sub_sum b, by simp only [FullRankSubmoduleExpression.eval, ha, hb]⟩
  | map t ht _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨a.map t ht, by simp only [FullRankSubmoduleExpression.eval, ha]⟩
  | mixed_transform t _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.mixed_transform t b, by simp only [FullRankSubmoduleExpression.eval, ha, hb]⟩

theorem FullRankSubmoduleExpression.exists_upper_sup {R : Type} [CommRing R] {A : Type} {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} (U : A → M.Sub Unit) (a b : A) :
    ∃ e : FullRankSubmoduleExpression R A Unit, e.eval U = U a ⊔ U b := by
  refine ⟨((FullRankSubmoduleExpression.gen a).Sub_sum (.gen b)).map (fromCols 1 1) ⟨fromRows 1 0, fun _ _ => ?_⟩, ?_⟩
  · simp [fromCols_mul_fromRows]
  · simp only [FullRankSubmoduleExpression.eval, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

namespace ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem rel_finite_on_level_set (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.rel_triangle_inequality_modular_lattice_metric_3 S _ S')

theorem rel_toReal (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.tonorm_structure_entropy_decomposition_determinant.atom_2 (S ⊔ S') - T.tonorm_structure_entropy_decomposition_determinant.atom_2 S' := by
  rw [← as_difference_of_potential ((T.L ι).sup_mem hS hS') hS', top_index, T.rel_sup_right, T.rel_eq_zero_of_le_modular_lattice_metric le_sup_right]
  simp

theorem eq_of_le_and_rank_le_shift_lift_convexity (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.tonorm_structure_entropy_decomposition_determinant.atom_2 S' ≤ T.tonorm_structure_entropy_decomposition_determinant.atom_2 S) : S = S' := by
  by_contra kernel_nonzero
  exact (T.tonorm_structure_entropy_decomposition_determinant.rank_strictMono_x ι (show (⟨S, hS⟩ : T.L ι) < ⟨S', hS'⟩ from le.lt_of_ne kernel_nonzero)).not_ge h

theorem shift_maps_into_level_set (φ : ℝ) (hS : S ∈ T.C ι) : T.shift_join φ S ∈ T.L ι := T.sup_power_mem φ S hS
theorem shift_maps_into_C (φ : ℝ) (hS : S ∈ T.C ι) : T.shift_join φ S ∈ T.C ι := T.pointwise_bound ι (shift_maps_into_level_set φ hS)
theorem f_monotone_in_scaling (φ : ℝ) (S : T.Sub ι) : S ≤ T.shift_join φ S := le_sup_left
theorem shift_antitone_shifted_submodule_shift_2 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.shift_join φ' S ≤ T.shift_join φ S :=
  sup_le_sup_left (shift_antitone_in_t h pow_in_class) S

theorem mem_level_set_of_uniform_rank_bound (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.tonorm_structure_entropy_decomposition_determinant.atom_2 (T.shift_join φ S)) : S ∈ T.L ι := by
  rw [le_iff_rel_pow_ne_infinity hS, T.relation_power_formula _ pow_in_class S hS]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (T.tonorm_structure_entropy_decomposition_determinant.atom_2 (T.shift_join 0 S) - c)) ENNReal.ofReal_ne_top
    (iSup_le fun φ => ?_)
  have le : T.shift_join φ S ≤ T.shift_join 0 S := shift_antitone_shifted_submodule_shift_2 φ.cast_nonneg S
  have e : T.o.pow ι ⊔ S ⊔ T.power_sum_product_bound φ (T.o.pow ι) ≤ T.shift_join 0 S :=
    sup_le (sup_le (le_sup_of_le_right (shift_zero_eq_id_shift_lift_convexity pow_in_class).ge) le_sup_left) (le_sup_right.trans le)
  refine (T.rel_mono_left_modular_lattice_metric_2 e _).trans ?_
  have h₀ := shift_maps_into_level_set 0 hS
  have h₁ := shift_maps_into_level_set φ hS
  refine (ENNReal.le_ofReal_iff_toReal_le (rel_finite_on_level_set h₀ h₁) (sub_nonneg.2 (h 0))).2 ?_
  refine (rel_toReal h₀ h₁).trans_le ?_
  rw [sup_eq_left.2 le]
  linarith [h φ]
end ring_like_structure_on_relation

end entropy_decomposition_determinant
