import Proofs.scalar_extension_lattices
import Proofs.block_diag_matrix_rank
import Proofs.valuation_meet_transfer

open scoped NNReal ENNReal BigOperators Kronecker
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

section Stable
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : finite_strict_complete_distance.{0} ℚ} {N : finite_strict_complete_distance.{0} 𝔽}

private theorem left_mul_matrix_identity {ι : Type} [DecidableEq ι] (a : 𝔽) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (a • (1 : Matrix ι ι 𝔽)) = (1 : Matrix ι ι ℚ) ⊗ₖ Algebra.leftMulMatrix b a := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : k = i
  · subst h
    simp [left_mul_matrix_block_algebraic_number_theory_minkowski_2]
  · simp [left_mul_matrix_block_algebraic_number_theory_minkowski_2, h]

private theorem index_map_commutes_with {ι κ : Type} (f : κ → ι) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (if_then_pick 𝔽 f) = if_then_pick ℚ fun p : κ × n => (f p.1, p.2) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : l' = l
    · subst h'
      simp [left_mul_matrix_block_algebraic_number_theory_minkowski_2, if_then_pick]
    · simp [left_mul_matrix_block_algebraic_number_theory_minkowski_2, if_then_pick, h', Matrix.one_apply_ne (Ne.symm h')]
  · simp [left_mul_matrix_block_algebraic_number_theory_minkowski_2, if_then_pick, h]

private theorem scalar_map_preserves_submodule_bound {ι : Type} [Fintype ι] [DecidableEq ι] (U : M.Sub ι) (a : 𝔽) :
    (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : n => U).map (left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (a • (1 : Matrix ι ι 𝔽))) ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : n => U := by
  rw [left_mul_matrix_identity]
  exact galois_correspondence_rank.tensor_kronecker_map_le _ U

omit [Algebra ℚ 𝔽] in
private theorem scalar_map_le_self {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    S.map (a • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_toLin_smul_apply, mulVec_one_x]
  exact S.1.smul_mem a hx

omit [DecidableEq n] in
private theorem fintype_card_nonzero [Nonempty n] : (Fintype.card n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

namespace scalar_extension_data
variable (st : scalar_extension_data b M N) [Nonempty n]

omit [Nonempty n] in
private theorem e_map_scalar_matrix_le {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    (st.e ι S).map (left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (a • (1 : Matrix ι ι 𝔽))) ≤ st.e ι S := by
  rw [← st.map]
  exact OrderHomClass.mono _ (scalar_map_le_self S a)

include st in
private theorem e_le_iff_sub_le {ι : Type} [Fintype ι] {S T : N.Sub ι} : st.e ι S ≤ st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono _ h⟩
  have l : finite_strict_complete_distance.log_cubed_bound (S ⊓ T) = finite_strict_complete_distance.log_cubed_bound S := by
    have e := congrArg finite_strict_complete_distance.log_cubed_bound (show st.e ι (S ⊓ T) = st.e ι S by rw [map_inf, inf_eq_left.2 h])
    rw [st.log_cubed_bound, st.log_cubed_bound] at e
    exact mul_left_cancel₀ (fintype_card_nonzero (n := n)) e
  rcases (inf_le_left : S ⊓ T ≤ S).lt_or_eq with lt | eq
  · exact absurd l (finite_strict_complete_distance.val_strictMono_x lt).ne
  · exact inf_eq_left.1 eq

private theorem e_injective {ι : Type} [Fintype ι] : Function.Injective (st.e ι) := fun _ _ h =>
  le_antisymm (st.e_le_iff_sub_le.1 h.le) (st.e_le_iff_sub_le.1 h.ge)

open Classical in
private def lift {ι : Type} [Fintype ι] (S : M.Sub (ι × n)) : N.Sub ι :=
  if h : ∃ T, st.e ι T = S then h.choose else ⊥

omit [Nonempty n] in
private theorem lift_spec_x {ι : Type} [Fintype ι] {S : M.Sub (ι × n)} (h : ∃ T, st.e ι T = S) :
    st.e ι (st.lift S) = S := by
  simp only [lift, h, ↓reduceDIte]
  exact h.choose_spec

omit [Nonempty n] in
private theorem e_surjective_onto_constant {ι : Type} [Fintype ι] (U : M.Sub ι) : ∃ T, st.e ι T = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : n => U := by
  classical exact st.surjective_cover _ (scalar_map_preserves_submodule_bound U)

omit [Nonempty n] in
private theorem ultraproduct_hom_extension (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    ∃ T, st.e ι T = φ.app _ (st.e ι S) := by
  classical
  refine st.surjective_cover _ fun a => ?_
  rw [← φ.graded_component_homomorphism_compat]
  exact φ.mono (st.e_map_scalar_matrix_le S a)

private def e_inv_mono (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι where
  toFun U := st.lift (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : n => U)
  monotone' U V h := st.e_le_iff_sub_le.1 (by
    rw [st.lift_spec_x (st.e_surjective_onto_constant U), st.lift_spec_x (st.e_surjective_onto_constant V)]
    exact matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_iinf_mono fun _ => h)

private theorem e_inv_mono_spec {ι : Type} [Fintype ι] (U : M.Sub ι) :
    st.e ι (st.e_inv_mono ι U) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : n => U :=
  st.lift_spec_x (st.e_surjective_onto_constant U)

private def hom_lift_x (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) (ι : Type) [Fintype ι] (S : N.Sub ι) : N.Sub ι :=
  st.lift (φ.app _ (st.e ι S))

omit [Nonempty n] in
private theorem hom_lift_spec (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι (st.hom_lift_x φ ι S) = φ.app _ (st.e ι S) :=
  st.lift_spec_x (st.ultraproduct_hom_extension φ S)

private def induced_hom (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) : N.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2 where
  app ι _ :=
    { toFun := st.hom_lift_x φ ι
      map_sup' := fun S T => st.e_injective (by simp only [map_sup, hom_lift_spec])
      map_inf' := fun S T => st.e_injective (by simp only [map_inf, hom_lift_spec])
      map_top' := st.e_injective (by simp only [map_top, hom_lift_spec])
      map_bot' := st.e_injective (by simp only [map_bot, hom_lift_spec]) }
  graded_component_homomorphism_compat t S := st.e_injective (by
    show st.e _ (st.hom_lift_x φ _ (S.map t)) = st.e _ ((st.hom_lift_x φ _ S).map t)
    simp only [st.map, hom_lift_spec, φ.graded_component_homomorphism_compat])
  reindex_t_app t S := st.e_injective (by
    show st.e _ (st.hom_lift_x φ _ (S.reindex_T t)) = st.e _ ((st.hom_lift_x φ _ S).reindex_T t)
    simp only [st.comap, hom_lift_spec, φ.reindex_t_app])

private theorem induced_hom_spec (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι ((st.induced_hom φ).app ι S) = φ.app _ (st.e ι S) :=
  st.hom_lift_spec φ S

private def group_action_transfer_submodule_embedding_lattice {G : Type} [Group G] (a : matroid_structure_entropy_decomposition_determinant_2.group_action_on_matroid G M.tomatroid_structure_entropy_decomposition_determinant_2)
    (hlg : ∀ g ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.log_cubed_bound ((a.hom g).app ι S) = finite_strict_complete_distance.log_cubed_bound S) : finite_strict_complete_distance.group_action_on_matroid G N where
  hom g := st.induced_hom (a.hom g)
  one ι _ S := st.e_injective (by rw [induced_hom_spec, a.one])
  mul g h ι _ S := st.e_injective (by simp only [induced_hom_spec, a.mul])
  log_cubed_bound g ι _ S := mul_left_cancel₀ (fintype_card_nonzero (n := n)) (by rw [← st.log_cubed_bound, ← st.log_cubed_bound, induced_hom_spec, hlg])

private theorem e_inv_mono_preserves_rank {ι : Type} [Fintype ι] (U : M.Sub ι) : finite_strict_complete_distance.log_cubed_bound (st.e_inv_mono ι U) = finite_strict_complete_distance.log_cubed_bound U := by
  refine mul_left_cancel₀ (fintype_card_nonzero (n := n)) ?_
  rw [← st.log_cubed_bound, e_inv_mono_spec, finite_strict_complete_distance.entropy_pi_eq_sum]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem e_inv_mono_sends_top_to_top {ι : Type} [Fintype ι] : st.e_inv_mono ι ⊤ = ⊤ :=
  st.e_injective (by rw [e_inv_mono_spec, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_iinf_top, map_top])

private theorem span_inter_distributes_over_inf {ι : Type} [Fintype ι] (U V : M.Sub ι) :
    st.e_inv_mono ι (U ⊓ V) = st.e_inv_mono ι U ⊓ st.e_inv_mono ι V :=
  st.e_injective (by rw [map_inf (st.e ι), e_inv_mono_spec, e_inv_mono_spec, e_inv_mono_spec]; exact matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_iinf_inf_distrib (fun _ => U) fun _ => V)

private theorem span_prod_family_eq_pi {κ : Type} [Fintype κ] (U : κ → M.Sub Unit) :
    st.e (Unit × κ) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun i => st.e_inv_mono Unit (U i)) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : n => matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod U := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_iinf_eq_inf_map, map_finset_inf]
  simp only [Function.comp_def, st.comap, st.e_inv_mono_spec, index_map_commutes_with]
  refine matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => ?_
  simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.finset_inf_sub_coe, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup, Function.comp_apply]
  exact forall_comm

private theorem card_mul_sup_eq_sup_product {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ 𝔽) (U : κ → M.Sub Unit) :
    (Fintype.card n : ℝ) * finite_strict_complete_distance.log_cubed_bound (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.mod_index (fun r => v r i) (st.e_inv_mono Unit (U i))) =
      finite_strict_complete_distance.log_cubed_bound (⨆ p : κ × n, matroid_structure_entropy_decomposition_determinant_2.Sub.mod_index (fun r => left_mul_matrix_block_algebraic_number_theory_minkowski_2 b v r p) (U p.1)) := by
  rw [finite_strict_complete_distance.sup_span_matrix_eq_map, ← st.log_cubed_bound, st.map, st.span_prod_family_eq_pi]
  exact congrArg finite_strict_complete_distance.log_cubed_bound (galois_correspondence_rank.blockExpand_sup_decomposition b v U)

private theorem module_action_property (A : admissible_structure_entropy_decomposition_determinant ℚ) (st : scalar_extension_data b A.M N) :
    A.transfer_structure_data N (st.e_inv_mono Unit) (st.group_action_transfer_submodule_embedding_lattice A.act A.log_bound_invariant) where
  log_cubed_bound := st.e_inv_mono_preserves_rank
  top := st.e_inv_mono_sends_top_to_top
  act g S := st.e_injective (by
    show st.e _ ((st.induced_hom (A.act.hom g)).app Unit (st.e_inv_mono Unit S)) = _
    rw [induced_hom_spec, e_inv_mono_spec, e_inv_mono_spec, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_commutes_with_sInf])
  pair _ _ _ _ a a' := by
    rw [← span_inter_distributes_over_inf, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold, e_inv_mono_preserves_rank]
  power := fun {_} c {_ _} _ _ v x a hx => mul_left_cancel₀ (fintype_card_nonzero (n := n)) (by
    rw [st.card_mul_sup_eq_sup_product, st.card_mul_sup_eq_sup_product]
    exact A.power c (left_mul_matrix_block_algebraic_number_theory_minkowski_2 b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j)

end scalar_extension_data
end Stable

theorem main_theorem_19 : filter_extension_exists_algebraic_number_theory_minkowski := by
  intro upper_range_set_is_closed A 𝔽 _ _ ω
  let b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽 := Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) 𝔽 ω
  have : Nonempty (Fin (finrank ℚ 𝔽)) := b.index_nonempty
  obtain ⟨N, ⟨st⟩⟩ := upper_range_set_is_closed 𝔽 _ b A.M
  exact ⟨{ b := b
           b_eq := fun j => Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) 𝔽 ω j
           B := (scalar_extension_data.module_action_property A st).make_instance
           st := st
           act := fun g _ _ S => st.induced_hom_spec (A.act.hom g) S
           ext := st.e_inv_mono
           poly_eq_of_sum_type := fun _ _ U => st.e_inv_mono_spec U
           step := fun _ _ => rfl }⟩

end bounded_height_framework.algebraic_number_theory_minkowski
