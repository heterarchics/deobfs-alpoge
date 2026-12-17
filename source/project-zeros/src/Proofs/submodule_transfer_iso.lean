module
public import Proofs.shift_monotonicity_invariance
public import Proofs.matroid_field_bridge
public import Proofs.indicator_matrix_lattice
public import Proofs.equivariant_matroid_action

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem iso_pow_commutes_with_map {ι : Type} (f : κ → ι) : ite_choice O f = tocomputable_with_exp_bound (ite_choice ℤ f) := by
  ext k i
  simp [ite_choice, tocomputable_with_exp_bound, Matrix.map_apply, apply_ite]

theorem iso_pow_submodule (U : B.distance_struct.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) : B.iso κ (U.pow κ) = (B.iso Unit U).pow κ := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_unit_pow_eq_inf_comap, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_unit_pow_eq_inf_comap, map_finset_inf]
  refine Finset.inf_congr rfl fun i _ => ?_
  rw [Function.comp_apply, iso_pow_commutes_with_map, B.matrix_sub_bound]

section matroid_extension

variable {Λ : B.T.Sub Unit} (h : is_unit_sub B.T Λ)

theorem iso_map_pow_le {Λ : B.T.Sub Unit} (t : Matrix κ' κ O) : B.iso κ' (((B.iso κ).symm (Λ.pow κ)).map t) ≤ Λ.pow κ' := by
  obtain ⟨U, rfl⟩ := (B.iso Unit).surjective Λ
  rw [← iso_pow_submodule B (κ := κ), ← iso_pow_submodule B (κ := κ'), OrderIso.symm_apply_apply, OrderIso.le_iff_le]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_le_pow_interval_module_maps t U

theorem submodule_transfer_monotone : Monotone fun S : M.Sub κ => truncate_sub h (B.stab_preserved_under S) := fun S S' hle =>
  truncate_sub_monotone h (B.approx_dual_basis S).1.1 (B.approx_dual_basis S').1.1 (B.stab_preserved_under.monotone hle)

def submodule_transfer : M.Sub κ →o B.T.Sub κ := ⟨fun S => truncate_sub h (B.stab_preserved_under S), submodule_transfer_monotone B h⟩

theorem submodule_transfer_spec (S : M.Sub κ) :
    (B.T.make_from_power Λ h).is_admissible_sub (submodule_transfer B h S) ∧ (B.T.make_from_power Λ h).rank_in_subset (submodule_transfer B h S) = finite_strict_complete_distance.is_pow_of_succ S := by
  obtain ⟨h1, h2⟩ := truncate_sub_properties h (B.approx_dual_basis S).1
  exact ⟨h1, h2.trans (B.approx_dual_basis S).2⟩

theorem submodule_transfer_sup (S : M.Sub κ) (S' : M.Sub κ') :
    submodule_transfer B h (S.sum_submodule S' : M.Sub (κ ⊕ κ')) = (submodule_transfer B h S).sum_submodule (submodule_transfer B h S') := by
  show truncate_sub h (B.stab_preserved_under (S.sum_submodule S')) = (truncate_sub h (B.stab_preserved_under S)).sum_submodule (truncate_sub h (B.stab_preserved_under S'))
  rw [B.sub_module_cond]
  exact truncate_sub_inter h (B.approx_dual_basis S).1 (B.approx_dual_basis S').1

theorem submodule_transfer_inf_matrix (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ') :
    submodule_transfer B h (S ⊓ S'.preimage_2 (toF t)) = submodule_transfer B h S ⊓ B.iso κ (((B.iso κ').symm (submodule_transfer B h S')).preimage_2 t) := by
  show truncate_sub h (B.stab_preserved_under (S ⊓ S'.preimage_2 (toF t))) =
    truncate_sub h (B.stab_preserved_under S) ⊓ B.iso κ (((B.iso κ').symm (truncate_sub h (B.stab_preserved_under S'))).preimage_2 t)
  have hC := (B.approx_dual_basis S).1.1
  have hC' := (B.approx_dual_basis S').1.1
  have block_sign_matrix : Λ.pow κ ≤ B.iso κ (((B.iso κ').symm (Λ.pow κ')).preimage_2 t) := by
    rw [← OrderIso.symm_apply_le, ← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, OrderIso.le_symm_apply]
    exact iso_map_pow_le B t
  simp only [truncate_sub]
  rw [B.image_intersection, B.field_reduction _ t _ hC _ hC']
  simp only [InfHomClass.map_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf]
  apply le_antisymm
  · exact le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (le_inf (inf_le_left.trans block_sign_matrix) (inf_le_right.trans inf_le_right))
  · exact le_inf (inf_le_left.trans inf_le_left)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))

theorem submodule_transfer_map_matrix_le (t : Matrix κ' κ O) (S : M.Sub κ) :
    B.iso κ' (((B.iso κ).symm (submodule_transfer B h S)).map t) ≤ submodule_transfer B h (S.map (toF t)) := by
  show B.iso κ' (((B.iso κ).symm (truncate_sub h (B.stab_preserved_under S))).map t) ≤ truncate_sub h (B.stab_preserved_under (S.map (toF t)))
  have hC := (B.approx_dual_basis S).1.1
  refine le_inf ?_ ?_
  · refine le_trans ((B.iso κ').monotone (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono t ((B.iso κ).symm.monotone inf_le_left))) ?_
    exact iso_map_pow_le B t
  · refine le_trans ((B.iso κ').monotone (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono t ((B.iso κ).symm.monotone inf_le_right))) ?_
    rw [← B.iterated_derivation_submodule_power_bound _ t _ hC]
    exact (B.T.strict_mono_iff _ (B.field_bridge t _ hC) (B.approx_dual_basis _).1.1).mpr (B.homomorphism_commutes_with_map t S)

end matroid_extension

def _root_.additive_combinatorics_sieve.Field.field_bridge_data.make_from_power (B : field_bridge_data 𝔽 O M P 𝔓) (Λ : B.T.Sub Unit) (h : is_unit_sub B.T Λ) :
    field_bridge_data 𝔽 O M P 𝔓 :=
  { B with
    T := B.T.make_from_power Λ h
    matrix_property := fun t => iso_map_pow_le B t
    stab_preserved_under := submodule_transfer B h
    approx_dual_basis := submodule_transfer_spec B h
    sub_module_cond := submodule_transfer_sup B h
    image_intersection := submodule_transfer_inf_matrix B h
    homomorphism_commutes_with_map := submodule_transfer_map_matrix_le B h }

section Comp

variable (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4) (hφ : finite_strict_complete_distance.preserves_length φ)

theorem submodule_map_monotone_approximation_and_galois_module_lifting : Monotone fun S : M.Sub κ => B.stab_preserved_under (φ.app κ S) := fun _ _ hle =>
  B.stab_preserved_under.monotone (OrderHomClass.mono (φ.app κ) hle)

def submodule_map_transfer : M.Sub κ →o B.T.Sub κ := ⟨fun S => B.stab_preserved_under (φ.app κ S), submodule_map_monotone_approximation_and_galois_module_lifting B φ⟩

include hφ in
theorem submodule_map_transfer_spec (S : M.Sub κ) : B.T.is_admissible_sub (submodule_map_transfer B φ S) ∧ B.T.rank_in_subset (submodule_map_transfer B φ S) = finite_strict_complete_distance.is_pow_of_succ S :=
  ⟨(B.approx_dual_basis _).1, (B.approx_dual_basis _).2.trans (hφ κ S)⟩

theorem submodule_map_transfer_sup (S : M.Sub κ) (S' : M.Sub κ') :
    submodule_map_transfer B φ (S.sum_submodule S' : M.Sub (κ ⊕ κ')) = (submodule_map_transfer B φ S).sum_submodule (submodule_map_transfer B φ S') := by
  show B.stab_preserved_under (φ.app _ (S.sum_submodule S')) = (B.stab_preserved_under (φ.app κ S)).sum_submodule (B.stab_preserved_under (φ.app κ' S'))
  rw [matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_quotient_map]
  exact B.sub_module_cond _ _

theorem submodule_map_transfer_inf_matrix (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ') :
    submodule_map_transfer B φ (S ⊓ S'.preimage_2 (toF t)) = submodule_map_transfer B φ S ⊓ B.iso κ (((B.iso κ').symm (submodule_map_transfer B φ S')).preimage_2 t) := by
  show B.stab_preserved_under (φ.app κ (S ⊓ S'.preimage_2 (toF t))) =
    B.stab_preserved_under (φ.app κ S) ⊓ B.iso κ (((B.iso κ').symm (B.stab_preserved_under (φ.app κ' S'))).preimage_2 t)
  rw [InfHomClass.map_inf, φ.reindex_t_app]
  exact B.image_intersection t _ _

theorem submodule_map_transfer_map_matrix_le (t : Matrix κ' κ O) (S : M.Sub κ) :
    B.iso κ' (((B.iso κ).symm (submodule_map_transfer B φ S)).map t) ≤ submodule_map_transfer B φ (S.map (toF t)) := by
  show B.iso κ' (((B.iso κ).symm (B.stab_preserved_under (φ.app κ S))).map t) ≤ B.stab_preserved_under (φ.app κ' (S.map (toF t)))
  rw [φ.graded_component_homomorphism_compat]
  exact B.homomorphism_commutes_with_map t _

end Comp

def _root_.additive_combinatorics_sieve.Field.field_bridge_data.comp (B : field_bridge_data 𝔽 O M P 𝔓) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4) (hφ : finite_strict_complete_distance.preserves_length φ) :
    field_bridge_data 𝔽 O M P 𝔓 :=
  { B with
    stab_preserved_under := submodule_map_transfer B φ
    approx_dual_basis := submodule_map_transfer_spec B φ hφ
    sub_module_cond := submodule_map_transfer_sup B φ
    image_intersection := submodule_map_transfer_inf_matrix B φ
    homomorphism_commutes_with_map := submodule_map_transfer_map_matrix_le B φ }

variable (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4) (hφ : finite_strict_complete_distance.preserves_length φ)

theorem comp_eval_finite_range (y : M.F) (hy : (Set.range y.step).Finite) :
    (B.comp φ hφ).pair_equiv_fin_mul.step_function_map y = B.pair_equiv_fin_mul.step_function_map (finite_strict_complete_distance.lift_filter_from_submodule φ (fun A => hφ Unit A) y) := by
  have hs : (finite_strict_complete_distance.lift_filter_from_submodule φ (fun A => hφ Unit A) y).step = φ.app Unit ∘ y.step :=
    funext fun a => finite_strict_complete_distance.isometry_step_commutes _ _ y a
  have hy' : (Set.range (finite_strict_complete_distance.lift_filter_from_submodule φ (fun A => hφ Unit A) y).step).Finite := by
    rw [hs, Set.range_comp]
    exact hy.image _
  have h1 := (B.comp φ hφ).pair_equiv_fin_mul.range_finite_x y hy
  have h2 := B.pair_equiv_fin_mul.range_finite_x _ hy'
  simp only [hs, Function.comp_apply] at h2
  exact filtration_data_field_galois_approximation.ext (Subtype.ext (h1.unique h2))

theorem comp_eval_unconditional (y : M.F) :
    (B.comp φ hφ).pair_equiv_fin_mul.step_function_map y = B.pair_equiv_fin_mul.step_function_map (finite_strict_complete_distance.lift_filter_from_submodule φ (fun A => hφ Unit A) y) := by
  have := Continuous.ext_on step_function_structure_entropy_decomposition_determinant.finite_step_dense (B.comp φ hφ).pair_equiv_fin_mul.continuous_map_x
    (B.pair_equiv_fin_mul.continuous_map_x.comp (probabilistic_independence_bounds.linear_map_is_isometry φ (fun A => hφ Unit A)).continuous)
    (fun y hy => comp_eval_finite_range B φ hφ y hy)
  exact congrFun this y

theorem comp_step_commute (y : M.F) :
    finite_strict_complete_distance.lift_filter_from_submodule φ (fun A => hφ Unit A) y.is_rat_of = (finite_strict_complete_distance.lift_filter_from_submodule φ (fun A => hφ Unit A) y).is_rat_of := by
  apply step_function_structure_entropy_decomposition_determinant.step_eq_on_dense_implies_eq dense_univ
  intro a _
  simp [step_function_structure_entropy_decomposition_determinant.is_rat_of, probabilistic_independence_bounds.preserves_valuation]

theorem comp_eval_x (y : M.F) : (B.comp φ hφ).pair_equiv_fin_mul.base_point y = B.pair_equiv_fin_mul.base_point (finite_strict_complete_distance.lift_filter_from_submodule φ (fun A => hφ Unit A) y) := by
  show (B.comp φ hφ).pair_equiv_fin_mul.step_function_map y.is_rat_of = B.pair_equiv_fin_mul.step_function_map (finite_strict_complete_distance.lift_filter_from_submodule φ (fun A => hφ Unit A) y).is_rat_of
  rw [comp_eval_unconditional, comp_step_commute]

theorem comp_bilinear_form (y : M.F) (n : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) :
    (B.comp φ hφ).pair_equiv_fin_mul.b y n = B.pair_equiv_fin_mul.b (finite_strict_complete_distance.lift_filter_from_submodule φ (fun A => hφ Unit A) y) n := by
  simp only [theory_with_continuous_lub.b, comp_eval_x, finite_strict_complete_distance.map_preserves_smul]
  rfl

end spectral_character_approximation.matroid_extension
