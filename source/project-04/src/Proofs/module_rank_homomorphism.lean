module

public import Proofs.matroid_closure_system

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_2
variable {R : Type} [CommRing R]

theorem Sub.kernel_of_from_rows {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (p : Matrix ι μ R)
    (k : Matrix κ μ R) : Sub.reindex_T (Matrix.fromRows p k) (⊥ : M.Sub _) = Sub.reindex_T k ⊥ ⊓ Sub.reindex_T p ⊥ :=
  Sub.ext fun x => by
    simp only [Sub.submodule_inf_carrier, Submodule.mem_inf, Sub.mem_sub_comap, Sub.sub_bot_coe, Submodule.mem_bot, matrix_toLin_fromRows,
      funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, and_comm]

theorem geodesic_point_bound (M N : matroid_structure_entropy_decomposition_determinant_2.{u} R) : ∃ (P : matroid_structure_entropy_decomposition_determinant_2.{u} R) (φ : P.Hom M) (ψ : P.Hom N),
    ∀ (A : M.Sub Unit) (B : N.Sub Unit), ∃ C, φ.app Unit C = A ∧ ψ.app Unit C = B := by
  obtain ⟨φ, hφ⟩ := piLift_proj (N := fun b => cond b M N) true
  obtain ⟨ψ, hψ⟩ := piLift_proj (N := fun b => cond b M N) false
  exact ⟨_, φ, ψ, fun A B => ⟨pi_submodule_lift_algebraic_endomorphism_submodule (M := fun b => cond b M N) (Bool.rec B A), hφ _ _, hψ _ _⟩⟩
end matroid_structure_entropy_decomposition_determinant_2

namespace finite_strict_complete_distance
open matroid_structure_entropy_decomposition_determinant_2
variable {R : Type} [CommRing R] {M N : finite_strict_complete_distance.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem dimension_intersection_map (S : M.Sub μ) (p : Matrix ι μ R) (k : Matrix κ μ R) :
    log_cubed_bound ((S ⊓ Sub.reindex_T k ⊥).map p : M.Sub ι) =
      log_cubed_bound (S.map (Matrix.fromRows p k) : M.Sub _) - log_cubed_bound (S.map k : M.Sub κ) := by
  have h₁ := entropy_map_add_comap k S
  have h₂ := entropy_map_add_comap (Matrix.fromRows p k) S
  have h₃ := entropy_map_add_comap p (S ⊓ Sub.reindex_T k ⊥)
  rw [Sub.kernel_of_from_rows, ← inf_assoc] at h₂
  linarith

theorem map_of_sup_decomposition (t : Matrix κ (Unit × ι) R) (U : ι → M.Sub Unit) :
    (Sub.Sub_prod U).map t = (⨆ i, Sub.mod_index (fun k => t k ((), i)) (U i) : M.Sub κ) :=
  (sup_span_matrix_eq_map (Matrix.of fun k i => t k ((), i)) U).symm

section Tagged
variable {T : Type} {U : Option T → M.Sub Unit} {V : Option T → N.Sub Unit} (hU : U none = ⊤) (hV : V none = ⊤)
  (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
    log_cubed_bound (M := M) (⨆ i, Sub.mod_index (fun k => t k i) (U (a i))) = log_cubed_bound (M := N) (⨆ i, Sub.mod_index (fun k => t k i) (V (a i))))
include hU hV h

theorem rank_invariance_under_homomorphism {P : matroid_structure_entropy_decomposition_determinant_2.{u} R} (φ : P.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) (ψ : P.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) {W : Option T → P.Sub Unit}
    (hφ : ∀ j, φ.app Unit (W j) = U j) (hψ : ∀ j, ψ.app Unit (W j) = V j) {A : P.Sub ι}
    (hA : sub_module_closure_inductive (Set.range W) ι A) : log_cubed_bound (M := N) (ψ.app ι A) = log_cubed_bound (M := M) (φ.app ι A) := by
  obtain ⟨n, m, S, k, p, hS, rfl⟩ := hA.normal_form
  have tag : ∀ i, ∃ j, φ.app Unit (S i) = U j ∧ ψ.app Unit (S i) = V j := fun i => by
    rcases hS i with ⟨j, e⟩ | e
    · exact ⟨j, e ▸ hφ j, e ▸ hψ j⟩
    · exact ⟨none, by rw [e, φ.hom_map_top_hom_submodule_lattice_action_2, hU], by rw [e, ψ.hom_map_top_hom_submodule_lattice_action_2, hV]⟩
  choose a ha ha' using tag
  simp only [Hom.graded_component_homomorphism_compat, Hom.hom_map_inf_hom_submodule_lattice_action_2, Hom.reindex_t_app, Hom.hom_map_bot_hom_submodule_lattice_action_2, Hom.hom_commutes_with_sInf, ha, ha', dimension_intersection_map,
    map_of_sup_decomposition]
  exact congrArg₂ (· - ·) (h a (Matrix.of fun r i => Matrix.fromRows p k r ((), i))).symm
    (h a (Matrix.of fun r i => k r ((), i))).symm

theorem homomorphism_extension_existence (hgen : ∀ (ι : Type) [Fintype ι],
      valued_lattice.epsilon_closure (L := M.Sub ι) {A | sub_module_closure_inductive (Set.range U) ι A} = Set.univ) :
    ∃ χ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2, (∀ j, χ.app Unit (U j) = V j) ∧ preserves_length χ := by
  obtain ⟨P, φ, ψ, pair⟩ := geodesic_point_bound M.tomatroid_structure_entropy_decomposition_determinant_2 N.tomatroid_structure_entropy_decomposition_determinant_2
  choose W hφ hψ using fun j => pair (U j) (V j)
  have feasible_set_def := matroid_closure_from_family (Set.range W)
  have word : ∀ ι [Fintype ι] A, sub_module_closure_inductive (Set.range W) ι (feasible_set_def.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra.app ι A) := fun ι _ A =>
    feasible_set_def.range_of_hom_eq_closures.le ⟨A, rfl⟩
  have dense : Hom.strong_nondegeneracy (N := M.todistance_structure_entropy_decomposition_determinant) (φ.comp feasible_set_def.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra) := fun ι _ B ε hε => by
    obtain ⟨δ, hδ, h_delta_bound_5⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ε := by
      obtain ⟨δ, -, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
      exact ⟨δ, ENNReal.ofReal_pos.1 h₁, h₂⟩
    obtain ⟨A, hA, d⟩ := (hgen ι).ge (Set.mem_univ B) δ hδ
    obtain ⟨A', hA', rfl⟩ := φ.preimage_of_generated_element (𝒱 := Set.range W) (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, hφ j⟩) hA
    obtain ⟨A'', rfl⟩ := feasible_set_def.range_of_hom_eq_closures.ge hA'
    refine ⟨A'', lt_trans ?_ h_delta_bound_5⟩
    rw [rel_eq_ofReal, rel_eq_ofReal, ← ENNReal.ofReal_add (valued_lattice.rel_nonneg_modular_lattice_metric_2 ..) (valued_lattice.rel_nonneg_modular_lattice_metric_2 ..),
      ENNReal.ofReal_lt_ofReal_iff hδ, ← valued_lattice.symmetric_rel_decomposition, valued_lattice.dist_comm_modular_lattice_metric_2]
    exact d
  have T_r_determine_point : ∀ ι [Fintype ι] A B, N.rel ((ψ.comp feasible_set_def.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra).app ι A) ((ψ.comp feasible_set_def.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra).app ι B) =
      (1 : NNReal) * M.rel ((φ.comp feasible_set_def.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra).app ι A) ((φ.comp feasible_set_def.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra).app ι B) := fun ι _ A B => by
    rw [ENNReal.coe_one, one_mul, rel_eq_ofReal, rel_eq_ofReal, valued_lattice.rel, valued_lattice.rel, ← Hom.hom_map_inf_hom_submodule_lattice_action_2,
      ← Hom.hom_map_inf_hom_submodule_lattice_action_2]
    simp only [val_unfold, Hom.hom_comp_app_hom_submodule_lattice_action_2, rank_invariance_under_homomorphism hU hV h φ ψ hφ hψ (word ι _)]
  obtain ⟨χ, ⟨ext, rel⟩, -⟩ := Hom.strong_nondegeneracy.extend_2 (N := M.tostrict_complete_distance) (P := N.tostrict_complete_distance) dense (ψ.comp feasible_set_def.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra) 1 T_r_determine_point
  refine ⟨χ, fun j => ?_, rel_preserving_hom_is_isomorphism fun ι _ A B => by rw [rel, ENNReal.coe_one, one_mul]⟩
  obtain ⟨A, hA⟩ := feasible_set_def.range_of_hom_eq_closures.ge (sub_module_closure_inductive.gen ⟨j, rfl⟩)
  have := ext Unit A
  rwa [Hom.hom_comp_app_hom_submodule_lattice_action_2, Hom.hom_comp_app_hom_submodule_lattice_action_2, hA, hφ, hψ] at this
end Tagged
end finite_strict_complete_distance

end entropy_decomposition_determinant
