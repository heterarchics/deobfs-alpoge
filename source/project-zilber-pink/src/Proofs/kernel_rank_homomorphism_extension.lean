module

public import Proofs.matroid_closure_system

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_4
variable {R : Type} [CommRing R]

theorem Sub.fromRows_bot_inter {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (p : Matrix ι μ R) (k : Matrix κ μ R) :
    Sub.preimage_2 (Matrix.fromRows p k) (⊥ : M.Sub _) = Sub.preimage_2 k ⊥ ⊓ Sub.preimage_2 p ⊥ :=
  Sub.ext fun x => by
    simp [matrix_toLin_fromRows, funext_iff, Sum.forall, and_comm]

theorem pair_sum_bound (M N : matroid_structure_entropy_decomposition_determinant_4.{u} R) : ∃ (P : matroid_structure_entropy_decomposition_determinant_4.{u} R) (φ : P.Hom M) (ψ : P.Hom N),
    ∀ (A : M.Sub Unit) (B : N.Sub Unit), ∃ C, φ.app Unit C = A ∧ ψ.app Unit C = B := by
  let F : Bool → matroid_structure_entropy_decomposition_determinant_4.{u} R := fun b => cond b M N
  obtain ⟨φ, hφ⟩ := exists_product_hom_component_eval (N := F) true
  obtain ⟨ψ, hψ⟩ := exists_product_hom_component_eval (N := F) false
  exact ⟨matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x F, φ, ψ, fun A B =>
    ⟨pi_submodule_lift_algebraic_endomorphism_submodule fun b => Bool.rec (motive := fun b => (F b).Sub Unit) B A b, hφ Unit _, hψ Unit _⟩⟩
end matroid_structure_entropy_decomposition_determinant_4

namespace finite_strict_complete_distance
open matroid_structure_entropy_decomposition_determinant_4
variable {R : Type} [CommRing R] {M N : finite_strict_complete_distance.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

theorem dim_subtraction_for_submodule_map (S : M.Sub μ) (p : Matrix ι μ R) (k : Matrix κ μ R) :
    theta_log_map ((S ⊓ Sub.preimage_2 k ⊥).map p : M.Sub ι) =
      theta_log_map (S.map (Matrix.fromRows p k) : M.Sub _) - theta_log_map (S.map k : M.Sub κ) := by
  have h1 := rank_map_decomposition (Matrix.fromRows p k) S
  rw [Sub.fromRows_bot_inter, ← inf_assoc] at h1
  linarith [rank_map_decomposition k S, rank_map_decomposition p (S ⊓ Sub.preimage_2 k ⊥)]

theorem product_subobject_map_decomposition (t : Matrix κ (Unit × ι) R) (U : ι → M.Sub Unit) :
    (Sub.iInf_mem_x U).map t = (⨆ i, Sub.vec_single_of_vanishing (fun k => t k ((), i)) (U i) : M.Sub κ) := by
  rw [sup_diagonal_map_eq_map_pi (fun k i => t k ((), i)) U]
  congr 1

section Tagged
variable {T : Type} {U : Option T → M.Sub Unit} {V : Option T → N.Sub Unit} (hU : U none = ⊤)
  (hV : V none = ⊤)
  (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
    theta_log_map (M := M) (⨆ i, Sub.vec_single_of_vanishing (fun k => t k i) (U (a i))) =
      theta_log_map (M := N) (⨆ i, Sub.vec_single_of_vanishing (fun k => t k i) (V (a i))))
include hU hV h

theorem rank_preservation_under_homomorphism {P : matroid_structure_entropy_decomposition_determinant_4.{u} R} (φ : P.Hom M.tomatroid_structure_entropy_decomposition_determinant_4) (ψ : P.Hom N.tomatroid_structure_entropy_decomposition_determinant_4) {W : Option T → P.Sub Unit}
    (hφ : ∀ j, φ.app Unit (W j) = U j) (hψ : ∀ j, ψ.app Unit (W j) = V j) {A : P.Sub ι}
    (hA : sub_module_closure_inductive (Set.range W) ι A) : theta_log_map (M := N) (ψ.app ι A) = theta_log_map (M := M) (φ.app ι A) := by
  obtain ⟨n, m, W', k, p, hW', rfl⟩ := hA.normal_form_exists
  have ex : ∀ j, ∃ o, φ.app Unit (W' j) = U o ∧ ψ.app Unit (W' j) = V o := fun j => by
    rcases hW' j with ⟨o, ho⟩ | ho
    · exact ⟨o, ho ▸ hφ o, ho ▸ hψ o⟩
    · exact ⟨none, by rw [ho, Hom.hom_map_top_hom_submodule_lattice_action_3, hU], by rw [ho, Hom.hom_map_top_hom_submodule_lattice_action_3, hV]⟩
  choose a ha using ex
  have key : ∀ {κ' : Type} [Fintype κ'] (t : Matrix κ' (Unit × Fin n) R),
      theta_log_map (M := N) ((Sub.iInf_mem_x fun j => V (a j)).map t) =
        theta_log_map (M := M) ((Sub.iInf_mem_x fun j => U (a j)).map t) := fun t => by
    rw [product_subobject_map_decomposition, product_subobject_map_decomposition, h a fun k i => t k ((), i)]
  simp only [Hom.eval_map_commutes_group_action_estimates, Hom.hom_map_inf_hom_submodule_lattice_action_3, Hom.reindex_t_app, Hom.hom_map_bot_hom_submodule_lattice_action_3, Hom.hom_map_sSup, ha]
  rw [dim_subtraction_for_submodule_map, dim_subtraction_for_submodule_map, key, key]

theorem homomorphism_extension_from_generators (hgen : ∀ (ι : Type) [Fintype ι],
      valued_lattice.definable_x (L := M.Sub ι) {A | sub_module_closure_inductive (Set.range U) ι A} = Set.univ) :
    ∃ χ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4, (∀ j, χ.app Unit (U j) = V j) ∧ preserves_length χ := by
  obtain ⟨P, φ, ψ, hP⟩ := matroid_structure_entropy_decomposition_determinant_4.pair_sum_bound M.tomatroid_structure_entropy_decomposition_determinant_4 N.tomatroid_structure_entropy_decomposition_determinant_4
  choose W hW using fun j => hP (U j) (V j)
  have hC := filter_bot_instance (M := P) (Set.range W)
  have hlg := fun (ι : Type) [Fintype ι] (A : hC.filtration_matroid.Sub ι) => rank_preservation_under_homomorphism hU hV h φ ψ
    (fun j => (hW j).1) (fun j => (hW j).2) (hC.closure_range_eq_C.subset ⟨A, rfl⟩)
  have hd : matroid_structure_entropy_decomposition_determinant_4.Hom.nonvanishing_existence (N := M.tostrict_complete_distance.todistance_structure_entropy_decomposition_determinant) (φ.comp hC.hom_to_matroid) := by
    intro ι _ B ε hε
    obtain ⟨r, -, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    rw [ENNReal.ofReal_pos] at hr
    obtain ⟨b, hb, hdb⟩ := (hgen ι).symm.subset (Set.mem_univ B) r hr
    obtain ⟨A₀, hA₀, rfl⟩ :=
      Hom.preimage_of_generated_element φ (𝒱 := Set.range W) (𝒰 := Set.range U)
        (fun _ ⟨j, hj⟩ => ⟨W j, ⟨j, rfl⟩, (hW j).1.trans hj⟩) hb
    obtain ⟨A, hA⟩ : A₀ ∈ Set.range (hC.hom_to_matroid.app ι) := hC.closure_range_eq_C.symm.subset hA₀
    refine ⟨A, ?_⟩
    rw [Hom.hom_comp_app_hom_submodule_lattice_action_3, hA, rel_eq_ofReal_rel, rel_eq_ofReal_rel,
      ← ENNReal.ofReal_add (valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _) (valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _), ← valued_lattice.dist_eq_rel_add,
      valued_lattice.dist_comm_modular_lattice_metric_3]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr).2 hdb).trans hrε
  obtain ⟨χ, ⟨h_cont_diff_3, h_cont_fderiv⟩, -⟩ := hd.extend_2 (P := N.tostrict_complete_distance) (ψ.comp hC.hom_to_matroid) 1
    fun ι _ A B => by
      simp only [ENNReal.coe_one, one_mul, rel_eq_ofReal_rel, valued_lattice.rel, Hom.hom_comp_app_hom_submodule_lattice_action_3, ← Hom.hom_map_inf_hom_submodule_lattice_action_3,
        val_unfold, hlg]
  refine ⟨χ, fun j => ?_, rel_preserving_implies_embedding fun ι _ A B => by rw [h_cont_fderiv, ENNReal.coe_one, one_mul]⟩
  obtain ⟨A, hA⟩ : W j ∈ Set.range (hC.hom_to_matroid.app Unit) :=
    hC.closure_range_eq_C.symm.subset (sub_module_closure_inductive.gen ⟨j, rfl⟩)
  simpa only [Hom.hom_comp_app_hom_submodule_lattice_action_3, hA, hW] using h_cont_diff_3 Unit A
end Tagged
end finite_strict_complete_distance

end entropy_decomposition_determinant
