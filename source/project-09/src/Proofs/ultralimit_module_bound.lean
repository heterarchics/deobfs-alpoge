module

public import Proofs.matroid_valuation_modular
public import Proofs.ultraproduct_normed_lattice
import Proofs.ultraproduct_pseudo_metric
import Proofs.subgroup_pow_commutes

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R]
structure ultrafilter_limit_structure_matroid_filtration_valuation {I : Type} (𝒰 : Ultrafilter I) (M : I → finite_strict_complete_distance.{u} R) (N : finite_strict_complete_distance.{u} R) where
  hom : (matroid_structure_entropy_decomposition_determinant_2.Sub_prod fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_2).Hom N.tomatroid_structure_entropy_decomposition_determinant_2
  surj : ∀ ι [Fintype ι], Function.Surjective (hom.app ι)
  log_cubed_bound_app : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι) (A : (matroid_structure_entropy_decomposition_determinant_2.Sub_prod fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_2).Sub ι),
    (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → log_cubed_bound (M := N) (hom.app ι A) = ultrafilter_limit_ennreal 𝒰 fun i => log_cubed_bound (S i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), (M i).top_val ≤ C
theorem exists_ultralimit_bounded_eventually {I : Type} (𝒰 : Ultrafilter I) (M : I → finite_strict_complete_distance.{u} R) (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), (M i).top_val ≤ C) : ∃ N, Nonempty (ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 M N) := by
  obtain ⟨N, φ, hs, lim⟩ := ultraproduct_pseudo_metric_completeness.uniform_rank_formula 𝒰 (fun i => (M i).todistance_structure_entropy_decomposition_determinant)
    ⟨fun _ => Set.univ, fun _ => univ_mem, fun i _ => (M i).complete⟩
  have submodule_prop_2 : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι),
      Tendsto (fun i => (M i).rel (S i) ⊥) 𝒰 (𝓝 (N.rel (φ.app ι (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule S)) ⊥)) := fun ι _ S => by
    simpa only [matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_preserves_bot, φ.hom_map_bot_hom_submodule_lattice_action_2, Pi.bot_apply] using lim ι S ⊥
  have fin : N.rel (⊤ : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) ⊥ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
    rw [← φ.hom_map_top_hom_submodule_lattice_action_2, ← matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_preserves_top]
    exact le_of_tendsto (submodule_prop_2 Unit ⊤) (h.mono fun i hi =>
      (ENNReal.ofReal_toReal (M i).fin).ge.trans (ENNReal.ofReal_le_ofReal hi))
  refine ⟨⟨N, fin⟩, ⟨φ, hs, fun ι _ S A hA => ?_, C, h⟩⟩
  obtain rfl : A = matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule S := matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => (hA x).trans matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_membership_algebraic_endomorphism_submodule.symm
  exact (ultrafilter_val_eq_of_equiv ((ENNReal.tendsto_toReal (rank_relation_finite (M := ⟨N, fin⟩) _ _)).comp (submodule_prop_2 ι S))).symm
theorem exists_nonempty_module_structure {I : Type} (𝒰 : Ultrafilter I) (M : I → finite_strict_complete_distance.{u} R) (C : ℝ) (h : ∀ i, (M i).top_val ≤ C) :
    ∃ N, Nonempty (ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 M N) := exists_ultralimit_bounded_eventually 𝒰 M C (.of_forall h)
theorem exists_limit_preserving_relations_nonempty_intersection {I : Type} (𝒰 : Ultrafilter I) (M : I → distance_structure_entropy_decomposition_determinant.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : strict_complete_distance.{u} R) (φ : (matroid_structure_entropy_decomposition_determinant_2.Sub_prod fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_2).Hom N.tomatroid_structure_entropy_decomposition_determinant_2), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule S)) (φ.app ι (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule T)))) :=
  let ⟨s, hs, empty⟩ := hc
  ultraproduct_pseudo_metric_completeness.uniform_rank_formula 𝒰 M ⟨s, hs, fun _ hi => absurd (empty ▸ Set.mem_iInter.2 hi) (Set.notMem_empty _)⟩
theorem exists_limit_preserving_relations_submodules {I : Type} (𝒰 : Ultrafilter I) (M : I → distance_structure_entropy_decomposition_determinant.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : strict_complete_distance.{u} R) (φ : (matroid_structure_entropy_decomposition_determinant_2.Sub_prod fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_2).Hom N.tomatroid_structure_entropy_decomposition_determinant_2), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (A B : (matroid_structure_entropy_decomposition_determinant_2.Sub_prod fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_2).Sub ι),
        (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → (∀ x, x ∈ B.1 ↔ ∀ i, (fun k => x k i) ∈ (T i).1) →
        Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (N.rel (φ.app ι A) (φ.app ι B))) := by
  obtain ⟨N, φ, hs, h⟩ := exists_limit_preserving_relations_nonempty_intersection 𝒰 M hc
  refine ⟨N, φ, hs, fun ι _ S T A B hA hB => ?_⟩
  rw [show A = matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule S from matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => (hA x).trans matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_membership_algebraic_endomorphism_submodule.symm,
    show B = matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule T from matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => (hB x).trans matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_membership_algebraic_endomorphism_submodule.symm]
  exact h ι S T

namespace ultrafilter_limit_structure_matroid_filtration_valuation
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → finite_strict_complete_distance.{u} R} {N : finite_strict_complete_distance.{u} R} (U : ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 M N)
  {ι κ : Type} [Fintype ι] [Fintype κ]
def mk_word (S : ∀ i, (M i).Sub ι) : N.Sub ι := U.hom.app ι (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule S)
theorem ultralimit_map_preserves_rank (S : ∀ i, (M i).Sub ι) : log_cubed_bound (U.mk_word S) = ultrafilter_limit_ennreal 𝒰 fun i => log_cubed_bound (S i) :=
  U.log_cubed_bound_app ι S _ fun _ => matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_membership_algebraic_endomorphism_submodule
theorem lifted_map_surjective : Function.Surjective (U.mk_word : (∀ i, (M i).Sub ι) → N.Sub ι) :=
  (U.surj ι).comp matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_bijective.2
theorem lattice_hom_map_inf (S T : ∀ i, (M i).Sub ι) : U.mk_word (S ⊓ T) = U.mk_word S ⊓ U.mk_word T :=
  (congrArg _ (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_preserves_meet S T)).trans (U.hom.hom_map_inf_hom_submodule_lattice_action_2 _ _)
theorem lattice_hom_map_sup (S T : ∀ i, (M i).Sub ι) : U.mk_word (S ⊔ T) = U.mk_word S ⊔ U.mk_word T :=
  (congrArg _ (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_preserves_join S T)).trans (U.hom.hom_map_sup_hom_submodule_lattice_action_2 _ _)
theorem cls_top_eq_top : U.mk_word (⊤ : ∀ i, (M i).Sub ι) = ⊤ := (congrArg _ matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_preserves_top).trans U.hom.hom_map_top_hom_submodule_lattice_action_2
theorem cls_bot_eq_bot : U.mk_word (⊥ : ∀ i, (M i).Sub ι) = ⊥ := (congrArg _ matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_preserves_bot).trans U.hom.hom_map_bot_hom_submodule_lattice_action_2
theorem ultralimit_map_commutes_with_matrix_map (t : Matrix κ ι R) (S : ∀ i, (M i).Sub ι) : U.mk_word (fun i => (S i).map t) = (U.mk_word S).map t :=
  (congrArg _ (matroid_structure_entropy_decomposition_determinant_2.piLift_map_commute t S)).trans (U.hom.graded_component_homomorphism_compat _ _)
theorem ultralimit_map_commutes_with_matrix_comap (t : Matrix κ ι R) (S : ∀ i, (M i).Sub κ) :
    U.mk_word (fun i => (S i).reindex_T t) = (U.mk_word S).reindex_T t :=
  (congrArg _ (matroid_structure_entropy_decomposition_determinant_2.piLift_vmap_commute t S)).trans (U.hom.reindex_t_app _ _)
theorem ultralimit_map_commutes_with_pairing (S : ∀ i, (M i).Sub ι) (T : ∀ i, (M i).Sub κ) :
    U.mk_word (fun i => (S i).Sub_sum (T i)) = (U.mk_word S).Sub_sum (U.mk_word T) := by
  simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_prod_eq_inf_map, ← ultralimit_map_commutes_with_matrix_comap, ← lattice_hom_map_inf]; rfl
theorem card_scaling (S : ∀ i, (M i).Sub Unit) : U.mk_word (fun i => (S i).pow ι) = (U.mk_word S).pow ι :=
  (congrArg _ (ultraproduct_pseudo_metric_completeness.subgroup_pow_commutes_with_map S)).trans (U.hom.hom_commutes_with_pow _)
include U in
theorem sub_rank_eventually_bounded (ι : Type) [Fintype ι] : ∃ C, ∀ᶠ i in (𝒰 : Filter I), entropy_decomposition_determinant.top_val ((M i).Sub ι) ≤ C := by
  obtain ⟨C, h⟩ := U.bdd
  exact ⟨Fintype.card ι * C, h.mono fun i hi => by rw [sub_rank_eq_card]; gcongr⟩
def limit_submodule_lattice_hom (ι : Type) [Fintype ι] : valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 (fun i => (M i).Sub ι) (N.Sub ι) where
  cls := { toFun := U.mk_word, map_sup' := U.lattice_hom_map_sup, map_inf' := U.lattice_hom_map_inf }
  surj := U.lifted_map_surjective
  val_cls_eq_limit := U.ultralimit_map_preserves_rank
  bdd := U.sub_rank_eventually_bounded ι
@[simp] theorem limit_submodule_cls_apply (S : ∀ i, (M i).Sub ι) : (U.limit_submodule_lattice_hom ι).cls S = U.mk_word S := rfl
theorem limit_submodule_monotone : Monotone (U.mk_word (ι := ι)) := OrderHomClass.mono (U.limit_submodule_lattice_hom ι).cls
theorem mk_word_eq_of_eq {S T : ∀ i, (M i).Sub ι} (h : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.mk_word S = U.mk_word T :=
  (U.limit_submodule_lattice_hom ι).mk_word_eq_of_eq h
include U in
theorem rank_tendsto_limit : Tendsto (fun i => (M i).top_val) 𝒰 (𝓝 N.top_val) := (U.limit_submodule_lattice_hom Unit).rank_tendsto_limit
end ultrafilter_limit_structure_matroid_filtration_valuation
end finite_strict_complete_distance

end entropy_decomposition_determinant
