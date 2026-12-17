module

public import Proofs.matroid_filtration_valuation
public import Proofs.ultraproduct_lattice_limit
import Proofs.ultraproduct_pseudo_metric
import Proofs.subgroup_pow_product

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R]
structure ultraproduct_module_structure_matroid_filtration_valuation {I : Type} (𝒰 : Ultrafilter I) (M : I → finite_strict_complete_distance.{u} R) (N : finite_strict_complete_distance.{u} R) where
  hom : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_4).Hom N.tomatroid_structure_entropy_decomposition_determinant_4
  surj : ∀ ι [Fintype ι], Function.Surjective (hom.app ι)
  log_cubed_bound_app : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι) (A : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_4).Sub ι),
    (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) →
      theta_log_map (M := N) (hom.app ι A) = ultrafilter_limit_ennreal 𝒰 fun i => theta_log_map (S i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), (M i).lift_sum_formula ≤ C

private theorem ultraproduct_sub_eq_of_pointwise_iff {I ι : Type} {M : I → matroid_structure_entropy_decomposition_determinant_4.{u} R} {S : ∀ i, (M i).Sub ι}
    {A : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x M).Sub ι} (h : ∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) :
    A = matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule S :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by rw [h, matroid_structure_entropy_decomposition_determinant_4.mem_pi_submodule_iff_algebraic_endomorphism_submodule_3]

theorem ultraproduct_exists_if_bounded {I : Type} (𝒰 : Ultrafilter I) (M : I → finite_strict_complete_distance.{u} R) (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), (M i).lift_sum_formula ≤ C) : ∃ N, Nonempty (ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M N) := by
  obtain ⟨N, φ, hφ, hlim⟩ := ultraproduct_pseudo_metric_completeness.exists_faithful_embedding 𝒰 (fun i => (M i).todistance_structure_entropy_decomposition_determinant)
    ⟨fun _ => Set.univ, fun _ => Filter.univ_mem, fun i _ => (M i).complete⟩
  have hfin : N.rel (⊤ : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) ⊥ ≠ ∞ := by
    have key := hlim Unit ⊤ ⊥
    rw [matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_preserves_top, matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_preserves_bot, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_top_hom_submodule_lattice_action_3, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_bot_hom_submodule_lattice_action_3] at key
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (le_of_tendsto key ?_)
    exact h.mono fun i hi =>
      (ENNReal.ofReal_toReal (M i).fin).symm.le.trans (ENNReal.ofReal_le_ofReal hi)
  let N' : finite_strict_complete_distance.{u} R := ⟨N, hfin⟩
  refine ⟨N', ⟨{ hom := φ, surj := hφ, log_cubed_bound_app := fun ι _ S A hA => ?_, bdd := ⟨C, h⟩ }⟩⟩
  have key := hlim ι S ⊥
  rw [matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_preserves_bot, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_bot_hom_submodule_lattice_action_3, ← ultraproduct_sub_eq_of_pointwise_iff hA] at key
  exact (ultrafilter_limit_respects_almost_le ((ENNReal.tendsto_toReal (rel_C_L_finite (M := N') _ _)).comp key)).symm

theorem ultraproduct_existence {I : Type} (𝒰 : Ultrafilter I) (M : I → finite_strict_complete_distance.{u} R) (C : ℝ)
    (h : ∀ i, (M i).lift_sum_formula ≤ C) :
    ∃ N, Nonempty (ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M N) :=
  ultraproduct_exists_if_bounded 𝒰 M C (Filter.Eventually.of_forall h)

theorem nonprincipal_ultraproduct_surjective_rel_tendsto {I : Type} (𝒰 : Ultrafilter I) (M : I → distance_structure_entropy_decomposition_determinant.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : strict_complete_distance.{u} R) (φ : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_4).Hom N.tomatroid_structure_entropy_decomposition_determinant_4),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_4.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule S)) (φ.app ι (matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule T)))) := by
  obtain ⟨s, hs, he⟩ := hc
  exact ultraproduct_pseudo_metric_completeness.exists_faithful_embedding 𝒰 M
    ⟨s, hs, fun i hi => by simpa [he] using Set.mem_iInter.2 hi⟩

theorem nonprincipal_ultraproduct_surjective_rel_tendsto_general {I : Type} (𝒰 : Ultrafilter I) (M : I → distance_structure_entropy_decomposition_determinant.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : strict_complete_distance.{u} R) (φ : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_4).Hom N.tomatroid_structure_entropy_decomposition_determinant_4),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (A B : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun i => (M i).tomatroid_structure_entropy_decomposition_determinant_4).Sub ι),
        (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) →
        (∀ x, x ∈ B.1 ↔ ∀ i, (fun k => x k i) ∈ (T i).1) →
        Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (N.rel (φ.app ι A) (φ.app ι B))) := by
  obtain ⟨N, φ, hφ, hlim⟩ := nonprincipal_ultraproduct_surjective_rel_tendsto 𝒰 M hc
  exact ⟨N, φ, hφ, fun ι _ S T A B hA hB => ultraproduct_sub_eq_of_pointwise_iff hA ▸ ultraproduct_sub_eq_of_pointwise_iff hB ▸ hlim ι S T⟩

namespace ultraproduct_module_structure_matroid_filtration_valuation
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → finite_strict_complete_distance.{u} R} {N : finite_strict_complete_distance.{u} R} (U : ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M N)
  {ι κ : Type} [Fintype ι] [Fintype κ]
def zmod_char_group_homomorphism (S : ∀ i, (M i).Sub ι) : N.Sub ι := U.hom.app ι (matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule S)
theorem ultralimit_map_preserves_rank (S : ∀ i, (M i).Sub ι) : theta_log_map (U.zmod_char_group_homomorphism S) = ultrafilter_limit_ennreal 𝒰 fun i => theta_log_map (S i) :=
  U.log_cubed_bound_app ι S _ fun _ => matroid_structure_entropy_decomposition_determinant_4.mem_pi_submodule_iff_algebraic_endomorphism_submodule_3
theorem ultraproduct_map_surjective : Function.Surjective (U.zmod_char_group_homomorphism : (∀ i, (M i).Sub ι) → N.Sub ι) := by
  intro B
  obtain ⟨A, rfl⟩ := U.surj ι B
  exact ⟨matroid_structure_entropy_decomposition_determinant_4.piLift_sections A, by rw [zmod_char_group_homomorphism, matroid_structure_entropy_decomposition_determinant_4.piLift_sections_left_inverse]⟩
theorem ultraproduct_map_preserves_inf (S T : ∀ i, (M i).Sub ι) : U.zmod_char_group_homomorphism (S ⊓ T) = U.zmod_char_group_homomorphism S ⊓ U.zmod_char_group_homomorphism T := by
  rw [zmod_char_group_homomorphism, matroid_structure_entropy_decomposition_determinant_4.pi_submodule_inf, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_inf_hom_submodule_lattice_action_3]; rfl
theorem ultraproduct_map_preserves_sup (S T : ∀ i, (M i).Sub ι) : U.zmod_char_group_homomorphism (S ⊔ T) = U.zmod_char_group_homomorphism S ⊔ U.zmod_char_group_homomorphism T := by
  rw [zmod_char_group_homomorphism, matroid_structure_entropy_decomposition_determinant_4.pi_submodule_sup, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_sup_hom_submodule_lattice_action_3]; rfl
theorem ultraproduct_cls_top : U.zmod_char_group_homomorphism (⊤ : ∀ i, (M i).Sub ι) = ⊤ := by
  rw [zmod_char_group_homomorphism, matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_preserves_top, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_top_hom_submodule_lattice_action_3]
theorem ultraproduct_cls_bot : U.zmod_char_group_homomorphism (⊥ : ∀ i, (M i).Sub ι) = ⊥ := by
  rw [zmod_char_group_homomorphism, matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_preserves_bot, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_bot_hom_submodule_lattice_action_3]
theorem ultraproduct_map_commutes_with_linear_map (t : Matrix κ ι R) (S : ∀ i, (M i).Sub ι) :
    U.zmod_char_group_homomorphism (fun i => (S i).map t) = (U.zmod_char_group_homomorphism S).map t := by
  rw [zmod_char_group_homomorphism, zmod_char_group_homomorphism, matroid_structure_entropy_decomposition_determinant_4.pi_submodule_map_matrix_algebraic_endomorphism_submodule_3, U.hom.eval_map_commutes_group_action_estimates]
theorem ultraproduct_map_commutes_with_preimage (t : Matrix κ ι R) (S : ∀ i, (M i).Sub κ) :
    U.zmod_char_group_homomorphism (fun i => (S i).preimage_2 t) = (U.zmod_char_group_homomorphism S).preimage_2 t := by
  rw [zmod_char_group_homomorphism, zmod_char_group_homomorphism, matroid_structure_entropy_decomposition_determinant_4.pi_submodule_comap_matrix_algebraic_endomorphism_submodule_3, U.hom.reindex_t_app]
theorem ultraproduct_map_commutes_with_pair (S : ∀ i, (M i).Sub ι) (T : ∀ i, (M i).Sub κ) :
    U.zmod_char_group_homomorphism (fun i => (S i).sum_submodule (T i)) = (U.zmod_char_group_homomorphism S).sum_submodule (U.zmod_char_group_homomorphism T) := by
  rw [zmod_char_group_homomorphism, zmod_char_group_homomorphism, zmod_char_group_homomorphism, ← matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_quotient_map]
  exact congrArg _ (matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by simp only [matroid_structure_entropy_decomposition_determinant_4.mem_pi_submodule_iff_algebraic_endomorphism_submodule_3, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, forall_and])
theorem card_power_lower_bound (S : ∀ i, (M i).Sub Unit) : U.zmod_char_group_homomorphism (fun i => (S i).pow ι) = (U.zmod_char_group_homomorphism S).pow ι := by
  rw [zmod_char_group_homomorphism, zmod_char_group_homomorphism, ultraproduct_pseudo_metric_completeness.sub_pow_commutes_with_prod, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_pow]
include U in
theorem ultraproduct_submodule_norm_bounded (ι : Type) [Fintype ι] :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), entropy_decomposition_determinant.lift_sum_formula ((M i).Sub ι) ≤ C := by
  obtain ⟨C, hC⟩ := U.bdd
  exact ⟨Fintype.card ι * C, hC.mono fun i hi => by rw [entropy_sub_fintype_card]; gcongr⟩
def ultraproduct_submodule_lattice_hom (ι : Type) [Fintype ι] : valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 (fun i => (M i).Sub ι) (N.Sub ι) where
  cls := { toFun := U.zmod_char_group_homomorphism, map_sup' := U.ultraproduct_map_preserves_sup, map_inf' := U.ultraproduct_map_preserves_inf }
  surj := U.ultraproduct_map_surjective
  val_cls_eq_limit := fun a => (val_unfold _).trans (U.ultralimit_map_preserves_rank a)
  bdd := U.ultraproduct_submodule_norm_bounded ι
@[simp] theorem limit_submodule_cls_apply (S : ∀ i, (M i).Sub ι) : (U.ultraproduct_submodule_lattice_hom ι).cls S = U.zmod_char_group_homomorphism S := rfl
theorem ultraproduct_monotone : Monotone (U.zmod_char_group_homomorphism (ι := ι)) :=
  fun _ _ h => OrderHomClass.mono (U.hom.app ι) (matroid_structure_entropy_decomposition_determinant_4.pi_submodule_order_iff.2 h)
theorem quotient_congruence {S T : ∀ i, (M i).Sub ι} (h : ∀ᶠ i in (𝒰 : Filter I), S i = T i) :
    U.zmod_char_group_homomorphism S = U.zmod_char_group_homomorphism T :=
  (U.ultraproduct_submodule_lattice_hom ι).quotient_congruence h
include U in
theorem ultraproduct_tendsto : Tendsto (fun i => (M i).lift_sum_formula) 𝒰 (𝓝 N.lift_sum_formula) := by
  simpa only [val_eq_M_val] using (U.ultraproduct_submodule_lattice_hom Unit).ultraproduct_tendsto
end ultraproduct_module_structure_matroid_filtration_valuation
end finite_strict_complete_distance

end entropy_decomposition_determinant
