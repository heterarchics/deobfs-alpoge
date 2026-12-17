module

public import Proofs.ultraproduct_module_limits
public import Proofs.determinant_lipschitz_norm
public import Proofs.ultralimit_convergence
import Proofs.filter_pushforward_dim

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → finite_strict_complete_distance.{u} R}
  {N N' : finite_strict_complete_distance.{u} R}
  (U : ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M N)
open normed_smul_metric_space
abbrev ultralimit (x : ∀ i, (M i).F) : N.F := (U.ultraproduct_submodule_lattice_hom Unit).ultralimit x
private def ultrapower_sub_apply (U' : ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M' N') (φ : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_4.Hom (M' i).tomatroid_structure_entropy_decomposition_determinant_4) (ι : Type)
    [Fintype ι] (A : N.Sub ι) : N'.Sub ι :=
  U'.zmod_char_group_homomorphism fun i => (φ i).app ι ((U.ultraproduct_map_surjective A).choose i)
private theorem ultrapower_sub_commutes (U' : ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M' N') {φ : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_4.Hom (M' i).tomatroid_structure_entropy_decomposition_determinant_4}
    (h : ∀ᶠ i in (𝒰 : Filter I), preserves_length (φ i)) {ι : Type} [Fintype ι] (S : ∀ i, (M i).Sub ι) :
    U.ultrapower_sub_apply U' φ ι (U.zmod_char_group_homomorphism S) = U'.zmod_char_group_homomorphism fun i => (φ i).app ι (S i) :=
  ultraproduct_pseudo_metric_completeness.pushforward_respects_equality U U' h (U.ultraproduct_map_surjective _).choose_spec
private def ultrapower_hom_from_family (U' : ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M' N') {φ : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_4.Hom (M' i).tomatroid_structure_entropy_decomposition_determinant_4}
    (h : ∀ᶠ i in (𝒰 : Filter I), preserves_length (φ i)) : N.tomatroid_structure_entropy_decomposition_determinant_4.Hom N'.tomatroid_structure_entropy_decomposition_determinant_4 where
  app ι _ :=
    { toFun := U.ultrapower_sub_apply U' φ ι
      map_sup' := U.ultraproduct_map_surjective.forall₂.2 fun S T => by
        simp [← U.ultraproduct_map_preserves_sup, U.ultrapower_sub_commutes U' h, ← U'.ultraproduct_map_preserves_sup, Pi.sup_def]
      map_inf' := U.ultraproduct_map_surjective.forall₂.2 fun S T => by
        simp [← U.ultraproduct_map_preserves_inf, U.ultrapower_sub_commutes U' h, ← U'.ultraproduct_map_preserves_inf, Pi.inf_def]
      map_top' := by simp [← U.ultraproduct_cls_top, U.ultrapower_sub_commutes U' h, ← U'.ultraproduct_cls_top, Pi.top_def]
      map_bot' := by simp [← U.ultraproduct_cls_bot, U.ultrapower_sub_commutes U' h, ← U'.ultraproduct_cls_bot, Pi.bot_def] }
  eval_map_commutes_group_action_estimates t := U.ultraproduct_map_surjective.forall.2 fun S => by
    simp [← U.ultraproduct_map_commutes_with_linear_map, U.ultrapower_sub_commutes U' h, ← U'.ultraproduct_map_commutes_with_linear_map, (φ _).eval_map_commutes_group_action_estimates]
  reindex_t_app t := U.ultraproduct_map_surjective.forall.2 fun S => by
    simp [← U.ultraproduct_map_commutes_with_preimage, U.ultrapower_sub_commutes U' h, ← U'.ultraproduct_map_commutes_with_preimage, (φ _).reindex_t_app]
theorem ultrapower_hom_exists (U' : ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M' N') (φ : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_4.Hom (M' i).tomatroid_structure_entropy_decomposition_determinant_4)
    (h : ∀ᶠ i in (𝒰 : Filter I), preserves_length (φ i)) : ∃ Φ : N.tomatroid_structure_entropy_decomposition_determinant_4.Hom N'.tomatroid_structure_entropy_decomposition_determinant_4, preserves_length Φ ∧
      ∀ ι [Fintype ι] S, Φ.app ι (U.zmod_char_group_homomorphism S) = U'.zmod_char_group_homomorphism fun i => (φ i).app ι (S i) := by
  refine ⟨U.ultrapower_hom_from_family U' h, fun ι _ => U.ultraproduct_map_surjective.forall.2 fun S => ?_,
    fun _ _ => U.ultrapower_sub_commutes U' h⟩
  simpa [ultrapower_hom_from_family, U.ultrapower_sub_commutes U' h, U.ultralimit_map_preserves_rank, U'.ultralimit_map_preserves_rank] using
    ultrafilter_limit_congr_entropy_decomposition_determinant_3 (h.mono fun i hi => hi ι (S i))
private theorem group_action_lift_to_ultraproduct {G : Type} [Group G] (φ : G → ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_4.Hom (M i).tomatroid_structure_entropy_decomposition_determinant_4)
    (hk : ∀ g i, preserves_length (φ g i)) (h1 : ∀ i ι [Fintype ι] A, (φ 1 i).app ι A = A)
    (hm : ∀ g g' i ι [Fintype ι] A, (φ (g * g') i).app ι A = (φ g i).app ι ((φ g' i).app ι A)) :
    ∃ b : group_action_on_matroid G N, ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.zmod_char_group_homomorphism S) = U.zmod_char_group_homomorphism fun i => (φ g i).app ι (S i) := by
  choose Φ h_house_bound hΦ using fun g => U.ultrapower_hom_exists U (φ g) (.of_forall (hk g))
  exact ⟨{ hom := Φ, theta_log_map := h_house_bound
           one := fun ι _ => U.ultraproduct_map_surjective.forall.2 fun S => by simp [hΦ, h1]
           mul := fun g g' ι _ => U.ultraproduct_map_surjective.forall.2 fun S => by simp [hΦ, hm] }, hΦ⟩
theorem pi_group_action_lift {G : I → Type} [∀ i, Group (G i)] (a : ∀ i, group_action_on_matroid (G i) (M i)) :
    ∃ b : group_action_on_matroid (∀ i, G i) N, ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.zmod_char_group_homomorphism S) = U.zmod_char_group_homomorphism fun i => ((a i).hom (g i)).app ι (S i) :=
  U.group_action_lift_to_ultraproduct (G := ∀ i, G i) (fun g i => (a i).hom (g i)) (fun g i => (a i).hom_is_group_hom (g i))
    (fun i ι _ A => (a i).one ι A) (fun g g' i ι _ A => (a i).mul (g i) (g' i) ι A)
theorem constant_group_action_lift {G : Type} [Group G] (a : ∀ i, group_action_on_matroid G (M i)) : ∃ b : group_action_on_matroid G N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.zmod_char_group_homomorphism S) = U.zmod_char_group_homomorphism fun i => ((a i).hom g).app ι (S i) :=
  U.group_action_lift_to_ultraproduct (G := G) (fun g i => (a i).hom g) (fun g i => (a i).hom_is_group_hom g)
    (fun i ι _ A => (a i).one ι A) (fun g g' i ι _ A => (a i).mul g g' ι A)
theorem exists_ultra_limit_morphism (U' : ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M' N') (d : ∀ i, chain_transfer_class (M i) (M' i)) : ∃ D : chain_transfer_class N N',
    ∀ ι [Fintype ι] S, D.to_onnf_abbrev ι (U.zmod_char_group_homomorphism S) = U'.zmod_char_group_homomorphism fun i => (d i).to_onnf_abbrev ι (S i) := by
  choose F hF _ using fun ι (_ : Fintype ι) => (U.ultraproduct_submodule_lattice_hom ι).exists_lifted_phi (U'.ultraproduct_submodule_lattice_hom ι)
    (fun i => (d i).to_onnf_abbrev ι) 1 (.of_forall fun i => ⟨(d i).to_onnf_abbrev ι |>.monotone, fun A B _ => by
      simp [val_unfold, chain_transfer_class.length_preserved_by_graded]⟩)
  simp only [limit_submodule_cls_apply] at hF
  refine ⟨⟨F, fun ι _ => U.ultraproduct_map_surjective.forall.2 fun S => ?_, fun ι _ => ?_,
    fun t => U.ultraproduct_map_surjective.forall.2 fun S => ?_, fun t => U.ultraproduct_map_surjective.forall.2 fun S => ?_,
    U.ultraproduct_map_surjective.forall.2 fun S => U.ultraproduct_map_surjective.forall.2 fun T => ?_⟩, hF⟩
  · simp [hF ι _, U.ultralimit_map_preserves_rank, U'.ultralimit_map_preserves_rank, chain_transfer_class.length_preserved_by_graded]
  · simp [← U.ultraproduct_cls_top, hF, ← U'.ultraproduct_cls_top, Pi.top_def, chain_transfer_class.quotient_top_decomposition]
  · simpa [hF, ← U.ultraproduct_map_commutes_with_linear_map, ← U'.ultraproduct_map_commutes_with_linear_map] using U'.ultraproduct_monotone fun i => (d i).map_le t (S i)
  · simpa [hF, ← U.ultraproduct_map_commutes_with_preimage, ← U'.ultraproduct_map_commutes_with_preimage] using U'.ultraproduct_monotone fun i => (d i).le_comap t (S i)
  · simp [← U.ultraproduct_map_commutes_with_pair, hF, ← U'.ultraproduct_map_commutes_with_pair, chain_transfer_class.saturated_commutes_with_quotient]
theorem ultra_limit_preserves_measure {M₀ : finite_strict_complete_distance.{u} R} (d : ∀ i, chain_transfer_class M₀ (M i)) (ι : Type) [Fintype ι]
    (A : M₀.Sub ι) :
    theta_log_map (U.zmod_char_group_homomorphism fun i => (d i).to_onnf_abbrev ι A) = theta_log_map A := by simp [U.ultralimit_map_preserves_rank, chain_transfer_class.length_preserved_by_graded]
def map_gen_x {M₀ : finite_strict_complete_distance.{u} R} (d : ∀ i, chain_transfer_class M₀ (M i)) : chain_transfer_class M₀ N where
  to_onnf_abbrev ι _ := ⟨fun A => U.zmod_char_group_homomorphism fun i => (d i).to_onnf_abbrev ι A,
    fun _ _ h => U.ultraproduct_monotone fun i => ((d i).to_onnf_abbrev ι).mono h⟩
  length_preserved_by_graded := U.ultra_limit_preserves_measure d
  quotient_top_decomposition ι _ := (congrArg U.zmod_char_group_homomorphism (funext fun i => (d i).quotient_top_decomposition ι)).trans U.ultraproduct_cls_top
  map_le t A := (U.ultraproduct_map_commutes_with_linear_map t _).symm.trans_le (U.ultraproduct_monotone fun i => (d i).map_le t A)
  le_comap t B := (U.ultraproduct_monotone fun i => (d i).le_comap t B).trans_eq (U.ultraproduct_map_commutes_with_preimage t _)
  saturated_commutes_with_quotient A B := (congrArg U.zmod_char_group_homomorphism (funext fun i => (d i).saturated_commutes_with_quotient A B)).trans (U.ultraproduct_map_commutes_with_pair _ _)
theorem product_module_hom_apply {M₀ : finite_strict_complete_distance.{u} R} (d : ∀ i, chain_transfer_class M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.map_gen_x d).to_onnf_abbrev ι A = U.zmod_char_group_homomorphism fun i => (d i).to_onnf_abbrev ι A := rfl
theorem ultrafilter_limit_of_morphism_images {M₀ : finite_strict_complete_distance.{u} R} (d : ∀ i, chain_transfer_class M₀ (M i)) (x : M₀.F) :
    step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 fun i => (d i).to_module_map x :=
  step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.bounded_of_constant_measure (Filter.Eventually.of_forall fun i => (d i).determinant_preserves_first_component x)
theorem cone_map_eq_cofinite_map {M₀ : finite_strict_complete_distance.{u} R} (d : ∀ i, chain_transfer_class M₀ (M i)) (x : M₀.F) :
    (U.map_gen_x d).to_module_map x = U.ultralimit fun i => (d i).to_module_map x :=
  (U.ultraproduct_submodule_lattice_hom Unit).ultrafilter_limit_map_single_source _ _ _ _ _ _ (fun _ => (U.limit_submodule_cls_apply _).symm) x
theorem ultra_limit_morphism_lifts_cocycle {M₀ : finite_strict_complete_distance.{u} R} (d : ∀ i, chain_transfer_class M₀ (M i)) {G : Type} [Group G] {a₀ : group_action_on_matroid G M₀}
    {a : ∀ i, group_action_on_matroid G (M i)} (h : ∀ i, (d i).cone_group_action_compat a₀ (a i)) {b : group_action_on_matroid G N}
    (hb : ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.zmod_char_group_homomorphism S) = U.zmod_char_group_homomorphism fun i => ((a i).hom g).app ι (S i)) :
    (U.map_gen_x d).cone_group_action_compat a₀ b := fun g ι _ A =>
  (congrArg U.zmod_char_group_homomorphism (funext fun i => h i g ι A)).trans (hb g ι _).symm
def ultra_limit_torsion_homomorphism {M₀ : finite_strict_complete_distance.{u} R} (φ : ∀ i, M₀.tomatroid_structure_entropy_decomposition_determinant_4.Hom (M i).tomatroid_structure_entropy_decomposition_determinant_4) : M₀.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4 :=
  U.hom.comp (matroid_structure_entropy_decomposition_determinant_4.Hom.pi_lift_algebraic_endomorphism_submodule_3 φ)
theorem ultra_limit_torsion_hom_app {M₀ : finite_strict_complete_distance.{u} R} (φ : ∀ i, M₀.tomatroid_structure_entropy_decomposition_determinant_4.Hom (M i).tomatroid_structure_entropy_decomposition_determinant_4) (ι : Type) [Fintype ι]
    (A : M₀.Sub ι) :
    (U.ultra_limit_torsion_homomorphism φ).app ι A = U.zmod_char_group_homomorphism fun i => (φ i).app ι A := rfl
theorem ultra_limit_preserves_injective_torsion_hom {M₀ : finite_strict_complete_distance.{u} R} {φ : ∀ i, M₀.tomatroid_structure_entropy_decomposition_determinant_4.Hom (M i).tomatroid_structure_entropy_decomposition_determinant_4}
    (h : ∀ᶠ i in (𝒰 : Filter I), preserves_length (φ i)) : preserves_length (U.ultra_limit_torsion_homomorphism φ) := fun ι _ A => by
  rw [ultra_limit_torsion_hom_app, U.ultralimit_map_preserves_rank, ultrafilter_limit_congr_entropy_decomposition_determinant_3 (g := fun _ => theta_log_map A) (h.mono fun i hi => hi ι A), ultrafilter_limit_constant]
theorem D_commutes_with_lim (U' : ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M' N') (d : ∀ i, chain_transfer_class (M i) (M' i)) {D : chain_transfer_class N N'}
    (hD : ∀ ι [Fintype ι] S, D.to_onnf_abbrev ι (U.zmod_char_group_homomorphism S) = U'.zmod_char_group_homomorphism fun i => (d i).to_onnf_abbrev ι (S i)) {x : ∀ i, (M i).F}
    (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) : D.to_module_map (U.ultralimit x) = U'.ultralimit fun i => (d i).to_module_map (x i) :=
  (U.ultraproduct_submodule_lattice_hom Unit).ultrafilter_limit_map_commute (U'.ultraproduct_submodule_lattice_hom Unit) _ _ _ _ _ _ (fun a => by simpa using hD Unit a) hx
theorem ultra_limit_torsion_action_formula {G : Type} [Group G] {b : group_action_on_matroid G N} {g : G} {φ : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_4.Hom (M i).tomatroid_structure_entropy_decomposition_determinant_4}
    (h : ∀ i, preserves_length (φ i))
    (hb : ∀ S, (b.hom g).app Unit (U.zmod_char_group_homomorphism S) = U.zmod_char_group_homomorphism fun i => (φ i).app Unit (S i))
    {x : ∀ i, (M i).F} (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) :
    b.to_module_map g (U.ultralimit x) = U.ultralimit fun i => lift_filter_from_submodule (φ i) (h i Unit) (x i) :=
  (U.ultraproduct_submodule_lattice_hom Unit).ultrafilter_limit_map_commute (U.ultraproduct_submodule_lattice_hom Unit) _ _ _ _ (b.theta_log_map g Unit) ((b.hom g).app Unit).map_top'
    (fun a => by simpa using hb a) hx
end finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation

end entropy_decomposition_determinant
