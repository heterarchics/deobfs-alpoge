module

public import Proofs.ultralimit_module_bound
public import Proofs.spectral_projection_lipschitz
public import Proofs.ultrafilter_limit_cauchy
import Proofs.pushforward_monotonicity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → finite_strict_complete_distance.{u} R} {N N' : finite_strict_complete_distance.{u} R}
  (U : ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 M N)
open normed_smul_metric_space
abbrev limit_of_bounded_antitone (x : ∀ i, (M i).F) : N.F := (U.limit_submodule_lattice_hom Unit).limit_of_bounded_antitone x
theorem ultraproduct_hom_extension (U' : ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 M' N') (φ : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_2.Hom (M' i).tomatroid_structure_entropy_decomposition_determinant_2)
    (h : ∀ᶠ i in (𝒰 : Filter I), preserves_length (φ i)) : ∃ Φ : N.tomatroid_structure_entropy_decomposition_determinant_2.Hom N'.tomatroid_structure_entropy_decomposition_determinant_2, preserves_length Φ ∧
      ∀ ι [Fintype ι] S, Φ.app ι (U.mk_word S) = U'.mk_word fun i => (φ i).app ι (S i) := by
  obtain ⟨π, hπ⟩ := matroid_structure_entropy_decomposition_determinant_2.Hom.pi_lift_algebraic_endomorphism_submodule_2 φ
  have h_comp_app_eq : ∀ ι [Fintype ι] S, (U'.hom.comp π).app ι (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule S) = U'.mk_word fun i => (φ i).app ι (S i) :=
    fun ι _ S => congrArg _ (hπ ι S)
  obtain ⟨Φ, hΦ⟩ := U.hom.nonempty_frobenius_lift (U'.hom.comp π) U.surj fun ι _ A B e => by
    obtain ⟨S, rfl⟩ := matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_bijective.2 A
    obtain ⟨T, rfl⟩ := matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_bijective.2 B
    rw [h_comp_app_eq, h_comp_app_eq, ultraproduct_pseudo_metric_completeness.pushforward_respects_equality U U' h e]
  have bounded_implies_smooth_approximation_existence_and_bounds : ∀ ι [Fintype ι] S, Φ.app ι (U.mk_word S) = U'.mk_word fun i => (φ i).app ι (S i) :=
    fun ι _ S => (hΦ ι _).trans (h_comp_app_eq ι S)
  refine ⟨Φ, fun ι _ A => ?_, bounded_implies_smooth_approximation_existence_and_bounds⟩
  obtain ⟨S, rfl⟩ := U.lifted_map_surjective A
  rw [bounded_implies_smooth_approximation_existence_and_bounds, U'.ultralimit_map_preserves_rank, U.ultralimit_map_preserves_rank]
  exact ultrafilter_limit_congr_entropy_decomposition_determinant_2 (h.mono fun i hi => hi ι (S i))
theorem exists_action_lift {G : I → Type} [∀ i, Group (G i)] (a : ∀ i, group_action_on_matroid (G i) (M i)) : ∃ b : group_action_on_matroid (∀ i, G i) N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.mk_word S) = U.mk_word fun i => ((a i).hom (g i)).app ι (S i) := by
  choose Φ step_bound_transfer hΦ using fun g : ∀ i, G i =>
    U.ultraproduct_hom_extension U (fun i => (a i).hom (g i)) (.of_forall fun i => (a i).hom_is_group_hom (g i))
  refine ⟨⟨⟨Φ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, step_bound_transfer⟩, hΦ⟩ <;> obtain ⟨S, rfl⟩ := U.lifted_map_surjective A
  · simp only [hΦ, Pi.one_apply, matroid_structure_entropy_decomposition_determinant_2.group_action_on_matroid.one]
  · simp only [hΦ, Pi.mul_apply, matroid_structure_entropy_decomposition_determinant_2.group_action_on_matroid.mul]
theorem exists_group_action_lift_single {G : Type} [Group G] (a : ∀ i, group_action_on_matroid G (M i)) : ∃ b : group_action_on_matroid G N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.mk_word S) = U.mk_word fun i => ((a i).hom g).app ι (S i) :=
  let ⟨b, hb⟩ := U.exists_action_lift a
  ⟨b.reindex_T (Pi.constMonoidHom I G), fun g => hb fun _ => g⟩
theorem morphism_preserves_relation (U' : ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 M' N') (d : ∀ i, submodule_morphism (M i) (M' i)) : ∃ D : submodule_morphism N N',
    ∀ ι [Fintype ι] S, D.full_step_window_sub ι (U.mk_word S) = U'.mk_word fun i => (d i).full_step_window_sub ι (S i) := by
  have pass : ∀ ι [Fintype ι], ∃ F : N.Sub ι →o N'.Sub ι, ∀ S, F (U.mk_word S) = U'.mk_word fun i => (d i).full_step_window_sub ι (S i) :=
    fun ι _ => ((U.limit_submodule_lattice_hom ι).exists_map_indexed (U'.limit_submodule_lattice_hom ι) (fun i => (d i).full_step_window_sub ι) 1 (.of_forall fun i =>
      ⟨((d i).full_step_window_sub ι).mono, fun a b _ => by simp only [val_unfold, submodule_morphism.length_preserved_by_graded, one_mul, le_refl]⟩)).imp fun _ => And.left
  choose F hF using pass
  refine ⟨⟨F, fun ι _ A => ?_, fun ι _ => ?_, fun t A => ?_, fun t A => ?_, fun A B => ?_⟩, hF⟩
  · obtain ⟨S, rfl⟩ := U.lifted_map_surjective A
    simp only [hF, ultralimit_map_preserves_rank, submodule_morphism.length_preserved_by_graded]
  · rw [← U.cls_top_eq_top, hF, ← U'.cls_top_eq_top]
    exact congrArg _ (funext fun i => (d i).map_top_is_top ι)
  · obtain ⟨S, rfl⟩ := U.lifted_map_surjective A
    rw [← ultralimit_map_commutes_with_matrix_map, hF, hF, ← ultralimit_map_commutes_with_matrix_map]
    exact U'.limit_submodule_monotone fun i => (d i).map_le t (S i)
  · obtain ⟨S, rfl⟩ := U.lifted_map_surjective A
    rw [← ultralimit_map_commutes_with_matrix_comap, hF, hF, ← ultralimit_map_commutes_with_matrix_comap]
    exact U'.limit_submodule_monotone fun i => (d i).le_comap t (S i)
  · obtain ⟨S, rfl⟩ := U.lifted_map_surjective A
    obtain ⟨T, rfl⟩ := U.lifted_map_surjective B
    simp only [← ultralimit_map_commutes_with_pairing, hF, submodule_morphism.mul_commutes_graded_component_idempotent_decomposition_3]
theorem rank_preserved_under_product_map {M₀ : finite_strict_complete_distance.{u} R} (d : ∀ i, submodule_morphism M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    log_cubed_bound (U.mk_word fun i => (d i).full_step_window_sub ι A) = log_cubed_bound A := by simp only [U.ultralimit_map_preserves_rank, submodule_morphism.length_preserved_by_graded, ultrafilter_limit_constant]
def map_gen_x {M₀ : finite_strict_complete_distance.{u} R} (d : ∀ i, submodule_morphism M₀ (M i)) : submodule_morphism M₀ N where
  full_step_window_sub ι _ := ⟨fun A => U.mk_word fun i => (d i).full_step_window_sub ι A, fun _ _ h => U.limit_submodule_monotone fun i => ((d i).full_step_window_sub ι).mono h⟩
  length_preserved_by_graded := U.rank_preserved_under_product_map d
  map_top_is_top ι _ := (congrArg U.mk_word (funext fun i => (d i).map_top_is_top ι)).trans U.cls_top_eq_top
  map_le t A := (U.ultralimit_map_commutes_with_matrix_map t _).ge.trans (U.limit_submodule_monotone fun i => (d i).map_le t A)
  le_comap t B := (U.limit_submodule_monotone fun i => (d i).le_comap t B).trans (U.ultralimit_map_commutes_with_matrix_comap t _).le
  mul_commutes_graded_component_idempotent_decomposition_3 A B := (congrArg U.mk_word (funext fun i => (d i).mul_commutes_graded_component_idempotent_decomposition_3 A B)).trans (U.ultralimit_map_commutes_with_pairing _ _)
theorem product_module_hom_apply {M₀ : finite_strict_complete_distance.{u} R} (d : ∀ i, submodule_morphism M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.map_gen_x d).full_step_window_sub ι A = U.mk_word fun i => (d i).full_step_window_sub ι A := rfl
theorem product_of_module_elements_is_bounded {M₀ : finite_strict_complete_distance.{u} R} (d : ∀ i, submodule_morphism M₀ (M i)) (x : M₀.F) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 fun i => (d i).to_module_map x :=
  .constant_measure_implies_cauchy (.of_forall fun i => (d i).field_preserved_under_projection_spectral_projection_determinant_2 x)
theorem to_submodule_morphism_coe {M₀ : finite_strict_complete_distance.{u} R} (d : ∀ i, submodule_morphism M₀ (M i)) (x : M₀.F) :
    (U.map_gen_x d).to_module_map x = U.limit_of_bounded_antitone fun i => (d i).to_module_map x :=
  (U.limit_submodule_lattice_hom Unit).ultraprod_morphism_single_source (fun i => (d i).full_step_window_sub Unit) _ _ _ _ _ (fun _ => rfl) x
theorem group_action_compat_with_product_hom {M₀ : finite_strict_complete_distance.{u} R} (d : ∀ i, submodule_morphism M₀ (M i)) {G : Type} [Group G] {a₀ : group_action_on_matroid G M₀}
    {a : ∀ i, group_action_on_matroid G (M i)} (h : ∀ i, (d i).equivariant_submodule_morphism a₀ (a i)) {b : group_action_on_matroid G N}
    (hb : ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.mk_word S) = U.mk_word fun i => ((a i).hom g).app ι (S i)) :
    (U.map_gen_x d).equivariant_submodule_morphism a₀ b := fun g ι _ A => by
  rw [product_module_hom_apply, product_module_hom_apply, hb]; exact congrArg U.mk_word (funext fun i => h i g ι A)
def product_of_linear_maps {M₀ : finite_strict_complete_distance.{u} R} (φ : ∀ i, M₀.tomatroid_structure_entropy_decomposition_determinant_2.Hom (M i).tomatroid_structure_entropy_decomposition_determinant_2) : M₀.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2 := U.hom.comp (matroid_structure_entropy_decomposition_determinant_2.Hom.piLift φ)
theorem product_linear_map_apply {M₀ : finite_strict_complete_distance.{u} R} (φ : ∀ i, M₀.tomatroid_structure_entropy_decomposition_determinant_2.Hom (M i).tomatroid_structure_entropy_decomposition_determinant_2) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.product_of_linear_maps φ).app ι A = U.mk_word fun i => (φ i).app ι A := rfl
theorem product_linear_map_continuous {M₀ : finite_strict_complete_distance.{u} R} {φ : ∀ i, M₀.tomatroid_structure_entropy_decomposition_determinant_2.Hom (M i).tomatroid_structure_entropy_decomposition_determinant_2}
    (h : ∀ᶠ i in (𝒰 : Filter I), preserves_length (φ i)) : preserves_length (U.product_of_linear_maps φ) := fun ι _ A => by
  rw [product_linear_map_apply, ultralimit_map_preserves_rank, ultrafilter_limit_congr_entropy_decomposition_determinant_2 (g := fun _ => log_cubed_bound A) (h.mono fun _ e => e ι A), ultrafilter_limit_constant]
theorem embedding_preserves_ultralimit (U' : ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 M' N') (d : ∀ i, submodule_morphism (M i) (M' i)) {D : submodule_morphism N N'}
    (hD : ∀ ι [Fintype ι] S, D.full_step_window_sub ι (U.mk_word S) = U'.mk_word fun i => (d i).full_step_window_sub ι (S i)) {x : ∀ i, (M i).F}
    (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) : D.to_module_map (U.limit_of_bounded_antitone x) = U'.limit_of_bounded_antitone fun i => (d i).to_module_map (x i) :=
  (U.limit_submodule_lattice_hom Unit).ultraprod_morphism_commutes (U'.limit_submodule_lattice_hom Unit) (fun i => (d i).full_step_window_sub Unit) _ _ _ _ _ (hD Unit) hx
theorem map_commutes_with_ultrafilter_limit {G : Type} [Group G] {b : group_action_on_matroid G N} {g : G} {φ : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_2.Hom (M i).tomatroid_structure_entropy_decomposition_determinant_2}
    (h : ∀ i, preserves_length (φ i)) (hb : ∀ S, (b.hom g).app Unit (U.mk_word S) = U.mk_word fun i => (φ i).app Unit (S i))
    {x : ∀ i, (M i).F} (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) : b.to_module_map g (U.limit_of_bounded_antitone x) = U.limit_of_bounded_antitone fun i => cone_maps_to_cone (φ i) (h i Unit) (x i) :=
  (U.limit_submodule_lattice_hom Unit).ultraprod_morphism_commutes (U.limit_submodule_lattice_hom Unit) _ (fun i => h i Unit) (fun i => (φ i).hom_map_top_hom_submodule_lattice_action_2) _ (b.log_cubed_bound g Unit)
    (b.hom g).hom_map_top_hom_submodule_lattice_action_2 hb hx
end finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation

end entropy_decomposition_determinant
