module

public import Proofs.cover_quotient_matroid
public import Proofs.step_function_lattice_metric

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.finite_strict_complete_distance
open normed_smul_metric_space
universe u
variable {R : Type} [CommRing R]

section Isometric
variable {M N : finite_strict_complete_distance.{u} R} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4) {ι : Type} [Fintype ι]

theorem lattice_join_preservation (h : ∀ A : M.Sub ι, theta_log_map (M := N) (φ.app ι A) = theta_log_map A) (A B : M.Sub ι) :
    valued_lattice.D1_lt_d (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = valued_lattice.D1_lt_d A B := by
  unfold valued_lattice.D1_lt_d
  rw [← SupHomClass.map_sup, ← InfHomClass.map_inf, val_unfold, val_unfold, h, h,
    val_unfold, val_unfold]

theorem injective_from_compatible_nakayama (h : ∀ A : M.Sub ι, theta_log_map (M := N) (φ.app ι A) = theta_log_map A) :
    Function.Injective (φ.app ι) := fun A B e =>
  valued_lattice.edist_eq_zero_implies_eq (by rw [← lattice_join_preservation φ h, e, valued_lattice.dist_self_eq_zero_modular_lattice_metric])

theorem app_preserves_supremum_matroid_filtration_valuation_3 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, map_finset_sup]
  rfl

theorem equal_on_all_submodules {ψ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4} {𝒰 : Set (M.Sub Unit)} (hgen : M.compatible_subring_structure 𝒰 ι = Set.univ)
    (hφ : ∀ A : M.Sub ι, theta_log_map (M := N) (φ.app ι A) = theta_log_map A)
    (hψ : ∀ A : M.Sub ι, theta_log_map (M := N) (ψ.app ι A) = theta_log_map A)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) (A : M.Sub ι) : φ.app ι A = ψ.app ι A := by
  have hw : ∀ {κ : Type} [Fintype κ] {B : M.Sub κ}, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 κ B → φ.app κ B = ψ.app κ B := by
    intro κ _ B hB
    induction hB with
    | gen hU => exact h _ hU
    | bot => rw [BotHomClass.map_bot, BotHomClass.map_bot]
    | inf _ _ ha hb => rw [InfHomClass.map_inf, InfHomClass.map_inf, ha, hb]
    | sup _ _ ha hb => rw [SupHomClass.map_sup, SupHomClass.map_sup, ha, hb]
    | map t _ ha => rw [φ.eval_map_commutes_group_action_estimates, ψ.eval_map_commutes_group_action_estimates, ha]
    | comap t _ ha => rw [φ.reindex_t_app, ψ.reindex_t_app, ha]
  have hA : A ∈ M.compatible_subring_structure 𝒰 ι := hgen ▸ Set.mem_univ A
  refine valued_lattice.edist_eq_zero_implies_eq (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
    (valued_lattice.dist_nonneg_modular_lattice_metric _ _))
  obtain ⟨B, hB, hd⟩ := hA (ε / 2) (half_pos hε)
  have t := valued_lattice.edist_triangle_inequality (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [lattice_join_preservation φ hφ, hw hB, lattice_join_preservation ψ hψ, valued_lattice.dist_comm_modular_lattice_metric_3 B A] at t
  linarith

variable (h : ∀ A : M.Sub Unit, theta_log_map (M := N) (φ.app Unit A) = theta_log_map A)

theorem preserves_inner_product (x y : M.F) : fin_sum_inclusion (lift_filter_from_submodule φ h x) (lift_filter_from_submodule φ h y) = fin_sum_inclusion x y := map_preserves_distance_matroid_filtration_valuation φ h x y

theorem preserves_valuation (x : M.F) : (lift_filter_from_submodule φ h x).step_mean = x.step_mean := by
  simp only [step_function_structure_entropy_decomposition_determinant.step_mean, isometry_preserves_norm_probabilistic_independence_bounds_3]

theorem preserves_adjacency {x y : M.F} : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (lift_filter_from_submodule φ h x) (lift_filter_from_submodule φ h y) ↔ step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x y := by
  unfold step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair
  rw [← map_preserves_addition_matroid_filtration_valuation, ← map_preserves_zero_matroid_filtration_valuation φ h]
  exact (map_is_isometry_matroid_filtration_valuation φ h).injective.eq_iff

private theorem commutes_with_matroid_filtration_valuation (S : M.Sub Unit) : step_function_structure_entropy_decomposition_determinant.lift_equiv (φ.app Unit S) = lift_filter_from_submodule φ h (step_function_structure_entropy_decomposition_determinant.lift_equiv S) :=
  by unfold lift_filter_from_submodule; rw [step_function_structure_entropy_decomposition_determinant.f_preserves_step]; rfl

theorem preserves_relation_matroid_filtration_valuation_3 {n n' x : M.F} (o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (k : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' x) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (lift_filter_from_submodule φ h n) (lift_filter_from_submodule φ h n') (lift_filter_from_submodule φ h x) := by
  intro a
  have preserves_mem := k a
  unfold step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level at preserves_mem ⊢
  rw [isometry_step_commutes, commutes_with_matroid_filtration_valuation φ h, preserves_inner_product, preserves_inner_product]
  exact preserves_mem

theorem surjectivity_from_range_condition {y : N.F} (hy : ∀ a, y.step a ∈ Set.range (φ.app Unit)) :
    ∃ x : M.F, lift_filter_from_submodule φ h x = y := by
  set e := φ.app Unit
  choose g hg using hy
  have inj : Function.Injective e := injective_from_compatible_nakayama φ h
  have hle : ∀ A B, e A ≤ e B → A ≤ B := fun A B hAB =>
    inf_eq_left.mp (inj (by rw [InfHomClass.map_inf, inf_eq_left.mpr hAB]))
  have boolean_component_weight : ∀ a, val (g a) = val (y.step a) := fun a => by
    rw [← hg a, val_unfold, val_unfold, h]
  have hm : entropy_decomposition_determinant.lift_sum_formula (M.Sub Unit) = entropy_decomposition_determinant.lift_sum_formula (N.Sub Unit) := by
    unfold entropy_decomposition_determinant.lift_sum_formula
    rw [val_unfold, val_unfold, ← h, TopHomClass.map_top]
  have hs : step_function_props g :=
    { anti := fun a b hab => hle _ _ (by rw [hg, hg]; exact y.anti hab)
      left := fun a => le_antisymm
        (le_iInf₂ fun b hb => hle _ _ (by rw [hg, hg]; exact y.anti hb.le))
        (hle _ _ (by
          rw [hg a, y.left a]
          exact le_iInf₂ fun b hb => by rw [← hg b]; exact OrderHomClass.mono e (iInf₂_le b hb)))
      top := eq_top_iff.mpr (hle _ _ (by
        rw [TopHomClass.map_top, ← y.top]
        exact iSup_le fun a => by rw [← hg a]; exact OrderHomClass.mono e (le_iSup g a)))
      bot := eq_bot_iff.mpr (hle _ _ (by
        rw [BotHomClass.map_bot, ← y.bot]
        exact le_iInf fun a => by rw [← hg a]; exact OrderHomClass.mono e (iInf_le g a)))
      h_integrable_on := by simp only [boolean_component_weight]; exact y.h_integrable_on
      h_integrable_4 := by simp only [boolean_component_weight, hm]; exact y.h_integrable_4 }
  exact ⟨step_function_structure_entropy_decomposition_determinant.of_exists_and_bound g hs, step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by rw [isometry_step_commutes]; exact hg a)⟩
end Isometric

section Gen
variable (M : finite_strict_complete_distance.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]

theorem gen_nakayama_preserved (A : (M.gen 𝒰).Sub ι) : theta_log_map (M := M) ((M.place_hom_to_valuation 𝒰).app ι A) = theta_log_map A := rfl

theorem range_char_membership {A : M.Sub ι} :
    A ∈ Set.range ((M.place_hom_to_valuation 𝒰).app ι) ↔ A ∈ M.compatible_subring_structure 𝒰 ι := by
  rw [cover_app_range_eq_cover_op]

theorem implies_membership_matroid_filtration_valuation {A : M.Sub ι} (h : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι A) : A ∈ M.compatible_subring_structure 𝒰 ι := cover_membership_implies_cover_op h

variable {M 𝒰}
theorem lifting_submodule {N : finite_strict_complete_distance.{u} R} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4) {𝒱 : Set (M.Sub Unit)}
    {𝒰 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι}
    (hB : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι B) : ∃ A, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒱 ι A ∧ φ.app ι A = B := by
  induction hB with
  | gen hU =>
    obtain ⟨V, hV, e⟩ := h _ hU
    exact ⟨V, .gen hV, e⟩
  | bot κ => exact ⟨⊥, .bot κ, BotHomClass.map_bot _⟩
  | inf _ _ ha hb =>
    obtain ⟨A, hA, rfl⟩ := ha
    obtain ⟨A', hA', rfl⟩ := hb
    exact ⟨A ⊓ A', .inf hA hA', InfHomClass.map_inf _ _ _⟩
  | sup _ _ ha hb =>
    obtain ⟨A, hA, rfl⟩ := ha
    obtain ⟨A', hA', rfl⟩ := hb
    exact ⟨A ⊔ A', .sup hA hA', SupHomClass.map_sup _ _ _⟩
  | map t _ ha =>
    obtain ⟨A, hA, rfl⟩ := ha
    exact ⟨A.map t, .map t hA, φ.eval_map_commutes_group_action_estimates t A⟩
  | comap t _ ha =>
    obtain ⟨A, hA, rfl⟩ := ha
    exact ⟨A.preimage_2 t, .comap t hA, φ.reindex_t_app t A⟩

theorem gen_generates_universe {𝒱 : Set ((M.gen 𝒰).Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.place_hom_to_valuation 𝒰).app Unit V = U) :
    (M.gen 𝒰).compatible_subring_structure 𝒱 ι = Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← gen_cover_at_unit_is_universal (M := M) (𝒰 := 𝒰) (ι := ι)]
  refine compatible_subring_structure.mono fun W hW => ?_
  obtain ⟨V, hV, e⟩ := h _ hW
  exact (app_is_homomorphism.implies_injective_at_zero e) ▸ cover_membership_implies_cover_op (.gen hV)
end Gen

end entropy_decomposition_determinant.finite_strict_complete_distance
