module

public import Proofs.approximable_valuation_place
public import Proofs.modular_lattice_step_metric

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.finite_strict_complete_distance
open normed_smul_metric_space
universe u
variable {R : Type} [CommRing R]

section Isometric
variable {M N : finite_strict_complete_distance.{u} R} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) {ι : Type} [Fintype ι]

theorem lattice_meet_preserved (h : ∀ A : M.Sub ι, log_cubed_bound (M := N) (φ.app ι A) = log_cubed_bound A) (A B : M.Sub ι) :
    valued_lattice.join_meet_val_diff (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = valued_lattice.join_meet_val_diff A B := by
  change log_cubed_bound (M := N) (φ.app ι A ⊔ φ.app ι B) - log_cubed_bound (M := N) (φ.app ι A ⊓ φ.app ι B) = log_cubed_bound (A ⊔ B) - log_cubed_bound (A ⊓ B)
  rw [← φ.hom_map_sup_hom_submodule_lattice_action_2, ← φ.hom_map_inf_hom_submodule_lattice_action_2, h, h]

theorem app_injective_matroid_filtration_valuation (h : ∀ A : M.Sub ι, log_cubed_bound (M := N) (φ.app ι A) = log_cubed_bound A) : Function.Injective (φ.app ι) :=
  fun A B e => valued_lattice.eq_of_rel_sum_zero (L := M.Sub ι) (by rw [← lattice_meet_preserved φ h, e, valued_lattice.dist_self_eq_zero_modular_lattice_metric])

theorem app_preserves_supremum_matroid_filtration_valuation_2 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.hom_map_finset_sup_hom_submodule_lattice_action_2 _ A

theorem app_unique_on_generating_set {ψ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2} {𝒰 : Set (M.Sub Unit)} (hgen : M.approximable_set_matroid_filtration_valuation 𝒰 ι = Set.univ)
    (hφ : ∀ A : M.Sub ι, log_cubed_bound (M := N) (φ.app ι A) = log_cubed_bound A) (hψ : ∀ A : M.Sub ι, log_cubed_bound (M := N) (ψ.app ι A) = log_cubed_bound A)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) (A : M.Sub ι) : φ.app ι A = ψ.app ι A := by
  refine valued_lattice.eq_of_rel_sum_zero (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (valued_lattice.symmetric_rel_nonneg _ _))
  obtain ⟨B, hB, d⟩ := hgen.ge (Set.mem_univ A) (ε / 2) (half_pos hε)
  have triangular_map := valued_lattice.triangle_inequality_relation (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [lattice_meet_preserved φ hφ, φ.hom_agree_on_covered h hB, lattice_meet_preserved ψ hψ, valued_lattice.dist_comm_modular_lattice_metric_2 B] at triangular_map
  linarith

variable (h : ∀ A : M.Sub Unit, log_cubed_bound (M := N) (φ.app Unit A) = log_cubed_bound A)
theorem preserves_distance_matroid_filtration_valuation (x y : M.F) : inner_product_form (cone_maps_to_cone φ h x) (cone_maps_to_cone φ h y) = inner_product_form x y := inner_preserved_by_isometry_normed_cone_structure (isometry_is_isometry φ h) (isometry_maps_zero_to_zero_matroid_filtration_valuation φ h) x y
theorem isometry_preserves_component (x : M.F) : (cone_maps_to_cone φ h x).step_mean = x.step_mean := step_function_structure_entropy_decomposition_determinant.map_mean_preserved _ _ _ x
theorem preserves_order_relation {x y : M.F} : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (cone_maps_to_cone φ h x) (cone_maps_to_cone φ h y) ↔ step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x y := by
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, ← isometry_preserves_addition_matroid_filtration_valuation, ← isometry_maps_zero_to_zero_matroid_filtration_valuation φ h, (isometry_is_isometry φ h).injective.eq_iff]
theorem isometry_preserves_ternary_relation_iff {n n' x : M.F} (o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (k : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' x) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (cone_maps_to_cone φ h n) (cone_maps_to_cone φ h n') (cone_maps_to_cone φ h x) := by
  rw [((preserves_order_relation φ h).2 o).step_decomposition_iff, preserves_distance_matroid_filtration_valuation, preserves_distance_matroid_filtration_valuation]
  exact (o.step_decomposition_iff x).1 k

theorem surjective_functor_on_range {y : N.F} (hy : ∀ a, y.step a ∈ Set.range (φ.app Unit)) : ∃ x : M.F, cone_maps_to_cone φ h x = y := by
  choose s hs using hy
  have inj := app_injective_matroid_filtration_valuation φ h
  have mono : Monotone (φ.app Unit) := fun _ _ => φ.mono
  have anti : Antitone s := fun a b hab => by
    rw [← inf_eq_left]
    refine inj ?_
    rw [φ.hom_map_inf_hom_submodule_lattice_action_2, hs, hs]
    exact inf_eq_left.2 (y.anti hab)
  have realized_L_lipschitz : ∀ A B : M.Sub Unit, B ≤ A →
      val (L := N.Sub Unit) (φ.app Unit A) - val (L := N.Sub Unit) (φ.app Unit B) ≤ 1 * (val A - val B) :=
    fun A B _ => by simp only [val_unfold, h, one_mul, le_refl]
  have h_val_eq_step : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, val_unfold, val_unfold, h]
  have val_eq_M_val : entropy_decomposition_determinant.top_val (M.Sub Unit) = entropy_decomposition_determinant.top_val (N.Sub Unit) := by
    rw [entropy_decomposition_determinant.top_val, entropy_decomposition_determinant.top_val, val_unfold, val_unfold, ← h, φ.hom_map_top_hom_submodule_lattice_action_2]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, step_function_structure_entropy_decomposition_determinant.ext (funext hs)⟩
  · have : Nonempty (Set.Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Set.Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', valued_complete_lattice.lipschitz_monotone_commutes_iInf_public (L' := N.Sub Unit) mono realized_L_lipschitz dir]
    simp only [hs]
  · rw [valued_complete_lattice.lipschitz_monotone_commutes_iSup_public (L' := N.Sub Unit) mono realized_L_lipschitz anti.directed_le, φ.hom_map_top_hom_submodule_lattice_action_2]
    simp only [hs]
    exact y.top
  · rw [valued_complete_lattice.lipschitz_monotone_commutes_iInf_public (L' := N.Sub Unit) mono realized_L_lipschitz anti.directed_ge, φ.hom_map_bot_hom_submodule_lattice_action_2]
    simp only [hs]
    exact y.bot
  · simpa only [h_val_eq_step] using y.h_integrable_on
  · simpa only [h_val_eq_step, val_eq_M_val] using y.h_integrable_3
end Isometric

section Gen
variable (M : finite_strict_complete_distance.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]
theorem compatible_with_gen (A : (M.gen 𝒰).Sub ι) : log_cubed_bound (M := M) ((M.place_hom_to_valuation 𝒰).app ι A) = log_cubed_bound A := rfl
theorem mem_range_iff_mem {A : M.Sub ι} : A ∈ Set.range ((M.place_hom_to_valuation 𝒰).app ι) ↔ A ∈ M.approximable_set_matroid_filtration_valuation 𝒰 ι := by
  constructor
  · rintro ⟨B, rfl⟩
    exact B.2.2
  · intro h
    exact ⟨⟨A.1, A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩, rfl⟩
theorem implies_mem {A : M.Sub ι} (h : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι A) : A ∈ M.approximable_set_matroid_filtration_valuation 𝒰 ι :=
  fun _ hε => ⟨A, h, by rwa [valued_lattice.dist_self_eq_zero_modular_lattice_metric]⟩

variable {M 𝒰}
theorem lift_subobject_along_hom {N : finite_strict_complete_distance.{u} R} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι B) :
    ∃ A, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒱 ι A ∧ φ.app ι A = B := by
  induction hB with
  | gen hU => obtain ⟨V, hV, e⟩ := h _ hU; exact ⟨V, .gen hV, e⟩
  | bot => exact ⟨⊥, .bot _, φ.hom_map_bot_hom_submodule_lattice_action_2⟩
  | inf _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.inf b, φ.hom_map_inf_hom_submodule_lattice_action_2 A B⟩
  | sup _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.sup b, φ.hom_map_sup_hom_submodule_lattice_action_2 A B⟩
  | map t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.map t, φ.graded_component_homomorphism_compat t A⟩
  | comap t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.comap t, φ.reindex_t_app t A⟩

theorem gen_is_univ {𝒱 : Set ((M.gen 𝒰).Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.place_hom_to_valuation 𝒰).app Unit V = U) :
    (M.gen 𝒰).approximable_set_matroid_filtration_valuation 𝒱 ι = Set.univ := Set.eq_univ_of_forall fun A ε hε => by
  obtain ⟨B, hB, d⟩ := (M.mem_range_iff_mem 𝒰).1 ⟨A, rfl⟩ ε hε
  obtain ⟨B', hB', rfl⟩ := lift_subobject_along_hom (M.place_hom_to_valuation 𝒰) h hB
  exact ⟨B', hB', by rwa [lattice_meet_preserved _ (M.compatible_with_gen 𝒰)] at d⟩
end Gen

end entropy_decomposition_determinant.finite_strict_complete_distance
