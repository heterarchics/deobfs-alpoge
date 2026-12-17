module

public import Proofs.step_norm_decomposition
public import Proofs.approximable_valuation_place
public import Proofs.empty_module_8
public import Proofs.step_indicator_integral_2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_2
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Sub.sub_map_le_of_le (f : M.algEndoSubalgebra) {A B : M.Sub ι} (h : A ≤ B) : A.map_algEndo f ≤ B.map_algEndo f :=
  Submodule.map_mono h

def Sub.filter_structure_shift_lift_convexity (f : Module.End R M.W) (S : M.Sub ι) : Prop := ∀ x ∈ S.1, (fun i => f (x i)) ∈ S.1

omit [Fintype κ] in
theorem end_commutes_with_matrix_linear_combination (f : Module.End R M.W) (t : Matrix κ ι R) (x : ι → M.W) :
    base_tag_true M.W t (fun i => f (x i)) = fun k => f (base_tag_true M.W t x k) := by
  funext k
  simp [mulVec_apply_x]

theorem sub_module_closure_inductive.upper_range_set_is_closed {𝒰 : Set (M.Sub Unit)} {f : Module.End R M.W} (h : ∀ U ∈ 𝒰, U.filter_structure_shift_lift_convexity f) {S : M.Sub ι}
    (hS : sub_module_closure_inductive 𝒰 ι S) : S.filter_structure_shift_lift_convexity f := by
  induction hS with
  | gen hU => exact h _ hU
  | bot =>
    intro x hx
    rw [Sub.mem_submodule_bot_iff.1 hx, Sub.mem_submodule_bot_iff]
    exact funext fun _ => map_zero f
  | inf _ _ a b => exact fun x hx => ⟨a x hx.1, b x hx.2⟩
  | sup _ _ a b =>
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Sub.submodule_sup_mem_iff.1 hx
    exact Sub.submodule_sup_mem_iff.2 ⟨_, a y hy, _, b z hz, funext fun _ => (map_add f _ _).symm⟩
  | map t _ a =>
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, a x hx, end_commutes_with_matrix_linear_combination f t x⟩
  | comap t _ a =>
    intro x hx
    rw [Sub.mem_sub_comap, end_commutes_with_matrix_linear_combination]
    exact a _ hx

theorem Sub.submodule_splits_iff_invariant {e : M.algEndoSubalgebra} (he : e * e = e) (S : M.Sub ι) :
    S = (S ⊓ Sub.map_algEndo e ⊤) ⊔ (S ⊓ Sub.map_algEndo (1 - e) ⊤) ↔ S.filter_structure_shift_lift_convexity e.1 := by
  have idem : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  constructor
  · intro h x hx
    rw [h] at hx
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Sub.submodule_sup_mem_iff.1 hx
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [idem]) hy
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    exact Sub.submodule_sup_mem_iff.2 ⟨fun i => e.1 (x i), ⟨h x hx, x, trivial, rfl⟩,
      fun i => (1 - e).1 (x i), ⟨S.1.sub_mem hx (h x hx), x, trivial, rfl⟩, funext fun i => by simp⟩
end matroid_structure_entropy_decomposition_determinant_2

namespace finite_strict_complete_distance
open normed_smul_metric_space matroid_structure_entropy_decomposition_determinant_2
variable {R : Type} [CommRing R] {M N : finite_strict_complete_distance.{u} R} {ι : Type} [Fintype ι]

theorem rank_preserved_under_injective_map_matroid_filtration_valuation_2 {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (hf : Function.Injective f.1) (S : M.Sub Unit) :
    neg_log (S.map_algEndo f : M.Sub Unit) = neg_log S := by
  obtain ⟨Γ, hΓ, mem⟩ := f.2
  let G : M.Sub (Unit ⊕ Unit) := ⟨Γ, hΓ⟩ ⊓ S.reindex_T (if_then_pick R Sum.inl)
  have hG : ∀ x, x ∈ G.1 ↔ x (.inr ()) = f.1 (x (.inl ())) ∧ (fun _ : Unit => x (.inl ())) ∈ S.1 := fun x =>
    and_congr (mem x) Sub.sub_comap_of_linearMap_mem
  have left : G.map (if_then_pick R Sum.inl) = S := Sub.ext fun y => Sub.sub_map_of_linearMap_mem.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y fun _ => f.1 (y ()), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right : G.map (if_then_pick R Sum.inr) = S.map_algEndo f := Sub.ext fun y => Sub.sub_map_of_linearMap_mem.trans
    ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, e ▸ funext fun _ => ((hG x).1 hx).1.symm⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨(congrFun e ()).symm, hz⟩, rfl⟩⟩
  have zero : ∀ x ∈ G.1, x (.inl ()) = 0 → x = 0 := fun x hx h => funext fun
    | .inl () => h
    | .inr () => by rw [((hG x).1 hx).1, h, map_zero]; rfl
  have h_inf_eq_bot : G ⊓ Sub.reindex_T (if_then_pick R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (congrFun (Sub.mem_submodule_bot_iff.1 (Sub.sub_comap_of_linearMap_mem.1 hx.2)) ())
  have h_inf_eq_bot_2 : G ⊓ Sub.reindex_T (if_then_pick R Sum.inr) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (hf (((hG x).1 hx.1).1.symm.trans
      ((congrFun (Sub.mem_submodule_bot_iff.1 (Sub.sub_comap_of_linearMap_mem.1 hx.2)) ()).trans (map_zero f.1).symm)))
  have h₁ := entropy_map_add_comap (if_then_pick R Sum.inl) G
  have h₂ := entropy_map_add_comap (if_then_pick R Sum.inr) G
  rw [left, h_inf_eq_bot] at h₁
  rw [right, h_inf_eq_bot_2] at h₂
  linarith

theorem exists_isometry_fixed_points_characterization {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (hf : Function.Bijective f.1) : ∃ φ : M.F → M.F, Isometry φ ∧
    ∀ y, φ y = y ↔ ∀ a, (y.step a).filter_structure_shift_lift_convexity f.1 := by
  have top : Sub.map_algEndo f (⊤ : M.Sub Unit) = ⊤ := top_le_iff.1 fun y _ => by
    obtain ⟨w, hw⟩ := hf.2 (y ())
    exact ⟨fun _ => w, trivial, funext fun _ => hw⟩
  have inf : ∀ A B : M.Sub Unit, Sub.map_algEndo f (A ⊓ B) = A.map_algEndo f ⊓ B.map_algEndo f := fun A B =>
    Subtype.ext (Submodule.map_inf _ fun x y e => funext fun i => hf.1 (congrFun e i))
  let F : M.Sub Unit →o M.Sub Unit := ⟨Sub.map_algEndo f, fun _ _ => Sub.sub_map_le_of_le f⟩
  refine ⟨step_function_structure_entropy_decomposition_determinant.ball_map F (rank_preserved_under_injective_map_matroid_filtration_valuation_2 hf.1) top, Isometry.of_dist_eq (step_function_structure_entropy_decomposition_determinant.map_preserves_distance_orthogonal_pair_lattice_steps_2 F _ top inf), fun y => ⟨?_, ?_⟩⟩
  · intro h a x hx
    rw [← h]
    exact ⟨x, hx, rfl⟩
  · intro h
    refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => rank_antisymm_matroid_filtration_valuation_2 ?_ (rank_preserved_under_injective_map_matroid_filtration_valuation_2 hf.1 _).ge)
    rintro _ ⟨x, hx, rfl⟩
    exact h a x hx

section height_function_structure_valuation_module_main_theorems
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

theorem generated_submodule_in_closure_matroid_filtration_valuation_2 {S : M.Sub ι} (h : sub_module_closure_inductive 𝒰 ι S) : S ∈ M.height_function_structure_valuation_module_main_theorems 𝒰 ι := fun ε hε => ⟨S, h, by rwa [valued_lattice.dist_self_eq_zero_modular_lattice_metric]⟩

theorem approximation_in_closure {S : M.Sub ι} (h : ∀ ε > 0, ∃ T ∈ M.height_function_structure_valuation_module_main_theorems 𝒰 ι, valued_lattice.join_meet_val_diff S T < ε) : S ∈ M.height_function_structure_valuation_module_main_theorems 𝒰 ι := fun ε hε => by
  obtain ⟨T, hT, h₁⟩ := h _ (half_pos hε)
  obtain ⟨B, hB, h₂⟩ := hT _ (half_pos hε)
  exact ⟨B, hB, by linarith [valued_lattice.triangle_inequality_relation S T B]⟩

theorem val_mono_of_divides (h : 𝒰 ⊆ 𝒰') : M.height_function_structure_valuation_module_main_theorems 𝒰 ι ⊆ M.height_function_structure_valuation_module_main_theorems 𝒰' ι := fun _ hS ε hε =>
  (hS ε hε).imp fun _ hB => ⟨hB.1.mono fun _ hU => .gen (h hU), hB.2⟩

variable {φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2} (hφ : ∀ S : M.Sub ι, neg_log (M := N) (φ.app ι S) = neg_log S)
include hφ

theorem app_distance_nonincreasing (S T : M.Sub ι) : valued_lattice.join_meet_val_diff (L := N.Sub ι) (φ.app ι S) (φ.app ι T) ≤ valued_lattice.join_meet_val_diff S T :=
  valued_lattice.sub_map_distance_le (L := M.Sub ι) (L' := N.Sub ι) (fun _ _ => φ.mono) hφ S T

theorem app_maps_closure_into_closure (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : S ∈ M.height_function_structure_valuation_module_main_theorems 𝒰 ι) : φ.app ι S ∈ N.height_function_structure_valuation_module_main_theorems 𝒱 ι :=
  fun ε hε => (hS ε hε).elim fun B hB =>
    ⟨_, φ.product_eval (fun U hU => .gen (h U hU)) hB.1, (app_distance_nonincreasing hφ S B).trans_lt hB.2⟩
end height_function_structure_valuation_module_main_theorems

theorem app_identity_on_closure {𝒰 : Set (M.Sub Unit)} {φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2} (hφ : ∀ S : M.Sub ι, neg_log (φ.app ι S) = neg_log S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.height_function_structure_valuation_module_main_theorems 𝒰 ι) : φ.app ι S = S := by
  refine valued_lattice.eq_of_rel_sum_zero (L := M.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (valued_lattice.symmetric_rel_nonneg _ _))
  obtain ⟨B, hB, hd⟩ := hS _ (half_pos hε)
  have fix : φ.app ι B = B := φ.hom_agree_on_covered (ψ := Hom.to_nnreal_instance _) h hB
  have h₁ := app_distance_nonincreasing hφ S B
  have h₂ := valued_lattice.triangle_inequality_relation (L := M.Sub ι) (φ.app ι S) B S
  rw [fix] at h₁
  rw [valued_lattice.dist_comm_modular_lattice_metric_2 B S] at h₂
  linarith

section is_fixed_by_group_element
variable {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (hm : x.step_mean = 0)
include h hm

theorem equivalence_characterized_by_set : ∃ E : Set M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, (∀ e ∈ E, e * e = e) ∧
    ∀ S : M.Sub Unit, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' S ↔ ∀ e ∈ E, S.filter_structure_shift_lift_convexity e.1 := by
  choose e he h₁ h₂ using idempotent_decomposition_from_equivalence h
  refine ⟨{f | ∃ a ha, e a ha = f}, ?_, fun S => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact he a ha
  · rw [step_decomposition_iff h hm]
    constructor
    · rintro hS _ ⟨a, ha, rfl⟩
      rw [← Sub.submodule_splits_iff_invariant (he a ha), h₁, h₂]
      exact hS a ha
    · intro hS a ha
      rw [← h₁ a ha, ← h₂ a ha]
      exact (Sub.submodule_splits_iff_invariant (he a ha) S).2 (hS _ ⟨a, ha, rfl⟩)

theorem equivalence_preserved_in_closure {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' U) {S : M.Sub Unit}
    (hS : S ∈ M.height_function_structure_valuation_module_main_theorems 𝒰 Unit) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' S := by
  obtain ⟨E, -, hE⟩ := equivalence_characterized_by_set h hm
  refine (congruence_set_is_closed x x').closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  refine ⟨step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule B, (hE B).2 fun e he => hB.upper_range_set_is_closed fun U hU => (hE U).1 (h𝒰 U hU) e he, ?_⟩
  rw [← step_function_structure_entropy_decomposition_determinant.squared_distance_equals_bilinear_form] at hd
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hd
end is_fixed_by_group_element

theorem projection_preserves_relation_matroid_filtration_valuation {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1) {n n' m m' y : M.F}
    (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hn : n.step_mean = 0) (hm : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair m m') (km : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element n n' m) (h_orthogonal_all : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element n n' m')
    (span_decomposition_modular : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element n n' y) : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element n n' (katet_metric_space.proj {z | sieve_parameter_conditions m m' z} y) := by
  obtain ⟨E, idem, hE⟩ := equivalence_characterized_by_set h hn
  refine fun a => (hE _).2 fun e he => ?_
  have partial_diag_product : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val (idem e he)) w
  let f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := 1 + (α - 1) • e
  have hf : ∀ w, f.1 w = w + (α - 1) • e.1 w := fun _ => rfl
  have bij : Function.Bijective f.1 := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun w => w + (α⁻¹ - 1) • e.1 w, fun w => ?_, fun w => ?_⟩ <;>
      simp only [hf, map_add, _root_.map_smul, partial_diag_product] <;> match_scalars <;> field_simp <;> ring
  have upper_range_set_is_closed : ∀ S : M.Sub Unit, S.filter_structure_shift_lift_convexity f.1 ↔ S.filter_structure_shift_lift_convexity e.1 := fun S => by
    refine ⟨fun hS x hx => ?_, fun hS x hx => S.1.add_mem hx (S.1.smul_mem (α - 1) (hS x hx))⟩
    convert S.1.smul_mem (α - 1)⁻¹ (S.1.sub_mem (hS x hx) hx) using 1
    funext i
    simp [hf, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 h₁)]
  obtain ⟨φ, iso, fix⟩ := exists_isometry_fixed_points_characterization bij
  have eval_with_bound : ∀ z, step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element n n' z → φ z = z := fun z hz =>
    (fix z).2 fun b => (upper_range_set_is_closed _).2 ((hE _).1 (hz b) e he)
  have zero : φ 0 = 0 := eval_with_bound 0 ((h.step_decomposition_iff 0).2 (dist_relation_zero n n'))
  have cc := congruence_set_compact hm
  have hp : sieve_parameter_conditions m m' (katet_metric_space.proj {z | sieve_parameter_conditions m m' z} y) := katet_metric_space.proj_mem cc y
  refine (upper_range_set_is_closed _).1 ((fix _).1 (katet_metric_space.proj_uniqueness cc ?_ ?_) a)
  · rwa [Set.mem_ofPred_eq, sieve_parameter_conditions, ← eval_with_bound m km, ← eval_with_bound m' h_orthogonal_all, inner_preserved_by_isometry_normed_cone_structure iso zero, inner_preserved_by_isometry_normed_cone_structure iso zero, eval_with_bound m km,
      eval_with_bound m' h_orthogonal_all]
  · nth_rw 1 [← eval_with_bound y span_decomposition_modular]
    exact (iso.dist_eq _ _).le
end finite_strict_complete_distance

end entropy_decomposition_determinant
