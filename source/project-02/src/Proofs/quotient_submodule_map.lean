module

public import Proofs.submodule_morphism_bounds
public import Proofs.stabilizer_subalgebra

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open matroid_structure_entropy_decomposition_determinant_2 matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (O : M.Sub Unit)

def mk_word : M.W →ₗ[K] (matrix_step_filtration_foundations.max_abs_value ⊤ O le_top).W where
  toFun w := Submodule.Quotient.mk ⟨fun _ => w, trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lifted_map_surjective : Function.Surjective (mk_word O) := fun y => by
  obtain ⟨⟨x, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨x (), rfl⟩

variable {O}

theorem quotient_mk_zero_iff_mem {w : M.W} : mk_word O w = 0 ↔ (fun _ => w) ∈ O.1 := Submodule.Quotient.mk_eq_zero _

theorem stabilizer_preserves_kernel {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (hf : Stab f O) {w : M.W} (hw : mk_word O w = 0) : mk_word O (f.1 w) = 0 :=
  quotient_mk_zero_iff_mem.2 (hf ⟨_, quotient_mk_zero_iff_mem.1 hw, rfl⟩)

theorem quotient_submodule_membership_probabilistic_independence_bounds {ι : Type} [Fintype ι] {S : M.Sub ι} {y} :
    y ∈ (residue_map_abbrev ⊤ O le_top ι S).1 ↔ ∃ x ∈ S.1, (fun i => mk_word O (x i)) = y := by
  have spec (x : ι → M.W) : (fun i => mk_word O (x i)) ∈ (residue_map_abbrev ⊤ O le_top ι S).1 ↔ x ∈ (S ⊔ singletons_iInf fun _ => O).1 := by
    have h := (exists_map_embedding ⊤ O le_top).choose_spec ι S fun p => x p.1
    rw [pi_submodule_top_eq_top, inf_top_eq] at h
    exact Iff.trans ⟨fun h => ⟨fun _ => trivial, h⟩, fun ⟨_, h⟩ => h⟩ h
  constructor
  · intro hy
    choose z hz using fun i => lifted_map_surjective O (y i)
    obtain rfl : (fun i => mk_word O (z i)) = y := funext hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Sub.submodule_sup_mem_iff.1 ((spec z).1 hy)
    refine ⟨a, ha, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, quotient_mk_zero_iff_mem.2 ((pi_sub_mem_iff _ b).1 hb i), add_zero]
  · rintro ⟨x, hx, rfl⟩
    exact (spec x).2 (Submodule.mem_sup_left hx)

theorem map_a_is_top : residue_map_abbrev ⊤ O le_top Unit ⊤ = ⊤ := top_le_iff.1 fun y _ => by
  obtain ⟨w, hw⟩ := lifted_map_surjective O (y ())
  exact quotient_submodule_membership_probabilistic_independence_bounds.2 ⟨fun _ => w, trivial, funext fun _ => hw⟩

theorem map_le_iff_le_sup {S T : M.Sub Unit} : residue_map_abbrev ⊤ O le_top Unit S ≤ residue_map_abbrev ⊤ O le_top Unit T ↔ S ≤ T ⊔ O := by
  constructor
  · intro h x hx
    obtain ⟨a, ha, e⟩ := quotient_submodule_membership_probabilistic_independence_bounds.1 (h (quotient_submodule_membership_probabilistic_independence_bounds.2 ⟨x, hx, rfl⟩))
    refine Sub.submodule_sup_mem_iff.2 ⟨a, ha, x - a, (quotient_mk_zero_iff_mem (w := x () - a ())).1 ?_, add_sub_cancel a x⟩
    rw [map_sub, congrFun e (), sub_self]
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := quotient_submodule_membership_probabilistic_independence_bounds.1 hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Sub.submodule_sup_mem_iff.1 (h hx)
    refine quotient_submodule_membership_probabilistic_independence_bounds.2 ⟨a, ha, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, (quotient_mk_zero_iff_mem (w := b i)).2 hb, add_zero]

theorem map_iSup_probabilistic_independence_bounds {J : Sort*} (A : J → M.Sub Unit) :
    residue_map_abbrev ⊤ O le_top Unit (⨆ j, A j) = ⨆ j, residue_map_abbrev ⊤ O le_top Unit (A j) := by
  refine le_antisymm ?_ (iSup_le fun j => (residue_map_abbrev ⊤ O le_top Unit).mono (le_iSup A j))
  obtain ⟨T, hT⟩ := residue_field_lift_surjective ⊤ O le_top Unit (⨆ j, residue_map_abbrev ⊤ O le_top Unit (A j))
  rw [← hT, map_le_iff_le_sup]
  exact iSup_le fun j => map_le_iff_le_sup.1 (hT ▸ le_iSup (fun j => residue_map_abbrev ⊤ O le_top Unit (A j)) j)

theorem map_card_le (S : M.Sub Unit) : finite_strict_complete_distance.neg_log (residue_map_abbrev ⊤ O le_top Unit S) ≤ finite_strict_complete_distance.neg_log S := by
  rw [measure_of_step_eq_measure_inf_diff, pi_submodule_top_eq_top, inf_top_eq]
  exact sub_le_self _ (finite_strict_complete_distance.log_nonneg_le_one _)

theorem exists_functor {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (hf : Stab f O) :
    ∃ g : (matrix_step_filtration_foundations.max_abs_value ⊤ O le_top).tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, ∀ w, g.1 (mk_word O w) = mk_word O (f.1 w) := by
  obtain ⟨s, hs⟩ := (mk_word O).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (lifted_map_surjective O))
  have key : ∀ w, (mk_word O ∘ₗ f.1 ∘ₗ s) (mk_word O w) = mk_word O (f.1 w) := fun w => by
    have h : mk_word O (s (mk_word O w) - w) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hs _
    simpa only [map_sub, sub_eq_zero, LinearMap.comp_apply] using stabilizer_preserves_kernel hf h
  refine ⟨⟨mk_word O ∘ₗ f.1 ∘ₗ s, (residue_map_abbrev ⊤ O le_top _ (unit_graph_submodule f)).1, (residue_map_abbrev ⊤ O le_top _ (unit_graph_submodule f)).2, fun y => ?_⟩, key⟩
  rw [quotient_submodule_membership_probabilistic_independence_bounds]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [key, ← mem_graph_iff_cols_eq.1 hx]
  · intro hy
    obtain ⟨w, hw⟩ := lifted_map_surjective O (y (.inl ()))
    refine ⟨Sum.elim (fun _ => w) fun _ => f.1 w, mem_graph_iff_cols_eq.2 rfl, funext fun | .inl () => hw | .inr () => ?_⟩
    rw [hy, ← hw, key]
    rfl

private theorem sub_eq_of_mem_iff {g g' : (matrix_step_filtration_foundations.max_abs_value ⊤ O le_top).tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (h : ∀ w, g.1 (mk_word O w) = g'.1 (mk_word O w)) : g = g' :=
  Subtype.ext (LinearMap.ext ((lifted_map_surjective O).forall.2 h))

variable (O) in
theorem alg_equiv_to_lift_exists : ∃ Φ : stab_subalgebra O →ₐ[K] (matrix_step_filtration_foundations.max_abs_value ⊤ O le_top).tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra,
    ∀ f w, (Φ f).1 (mk_word O w) = mk_word O (f.1.1 w) := by
  choose φ h using fun f : stab_subalgebra O => exists_functor f.2
  refine ⟨AlgHom.mk' ⟨⟨⟨φ, sub_eq_of_mem_iff fun w => h 1 w⟩, fun f g => sub_eq_of_mem_iff fun w => ?_⟩, sub_eq_of_mem_iff fun w => ?_,
    fun f g => sub_eq_of_mem_iff fun w => ?_⟩ fun c f => sub_eq_of_mem_iff fun w => ?_, h⟩
  · exact (h _ w).trans ((h f _).symm.trans (congrArg (φ f).1 (h g w).symm))
  · exact (h _ w).trans (map_zero _)
  · exact (h _ w).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) (h f w).symm (h g w).symm))
  · exact (h _ w).trans ((map_smul _ _ _).trans (congrArg (c • ·) (h f w).symm))

variable (O) in
def alg_equiv : stab_subalgebra O →ₐ[K] (matrix_step_filtration_foundations.max_abs_value ⊤ O le_top).tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := (alg_equiv_to_lift_exists O).choose

theorem alg_equiv_apply (f : stab_subalgebra O) (w : M.W) : (alg_equiv O f).1 (mk_word O w) = mk_word O (f.1.1 w) :=
  (alg_equiv_to_lift_exists O).choose_spec f w

theorem alg_equiv_comap_submodule (f : stab_subalgebra O) (S : M.Sub Unit) :
    (residue_map_abbrev ⊤ O le_top Unit S).map_algEndo (alg_equiv O f) = residue_map_abbrev ⊤ O le_top Unit (S.map_algEndo f.1) := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := quotient_submodule_membership_probabilistic_independence_bounds.1 hz
    exact quotient_submodule_membership_probabilistic_independence_bounds.2 ⟨_, ⟨x, hx, rfl⟩, funext fun i => (alg_equiv_apply f _).symm⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := quotient_submodule_membership_probabilistic_independence_bounds.1 hy
    exact ⟨_, quotient_submodule_membership_probabilistic_independence_bounds.2 ⟨x, hx, rfl⟩, funext fun i => alg_equiv_apply f _⟩

theorem alg_equiv_ker (f : stab_subalgebra O) : sub_of_unit (alg_equiv O f) = residue_map_abbrev ⊤ O le_top Unit (sub_of_unit f.1) := by
  rw [sub_of_unit, ← map_a_is_top, alg_equiv_comap_submodule, sub_of_unit]

theorem alg_equiv_eq_zero_of_ker_le_O {f : stab_subalgebra O} (h : sub_of_unit f.1 ≤ O) : alg_equiv O f = 0 :=
  sub_eq_of_mem_iff fun w => (alg_equiv_apply f w).trans (quotient_mk_zero_iff_mem.2 (h ⟨fun _ => w, trivial, rfl⟩))

theorem Stab.map_stab {f : stab_subalgebra O} {T : M.Sub Unit} (h : Stab f.1 T) : Stab (alg_equiv O f) (residue_map_abbrev ⊤ O le_top Unit T) :=
  (alg_equiv_comap_submodule f T).trans_le ((residue_map_abbrev ⊤ O le_top Unit).mono h)
end entropy_decomposition_determinant.probabilistic_independence_bounds
