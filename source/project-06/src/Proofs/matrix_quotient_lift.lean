module

public import Proofs.empty_module_placeholder_2
import Proofs.submodule_interval_map
import Proofs.quotient_submodule_lifts
import Proofs.indicator_matrix_submodule

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_matrix_lift
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {R : Type} [CommRing R]

section System
variable {M : matroid_structure_entropy_decomposition_determinant_2.{0} R} {κ : Type} [Fintype κ] {A B : M.Sub κ}

theorem matrix_submodule_extension_exists (t : Matrix κ κ M.algEndoSubalgebra) (B : M.Sub κ) : ∃ X : M.Sub ((Unit ⊕ Unit) × κ), ∀ x,
    x ∈ X.1 ↔ (fun k => x (.inr (), k)) - matrix_linear_map_algebraic_endomorphism_submodule t (fun k => x (.inl (), k)) ∈ B.1 := by
  classical
  refine ⟨(B.sub_matrix_comap (Matrix.fromCols (-t) 1)).reindex_T
    (if_then_pick R (Sum.elim (fun k => (.inl (), k)) fun k => (.inr (), k))), fun x => Sub.sub_comap_of_linearMap_mem.trans ?_⟩
  refine iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [matrix_linear_map_apply_algebraic_endomorphism_submodule, Fintype.sum_sum_type, Matrix.one_apply, apply_ite, ite_apply, sub_eq_neg_add]

theorem quotient_module_map_of_matrix (hBA : B ≤ A) (t : Matrix κ κ M.algEndoSubalgebra) (hA : A.sub_matrix_map t ≤ A) (hB : B.sub_matrix_map t ≤ B) :
    ∃ g : (matroid_structure_entropy_decomposition_determinant_2.product_matroid A B hBA).algEndoSubalgebra, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨matrix_linear_map_algebraic_endomorphism_submodule t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  let g : Module.End R (matroid_structure_entropy_decomposition_determinant_2.product_matroid A B hBA).W :=
    Submodule.mapQ _ _ ((matrix_linear_map_algebraic_endomorphism_submodule t).restrict fun x hx => hA ⟨x, hx, rfl⟩) fun x hx => hB ⟨x.1, hx, rfl⟩
  obtain ⟨X, hX⟩ := matrix_submodule_extension_exists t B
  have row_at_label : B.row_at_label (Unit ⊕ Unit) ≤ X := fun x hx =>
    (hX x).2 (B.1.sub_mem (Sub.mem_kernel_matrix_iff.1 hx _) (hB ⟨_, Sub.mem_kernel_matrix_iff.1 hx _, rfl⟩))
  have lift : submoduleEmbedding (preimage_sub_x hBA X) = X ⊓ A.row_at_label _ := by
    rw [preimage_sub_spec, sup_eq_left.2 (le_inf row_at_label (interval_module_maps.pow_monotone_in_index hBA))]
  refine ⟨⟨g, _, (preimage_sub_x hBA X).2, fun y => ?_⟩, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := chain_submodule_lifts.Lp_has_measurable_rep (hBA := hBA) y
  refine (chain_submodule_lifts.quotient_submodule_membership_chain_submodule_lifts (hBA := hBA) x).trans ?_
  rw [lift]
  refine (and_iff_left (Sub.mem_kernel_matrix_iff.2 fun i => (x i).2)).trans ((hX _).trans ?_)
  exact (Submodule.Quotient.eq (B.1.comap A.1.subtype) (x := x (.inr ()))
    (y := ⟨matrix_linear_map_algebraic_endomorphism_submodule t (x (.inl ())).1, hA ⟨_, (x (.inl ())).2, rfl⟩⟩)).symm
end System

variable {M : finite_strict_complete_distance.{0} R} {b a : M.Sub Unit} (h : b ≤ a)

abbrev mk_word (x : a.1) : (M.quotient_module_matroid_filtration_valuation b a h).tomatroid_structure_entropy_decomposition_determinant_2.W := Submodule.Quotient.mk x

theorem quotient_mk_zero_iff_mem {x : a.1} : mk_word h x = 0 ↔ x.1 ∈ b.1 := Submodule.Quotient.mk_eq_zero _

theorem mem_image_iff_exists_preimage {S : M.Sub Unit} (hS : S ≤ a) {y : Unit → (M.quotient_module_matroid_filtration_valuation b a h).tomatroid_structure_entropy_decomposition_determinant_2.W} :
    y ∈ (quotient_subspace_map h Unit S).1 ↔ ∃ x : a.1, x.1 ∈ S.1 ∧ y = fun _ => mk_word h x := by
  have key : ∀ x : a.1, (fun _ => mk_word h x) ∈ (quotient_subspace_map h Unit S).1 ↔ x.1 ∈ (S ⊔ b).1 := fun x => by
    refine (chain_submodule_lifts.quotient_submodule_membership_chain_submodule_lifts (hBA := h) (S := quotient_subspace_map h Unit S) fun _ => x).trans
      ((interval_module_maps.submodule_interval_map_mem_iff (T := quotient_subspace_map h Unit S) (x := x.1)).symm.trans ?_)
    rw [interval_module_maps.closure_of_restrict_eq_meet_join, Sub.sub_pow_unit_eq_id, Sub.sub_pow_unit_eq_id, inf_eq_left.2 hS]
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (y ())
    obtain rfl : y = fun _ => mk_word h x := funext fun _ => hx.symm
    obtain ⟨s, hs, z, hz, e⟩ := Submodule.mem_sup.1 ((key x).1 hy)
    refine ⟨⟨s, hS hs⟩, hs, funext fun _ => (Submodule.Quotient.eq _).2 ?_⟩
    change x.1 - s ∈ b.1
    rwa [← e, add_sub_cancel_left]
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 (Submodule.mem_sup_left hx)

def lift_compat (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (g : (M.quotient_module_matroid_filtration_valuation b a h).tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : Prop :=
  ∀ x y : a.1, (fun k => f.1 (x.1 k)) = y.1 → g.1 (mk_word h x) = mk_word h y

theorem lift_exists_quotient_matrix_lift (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (ha : a.map_algEndo f ≤ a) (hb : b.map_algEndo f ≤ b) : ∃ g, lift_compat h f g := by
  have act : ∀ x : Unit → M.tomatroid_structure_entropy_decomposition_determinant_2.W, matrix_linear_map_algebraic_endomorphism_submodule (Matrix.of fun _ _ : Unit => f) x = fun k => f.1 (x k) := fun x => by
    funext k
    simp [matrix_linear_map_apply_algebraic_endomorphism_submodule]
  obtain ⟨g, hg⟩ := quotient_module_map_of_matrix h (Matrix.of fun _ _ : Unit => f)
    (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ ha ⟨x, hx, rfl⟩) (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ hb ⟨x, hx, rfl⟩)
  exact ⟨g, fun x y e => (hg x).trans (congrArg (mk_word h) (Subtype.ext ((act x.1).trans e)))⟩

theorem lift_unique_on_range {g g' : (M.quotient_module_matroid_filtration_valuation b a h).tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (e : ∀ x, g.1 (mk_word h x) = g'.1 (mk_word h x)) : g = g' :=
  Subtype.ext (LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact e x)

theorem lift_algebra_map_compat_quotient_matrix_lift (r : R) : lift_compat h (algebraMap R _ r) (algebraMap R _ r) := fun x y e => by
  obtain rfl : r • x = y := Subtype.ext e
  rfl

namespace lift_compat
variable {h} {f f' : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {g g' : (M.quotient_module_matroid_filtration_valuation b a h).tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}

theorem apply (hg : lift_compat h f g) (ha : a.map_algEndo f ≤ a) (x : a.1) :
    g.1 (mk_word h x) = mk_word h ⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ := hg _ _ rfl

theorem unique_2 (hg : lift_compat h f g) (hg' : lift_compat h f g') (ha : a.map_algEndo f ≤ a) : g = g' :=
  lift_unique_on_range h fun x => (hg.apply ha x).trans (hg'.apply ha x).symm

theorem mul (hg : lift_compat h f g) (hg' : lift_compat h f' g') (ha' : a.map_algEndo f' ≤ a) : lift_compat h (f * f') (g * g') :=
  fun x y e => (congrArg g.1 (hg'.apply ha' x)).trans (hg _ y e)

theorem add (hg : lift_compat h f g) (hg' : lift_compat h f' g') (ha : a.map_algEndo f ≤ a) (ha' : a.map_algEndo f' ≤ a) :
    lift_compat h (f + f') (g + g') := fun x y e => by
  obtain rfl : (⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ : a.1) + ⟨fun k => f'.1 (x.1 k), ha' ⟨x.1, x.2, rfl⟩⟩ = y :=
    Subtype.ext e
  exact congrArg₂ (· + ·) (hg.apply ha x) (hg'.apply ha' x)

theorem lift_comap_eq (hg : lift_compat h f g) (ha : a.map_algEndo f ≤ a) {S : M.Sub Unit} (hS : S ≤ a) :
    (quotient_subspace_map h Unit S).map_algEndo g = quotient_subspace_map h Unit (S.map_algEndo f) := by
  have bilinear_form_action_on_f_i : S.map_algEndo f ≤ a := ((Sub.gc_map_comap_algEndo f).monotone_l hS).trans ha
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_image_iff_exists_preimage h hS).1 hz
    exact (mem_image_iff_exists_preimage h bilinear_form_action_on_f_i).2 ⟨_, ⟨x.1, hx, rfl⟩, funext fun _ => hg.apply ha x⟩
  · obtain ⟨z, ⟨x, hx, e⟩, rfl⟩ := (mem_image_iff_exists_preimage h bilinear_form_action_on_f_i).1 hy
    exact ⟨_, (mem_image_iff_exists_preimage h hS).2 ⟨⟨x, hS hx⟩, hx, rfl⟩, funext fun _ => hg ⟨x, hS hx⟩ z e⟩

theorem lift_eq_zero_iff (hg : lift_compat h f g) (ha : a.map_algEndo f ≤ a) : g = 0 ↔ a.map_algEndo f ≤ b := by
  constructor
  · rintro rfl _ ⟨x, hx, rfl⟩
    exact (quotient_mk_zero_iff_mem h).1 (hg.apply ha ⟨x, hx⟩).symm
  · exact fun l => lift_unique_on_range h fun x => (hg.apply ha x).trans ((quotient_mk_zero_iff_mem h).2 (l ⟨x.1, x.2, rfl⟩))
end lift_compat

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_matrix_lift
