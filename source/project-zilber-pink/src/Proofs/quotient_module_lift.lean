module

public import Proofs.empty_module_placeholder_3
import Proofs.interval_submodule_maps
import Proofs.quotient_module_lift_2
import Proofs.indicator_matrix_lattice

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_matrix_lift
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {R : Type} [CommRing R]

section System
variable {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {κ : Type} [Fintype κ] {A B : M.Sub κ}

theorem exists_submodule_preimage (t : Matrix κ κ M.algEndoSubalgebra) (B : M.Sub κ) :
    ∃ X : M.Sub ((Unit ⊕ Unit) × κ), ∀ x,
    x ∈ X.1 ↔ (fun k => x (.inr (), k)) - matrix_linear_map_algebraic_endomorphism_submodule t (fun k => x (.inl (), k)) ∈ B.1 := by
  classical
  refine ⟨(B.sub_comap_matrix (Matrix.fromCols (-t) 1)).preimage_2
    (ite_choice R (Sum.elim (Prod.mk (.inl ())) (Prod.mk (.inr ())))),
    fun x => Sub.sub_comap_of_linearMap_mem.trans (iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_)))⟩
  simp [matrix_endomorphism_apply, Fintype.sum_sum_type, Matrix.one_apply, apply_ite, ite_apply, sub_eq_neg_add]

theorem induced_quotient_map_exists (hBA : B ≤ A) (t : Matrix κ κ M.algEndoSubalgebra) (hA : A.sub_map_matrix t ≤ A)
    (hB : B.sub_map_matrix t ≤ B) :
    ∃ g : (matroid_structure_entropy_decomposition_determinant_4.e_is_idempotent A B hBA).algEndoSubalgebra, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨matrix_linear_map_algebraic_endomorphism_submodule t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  obtain ⟨X, hX⟩ := exists_submodule_preimage t B
  have hBX : B.row_at_label _ ≤ X := fun z hz =>
    (hX z).2 (sub_mem (Sub.mem_kernel_matrix_iff.1 hz _) (hB ⟨_, Sub.mem_kernel_matrix_iff.1 hz _, rfl⟩))
  refine ⟨⟨(B.1.comap A.1.subtype).mapQ (B.1.comap A.1.subtype)
    ((matrix_linear_map_algebraic_endomorphism_submodule t).restrict fun x hx => hA ⟨x, hx, rfl⟩) fun x hx => hB ⟨x.1, hx, rfl⟩,
    (preimage_sub_x hBA X).1, (preimage_sub_x hBA X).2, fun y => ?_⟩, fun x => rfl⟩
  obtain ⟨x, rfl⟩ := chain_submodule_lifts.tov_nonempty y
  refine (chain_submodule_lifts.quotient_membership_iff (S := preimage_sub_x hBA X) x).trans ?_
  rw [preimage_sub_spec, sup_eq_left.2 (le_inf hBX (interval_module_maps.prod_mono_right_2 hBA))]
  refine (Submodule.mem_inf.trans (and_iff_left (Sub.mem_kernel_matrix_iff.2 fun i => (x i).2))).trans
    ((hX _).trans ?_)
  show _ ↔ Submodule.Quotient.mk (x (.inr ())) =
    Submodule.Quotient.mk (⟨matrix_linear_map_algebraic_endomorphism_submodule t (x (.inl ())).1, hA ⟨_, (x (.inl ())).2, rfl⟩⟩ : A.1)
  rw [Submodule.Quotient.eq]
  exact Iff.rfl
end System

variable {M : finite_strict_complete_distance.{0} R} {b a : M.Sub Unit} (h : b ≤ a)

abbrev zmod_char_group_homomorphism (x : a.1) : (M.interval_module b a h).tomatroid_structure_entropy_decomposition_determinant_4.W := Submodule.Quotient.mk x

theorem mem_iff_quotient_matrix_lift {S : M.Sub Unit} (hS : S ≤ a) {y : Unit → (M.interval_module b a h).tomatroid_structure_entropy_decomposition_determinant_4.W} :
    y ∈ (interval_submodule_map h Unit S).1 ↔ ∃ x : a.1, x.1 ∈ S.1 ∧ y = fun _ => zmod_char_group_homomorphism h x := by
  have key : ∀ v : a.1, (fun _ => zmod_char_group_homomorphism h v) ∈ (interval_submodule_map h Unit S).1 ↔ v.1 ∈ (S ⊔ b).1 := fun v => by
    have := (chain_submodule_lifts.quotient_membership_iff (S := interval_submodule_map h Unit S) fun _ => v).trans
      (interval_module_maps.mem_iff_lift_mem (T := interval_submodule_map h Unit S) (x := v.1)).symm
    rwa [interval_module_maps.of_interval_module_maps, Sub.sub_pow_unit_eq_id, Sub.sub_pow_unit_eq_id, inf_eq_left.2 hS] at this
  constructor
  · intro hy
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (y ())
    obtain rfl : y = fun _ => zmod_char_group_homomorphism h w := funext fun _ => hw.symm
    obtain ⟨s, hs, c, hc, e⟩ := Submodule.mem_sup.1 ((key w).1 hy)
    refine ⟨⟨s, hS hs⟩, hs, funext fun _ => (Submodule.Quotient.eq _).2 ?_⟩
    show w.1 - s ∈ b.1
    rwa [← e, add_sub_cancel_left]
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 (Submodule.mem_sup_left hx)

def lift_compat (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (g : (M.interval_module b a h).tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : Prop :=
  ∀ x y : a.1, (fun k => f.1 (x.1 k)) = y.1 → g.1 (zmod_char_group_homomorphism h x) = zmod_char_group_homomorphism h y

theorem exists_induced_map (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (ha : a.sub_map_by_endomorphism f ≤ a) (hb : b.sub_map_by_endomorphism f ≤ b) :
    ∃ g, lift_compat h f g := by
  have e : ∀ y, matrix_linear_map_algebraic_endomorphism_submodule (fun _ _ => f : Matrix Unit Unit M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) y = fun k => f.1 (y k) :=
    fun y => funext fun k => (matrix_endomorphism_apply _ y k).trans (Fintype.sum_unique _)
  obtain ⟨g, hg⟩ := induced_quotient_map_exists h (fun _ _ => f)
    (fun z ⟨y, hy, hz⟩ => ha ⟨y, hy, (e y).symm.trans hz⟩)
    (fun z ⟨y, hy, hz⟩ => hb ⟨y, hy, (e y).symm.trans hz⟩)
  exact ⟨g, fun x y hxy => (hg x).trans (congrArg _ (Subtype.ext ((e x.1).trans hxy)))⟩

theorem induced_map_unique {g g' : (M.interval_module b a h).tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (e : ∀ x, g.1 (zmod_char_group_homomorphism h x) = g'.1 (zmod_char_group_homomorphism h x)) :
    g = g' :=
  Subtype.ext (Submodule.linearMap_qext _ (LinearMap.ext e))

theorem algebra_map_self_related (r : R) : lift_compat h (algebraMap R _ r) (algebraMap R _ r) := by
  intro x y e
  obtain rfl : y = r • x := Subtype.ext (by rw [← e]; ext k; simp)
  exact Module.algebraMap_end_apply R R (M.interval_module b a h).W r _

namespace lift_compat
variable {h} {f f' : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {g g' : (M.interval_module b a h).tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}

theorem apply (hg : lift_compat h f g) (ha : a.sub_map_by_endomorphism f ≤ a) (x : a.1) :
    g.1 (zmod_char_group_homomorphism h x) = zmod_char_group_homomorphism h ⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ :=
  hg x _ rfl

theorem lift_ae_eq_implies_eq (hg : lift_compat h f g) (hg' : lift_compat h f g') (ha : a.sub_map_by_endomorphism f ≤ a) : g = g' :=
  induced_map_unique h fun x => (hg.apply ha x).trans (hg'.apply ha x).symm

theorem mul (hg : lift_compat h f g) (hg' : lift_compat h f' g') (ha' : a.sub_map_by_endomorphism f' ≤ a) :
    lift_compat h (f * f') (g * g') :=
  fun x y e => (congrArg g.1 (hg'.apply ha' x)).trans (hg _ y e)

theorem add (hg : lift_compat h f g) (hg' : lift_compat h f' g') (ha : a.sub_map_by_endomorphism f ≤ a)
    (ha' : a.sub_map_by_endomorphism f' ≤ a) :
    lift_compat h (f + f') (g + g') := fun x y e => by
  rw [show y = ⟨_, ha ⟨x.1, x.2, rfl⟩⟩ + ⟨_, ha' ⟨x.1, x.2, rfl⟩⟩ from Subtype.ext e.symm]
  exact congrArg₂ (· + ·) (hg.apply ha x) (hg'.apply ha' x)

theorem induced_map_preserves_submodule (hg : lift_compat h f g) (ha : a.sub_map_by_endomorphism f ≤ a) {S : M.Sub Unit} (hS : S ≤ a) :
    (interval_submodule_map h Unit S).sub_map_by_endomorphism g = interval_submodule_map h Unit (S.sub_map_by_endomorphism f) := by
  have bilinear_form_action_on_f_i : S.sub_map_by_endomorphism f ≤ a := ((Sub.gc_map_comap_algEndo f).monotone_l hS).trans ha
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_iff_quotient_matrix_lift h hS).1 hz
    exact (mem_iff_quotient_matrix_lift h bilinear_form_action_on_f_i).2
      ⟨⟨_, ha ⟨x.1, x.2, rfl⟩⟩, ⟨x.1, hx, rfl⟩, funext fun _ => hg.apply ha x⟩
  · obtain ⟨x, ⟨s, hs, e⟩, rfl⟩ := (mem_iff_quotient_matrix_lift h bilinear_form_action_on_f_i).1 hy
    exact ⟨_, (mem_iff_quotient_matrix_lift h hS).2 ⟨⟨s, hS hs⟩, hs, rfl⟩, funext fun _ => hg _ _ e⟩

theorem g_eq_zero_iff_bound (hg : lift_compat h f g) (ha : a.sub_map_by_endomorphism f ≤ a) : g = 0 ↔ a.sub_map_by_endomorphism f ≤ b := by
  constructor
  · rintro rfl z ⟨x, hx, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero (b.1.comap a.1.subtype)).1 (hg.apply ha ⟨x, hx⟩).symm
  · exact fun hb => induced_map_unique h fun x =>
      (hg.apply ha x).trans ((Submodule.Quotient.mk_eq_zero _).2 (hb ⟨x.1, x.2, rfl⟩))
end lift_compat

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_matrix_lift
