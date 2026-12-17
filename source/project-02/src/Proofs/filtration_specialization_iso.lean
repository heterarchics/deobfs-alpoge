import Proofs.cone_existence_chain
import Proofs.sheaf_ideal_pullback

noncomputable section

open CategoryTheory AlgebraicGeometry bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

namespace filtration_specialization

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem is_iso_preserves_specialization {Y : auxiliary_polynomial_system_height_bound_transcendence k K} {X X' : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X} (g : X' ⟶ X) [IsIso g]
    (h : chart_cover_condition Y f η) : chart_cover_condition Y (g ≫ f) (η ≫ inv g) := by
  obtain ⟨ι, hι, hcov, hiff⟩ := h
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hgi : ∀ y, (inv g).base (g.base y) = y := fun y => by
    simpa using Scheme.hom_inv_apply (asIso g) y
  have hinj : Function.Injective (inv g).base := fun a a' e => by
    simpa [← Scheme.Hom.comp_apply] using congrArg g.base e
  refine ⟨fun b => ι b ≫ inv g, fun b => ⟨by dsimp only; infer_instance, ?_, ?_⟩,
    fun x => ?_, fun b c q => ?_⟩
  · simp [(hι b).2.1]
  · rw [← Category.assoc, (hι b).2.2]
  · obtain ⟨b, q, hq⟩ := hcov (g.base x)
    exact ⟨b, q, by simp only [Scheme.Hom.comp_base, TopCat.comp_app, hq, hgi]⟩
  · rw [← hiff b c q]
    simp only [Scheme.Hom.comp_base, TopCat.comp_app]
    exact ⟨fun ⟨q', e⟩ => ⟨q', hinj e⟩, fun ⟨q', e⟩ => ⟨q', by rw [e]; rfl⟩⟩

theorem filtration_transition_is_iso {X : Scheme.{0}} (t : ideal_sheaf_smooth_resolution.blowup_sequence X) :
    IsIso (t.stratum_inclusion 0) := by
  have hd : t.val_tendsto_inf (Nat.zero_le 0) = 𝟙 _ := by
    rw [ideal_sheaf_smooth_resolution.blowup_sequence.val_tendsto_inf, show (homOfLE (Nat.zero_le 0)).op = 𝟙 (Opposite.op 0) from
      Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
  rw [ideal_sheaf_smooth_resolution.blowup_sequence.stratum_inclusion, hd]
  infer_instance

theorem bracketing_existence_bound (h_ideal_gen_prop : ideal_generation_property_main_multivariable_approximation) {Y : auxiliary_polynomial_system_height_bound_transcendence k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    (t : ideal_sheaf_smooth_resolution.blowup_sequence X) (hY : chart_cover_condition Y f η) (htop : Nonempty t.top) :
    ∀ i, i ≤ t.length → ∃ (Y' : auxiliary_polynomial_system_height_bound_transcendence k K) (η' : Spec (CommRingCat.of K) ⟶ t.blowup_sequence_term i),
      chart_cover_condition Y' (t.stratum_inclusion i ≫ f) η' ∧ η' ≫ t.stratum_inclusion i = η ∧
        ∀ b', ∃ b, Y.local_deriv_bound b ≤ Y'.local_deriv_bound b' := by
  intro i
  induction i with
  | zero =>
    intro _
    have := filtration_transition_is_iso t
    exact ⟨Y, η ≫ inv (t.stratum_inclusion 0), is_iso_preserves_specialization _ hY, by simp,
      fun b' => ⟨b', le_rfl⟩⟩
  | succ i ih =>
    intro hi
    obtain ⟨y_matrix, derivation_witness_2, h_diag_nonneg, h_sum_existence, hle⟩ := ih (Nat.le_of_succ_le hi)
    have kernel_nonzero : Nonempty (t.blowup_sequence_term (i + 1)) := ⟨(t.val_tendsto_inf hi).base htop.some⟩
    obtain ⟨Y', η', hY', eta_bound, hle'⟩ := lift_covering_family_along_morphism h_ideal_gen_prop y_matrix (t.stratum_inclusion i ≫ f) derivation_witness_2
      (t.blowup_sequence_step i) (t.center i) h_diag_nonneg (t.blowup_map i hi) kernel_nonzero
    have hs : t.blowup_sequence_step i ≫ t.stratum_inclusion i = t.stratum_inclusion (i + 1) :=
      t.stratum_inclusion_compat (Nat.le_succ i)
    refine ⟨Y', η', ?_, ?_, fun b' => ?_⟩
    · rw [← hs, Category.assoc]
      exact hY'
    · rw [← hs, ← Category.assoc, eta_bound, h_sum_existence]
    · obtain ⟨b, hb⟩ := hle' b'
      obtain ⟨b₀, hb₀⟩ := hle b
      exact ⟨b₀, hb₀.trans hb⟩

end filtration_specialization

theorem ideal_generation_implies_chart_cover_refinement_cone_bound_implication_chain_2 : ideal_generation_implies_chart_cover_refinement_cone_bound_implication_chain_3 := by
  intro h_ideal_gen_prop k K _ _ _ Y X f η t hY htop
  exact filtration_specialization.bracketing_existence_bound h_ideal_gen_prop t hY htop t.length le_rfl

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain
