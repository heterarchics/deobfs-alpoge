import Mathlib
import Background.ideal_sheaf_localization_4

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def constant_rank_condition {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) : Prop :=
  ∀ x : X, ∃ (U : X'.Opens) (_ : τ.base x ∈ U) (m : ℕ) (ch : tale_chart_data p U m)
    (S : Finset (Fin m)), S.card = c ∧ ideal_sheaf_data_restrict τ.ker U = ch.pullback_ideal S

theorem constant_rank_iff_local_condition {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) :
    constant_rank_condition p τ c ↔
      ∀ x : X, ∃ (U : X'.Opens) (_ : τ.base x ∈ U) (m : ℕ) (ch : tale_chart_data p U m)
        (S : Finset (Fin m)), S.card = c ∧ ideal_sheaf_data_restrict τ.ker U = ch.pullback_ideal S :=
  Iff.rfl

end ideal_sheaf_smooth_resolution
