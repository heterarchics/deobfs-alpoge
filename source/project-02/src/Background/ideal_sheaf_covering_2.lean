import Mathlib
import Background.affine_space_evaluation
import Background.ideal_sheaf_localization_4
import Background.going_down_krull_dim
import Background.stalk_ideal_germ
import Background.ideal_sheaf_power_iteration
import Background.kaehler_differential_scheme

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ideal_sheaf_smooth_resolution

section finite_set_coefficient_descent

variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
  [LocallyOfFiniteType p]

def ideal_sheaf_local_covering_condition (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
    ((Disjoint (ideal_sheaf_vanishing_set A m) (U : Set ↥X) ∧ ideal_sheaf_data_restrict H U = ⊤) ∨
      (∃ (n : ℕ) (c : tale_chart_data p U n) (j : Fin n),
        ideal_sheaf_data_restrict H U = c.pullback_ideal {j} ∧ local_condition_on_chart k p A m c j))

theorem ideal_sheaf_local_covering_iff (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData) :
    ideal_sheaf_local_covering_condition k p A m H ↔
      ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
        ((Disjoint (ideal_sheaf_vanishing_set A m) (U : Set ↥X) ∧ ideal_sheaf_data_restrict H U = ⊤) ∨
          (∃ (n : ℕ) (c : tale_chart_data p U n) (j : Fin n),
            ideal_sheaf_data_restrict H U = c.pullback_ideal {j} ∧ local_condition_on_chart k p A m c j)) :=
  Iff.rfl

end finite_set_coefficient_descent

section section_name_12

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
  {p : X ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]

theorem ideal_sheaf_local_covering_condition.support_subset_of_relation {A : X.IdealSheafData} {m : ℕ}
    {H : X.IdealSheafData} (h : ideal_sheaf_local_covering_condition k p A m H) (hm : 1 ≤ m) :
    ideal_sheaf_vanishing_set A m ⊆ (H.support : Set ↥X) := by
  intro x hx
  obtain ⟨U, hU, hxU, p_j_eq_two_false⟩ := h x
  rcases p_j_eq_two_false with ⟨hdisj, -⟩ | ⟨n, c, j, hH, unitary_inverse_product⟩
  · exact absurd hxU (Set.disjoint_left.mp hdisj hx)
  · have hmem : c.mv_polynomial_var_image j ∈ (iterate_ideal_sheaf_op k p A m).ideal ⟨U, hU⟩ :=
      (cover_element_bounded_iff_section_in_scaled_ideal k p A m hU c j).mp unitary_inverse_product
    have ideal_sheaf_pushforward_2 :
        H.ideal ⟨U, hU⟩ = Ideal.span (c.mv_polynomial_var_image '' (({j} : Finset (Fin n)) : Set (Fin n))) :=
      c.ideal_sheaf_data_span hU H {j} hH
    have hle : H.ideal ⟨U, hU⟩ ≤ (iterate_ideal_sheaf_op k p A m).ideal ⟨U, hU⟩ := by
      rw [ideal_sheaf_pushforward_2, Finset.coe_singleton, Set.image_singleton, Ideal.span_le,
        Set.singleton_subset_iff]
      exact hmem
    have hst : stalk_ideal H x ≤ stalk_ideal (iterate_ideal_sheaf_op k p A m) x := by
      rw [stalk_ideal_eq_germ_image H x ⟨U, hU⟩ hxU,
        stalk_ideal_eq_germ_image (iterate_ideal_sheaf_op k p A m) x ⟨U, hU⟩ hxU]
      exact Ideal.map_mono hle
    have hx' : x ∈ (iterate_ideal_sheaf_op k p A m).support :=
      vanishing_locus_subset_support k p A hm hx
    rw [mem_support_iff_stalk_le_maximal_ideal] at hx'
    have hfin : x ∈ H.support := by
      rw [mem_support_iff_stalk_le_maximal_ideal]
      exact hst.trans hx'
    exact hfin

end section_name_12

section Center

theorem ideal_sheaf_data_le (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (Z A H : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (h_extra_18 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (center_support_prop : (Z.support : Set ↥P) ⊆ ideal_sheaf_vanishing_set A μ)
    (hH : ideal_sheaf_local_covering_condition k p A μ H) :
    H ≤ Z := by
  have hsupp : Z.support ≤ H.support := fun x hx =>
    (center_support_prop.trans (hH.support_subset_of_relation hμ)) hx
  have h3 : H ≤ Scheme.IdealSheafData.vanishingIdeal Z.support :=
    (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal).mp hsupp
  rwa [vanishing_ideal_eq_self_smooth_charzero p Z h_extra_18] at h3

end Center

end ideal_sheaf_smooth_resolution
