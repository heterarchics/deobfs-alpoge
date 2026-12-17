import Mathlib
import Background.blowup_factorization
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.ideal_sheaf_morphism_2
import Background.colon_ideal_sheaf
import Background.ideal_sheaf_comap_stalk
import Background.stalk_ideal_transform
import Background.ideal_sheaf_pullback
import Background.closed_immersion_pullback
import Background.ideal_sheaf_tower

universe u

open AlgebraicGeometry CategoryTheory

namespace ideal_sheaf_smooth_resolution

section GoingUp

variable (k : Type u) [Field k] [CharZero k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (ι : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion ι]
    [AlgebraicGeometry.Smooth (ι ≫ p)]

theorem ideal_sheaf_membership_under_comap
    (m : ℕ) (hm : 1 ≤ m) (A : X.IdealSheafData) (K : ℕ → X.IdealSheafData)
    (hdom : iterated_integral_closure k p (m - 1) A
      ≤ ⨆ l ≤ m - 1, iterate_colon_ideal_sheaf k p ι.ker (m - 1 - l) (K l))
    (h_u_exists_4 : ∀ l < m, K l ^ m ≤ A ^ (m - l))
    (y : S) (hy : y ∈ ideal_sheaf_vanishing_set (A.comap ι) m) :
    ι.base y ∈ ideal_sheaf_vanishing_set A m := by
  have hsupp : ι.base y ∈
      (⨆ l ≤ m - 1, iterate_colon_ideal_sheaf k p ι.ker (m - 1 - l) (K l)).support := by
    refine point_in_sup_support_if_in_each (m - 1)
      (fun l => iterate_colon_ideal_sheaf k p ι.ker (m - 1 - l) (K l)) (ι.base y) ?_
    intro l hl
    have hlm : l < m := by omega
    have hml : 1 ≤ m - l := by omega
    apply (Scheme.IdealSheafData.comap_support_iff).mp
    refine Scheme.IdealSheafData.support_antitone
      (kernel_ideal_sheaf_comap_le_public k p ι (K l) (m - 1 - l)) ?_
    have house_pow_le_pow_house : ((K l).comap ι) ^ m ≤ (A.comap ι) ^ (m - l) := by
      have h1 : (K l ^ m).comap ι ≤ (A ^ (m - l)).comap ι :=
        Scheme.IdealSheafData.comap_mono ι (h_u_exists_4 l hlm)
      rwa [Scheme.IdealSheafData.comap_pow, Scheme.IdealSheafData.comap_pow] at h1
    have hy2 : y ∈ ideal_sheaf_vanishing_set ((K l).comap ι) (m - l) :=
      smooth_ideal_power_containment k (ι ≫ p) ((K l).comap ι) (A.comap ι) l m hlm house_pow_le_pow_house hy
    have reduce_polynomial_identity_to_S := support_truncation_equals_order_locus k (ι ≫ p) ((K l).comap ι) hml
    rw [← reduce_polynomial_identity_to_S] at hy2
    have exp_nilpotent_intertiner : m - 1 - l = m - l - 1 := by omega
    rw [exp_nilpotent_intertiner]
    exact hy2
  rw [← support_truncation_equals_order_locus k p A hm]
  exact Scheme.IdealSheafData.support_antitone hdom hsupp

end GoingUp

end ideal_sheaf_smooth_resolution
