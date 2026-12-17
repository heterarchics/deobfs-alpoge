import Mathlib
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.etale_chart_pullback
import Background.ideal_sheaf_localization_4
import Background.scheme_tower_projection
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace iterated_comap_ideal_preservation

def iterate_comap_along_diagram {X : Scheme.{u}} (d : scheme_tower X) (B : (d.obj 0).IdealSheafData) (t : ℕ) :
    (d.obj t).IdealSheafData :=
  Nat.rec (motive := fun n => (d.obj n).IdealSheafData) B
    (fun n ih => ih.comap (d.map n)) t

@[simp]
theorem iterated_comap_zero {X : Scheme.{u}} (d : scheme_tower X) (B : (d.obj 0).IdealSheafData) :
    iterate_comap_along_diagram d B 0 = B := rfl

@[simp]
theorem iterated_comap_succ {X : Scheme.{u}} (d : scheme_tower X) (B : (d.obj 0).IdealSheafData)
    (t : ℕ) : iterate_comap_along_diagram d B (t + 1) = (iterate_comap_along_diagram d B t).comap (d.map t) := rfl

theorem pullback_support_subset_iterated_comap_ideal_preservation {Y Y' : Scheme.{u}} [IsLocallyNoetherian Y']
    (π : Y' ⟶ Y) (Z D : Y.IdealSheafData) :
    ((ideal_sheaf_data_ker_of_morphism π Z D).support : Set Y') ⊆ ⇑π.base ⁻¹' (D.support : Set Y) := by
  have h2 : (((D.comap π).support : Closeds Y') : Set Y') = ⇑π.base ⁻¹' (D.support : Set Y) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed (((D.comap π).support : Closeds Y') : Set Y') :=
    (D.comap π).support.2
  rw [ideal_sheaf_map_support_eq_closure_comap_diff π Z D, ← h2]
  exact closure_minimal Set.sdiff_subset nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat

theorem iterated_comap_smooth_preservation {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (d : scheme_tower X) (L : ℕ) (hL : L ≤ d.length)
    (aeval_homogeneous_scaling_span_integrality_transcendence : ∀ t, t ≤ L → AlgebraicGeometry.Smooth (scheme_tower.proj d t ≫ p))
    (B₀ : (d.obj 0).IdealSheafData)
    (hB₀ : ideal_sheaf_smooth_over_field (scheme_tower.proj d 0 ≫ p) B₀)
    (commute_bound : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((iterate_comap_along_diagram d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L → ideal_sheaf_smooth_over_field (scheme_tower.proj d t ≫ p) (iterate_comap_along_diagram d B₀ t) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact hB₀
  | succ n ih =>
    intro hn
    have scaled_bound_lower : n < L := Nat.lt_of_succ_le hn
    have hnle : n ≤ L := le_of_lt scaled_bound_lower
    have h1 : AlgebraicGeometry.Smooth (scheme_tower.proj d n ≫ p) := aeval_homogeneous_scaling_span_integrality_transcendence n hnle
    have hcomp : scheme_tower.proj d (n + 1) ≫ p = d.map n ≫ scheme_tower.proj d n ≫ p := by
      rw [scheme_tower.proj_succ, Category.assoc]
    have h2 : AlgebraicGeometry.Smooth (d.map n ≫ scheme_tower.proj d n ≫ p) := by
      rw [← hcomp]
      exact aeval_homogeneous_scaling_span_integrality_transcendence (n + 1) hn
    have hbl : normalized_blowup (d.map n) (d.center n) := d.blowup_map n (lt_of_lt_of_le scaled_bound_lower hL)
    have hres := smooth_pullback_preserves_ideal_sheaf_condition (scheme_tower.proj d n ≫ p) (d.map n)
      (d.center n) (iterate_comap_along_diagram d B₀ n) hbl (ih hnle) (commute_bound n scaled_bound_lower)
    rw [iterated_comap_succ, hcomp]
    exact hres

theorem iterated_comap_factorization {X : Scheme.{u}} (d : scheme_tower X) (L : ℕ)
    (infimum_bound : ∀ t, t ≤ L → IsLocallyNoetherian (d.obj t))
    (K A : ∀ t : ℕ, (d.obj t).IdealSheafData) (B₀ : (d.obj 0).IdealSheafData)
    (hK0 : K 0 = A 0 * B₀)
    (h_disjoint_supports : Disjoint ((A 0).support : Set (d.obj 0)) ((B₀).support : Set (d.obj 0)))
    (h_ker_recurrence : ∀ t, t < L → K (t + 1) = ideal_sheaf_data_ker_of_morphism (d.map t) (d.center t) (K t))
    (h_kernel_recursion : ∀ t, t < L → A (t + 1) = ideal_sheaf_data_ker_of_morphism (d.map t) (d.center t) (A t))
    (commute_bound : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((iterate_comap_along_diagram d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L →
      K t = A t * iterate_comap_along_diagram d B₀ t ∧
        Disjoint ((A t).support : Set (d.obj t))
          ((iterate_comap_along_diagram d B₀ t).support : Set (d.obj t)) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨hK0, h_disjoint_supports⟩
  | succ n ih =>
    intro hn
    have scaled_bound_lower : n < L := Nat.lt_of_succ_le hn
    have hnle : n ≤ L := le_of_lt scaled_bound_lower
    obtain ⟨is_min_on_point, hdn⟩ := ih hnle
    have h_noetherian_adjoin : IsLocallyNoetherian (d.obj (n + 1)) := infimum_bound (n + 1) hn
    have hmul : K (n + 1) = A (n + 1) * iterate_comap_along_diagram d B₀ (n + 1) := by
      rw [h_ker_recurrence n scaled_bound_lower, is_min_on_point, pullback_mul_disjoint_support (d.map n) (d.center n)
        (A n) (iterate_comap_along_diagram d B₀ n) (commute_bound n scaled_bound_lower).symm, h_kernel_recursion n scaled_bound_lower, iterated_comap_succ]
    refine ⟨hmul, ?_⟩
    have h_support_sub : ((A (n + 1)).support : Set (d.obj (n + 1))) ⊆
        ⇑(d.map n).base ⁻¹' ((A n).support : Set (d.obj n)) := by
      rw [h_kernel_recursion n scaled_bound_lower]
      exact pullback_support_subset_iterated_comap_ideal_preservation (d.map n) (d.center n) (A n)
    have h_t_filter_eq : ((((iterate_comap_along_diagram d B₀ n).comap (d.map n)).support : Closeds (d.obj (n + 1))) :
          Set (d.obj (n + 1))) =
        ⇑(d.map n).base ⁻¹' ((iterate_comap_along_diagram d B₀ n).support : Set (d.obj n)) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    rw [iterated_comap_succ, h_t_filter_eq]
    rw [Set.disjoint_left] at hdn ⊢
    intro x hx hx'
    exact hdn (h_support_sub hx) hx'

theorem smooth_preservation_under_factorization {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (d : scheme_tower X) (L : ℕ) (hL : L ≤ d.length)
    (infimum_bound : ∀ t, t ≤ L → IsLocallyNoetherian (d.obj t))
    (aeval_homogeneous_scaling_span_integrality_transcendence : ∀ t, t ≤ L → AlgebraicGeometry.Smooth (scheme_tower.proj d t ≫ p))
    (K A : ∀ t : ℕ, (d.obj t).IdealSheafData) (B₀ : (d.obj 0).IdealSheafData)
    (hK0 : K 0 = A 0 * B₀)
    (h_disjoint_supports : Disjoint ((A 0).support : Set (d.obj 0)) ((B₀).support : Set (d.obj 0)))
    (h_ker_recurrence : ∀ t, t < L → K (t + 1) = ideal_sheaf_data_ker_of_morphism (d.map t) (d.center t) (K t))
    (h_kernel_recursion : ∀ t, t < L → A (t + 1) = ideal_sheaf_data_ker_of_morphism (d.map t) (d.center t) (A t))
    (hB₀ : ideal_sheaf_smooth_over_field (scheme_tower.proj d 0 ≫ p) B₀)
    (hA : ∀ t, t ≤ L → ideal_sheaf_smooth_over_field (scheme_tower.proj d t ≫ p) (A t))
    (commute_bound : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((iterate_comap_along_diagram d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L → ideal_sheaf_smooth_over_field (scheme_tower.proj d t ≫ p) (K t) := by
  intro t ht
  have hst : AlgebraicGeometry.Smooth (scheme_tower.proj d t ≫ p) := aeval_homogeneous_scaling_span_integrality_transcendence t ht
  have hf := iterated_comap_factorization d L infimum_bound K A B₀ hK0 h_disjoint_supports h_ker_recurrence h_kernel_recursion commute_bound t ht
  have hB := iterated_comap_smooth_preservation p d L hL aeval_homogeneous_scaling_span_integrality_transcendence B₀ hB₀ commute_bound t ht
  rw [hf.1]
  exact smooth_disjoint_product_preserves_property (scheme_tower.proj d t ≫ p) (A t)
    (iterate_comap_along_diagram d B₀ t) (hA t ht) hB hf.2

end iterated_comap_ideal_preservation

end ideal_sheaf_smooth_resolution

end
