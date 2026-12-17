import Mathlib
import Background.ideal_sheaf_comap_support
import Background.smooth_composition_preserved
import Background.ideal_sheaf_operations
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_support_7
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.smooth_ideal_order
import Background.stalk_ideal_transform
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_lcm_bound
import Background.ideal_sheaf_jacobian
import Background.lcm_factorial_divisibility
import Background.ideal_product_pullback
import Background.scheme_tower_projection
import Background.iterated_ideal_sheaf
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

private theorem scheme_point_in_affine_open_ideal_sheaf_smooth_resolution {X : Scheme.{u}} (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1.1 := by
  have hx : x ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by
    rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
    trivial
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨U, hU⟩

private theorem ideal_sheaf_iSup_le {X : Scheme.{u}} {ι : Type}
    (F : ι → X.IdealSheafData) (x : X) (nonvanishing_evaluation_set : Ideal (X.presheaf.stalk x))
    (h : ∀ i, stalk_ideal (F i) x ≤ nonvanishing_evaluation_set) : stalk_ideal (iSup F) x ≤ nonvanishing_evaluation_set := by
  obtain ⟨U, hxu_2⟩ := scheme_point_in_affine_open_ideal_sheaf_smooth_resolution x
  have hxU : x ∈ U.1 := hxu_2
  have h_decomposition_4 : (iSup F).ideal U = ⨆ i, (F i).ideal U := by
    simp only [Scheme.IdealSheafData.ideal_iSup, iSup_apply]
  rw [stalk_ideal_eq_germ_image _ x U hxU, h_decomposition_4, (Ideal.gc_map_comap _).l_iSup]
  refine iSup_le fun i => ?_
  rw [← stalk_ideal_eq_germ_image (F i) x U hxU]
  exact h i

private theorem list_range_map_sum_eq_finset_sum_ideal_sheaf_smooth_resolution (w : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map w).sum = ∑ j ∈ Finset.range n, w j := by
  induction n with
  | zero => simp
  | succ t ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

private theorem ideal_sheaf_prod_trivial {X : Scheme.{u}} (f : ℕ → X.IdealSheafData) (s n : ℕ) :
    ((List.range (n + 1)).map (fun j => f j ^ (if j = 0 then s else 0))).prod = f 0 ^ s := by
  induction n with
  | zero => simp
  | succ t ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      simp

private theorem ideal_sheaf_data_list_prod_sum_membership {X : Scheme.{u}} (x : X)
    (g : ℕ → X.IdealSheafData) (w : ℕ → ℕ) (h : ∀ j, x ∈ ideal_sheaf_vanishing_set (g j) (w j)) (l : List ℕ) :
    x ∈ ideal_sheaf_vanishing_set ((l.map g).prod) ((l.map w).sum) := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      rw [ideal_sheaf_vanishing_zero]
      exact Set.mem_univ x
  | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact ideal_sheaf_vanishing_mul _ _ _ _ ⟨h a, ih⟩

theorem ideal_sheaf_data_integral_closure_subset (k : Type u) [Field k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (A : Y.IdealSheafData) (m n : ℕ) :
    ideal_sheaf_vanishing_set A m ⊆ ideal_sheaf_vanishing_set (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p A m n) n := by
  intro x hx
  rw [ideal_sheaf_vanishing_set_mem_stalk, mul_ideal_eq_sup_prod]
  refine ideal_sheaf_iSup_le _ x _ ?_
  rintro ⟨c, hc⟩
  refine (ideal_sheaf_vanishing_set_mem_stalk _ n x).mp ?_
  have key := ideal_sheaf_data_list_prod_sum_membership x (fun j => iterated_integral_closure k p j A ^ c j)
      (fun j => c j * (m - j))
      (fun j => ideal_sheaf_vanishing_pow _ _ _
        (vanishing_subscheme_inclusion_under_transform k p A j m hx)) (List.range m)
  have hn : n ≤ ((List.range m).map (fun j => c j * (m - j))).sum := by
    rw [list_range_map_sum_eq_finset_sum_ideal_sheaf_smooth_resolution]
    refine le_trans hc (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ => Nat.mul_comm _ _
  exact ideal_sheaf_vanishing_antitone _ hn key

theorem smooth_ideal_sheaf_data_power_mul (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (A : X.IdealSheafData)
    (m : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ideal_sheaf_vanishing_set (A ^ s) (m * s) = ideal_sheaf_vanishing_set A m := by
  rw [mul_comm]
  exact order_scaled_by_power k p A hs m

theorem smooth_ideal_sheaf_data_sandwich_integral_closure (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I J : X.IdealSheafData) (m : ℕ)
    {s : ℕ} (hs : 1 ≤ s) (h1 : I ^ s ≤ J) (h2 : J ≤ ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (m * s)) :
    ideal_sheaf_vanishing_set J (m * s) = ideal_sheaf_vanishing_set I m := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← smooth_ideal_sheaf_data_power_mul k p I m hs]
    exact ideal_sheaf_vanishing_antitone_ideal h1 (m * s)
  · exact fun x hx => ideal_sheaf_vanishing_antitone_ideal h2 (m * s)
      (ideal_sheaf_data_integral_closure_subset k p I m (m * s) hx)

theorem ideal_sheaf_data_power_le_integral_closure (k : Type u) [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    I ^ s ≤ ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (m * s) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hsum : (m' + 1) * s ≤
      ∑ j ∈ Finset.range (m' + 1), (m' + 1 - j) * (if j = 0 then s else 0) := by
    have h := Finset.sum_eq_single_of_mem (s := Finset.range (m' + 1))
      (f := fun j => (m' + 1 - j) * (if j = 0 then s else 0)) 0
      (Finset.mem_range.mpr (Nat.succ_pos m'))
      (fun b _ hb => by simp [hb])
    rw [h]
    simp
  have hle := le_iSup
    (fun c : {c : ℕ → ℕ // (m' + 1) * s ≤ ∑ j ∈ Finset.range (m' + 1), (m' + 1 - j) * c j} =>
      ((List.range (m' + 1)).map (fun j => iterated_integral_closure k p j I ^ (c.1 j))).prod)
    ⟨fun j => if j = 0 then s else 0, hsum⟩
  rw [mul_ideal_eq_sup_prod]
  refine le_trans (le_of_eq ?_) hle
  have := ideal_sheaf_prod_trivial (fun j => iterated_integral_closure k p j I) s m'
  rw [this]
  simp

theorem nat_factorization_properties {m : ℕ} (hm : 1 ≤ m) :
    ∃ r s : ℕ, m - 1 ≤ r ∧ factorial_times_lcm m = r * lcm_of_range m ∧ 1 ≤ s ∧ factorial_times_lcm m = m * s := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have hm1 : m = 1 := by omega
    subst hm1
    refine ⟨1, 1, by omega, ?_, le_rfl, ?_⟩
    · rw [factorial_times_lcm_one_eq_one, lcm_of_range_one_eq_one]
    · rw [factorial_times_lcm_one_eq_one]
  · obtain ⟨t, ht⟩ := dvd_factorial_2 m m (by omega) le_rfl
    have h_t_pos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0, Nat.mul_zero] at ht
        have hpos := lcm_of_range_positivity m
        omega
      · exact h0
    refine ⟨m - 1, (m - 1) * t, le_rfl, factorial_times_lcm_large h, ?_, ?_⟩
    · have : 0 < (m - 1) * t := Nat.mul_pos (by omega) h_t_pos
      omega
    · rw [factorial_times_lcm_large h, ht]
      ring

private theorem smooth_projections_from_diagram (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (E : List X.IdealSheafData) (d : scheme_tower X)
    (hiso : AlgebraicGeometry.Smooth d.isoZero.hom)
    (h_regular_embedding_2 : ∀ i, i < d.length → locally_generated_by_chart (d.proj i ≫ p) (d.center i) (d.iterated_boundary_list E i)) :
    ∀ i, i ≤ d.length → AlgebraicGeometry.Smooth (d.proj i ≫ p) := by
  intro i
  induction i with
  | zero =>
      intro _
      have := hiso
      rw [scheme_tower.proj_zero_2]
      infer_instance
  | succ j ih =>
      intro hj
      have := ih (Nat.le_of_succ_le hj)
      have hb := smooth_preserved_under_composition_with_condition (h_regular_embedding_2 j hj) (d.blowup_map j hj)
      rw [scheme_tower.proj_succ, Category.assoc]
      exact hb

private theorem locally_finite_type_projections_from_diagram (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (E : List X.IdealSheafData) (d : scheme_tower X)
    (hiso : AlgebraicGeometry.Smooth d.isoZero.hom)
    (h_regular_embedding_2 : ∀ i, i < d.length → locally_generated_by_chart (d.proj i ≫ p) (d.center i) (d.iterated_boundary_list E i)) :
    ∀ i, i ≤ d.length → LocallyOfFiniteType (d.proj i ≫ p) := by
  intro i hi
  have := smooth_projections_from_diagram k p E d hiso h_regular_embedding_2 i hi
  infer_instance

private theorem pullback_ideal_sheaf_integral_closure (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (π : P₁ ⟶ P)
    (p₁ : P₁ ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p₁] (hp₁ : p₁ = π ≫ p)
    (Z : P.IdealSheafData) (E : List P.IdealSheafData) (morphism_evaluation_at_points : locally_generated_by_chart p Z E)
    (hπ : normalized_blowup π Z) (m s : ℕ) (A B : P.IdealSheafData) (A' B' : P₁.IdealSheafData)
    (hA : A ≤ Z ^ m)
    (hA' : ideal_sheaf_data_comap π Z ^ m * A' = A.comap π)
    (hB' : ideal_sheaf_data_comap π Z ^ (m * s) * B' = B.comap π)
    (h1 : A ^ s ≤ B) (h2 : B ≤ ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p A m (m * s)) :
    A' ^ s ≤ B' ∧ B' ≤ ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p₁ A' m (m * s) := by
  have : IsLocallyNoetherian P₁ := LocallyOfFiniteType.isLocallyNoetherian p₁
  have : LocallyOfFiniteType (π ≫ p) := by
    rw [← hp₁]
    infer_instance
  have hF : locally_principal_ideal (ideal_sheaf_data_comap π Z) := invertible_pullback hπ
  constructor
  · refine hF.ideal_cancellation_power (m * s) ?_
    have preservation : (A.comap π) ^ s ≤ B.comap π := by
      rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
      exact Scheme.IdealSheafData.comap_mono π h1
    calc ideal_sheaf_data_comap π Z ^ (m * s) * A' ^ s
        = (ideal_sheaf_data_comap π Z ^ m * A') ^ s := by rw [mul_pow, ← pow_mul]
      _ = (A.comap π) ^ s := by rw [hA']
      _ ≤ B.comap π := preservation
      _ = ideal_sheaf_data_comap π Z ^ (m * s) * B' := hB'.symm
  · refine hF.ideal_cancellation_power (m * s) ?_
    have hct : A' = integral_closure_ideal_ideal_sheaf_smooth_resolution π Z A m hπ hA :=
      integral_closure_unique π Z A m hπ hA A' hA'
    calc ideal_sheaf_data_comap π Z ^ (m * s) * B' = B.comap π := hB'
      _ ≤ (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p A m (m * s)).comap π := Scheme.IdealSheafData.comap_mono π h2
      _ ≤ ideal_sheaf_data_comap π Z ^ (m * s) *
            ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p₁ (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z A m hπ hA) m (m * s) :=
          comap_ideal_power_bound k p π p₁ hp₁ Z E morphism_evaluation_at_points hπ A m hA (m * s)
      _ = ideal_sheaf_data_comap π Z ^ (m * s) * ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p₁ A' m (m * s) := by rw [hct]

private theorem diagram_ideal_sheaf_data_equality_and_comap (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I J : X.IdealSheafData) (m s : ℕ)
    (hs : 1 ≤ s) (h1 : I ^ s ≤ J) (h2 : J ≤ ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (m * s))
    (E : List X.IdealSheafData) (d : scheme_tower X)
    (hiso : AlgebraicGeometry.Smooth d.isoZero.hom)
    (hft : ∀ i, i ≤ d.length → LocallyOfFiniteType (d.proj i ≫ p))
    (h_regular_embedding_2 : ∀ i, i < d.length → locally_generated_by_chart (d.proj i ≫ p) (d.center i) (d.iterated_boundary_list E i))
    (add_order_eq_n : ∀ i, i < d.length →
      ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution J (m * s) i) (m * s) = ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i) m →
      ((d.center i).support : Set ↥(d.obj i)) ⊆ ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i) m) :
    (∀ i, i ≤ d.length →
        ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution J (m * s) i) (m * s) = ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i) m) ∧
    (∀ i, i < d.length → ∃ B : (d.obj (i + 1)).IdealSheafData,
        ideal_sheaf_data_comap (d.map i) (d.center i) ^ m * B = (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i).comap (d.map i)) ∧
    (∀ i, i < d.length → ∃ B : (d.obj (i + 1)).IdealSheafData,
        ideal_sheaf_data_comap (d.map i) (d.center i) ^ (m * s) * B =
          (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution J (m * s) i).comap (d.map i)) := by
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ i, i ≤ d.length → AlgebraicGeometry.Smooth (d.proj i ≫ p) :=
    smooth_projections_from_diagram k p E d hiso h_regular_embedding_2
  have key : ∀ i, i ≤ d.length →
      (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i) ^ s ≤ d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution J (m * s) i ∧
      ∀ [_hq : LocallyOfFiniteType (d.proj i ≫ p)],
        d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution J (m * s) i ≤
          ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k (d.proj i ≫ p) (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i) m (m * s) := by
    intro i
    induction i with
    | zero =>
        intro _
        constructor
        · simp only [scheme_tower.iterated_ideal_base_case]
          rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
          exact Scheme.IdealSheafData.comap_mono _ h1
        · intro zero_character_bounded_denominator
          have := zero_character_bounded_denominator
          have := hiso
          simp only [scheme_tower.iterated_ideal_base_case]
          have heq : (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (m * s)).comap d.isoZero.hom
              = ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k (d.proj 0 ≫ p) (I.comap d.isoZero.hom) m (m * s) :=
            comap_commutes_with_smooth k p d.isoZero.hom (d.proj 0 ≫ p) rfl I m (m * s)
          rw [← heq]
          exact Scheme.IdealSheafData.comap_mono _ h2
    | succ j ih =>
        intro hj
        have hj' : j < d.length := hj
        have h_degree_bound_2 : j ≤ d.length := Nat.le_of_succ_le hj
        obtain ⟨ih1, ih2⟩ := ih h_degree_bound_2
        have := aeval_homogeneous_scaling_span_integrality_transcendence j h_degree_bound_2
        have := hft j h_degree_bound_2
        have := hft (j + 1) hj
        have ideal_sheaf_vanishing_5 : ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution J (m * s) j) (m * s)
            = ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m j) m :=
          smooth_ideal_sheaf_data_sandwich_integral_closure k (d.proj j ≫ p) _ _ m hs ih1 ih2
        have h_j_bound_result := add_order_eq_n j hj' ideal_sheaf_vanishing_5
        have h_free_eval : d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m j ≤ d.center j ^ m :=
          smooth_ideal_power_from_list (d.proj j ≫ p) (d.center j) _ (d.iterated_boundary_list E j) (h_regular_embedding_2 j hj') m h_j_bound_result
        have h_omega_bound : d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution J (m * s) j ≤ d.center j ^ (m * s) := by
          refine smooth_ideal_power_from_list (d.proj j ≫ p) (d.center j) _ (d.iterated_boundary_list E j)
            (h_regular_embedding_2 j hj') (m * s) ?_
          rw [ideal_sheaf_vanishing_5]
          exact h_j_bound_result
        have : IsLocallyNoetherian (d.obj (j + 1)) :=
          LocallyOfFiniteType.isLocallyNoetherian (d.proj (j + 1) ≫ p)
        obtain ⟨A1, hA1, -⟩ := comap_factorization_exists_unique_flat (d.map j) (d.center j)
          (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m j) m (d.blowup_map j hj') h_free_eval
        obtain ⟨sl2_triple_module_conversion, hB1, -⟩ := comap_factorization_exists_unique_flat (d.map j) (d.center j)
          (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution J (m * s) j) (m * s) (d.blowup_map j hj') h_omega_bound
        have lift_seq_eq_upper : ideal_sheaf_data_comap (d.map j) (d.center j) ^ m * d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m (j + 1)
            = (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m j).comap (d.map j) :=
          d.iterated_ideal_divisibility I m j ⟨A1, hA1⟩
        have h_lift_seq_eq_limit : ideal_sheaf_data_comap (d.map j) (d.center j) ^ (m * s) *
              d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution J (m * s) (j + 1)
            = (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution J (m * s) j).comap (d.map j) :=
          d.iterated_ideal_divisibility J (m * s) j ⟨sl2_triple_module_conversion, hB1⟩
        have hp1 : d.proj (j + 1) ≫ p = d.map j ≫ (d.proj j ≫ p) := by
          rw [scheme_tower.proj_succ, Category.assoc]
        obtain ⟨r1, r2⟩ := pullback_ideal_sheaf_integral_closure k (d.proj j ≫ p) (d.map j)
          (d.proj (j + 1) ≫ p) hp1
          (d.center j) (d.iterated_boundary_list E j) (h_regular_embedding_2 j hj') (d.blowup_map j hj') m s
          (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m j) (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution J (m * s) j) (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m (j + 1))
          (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution J (m * s) (j + 1)) h_free_eval lift_seq_eq_upper h_lift_seq_eq_limit ih1 ih2
        refine ⟨r1, ?_⟩
        intro _
        exact r2
  have hcos : ∀ i, i ≤ d.length →
      ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution J (m * s) i) (m * s) = ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i) m := by
    intro i hi
    have := aeval_homogeneous_scaling_span_integrality_transcendence i hi
    have := hft i hi
    exact smooth_ideal_sheaf_data_sandwich_integral_closure k (d.proj i ≫ p) _ _ m hs
      (key i hi).1 (key i hi).2
  have gauss_valuation_on_polynomials : ∀ i, i < d.length →
      (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i ≤ d.center i ^ m) ∧
        (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution J (m * s) i ≤ d.center i ^ (m * s)) := by
    intro i hi
    have := aeval_homogeneous_scaling_span_integrality_transcendence i (Nat.le_of_succ_le hi)
    have h_cos_bound := add_order_eq_n i hi (hcos i (Nat.le_of_succ_le hi))
    constructor
    · exact smooth_ideal_power_from_list (d.proj i ≫ p) (d.center i) _ (d.iterated_boundary_list E i) (h_regular_embedding_2 i hi) m h_cos_bound
    · refine smooth_ideal_power_from_list (d.proj i ≫ p) (d.center i) _ (d.iterated_boundary_list E i)
        (h_regular_embedding_2 i hi) (m * s) ?_
      rw [hcos i (Nat.le_of_succ_le hi)]
      exact h_cos_bound
  refine ⟨hcos, ?_, ?_⟩
  · intro i hi
    have := hft (i + 1) hi
    have : IsLocallyNoetherian (d.obj (i + 1)) :=
      LocallyOfFiniteType.isLocallyNoetherian (d.proj (i + 1) ≫ p)
    obtain ⟨B, hB, -⟩ := comap_factorization_exists_unique_flat (d.map i) (d.center i)
      (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i) m (d.blowup_map i hi) (gauss_valuation_on_polynomials i hi).1
    exact ⟨B, hB⟩
  · intro i hi
    have := hft (i + 1) hi
    have : IsLocallyNoetherian (d.obj (i + 1)) :=
      LocallyOfFiniteType.isLocallyNoetherian (d.proj (i + 1) ≫ p)
    obtain ⟨B, hB, -⟩ := comap_factorization_exists_unique_flat (d.map i) (d.center i)
      (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution J (m * s) i) (m * s) (d.blowup_map i hi) (gauss_valuation_on_polynomials i hi).2
    exact ⟨B, hB⟩

theorem ideal_sheaf_comparison_property_ideal_sheaf_smooth_resolution_3 : ideal_sheaf_comparison_property_ideal_sheaf_smooth_resolution_2.{u} := by
  intro k from_membership transfer_prop_a k_at_least_three X p hp1 hp2 I m _hm h_transfer_9 s hs J h1 h2 E d
  have hiso : AlgebraicGeometry.Smooth d.isoZero.hom := inferInstance
  constructor
  · constructor
    · intro hI
      have hft := locally_finite_type_projections_from_diagram k p E d hiso hI.boundary_chart_satisfies_condition
      obtain ⟨hc, -, diagram_ideal_equality⟩ := diagram_ideal_sheaf_data_equality_and_comap k p I J m s hs h1 h2 E d
        hiso hft hI.boundary_chart_satisfies_condition (fun i hi _ => hI.h_tower_cond i hi)
      exact { exists_mth_root_in_idele_group := diagram_ideal_equality
              h_tower_cond := fun i hi => by
                rw [hc i (Nat.le_of_succ_le hi)]
                exact hI.h_tower_cond i hi
              boundary_chart_smooth_morphism := hI.boundary_chart_smooth_morphism
              boundary_chart_satisfies_condition := hI.boundary_chart_satisfies_condition }
    · intro left_kernel_of_one_minus_eps
      have hft := locally_finite_type_projections_from_diagram k p E d hiso left_kernel_of_one_minus_eps.boundary_chart_satisfies_condition
      obtain ⟨hc, diagram_ideal_eq, -⟩ := diagram_ideal_sheaf_data_equality_and_comap k p I J m s hs h1 h2 E d
        hiso hft left_kernel_of_one_minus_eps.boundary_chart_satisfies_condition
        (fun i hi heq => by
          rw [← heq]
          exact left_kernel_of_one_minus_eps.h_tower_cond i hi)
      exact { exists_mth_root_in_idele_group := diagram_ideal_eq
              h_tower_cond := fun i hi => by
                rw [← hc i (Nat.le_of_succ_le hi)]
                exact left_kernel_of_one_minus_eps.h_tower_cond i hi
              boundary_chart_smooth_morphism := left_kernel_of_one_minus_eps.boundary_chart_smooth_morphism
              boundary_chart_satisfies_condition := left_kernel_of_one_minus_eps.boundary_chart_satisfies_condition }
  · intro hI i hi
    have hft := locally_finite_type_projections_from_diagram k p E d hiso hI.boundary_chart_satisfies_condition
    obtain ⟨hc, -, -⟩ := diagram_ideal_sheaf_data_equality_and_comap k p I J m s hs h1 h2 E d
      hiso hft hI.boundary_chart_satisfies_condition (fun i hi _ => hI.h_tower_cond i hi)
    exact hc i hi

theorem smooth_boundary_compatibility_ideal_sheaf_smooth_resolution_3 : smooth_boundary_compatibility_ideal_sheaf_smooth_resolution_2.{u} := by
  intro k from_membership transfer_prop_a k_at_least_three X p hp1 hp2 I m hm hmax E d
  obtain ⟨r, s, hr, hasFDeriv_re_of_hasDerivAt, hs, hms⟩ := nat_factorization_properties hm
  have term_gydzxv : optimal_ideal_sheaf k p I m = ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (m * s) := by rw [optimal_ideal_sheaf_unfold, hms]
  have h1 : I ^ s ≤ optimal_ideal_sheaf k p I m := by
    rw [term_gydzxv]
    exact ideal_sheaf_data_power_le_integral_closure k p I hm s
  have h2 : optimal_ideal_sheaf k p I m ≤ ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (m * s) := le_of_eq term_gydzxv
  have lam_ge_hundred := ideal_sheaf_comparison_property_ideal_sheaf_smooth_resolution_3.{u} k X p I m hm hmax s hs
    (optimal_ideal_sheaf k p I m) h1 h2 E d
  rw [← hms] at lam_ge_hundred
  have he1 : 1 ≤ factorial_times_lcm m := by
    rw [hms]
    exact Nat.mul_pos hm hs
  refine ⟨lam_ge_hundred.1, lam_ge_hundred.2, ?_, ?_⟩
  · have h5 := product_bound_property_holds.{u} k X p I m hm hmax
      (factorial_times_lcm m) he1
    rw [optimal_ideal_sheaf_unfold]
    exact h5
  · have z_sub_x_ne_zero := exponent_inequality_property_proof.{u} k X p I m hm hmax r hr
    rw [← hasFDeriv_re_of_hasDerivAt] at z_sub_x_ne_zero
    rw [optimal_ideal_sheaf_unfold]
    exact z_sub_x_ne_zero

theorem main_result_3_ideal_sheaf_smooth_resolution_2 (h1 : monotone_decreasing_property.{u}) (h2 : supermultiplicative_property.{u}) :
    all_hypotheses_bundle_ideal_sheaf_smooth_resolution.{u} where
  smooth_boundary_compatibility_ideal_sheaf_smooth_resolution_3 := smooth_boundary_compatibility_ideal_sheaf_smooth_resolution_3.{u}
  ideal_sheaf_data_instance := h1
  ideal_sheaf_data_instance2 := h2
  main_theorem_44 := main_theorem_44.{u}
  boundary_ideal_identity_main_result := boundary_ideal_identity_main_result.{u}
  product_bound_property_holds :=
    product_bound_property_holds.{u}
  additive_split_property_proof := additive_split_property_proof.{u}
  power_identity_property_proof := power_identity_property_proof.{u}
  exponent_inequality_property_proof := exponent_inequality_property_proof.{u}
  invariant_preservation_property_proof := invariant_preservation_property_proof.{u}
  ideal_sheaf_comparison_property_ideal_sheaf_smooth_resolution_3 := ideal_sheaf_comparison_property_ideal_sheaf_smooth_resolution_3.{u}

end ideal_sheaf_smooth_resolution
