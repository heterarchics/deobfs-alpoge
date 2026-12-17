import Mathlib
import Background.blowup_factorization
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_operations
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.ideal_sheaf_power_iteration
import Background.ideal_sheaf_lcm_bound
import Background.ideal_sheaf_multiplicity
import Background.closed_immersion_pullback
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_restriction_3
import Background.divisor_cover_construction
import Background.ideal_sheaf_deriv_bound
import Background.resolution_singularity_inductive
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.iso_comap_blowup
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem vanishing_locus_comap {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) (n : ℕ) :
    ideal_sheaf_vanishing_set (J.comap e.hom) n = ⇑e.hom ⁻¹' ideal_sheaf_vanishing_set J n :=
  nth_level_comap_preimage e J n

namespace scheme_tower

def image_indices {X : Scheme.{u}} (d : scheme_tower X) (i : ℕ) (D : X.IdealSheafData) :
    (d.obj i).IdealSheafData :=
  Nat.rec (motive := fun j => (d.obj j).IdealSheafData) (D.comap d.isoZero.hom)
    (fun j J => ideal_sheaf_data_ker_of_morphism (d.map j) (d.center j) J) i

@[simp] theorem pullback_ideal_sheaf_data_zero {X : Scheme.{u}} (d : scheme_tower X) (D : X.IdealSheafData) :
    d.image_indices 0 D = D.comap d.isoZero.hom := rfl

@[simp] theorem pullback_ideal_sheaf_data_succ {X : Scheme.{u}} (d : scheme_tower X) (i : ℕ)
    (D : X.IdealSheafData) :
    d.image_indices (i + 1) D = ideal_sheaf_data_ker_of_morphism (d.map i) (d.center i) (d.image_indices i D) := rfl

theorem pullback_ideal_sheaf_data_cons {X : Scheme.{u}} (d : scheme_tower X) (D : X.IdealSheafData)
    (L : List X.IdealSheafData) (i : ℕ) :
    d.iterated_boundary_list (D :: L) i = d.image_indices i D :: d.iterated_boundary_list L i := by
  induction i with
  | zero => simp [scheme_tower.iterated_boundary_list_zero]
  | succ i ih => simp [scheme_tower.iterated_boundary_list_succ, ih]

theorem pullback_ideal_sheaf_data_append {X : Scheme.{u}} (d : scheme_tower X)
    (L₁ L₂ : List X.IdealSheafData) (i : ℕ) :
    d.iterated_boundary_list (L₁ ++ L₂) i = L₁.map (d.image_indices i) ++ d.iterated_boundary_list L₂ i := by
  induction L₁ with
  | nil => simp
  | cons D L ih => simp [scheme_tower.pullback_ideal_sheaf_data_cons, ih]

end scheme_tower

namespace deformation_data_ideal_sheaf_smooth_resolution

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

private theorem ideal_sheaf_data_map_preserves_property {Y Y' : Scheme.{u}} (π : Y' ⟶ Y)
    (J : Y.IdealSheafData) (h : normalized_blowup π J) : locally_principal_ideal (ideal_sheaf_data_comap π J) := h.1

private theorem ideal_sheaf_data_uniqueness (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) :
    ∀ i < s.length, ∀ A B : (s.obj (i + 1)).IdealSheafData,
      ideal_sheaf_data_comap (s.map i) (s.center i) ^ m * A = (s.ideal i).comap (s.map i) →
      ideal_sheaf_data_comap (s.map i) (s.center i) ^ m * B = (s.ideal i).comap (s.map i) → A = B := by
  intro i hi A B hA hB
  exact ((ideal_sheaf_data_map_preserves_property (s.map i) (s.center i) (s.blowup_map i hi)).pow
    m).ideal_sheaf_mul_cancellation_eq (hA.trans hB.symm)

theorem tower_ideal_eq_ideal (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) (hi : i ≤ s.length) :
    s.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i = s.ideal i :=
  (s.ideal_boundary_unique (ideal_sheaf_data_uniqueness s) i hi).1

theorem tower_boundary_eq_pullback (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) (hi : i ≤ s.length) :
    s.iterated_boundary_list E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      simp [scheme_tower.iterated_boundary_list_zero, s.boundary_zero]
  | succ j ih =>
      intro hi
      have hj : j < s.length := hi
      rw [scheme_tower.iterated_boundary_list_succ, ih (le_of_lt hj), s.h_tower j hj]

end deformation_data_ideal_sheaf_smooth_resolution

private theorem lcm_range_ne_zero (n : ℕ) :
    ∀ s : ℕ, s ≠ 0 → List.foldr Nat.lcm 1 (List.range' s n) ≠ 0 := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
      intro s hs
      have hr : List.range' s (n + 1) 1 = s :: List.range' (s + 1) n 1 := rfl
      rw [hr, List.foldr_cons]
      exact Nat.lcm_ne_zero hs (ih (s + 1) (by omega))

theorem mult_positive (m : ℕ) : 1 ≤ factorial_times_lcm m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have h1 : m ≤ 1 := by omega
    exact le_of_eq (factorial_times_lcm_small h1).symm
  · have hl : lcm_of_range m ≠ 0 := by
      rw [lcm_of_range_unfold]
      exact lcm_range_ne_zero m 1 one_ne_zero
    have hm : m - 1 ≠ 0 := by omega
    have kernel_nonzero : factorial_times_lcm m ≠ 0 := by
      rw [factorial_times_lcm_large h]
      exact Nat.mul_ne_zero hm hl
    omega

namespace stratification_lift_construction

def terminal_ideal_sheaf_data_stratification_lift_construction (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion)) :
    (s.obj s.length).IdealSheafData :=
  haveI := hft
  optimal_ideal_sheaf S.base (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length) S.mult

theorem terminal_ideal_sheaf_data_unfold (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion)) :
    terminal_ideal_sheaf_data_stratification_lift_construction S s hft =
      haveI := hft
      optimal_ideal_sheaf S.base (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length) S.mult :=
  rfl

abbrev thickening_data (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : Type (u + 1) :=
  tower_with_ideal_data (s.proj s.length ≫ S.stratum_inclusion) (terminal_ideal_sheaf_data_stratification_lift_construction S s hft) (factorial_times_lcm S.mult)
    (extra ++ (s.boundary s.length).drop keep)

private theorem thickening_data_eq_concrete (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    thickening_data S s hft extra keep = (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).tower_data_type :=
  rfl

theorem thickening_data_base_scheme (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).stratum_inclusion = s.proj s.length ≫ S.stratum_inclusion :=
  atlas_tower_lift_construction.extend_scheme_base_eq S s hft extra keep

theorem blowup_ideal_eq_target (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).ideal = terminal_ideal_sheaf_data_stratification_lift_construction S s hft :=
  rfl

theorem ideal_bound_preserved_along_sequence (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary) :
    ∀ x : ↥(s.obj s.length), ideal_sheaf_order (s.ideal s.length) x ≤ (S.mult : ℕ∞) := by
  have h := h_nonzero_points_sum.multiplicity_bound_chain S hV hO s.to_ideal_sheaf_data s.length
    (le_of_eq (deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq s).symm)
  intro x
  exact h x

theorem ideal_maximal_at_stage (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (kernel_nonzero : (ideal_sheaf_vanishing_set (s.ideal s.length) S.mult).Nonempty) :
    ideal_sheaf_bounded_and_nonvanishing (s.ideal s.length) S.mult :=
  ⟨(ideal_sheaf_bounded_by_iff _ _).2 (ideal_bound_preserved_along_sequence h_nonzero_points_sum S hV hO s), kernel_nonzero⟩

theorem blowup_result_has_property (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (hm : 1 ≤ S.mult) (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).good_hypotheses) :
    (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).multiplicity_bound_torsion_data_pullback_tower := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.stratum_inclusion) := by
    have h := hVc.smooth
    rwa [atlas_tower_lift_construction.extend_scheme_base_eq S s hft extra keep] at h
  have h_locally_finite_type_7 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion) := hft
  have key : ∀ y : ↥(s.obj s.length),
      ideal_sheaf_order (terminal_ideal_sheaf_data_stratification_lift_construction S s hft) y ≤ ((factorial_times_lcm S.mult : ℕ) : ℕ∞) := by
    by_cases hempty : ideal_sheaf_vanishing_set (s.ideal s.length) S.mult = ∅
    · have terminal_lift_top : terminal_ideal_sheaf_data_stratification_lift_construction S s hft = ⊤ :=
        multiplicity_top_when_empty S.base (s.proj s.length ≫ S.stratum_inclusion)
          (s.ideal s.length) hm hempty
      intro y
      rw [terminal_lift_top, ideal_sheaf_order_top_zero]
      exact zero_le
    · have kernel_nonzero : (ideal_sheaf_vanishing_set (s.ideal s.length) S.mult).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hempty
      have hmax : ideal_sheaf_bounded_and_nonvanishing (s.ideal s.length) S.mult :=
        ideal_maximal_at_stage h_nonzero_points_sum S hV hO s kernel_nonzero
      have htune := h_nonzero_points_sum.resolution_hypothesis_7.invariant_preservation_property_proof S.base (s.obj s.length)
        (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length) S.mult hm hmax
        (factorial_times_lcm S.mult) (mult_positive S.mult)
      have heq : terminal_ideal_sheaf_data_stratification_lift_construction S s hft =
          ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 S.base (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length) S.mult
            (factorial_times_lcm S.mult) :=
        optimal_ideal_sheaf_unfold S.base (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length) S.mult
      intro y
      rw [heq]
      exact (ideal_sheaf_bounded_by_iff _ _).1 htune.2 y
  intro x
  rw [blowup_ideal_eq_target S s hft extra keep, atlas_tower_lift_construction.extend_scheme_mult_eq S s hft extra keep]
  exact key x

private theorem top_ideal_sheaf_pow_eq_top_stratification_lift_construction {X : Scheme.{u}} (n : ℕ) :
    (⊤ : X.IdealSheafData) ^ n = ⊤ := by
  have h1 : (1 : X.IdealSheafData) = ⊤ := by simp
  rw [← h1, one_pow]

theorem blowup_result_satisfies_condition (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (hm : 1 ≤ S.mult) (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).good_hypotheses) :
    (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).finite_type_multiplicity_condition hVc.locally_finite_type_13 := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.stratum_inclusion) := by
    have h := hVc.smooth
    rwa [atlas_tower_lift_construction.extend_scheme_base_eq S s hft extra keep] at h
  have h_locally_finite_type_7 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion) := hft
  have key : ideal_sheaf_power_condition S.base (s.proj s.length ≫ S.stratum_inclusion) (terminal_ideal_sheaf_data_stratification_lift_construction S s hft)
      (factorial_times_lcm S.mult) := by
    rcases Nat.lt_or_ge S.mult 2 with hlt | independent_on_Z
    · have h1 : factorial_times_lcm S.mult = 1 := factorial_times_lcm_small (by omega)
      rw [h1]
      exact ideal_sheaf_power_condition_base S.base (s.proj s.length ≫ S.stratum_inclusion) (terminal_ideal_sheaf_data_stratification_lift_construction S s hft)
    · rcases Set.eq_empty_or_nonempty (ideal_sheaf_vanishing_set (s.ideal s.length) S.mult) with hempty | kernel_nonzero
      · have htop : terminal_ideal_sheaf_data_stratification_lift_construction S s hft = ⊤ :=
          multiplicity_top_when_empty S.base (s.proj s.length ≫ S.stratum_inclusion)
            (s.ideal s.length) hm hempty
        rw [htop]
        refine ideal_sheaf_power_condition_intro S.base (s.proj s.length ≫ S.stratum_inclusion) ?_
        intro i _
        rw [top_ideal_sheaf_pow_eq_top_stratification_lift_construction]
        exact le_top
      · have hmax : ideal_sheaf_bounded_and_nonvanishing (s.ideal s.length) S.mult :=
          ideal_maximal_at_stage h_nonzero_points_sum S hV hO s kernel_nonzero
        have exp_nilpotent_intertiner : factorial_times_lcm S.mult = (S.mult - 1) * lcm_of_range S.mult := factorial_times_lcm_large independent_on_Z
        have z_sub_x_ne_zero := h_nonzero_points_sum.resolution_hypothesis_7.exponent_inequality_property_proof
        unfold ideal_sheaf_smooth_resolution.exponent_inequality_property at z_sub_x_ne_zero
        have cast_expansion_eq := z_sub_x_ne_zero S.base (s.obj s.length) (s.proj s.length ≫ S.stratum_inclusion)
          (s.ideal s.length) S.mult hm hmax (S.mult - 1) le_rfl
        have h_set_eq_singleton : terminal_ideal_sheaf_data_stratification_lift_construction S s hft =
            ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 S.base (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length) S.mult
              ((S.mult - 1) * lcm_of_range S.mult) := by
          rw [← exp_nilpotent_intertiner]
          exact optimal_ideal_sheaf_unfold S.base (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length) S.mult
        refine ideal_sheaf_power_condition_intro S.base (s.proj s.length ≫ S.stratum_inclusion) ?_
        intro i hi
        rw [exp_nilpotent_intertiner] at hi
        rw [h_set_eq_singleton, exp_nilpotent_intertiner]
        exact cast_expansion_eq i hi
  exact key

theorem tower_length_zero_when_ideal_empty (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (P : ℕ → Prop) (j : ℕ)
    (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : boundary_step_inductive_hypothesis P j A B)
    (S : torsion_data.{u}) (hV : S.good_hypotheses) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hP : P (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).dim)
    (hVc : (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).good_hypotheses)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hempty : ideal_sheaf_vanishing_set (s.ideal s.length) S.mult = ∅) :
    (A (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep)).toblowup_sequence.length = 0 := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.stratum_inclusion) := by
    have h := hVc.smooth
    rwa [atlas_tower_lift_construction.extend_scheme_base_eq S s hft extra keep] at h
  have h_locally_finite_type_7 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion) := hft
  have terminal_lift_top : terminal_ideal_sheaf_data_stratification_lift_construction S s hft = ⊤ :=
    multiplicity_top_when_empty S.base (s.proj s.length ≫ S.stratum_inclusion)
      (s.ideal s.length) hm hempty
  have h_j_eq_comp : j < (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).boundary.length := by
    rw [atlas_tower_lift_construction.extend_scheme_boundary_eq S s hft extra keep]
    exact hj
  have h1 : (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).ideal = ⊤ := by
    rw [blowup_ideal_eq_target S s hft extra keep]
    exact terminal_lift_top
  have hcs : ideal_sheaf_vanishing_set (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).ideal
      (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).mult = ∅ := by
    rw [h1, atlas_tower_lift_construction.extend_scheme_mult_eq S s hft extra keep]
    exact ideal_sheaf_vanishing_top_empty _ (mult_positive S.mult)
  exact hspec.h_valid_tower _ hVc hP
    (blowup_result_has_property h_nonzero_points_sum S hV hm hO s hft extra keep hVc)
    (blowup_result_satisfies_condition h_nonzero_points_sum S hV hm hO s hft extra keep hVc) h_j_eq_comp hcs

private theorem disjoint_support_preserved_under_decomposition (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) {k : Type u}
    [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : scheme_tower X} (main_conjunction_third_group_holds : d.tower_conditions p I m E)
    (D : X.IdealSheafData) (hD : ideal_sheaf_vanishing_set I m ∩ (D.support : Set ↥X) = ∅) :
    ∀ i, i ≤ d.length →
      ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i) m ∩ ((d.image_indices i D).support : Set ↥(d.obj i)) = ∅ := by
  intro i
  induction i with
  | zero =>
      intro _
      have hsupp : ((D.comap d.isoZero.hom).support : Set ↥(d.obj 0)) =
          ⇑d.isoZero.hom ⁻¹' (D.support : Set ↥X) := by
        rw [Scheme.IdealSheafData.support_comap]; rfl
      rw [scheme_tower.iterated_ideal_base_case, scheme_tower.pullback_ideal_sheaf_data_zero, vanishing_locus_comap,
        hsupp, ← Set.preimage_inter, hD, Set.preimage_empty]
  | succ i ih =>
      intro hi
      have hilt : i < d.length := hi
      have ih_result_4 := ih (le_of_lt hilt)
      apply Set.eq_empty_of_subset_empty
      rintro x ⟨hx1, hx2⟩
      have heq := scheme_tower.iterated_ideal_divisibility d I m i (main_conjunction_third_group_holds.exists_mth_root_in_idele_group i hilt)
      have hsub := h_nonzero_points_sum.resolution_hypothesis (d.map i) (d.center i) (d.blowup_map i hilt)
        (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i) (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m (i + 1)) m heq (main_conjunction_third_group_holds.h_tower_cond i hilt)
      rw [scheme_tower.pullback_ideal_sheaf_data_succ] at hx2
      have hmem : ⇑(d.map i) x ∈
          ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i) m ∩ ((d.image_indices i D).support : Set ↥(d.obj i)) :=
        ⟨hsub hx1,
          transform_support_subset_preimage (d.map i) (d.center i) (d.image_indices i D) hx2⟩
      rw [ih_result_4] at hmem
      simp at hmem

private theorem decomposition_replaces_list_prefix (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) {k : Type u} [Field k]
    {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {L₁ L₃ : List X.IdealSheafData} (L₂ : List X.IdealSheafData) {d : scheme_tower X}
    (main_conjunction_third_group_holds : d.tower_conditions p I m (L₁ ++ L₃))
    (hsep : ∀ D ∈ L₂, ideal_sheaf_vanishing_set I m ∩ (D.support : Set ↥X) = ∅) :
    d.tower_conditions p I m (L₂ ++ L₃) := by
  refine ⟨main_conjunction_third_group_holds.exists_mth_root_in_idele_group, main_conjunction_third_group_holds.h_tower_cond, main_conjunction_third_group_holds.boundary_chart_smooth_morphism, ?_⟩
  intro i hi
  have h1 := main_conjunction_third_group_holds.boundary_chart_satisfies_condition i hi
  rw [scheme_tower.pullback_ideal_sheaf_data_append] at h1
  rw [scheme_tower.pullback_ideal_sheaf_data_append]
  refine locally_generated_by_chart.relation_append_disjoint_support (locally_generated_by_chart.relation_drop_prefix h1) ?_
  intro D hD
  obtain ⟨norm_quotient_bound, hD0, h_integrality_2⟩ := List.mem_map.mp hD
  subst h_integrality_2
  have hdis := disjoint_support_preserved_under_decomposition h_nonzero_points_sum main_conjunction_third_group_holds norm_quotient_bound (hsep norm_quotient_bound hD0) i (le_of_lt hi)
  apply Set.eq_empty_of_subset_empty
  rintro x ⟨hx1, hx2⟩
  have hx3 : x ∈ ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i) m := main_conjunction_third_group_holds.h_tower_cond i hi hx2
  have hmem : x ∈ ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i) m ∩
      ((d.image_indices i norm_quotient_bound).support : Set ↥(d.obj i)) := ⟨hx3, hx1⟩
  rw [hdis] at hmem
  simp at hmem

private theorem decomposition_of_empty_list {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (d : scheme_tower X) (hd : d.length = 0) :
    d.tower_conditions p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals intro i hi
  all_goals rw [hd] at hi
  all_goals exact absurd hi (Nat.not_lt_zero i)

private theorem ideal_eq_under_empty_tower {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {n : ℕ}
    {E : List X.IdealSheafData} (t : tower_with_ideal_data p J n E)
    (I : X.IdealSheafData) (m n' : ℕ) (hlen : t.toblowup_sequence.length = 0)
    (hempty : ideal_sheaf_vanishing_set I m = ∅) (left_kernel_of_one_minus_eps : J = ⊤) (hn1 : 1 ≤ n') :
    ∀ i ≤ t.toblowup_sequence.length,
      ideal_sheaf_vanishing_set ((scheme_tower.to_diagram t.toblowup_sequence).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i) m =
        ideal_sheaf_vanishing_set (t.ideal i) n' := by
  have vanishing_set_empty_2 : ideal_sheaf_vanishing_set J n' = ∅ := by
    rw [left_kernel_of_one_minus_eps]
    exact ideal_sheaf_vanishing_top_empty n' hn1
  intro i hi
  rw [hlen, Nat.le_zero] at hi
  subst hi
  have h1 : ideal_sheaf_vanishing_set ((scheme_tower.to_diagram t.toblowup_sequence).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m 0) m = ∅ := by
    rw [scheme_tower.iterated_ideal_base_case, vanishing_locus_comap, hempty, Set.preimage_empty]
  have h2 : ideal_sheaf_vanishing_set (t.ideal 0) n' = ∅ := by
    rw [t.derivation_closed_ideal_is_zero, vanishing_locus_comap, vanishing_set_empty_2, Set.preimage_empty]
  exact h1.trans h2.symm

private theorem smooth_decomposition_exists (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) {k : Type u} [Field k]
    [CharZero k] [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (hmax : ideal_sheaf_bounded_and_nonvanishing I m)
    (L₁ L₂ L₃ E₀ : List X.IdealSheafData) (h_disjoint_surj_2 : L₂ ++ L₃ = E₀)
    (hsep : ∀ D ∈ L₂, ideal_sheaf_vanishing_set I m ∩ (D.support : Set ↥X) = ∅)
    (t : tower_with_ideal_data p (optimal_ideal_sheaf k p I m) (factorial_times_lcm m) (L₁ ++ L₃)) :
    ∃ h_tower_conditions : (scheme_tower.to_diagram t.toblowup_sequence).tower_conditions p I m E₀,
      ∀ i ≤ t.toblowup_sequence.length,
        ideal_sheaf_vanishing_set ((scheme_tower.to_diagram t.toblowup_sequence).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i) m =
          ideal_sheaf_vanishing_set (t.ideal i) (factorial_times_lcm m) := by
  subst h_disjoint_surj_2
  have smooth_res_compat := h_nonzero_points_sum.resolution_hypothesis_7.smooth_boundary_compatibility_ideal_sheaf_smooth_resolution_3 k X p I m hm hmax (L₁ ++ L₃)
    (scheme_tower.to_diagram t.toblowup_sequence)
  have tower_conditions_2 : (scheme_tower.to_diagram t.toblowup_sequence).tower_conditions p (optimal_ideal_sheaf k p I m) (factorial_times_lcm m)
      (L₁ ++ L₃) := (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data t).chain_satisfies_tower_condition
  have h_tower_cond_2 : (scheme_tower.to_diagram t.toblowup_sequence).tower_conditions p I m (L₁ ++ L₃) := smooth_res_compat.1.mpr tower_conditions_2
  refine ⟨decomposition_replaces_list_prefix h_nonzero_points_sum L₂ h_tower_cond_2 hsep, ?_⟩
  intro i hi
  have h2 := smooth_res_compat.2.1 h_tower_cond_2 i (by rw [scheme_tower.to_diagram_length]; exact hi)
  have h3 : (scheme_tower.to_diagram t.toblowup_sequence).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution (optimal_ideal_sheaf k p I m) (factorial_times_lcm m) i =
      t.ideal i :=
    deformation_data_ideal_sheaf_smooth_resolution.chain_ideal_extraction (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data t) i
      (by rw [deformation_data_ideal_sheaf_smooth_resolution.tower_length_preserved]; exact hi)
  exact h2.symm.trans (congrArg (fun Z => ideal_sheaf_vanishing_set Z (factorial_times_lcm m)) h3)

theorem recursive_step_with_extension (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (T : torsion_data.{u}) (P : ℕ → Prop) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ) (hspec : boundary_step_inductive_hypothesis P j (A j) B)
    (rc : (S' : torsion_data.{u}) → S'.dim ≤ T.dim → ℕ → S'.tower_data_type)
    (hrc : ∀ (S' : torsion_data.{u}) (h : S'.dim ≤ T.dim) (i : ℕ), rc S' h i = A i S')
    (S : torsion_data.{u}) (hV : S.good_hypotheses) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (hdim : (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).dim ≤ T.dim)
    (hP : P (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).dim)
    (hVc : (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).good_hypotheses)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ D ∈ (s.boundary s.length).take keep,
      ideal_sheaf_vanishing_set (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅) :
    ∃ main_conjunction_third_group_holds :
        (scheme_tower.to_diagram
            (A j (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep)).toblowup_sequence).tower_conditions
          (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length) S.mult (s.boundary s.length),
      divisor_cover_construction.conditional_resolution_step hinv T rc S s extra keep j =
          s.build_combined_tower
            ((scheme_tower.to_diagram
                (A j (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep)).toblowup_sequence).build_tower_object
              (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length) S.mult
              (s.boundary s.length) main_conjunction_third_group_holds) hinv ∧
        ∀ i ≤ (A j (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep)).toblowup_sequence.length,
          ideal_sheaf_vanishing_set
              ((scheme_tower.to_diagram
                  (A j (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep)).toblowup_sequence).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
                (s.ideal s.length) S.mult i) S.mult =
            ideal_sheaf_vanishing_set ((A j (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep)).ideal i)
              (factorial_times_lcm S.mult) := by
  have h_recursive_cond : divisor_cover_construction.conditional_resolution_step hinv T rc S s extra keep j =
      divisor_cover_construction.extend_or_keep_sequence hinv s
        (scheme_tower.to_diagram (A j (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep)).toblowup_sequence) := by
    rw [atlas_tower_lift_construction.recursive_step_finite_type_dim_ok hinv T rc S s extra keep j hft hdim,
      hrc (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep) hdim j]
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.stratum_inclusion) := by
    have h := hVc.smooth
    rwa [atlas_tower_lift_construction.extend_scheme_base_eq S s hft extra keep] at h
  have h_locally_finite_type_7 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion) := hft
  by_cases hempty : ideal_sheaf_vanishing_set (s.ideal s.length) S.mult = ∅
  · have hlen : (A j (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep)).toblowup_sequence.length = 0 :=
      tower_length_zero_when_ideal_empty h_nonzero_points_sum P j (A j) B hspec S hV hm hO s hft extra keep hP hVc hj hempty
    have h_ideal_eq_9 : (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).ideal = ⊤ := by
      rw [blowup_ideal_eq_target S s hft extra keep]
      exact multiplicity_top_when_empty S.base (s.proj s.length ≫ S.stratum_inclusion)
        (s.ideal s.length) hm hempty
    have main_conjunction_third_group_holds : (scheme_tower.to_diagram
        (A j (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep)).toblowup_sequence).tower_conditions
        (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length) S.mult (s.boundary s.length) :=
      decomposition_of_empty_list (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length)
        S.mult (s.boundary s.length) _ ((scheme_tower.to_diagram_length _).trans hlen)
    exact ⟨main_conjunction_third_group_holds, h_recursive_cond.trans (atlas_tower_lift_construction.extend_with_invertibility_some hinv s _ main_conjunction_third_group_holds),
      ideal_eq_under_empty_tower
        (A j (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep))
        (s.ideal s.length) S.mult (factorial_times_lcm S.mult) hlen hempty h_ideal_eq_9
        (mult_positive S.mult)⟩
  · have kernel_nonzero : (ideal_sheaf_vanishing_set (s.ideal s.length) S.mult).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hempty
    have hmax : ideal_sheaf_bounded_and_nonvanishing (s.ideal s.length) S.mult :=
      ideal_maximal_at_stage h_nonzero_points_sum S hV hO s kernel_nonzero
    obtain ⟨main_conjunction_third_group_holds, hcos⟩ := smooth_decomposition_exists h_nonzero_points_sum (s.proj s.length ≫ S.stratum_inclusion)
      (s.ideal s.length) S.mult hm hmax extra ((s.boundary s.length).take keep)
      ((s.boundary s.length).drop keep) (s.boundary s.length)
      (List.take_append_drop keep (s.boundary s.length)) hsep
      (A j (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep))
    exact ⟨main_conjunction_third_group_holds, h_recursive_cond.trans (atlas_tower_lift_construction.extend_with_invertibility_some hinv s _ main_conjunction_third_group_holds), hcos⟩

end stratification_lift_construction

end ideal_sheaf_smooth_resolution

end
