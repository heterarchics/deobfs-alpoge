import Mathlib
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.variable_ideal_rees_algebra
import Background.smooth_subscheme_covering
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.smooth_ideal_local_support
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.stalk_ideal_transform
import Background.scheme_tower_limits
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_power_iteration
import Background.kaehler_differential_scheme
import Background.ideal_sheaf_lcm_bound
import Background.ideal_sheaf_multiplicity
import Background.closed_immersion_pullback
import Background.scheme_cover_splicing
import Background.ideal_sheaf_pullback_tower
import Background.surjectivity_divisor_map
import Background.etale_ideal_chain_extension
import Background.tale_cover_tower_order
import Background.divisor_cover_construction
import Background.filtration_boundary_separation
import Background.ideal_sheaf_support_3
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.thomassen_char_ideal_support
import Background.scheme_cover_open_immersion
import Background.resolution_singularity_inductive
import Background.ideal_sheaf_congruence
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.scheme_iso_vanishing_ideal
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

private theorem ideal_trivial_at_mult_one (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (pp : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth pp]
    [AlgebraicGeometry.LocallyOfFiniteType pp] (I : X.IdealSheafData) (m : ℕ) (hm : m = 1) :
    optimal_ideal_sheaf k pp I m = I := by
  subst hm
  exact multiplicity_one_eq_ideal k pp I

private theorem state_congruence {k : Type u} [Field k] {X : Scheme.{u}}
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData}
    (hp : p = p') (hI : I = I') (hm : m = m') (hE : E = E') :
    torsion_data.mk k X p I m E = torsion_data.mk k X p' I' m' E' := by
  subst hp
  subst hI
  subst hm
  subst hE
  rfl

private theorem tower_last_proj_composes_to_original (S : torsion_data.{u}) :
    (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).proj
        (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).length ≫ S.stratum_inclusion
      = S.stratum_inclusion :=
  Category.id_comp S.stratum_inclusion

private theorem extend_preserves_underlying_scheme (S : torsion_data.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).proj
        (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).length ≫ S.stratum_inclusion))
    (extra : List ((trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).obj
      (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (atlas_tower_lift_construction.extend_scheme_def S (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary) hft
      extra keep).stratum_inclusion = S.stratum_inclusion := by
  rw [atlas_tower_lift_construction.extend_scheme_base_eq]
  exact tower_last_proj_composes_to_original S

private theorem extend_preserves_ideal (S : torsion_data.{u}) (hcz : CharZero S.base)
    (h1 : S.mult = 1)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).proj
        (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).length ≫ S.stratum_inclusion))
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth
      ((trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).proj
        (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).length ≫ S.stratum_inclusion))
    (extra : List ((trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).obj
      (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (atlas_tower_lift_construction.extend_scheme_def S (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary) hft
      extra keep).ideal = S.ideal := by
  have := hcz
  have := hft
  have := aeval_homogeneous_scaling_span_integrality_transcendence
  rw [stratification_lift_construction.blowup_ideal_eq_target]
  exact Eq.trans
    (ideal_trivial_at_mult_one S.base
      ((trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).proj
        (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).length ≫ S.stratum_inclusion)
      ((trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).ideal
        (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).length) S.mult h1)
    (trivial_tower_ideal_eq_I S.stratum_inclusion S.ideal S.mult S.boundary
      (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).length)

private theorem extend_preserves_mult (S : torsion_data.{u}) (h1 : S.mult = 1)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).proj
        (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).length ≫ S.stratum_inclusion))
    (extra : List ((trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).obj
      (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (atlas_tower_lift_construction.extend_scheme_def S (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary) hft
      extra keep).mult = 1 := by
  rw [atlas_tower_lift_construction.extend_scheme_mult_eq, h1]
  exact factorial_times_lcm_one_eq_one

private theorem extend_sets_boundary_to_extra (S : torsion_data.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).proj
        (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).length ≫ S.stratum_inclusion))
    (extra : List ((trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).obj
      (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).length).IdealSheafData) :
    (atlas_tower_lift_construction.extend_scheme_def S (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary) hft
      extra S.boundary.length).boundary = extra := by
  have hB : (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).boundary
      (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).length = S.boundary :=
    trivial_tower_boundary_eq_E S.stratum_inclusion S.ideal S.mult S.boundary
      (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).length
  have h_annulus_bound : List.drop S.boundary.length
      ((trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).boundary
        (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).length) = [] := by
    rw [hB]
    simp
  rw [atlas_tower_lift_construction.extend_scheme_boundary_eq, h_annulus_bound]
  exact List.append_nil extra

private theorem iterate_preserves_termination_bound {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (t : deformation_data_ideal_sheaf_smooth_resolution
      ((trivial_tower_data p I m E).proj (trivial_tower_data p I m E).toscheme_tower.length ≫ p)
      ((trivial_tower_data p I m E).ideal (trivial_tower_data p I m E).toscheme_tower.length) m
      ((trivial_tower_data p I m E).boundary (trivial_tower_data p I m E).toscheme_tower.length))
    (hinv : ideal_sheaf_data_compat_class.{u}) :
    ((trivial_tower_data p I m E).build_combined_tower t hinv).to_sphereLike.filtration_isomorphic t.to_sphereLike := by
  have log_bound_2 := deformation_data_ideal_sheaf_smooth_resolution.terminal_tower p I m E t hinv
  have e1 := deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_chain ((trivial_tower_data p I m E).build_combined_tower t hinv)
  have e2 := deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_chain t
  rw [e1, e2] at log_bound_2
  exact log_bound_2

private theorem vanishing_for_bounded_ideal_smooth (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData)
    (add_order_eq_n : ∀ x : ↥P, ideal_sheaf_order A x ≤ ((1 : ℕ) : ℕ∞)) :
    ideal_sheaf_integral_closure k p A = ⊤ := by
  have hempty : ideal_sheaf_vanishing_set A 2 = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have h2 : ((2 : ℕ) : ℕ∞) ≤ ideal_sheaf_order A x := (ideal_sheaf_vanishing_set_mem A 2 x).1 hx
    have h21 : ((2 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := le_trans h2 (add_order_eq_n x)
    have e_diff_ne_zero : (2 : ℕ) ≤ 1 := by exact_mod_cast h21
    omega
  have h := support_truncation_shift k p A (r := 1) (m := 2) (by norm_num)
  rw [hempty] at h
  have h1 : ideal_sheaf_vanishing_set (iterated_integral_closure k p 1 A) 1 = ∅ := h
  have tower_growth_result : ideal_sheaf_integral_closure k p A = iterated_integral_closure k p 1 A := rfl
  rw [tower_growth_result]
  refine (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty _).2 ?_
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have hy1 : y ∈ ideal_sheaf_vanishing_set (iterated_integral_closure k p 1 A) 1 :=
    (ideal_sheaf_vanishing_one_iff_support _ y).2 hy
  rw [h1] at hy1
  exact hy1

private theorem property_holds_at_mult_one (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : m = 1)
    (add_order_eq_n : ∀ x : ↥P, ideal_sheaf_order A x ≤ ((1 : ℕ) : ℕ∞)) :
    ideal_sheaf_convergence_condition k p A m := by
  subst hm
  unfold ideal_sheaf_smooth_resolution.ideal_sheaf_convergence_condition
  rw [vanishing_for_bounded_ideal_smooth k p A add_order_eq_n]
  have unitary_inverse_product : iterate_ideal_sheaf_op k p A 1 = A := rfl
  rw [unitary_inverse_product]
  simp

private theorem etale_map_compatibility {X Y : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : Y.Opens} {n : ℕ} (c : tale_chart_data p U n)
    (φ : (V : Scheme.{u}) ⟶ (U : Scheme.{u}))
    (hcs : (φ ≫ c.map) ≫ affine_space_structure_morphism k n = V.ι ≫ q)
    (he : AlgebraicGeometry.Etale (φ ≫ c.map)) (S : Finset (Fin n)) :
    (⟨φ ≫ c.map, hcs, he⟩ : tale_chart_data q V n).pullback_ideal S = (c.pullback_ideal S).comap φ := by
  rw [tale_chart_data.pullback_ideal_eq, tale_chart_data.pullback_ideal_eq]
  show (coordinate_ideal_sheaf_data k n S).comap (φ ≫ c.map)
      = ((coordinate_ideal_sheaf_data k n S).comap c.map).comap φ
  rw [Scheme.IdealSheafData.comap_comp]

theorem locally_principal_ideal_relation {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A D : P.IdealSheafData)
    (eventually_near_zero_2 : ∀ x : ↥P, x ∈ D.support →
      ∃ (U : P.Opens) (n : ℕ) (c : tale_chart_data p U n) (j : Fin n),
        x ∈ U ∧ ideal_sheaf_data_restrict D U = c.pullback_ideal ({j} : Finset (Fin n)))
    (hDA : D ≤ A) :
    ideal_sheaf_local_covering_condition k p A 1 D := by
  intro x
  by_cases hx : x ∈ D.support
  · obtain ⟨U, n, c, j, hxU, hypothesis_name⟩ := eventually_near_zero_2 x hx
    obtain ⟨V, h_affine_open_4, hxV, hVU⟩ :
        ∃ V : P.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x ∈ V ∧ V ≤ U :=
      exists_isAffineOpen_mem_and_subset hxU
    refine ⟨V, h_affine_open_4, hxV, Or.inr ⟨n, c.restrict_embedding_to_smaller_subalgebra hVU, j, ?_, ?_⟩⟩
    · exact section_restriction_compat hVU c D ({j} : Finset (Fin n)) hypothesis_name
    · rw [cover_element_bounded_by_ideal_at_one,
        ← section_restriction_compat hVU c D ({j} : Finset (Fin n)) hypothesis_name,
        ideal_sheaf_data_restrict_eq_comap, ideal_sheaf_data_restrict_eq_comap]
      exact Scheme.IdealSheafData.comap_mono _ hDA
  · have hclosed : IsClosed ((D.support : Set ↥P)) := D.support.isClosed
    obtain ⟨V, h_affine_open_4, hxV, hVW⟩ :
        ∃ V : P.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x ∈ V ∧
          V ≤ (⟨((D.support : Set ↥P))ᶜ, hclosed.isOpen_compl⟩ : P.Opens) :=
      exists_isAffineOpen_mem_and_subset hx
    have hdisj : Disjoint ((D.support : Set ↥P)) ((V : Set ↥P)) := by
      rw [Set.disjoint_right]
      intro y hyV h_approx_growth
      exact (hVW hyV) h_approx_growth
    have htop : ideal_sheaf_data_restrict D V = ⊤ :=
      (ideal_sheaf_smooth_resolution.ideal_sheaf_localization_eq_top_iff _ _).mpr
        (fun y hyV h_approx_growth => Set.disjoint_left.mp hdisj h_approx_growth hyV)
    refine ⟨V, h_affine_open_4, hxV, Or.inl ⟨?_, htop⟩⟩
    rw [Set.disjoint_left]
    intro y hy hyV
    have h1 : y ∈ D.support :=
      (multiplicity_pos_iff_support D y).1
        (le_trans ((multiplicity_pos_iff_support A y).2 ((ideal_sheaf_vanishing_one_iff_support A y).1 hy))
          (ideal_sheaf_order_antitone hDA y))
    exact (Set.disjoint_left.mp hdisj h1) hyV

theorem ideal_sheaf_local_covering_condition.relation_pullback_smooth {k : Type u} [Field k] [CharZero k]
    {P P' : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] {A H : P.IdealSheafData}
    (hH : ideal_sheaf_local_covering_condition k p A 1 H) (g : P' ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (hg : blowup_boundary_convergence.pointwise_open_immersion g) :
    ideal_sheaf_local_covering_condition k (g ≫ p) (A.comap g) 1 (H.comap g) := by
  have : AlgebraicGeometry.Smooth (g ≫ p) := inferInstance
  intro x'
  obtain ⟨U₀, h_neighborhood_2, open_immersion_iso⟩ := hg x'
  have := open_immersion_iso
  obtain ⟨U, _, hxU, p_j_eq_two_false⟩ := hH (g.base x')
  have h_x_in_preimage : x' ∈ (g ⁻¹ᵁ U) := hxU
  obtain ⟨V, h_affine_open_4, hxV, hVW⟩ :
      ∃ V : P'.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x' ∈ V ∧ V ≤ U₀ ⊓ (g ⁻¹ᵁ U) :=
    exists_isAffineOpen_mem_and_subset (⟨h_neighborhood_2, h_x_in_preimage⟩ : x' ∈ U₀ ⊓ (g ⁻¹ᵁ U))
  have v_le_u0 : V ≤ U₀ := le_trans hVW inf_le_left
  have connected_result : V ≤ (g ⁻¹ᵁ U) := le_trans hVW inf_le_right
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = P'.homOfLE connected_result ≫ (g ∣_ U) := ⟨_, rfl⟩
  have hfac : V.ι ≫ g = φ ≫ U.ι := by
    rw [hφ, Category.assoc, morphismRestrict_ι, ← Category.assoc, P'.homOfLE_ι]
  have is_open_immersion_3 : AlgebraicGeometry.IsOpenImmersion (V.ι ≫ g) := by
    have hrw : V.ι ≫ g = P'.homOfLE v_le_u0 ≫ (U₀.ι ≫ g) := by
      rw [← Category.assoc, P'.homOfLE_ι]
    rw [hrw]
    infer_instance
  have : AlgebraicGeometry.IsOpenImmersion (φ ≫ U.ι) := by
    rw [← hfac]
    exact is_open_immersion_3
  have : AlgebraicGeometry.IsOpenImmersion φ :=
    AlgebraicGeometry.IsOpenImmersion.of_comp φ U.ι
  have : AlgebraicGeometry.Etale φ := inferInstance
  have ideal_sheaf_prop_3 : ∀ J : P.IdealSheafData,
      ideal_sheaf_data_restrict (J.comap g) V = (ideal_sheaf_data_restrict J U).comap φ := by
    intro J
    rw [ideal_sheaf_data_restrict_eq_comap, ideal_sheaf_data_restrict_eq_comap, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, hfac]
  refine ⟨V, h_affine_open_4, hxV, ?_⟩
  rcases p_j_eq_two_false with ⟨hdisj, htop⟩ | ⟨n, c, j, hypothesis_name, unitary_inverse_product⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [smooth_comap_ideal_sheaf_sing_locus_pullback k p g A 1, Set.disjoint_left]
      intro y hy hyV
      exact (Set.disjoint_left.mp hdisj hy) (connected_result hyV)
    · rw [ideal_sheaf_prop_3 H, htop]
      simp
  · have := c.etale_map
    have hcs : (φ ≫ c.map) ≫ affine_space_structure_morphism k n = V.ι ≫ (g ≫ p) := by
      rw [Category.assoc, c.tale_chart_commute, ← Category.assoc, ← hfac, Category.assoc]
    have he : AlgebraicGeometry.Etale (φ ≫ c.map) := inferInstance
    refine Or.inr ⟨n, ⟨φ ≫ c.map, hcs, he⟩, j, ?_, ?_⟩
    · rw [ideal_sheaf_prop_3 H, hypothesis_name, etale_map_compatibility c φ hcs he]
    · rw [cover_element_bounded_by_ideal_at_one, etale_map_compatibility c φ hcs he, ideal_sheaf_prop_3 A]
      exact Scheme.IdealSheafData.comap_mono _ ((cover_element_bounded_by_ideal_at_one k p A c j).1 unitary_inverse_product)

private theorem recursive_construction_valid (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (S : torsion_data.{u}) (h_surj_9 : S.good_hypotheses)
    (add_order_eq_n : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).proj
        (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).length ≫ S.stratum_inclusion))
    (L : List ((trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).obj
      (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) (D : torsion_data.{u})
    (h_integrality_5 : atlas_tower_lift_construction.extend_scheme_def S
      (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary) hft L keep = D)
    (h_third_2 : D.good_hypotheses) :
    ∀ h_lft : AlgebraicGeometry.LocallyOfFiniteType D.stratum_inclusion, D.finite_type_multiplicity_condition h_lft := by
  subst h_integrality_5
  intro h_lft
  exact stratification_lift_construction.blowup_result_satisfies_condition h_nonzero_points_sum S h_surj_9 h_surj_9.one_le_mult add_order_eq_n
    (trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary) hft L keep h_third_2

private theorem tower_extension_multiplicity_one (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (e_two_arg_function B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (h_eval_zero_3 : boundary_step_inductive_hypothesis P 0 e_two_arg_function B) (S : torsion_data.{u})
    [CharZero S.base] [AlgebraicGeometry.Smooth S.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType S.stratum_inclusion]
    (h_surj_9 : S.good_hypotheses) (hP : P S.dim)
    (add_order_eq_n : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hm1 : S.mult = 1) (H₁ H₂ : S.scheme.IdealSheafData) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : S.boundary = [H₁])
    (hD : ∀ h_lft : AlgebraicGeometry.LocallyOfFiniteType S.stratum_inclusion, S.finite_type_multiplicity_condition h_lft)
    (hV₂ : (S.set_boundary [H₂]).good_hypotheses)
    (hH₁ : ideal_sheaf_local_covering_condition S.base S.stratum_inclusion S.ideal S.mult H₁)
    (hH₂ : ideal_sheaf_local_covering_condition S.base S.stratum_inclusion S.ideal S.mult H₂) :
    (e_two_arg_function S).toblowup_sequence.filtration_isomorphic (e_two_arg_function (S.set_boundary [H₂])).toblowup_sequence := by
  have h_one_le_mul : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.stratum_inclusion],
      ideal_sheaf_convergence_condition S.base S.stratum_inclusion S.ideal S.mult := by
    intro _i
    refine property_holds_at_mult_one S.base S.stratum_inclusion S.ideal S.mult hm1 ?_
    intro x
    have hx := add_order_eq_n x
    rw [hm1] at hx
    exact hx
  exact tower_ordering_congruence.boundary_head_replacement_ordering opaque_X_property_from_group_data P hmono e_two_arg_function B h_eval_zero_3 S h_surj_9 hP add_order_eq_n hD h_one_le_mul
    [] H₁ H₂ homogeneous_poly_eval_bound_galois_valuation_analytic_structure hV₂ (by intro _i; exact hH₁) (by intro _i; exact hH₂)

namespace atlas_tower_lift_construction

private theorem tower_lift_with_sequence (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T : torsion_data.{u}) (h : blowup_boundary_convergence.valid_induction_hypothesis P T)
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : T.boundary = []) (h_nonzero_conductor : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hadm : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion],
      ideal_sheaf_local_covering_condition T.base T.stratum_inclusion T.ideal T.mult
        (AlgebraicGeometry.Scheme.Hom.ker e))
    (hV : (T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).good_hypotheses)
    (s : deformation_data_ideal_sheaf_smooth_resolution (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
      (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
    (hs : s = trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
      (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      (s.proj s.length ≫ (atlas_chart_object T h.valid).stratum_inclusion))
    (hVc : (extend_scheme_def (atlas_chart_object T h.valid) s hft
      [divisor_cover_construction.final_ideal_sheaf_data s (atlas_ideal_sheaf_data T h.valid)]
      (atlas_chart_object T h.valid).boundary.length).good_hypotheses)
    (main_conjunction_third_group_holds : (scheme_tower.to_diagram (A 0 (extend_scheme_def (atlas_chart_object T h.valid) s hft
        [divisor_cover_construction.final_ideal_sheaf_data s (atlas_ideal_sheaf_data T h.valid)]
        (atlas_chart_object T h.valid).boundary.length)).toblowup_sequence).tower_conditions
      (s.proj s.length ≫ (atlas_chart_object T h.valid).stratum_inclusion) (s.ideal s.length)
      (atlas_chart_object T h.valid).mult (s.boundary s.length))
    (heq : pullback_state T h.valid hinv (blowup_boundary_convergence.constant_family_selector A T)
      = s.build_combined_tower ((scheme_tower.to_diagram (A 0 (extend_scheme_def (atlas_chart_object T h.valid) s hft
          [divisor_cover_construction.final_ideal_sheaf_data s (atlas_ideal_sheaf_data T h.valid)]
          (atlas_chart_object T h.valid).boundary.length)).toblowup_sequence).build_tower_object
        (s.proj s.length ≫ (atlas_chart_object T h.valid).stratum_inclusion) (s.ideal s.length)
        (atlas_chart_object T h.valid).mult (s.boundary s.length) main_conjunction_third_group_holds) hinv) :
    morphism_respects_complexes (atlas_transition_morphism T h.valid)
      (pullback_state T h.valid hinv (blowup_boundary_convergence.constant_family_selector A T)).to_sphereLike
      (A 0 (T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e])).toblowup_sequence := by
  have := h.valid.locally_finite_type_13
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  subst hs
  have := hft
  have h_good_hypotheses_7 : (atlas_chart_object T h.valid).good_hypotheses :=
    stratification_ideal_multiplicity.restricted_stratum_nonempty h_nonzero_points_sum P T h
  have h_finite_type_2 : AlgebraicGeometry.LocallyOfFiniteType (atlas_chart_object T h.valid).stratum_inclusion :=
    h_good_hypotheses_7.locally_finite_type_13
  have congr_stratum_incl : AlgebraicGeometry.Smooth (atlas_chart_object T h.valid).stratum_inclusion := h_good_hypotheses_7.smooth
  have char_zero_base : CharZero (atlas_chart_object T h.valid).base := h_good_hypotheses_7.charZero
  have h_char_zero_3 : CharZero
      ((T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_structure
        (atlas_chart_object T h.valid).scheme (atlas_chart_object T h.valid).stratum_inclusion
        (atlas_transition_morphism T h.valid)).base := h.valid.charZero
  have smooth_instance_2 : AlgebraicGeometry.Smooth
      ((T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_structure
        (atlas_chart_object T h.valid).scheme (atlas_chart_object T h.valid).stratum_inclusion
        (atlas_transition_morphism T h.valid)).stratum_inclusion := h_good_hypotheses_7.smooth
  have h_locally_finite_type_15 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_structure
        (atlas_chart_object T h.valid).scheme (atlas_chart_object T h.valid).stratum_inclusion
        (atlas_transition_morphism T h.valid)).stratum_inclusion := h_good_hypotheses_7.locally_finite_type_13
  have h_ideal_mult_bound := stratification_ideal_multiplicity.ideal_multiplicity_bound_stratification_ideal_multiplicity h_nonzero_points_sum P T h
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth
      ((trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
          (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary).proj
        (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
          (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary).length ≫
        (atlas_chart_object T h.valid).stratum_inclusion) :=
    stratification_ideal_multiplicity.smooth_3 h_nonzero_points_sum (atlas_chart_object T h.valid) h_good_hypotheses_7
      (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
        (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
      (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
        (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary).length le_rfl
  have := aeval_homogeneous_scaling_span_integrality_transcendence
  have ideal_sup_eq : ideal_sup_weighted_product T h.valid = T.ideal :=
    ideal_trivial_at_mult_one T.base T.stratum_inclusion T.ideal T.mult h_nonzero_conductor
  have chart_mult_one : (atlas_chart_object T h.valid).mult = 1 := by
    rw [pullback_mult_simp]
    show ideal_sheaf_smooth_resolution.factorial_times_lcm T.mult = 1
    rw [h_nonzero_conductor]
    exact factorial_times_lcm_one_eq_one
  have h_ideal_eq_7 : (atlas_chart_object T h.valid).ideal = T.ideal.comap (atlas_transition_morphism T h.valid) := by
    rw [pullback_ideal_eq_comap_atlas_tower_lift_construction, ideal_sup_eq]
  have hqc : AlgebraicGeometry.QuasiCompact (atlas_chart_object T h.valid).stratum_inclusion :=
    h_good_hypotheses_7.quasi_compact_hyp
  have hsurj : AlgebraicGeometry.Surjective (atlas_transition_morphism T h.valid) :=
    surjectivity_from_divisor_existence T h.valid (h_nonzero_points_sum.ih_for_resolution T h.valid h.invariant_preservation_second)
  have h_locally_finite_type_21 : AlgebraicGeometry.LocallyOfFiniteType
      ((trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary).proj
        (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary).length ≫ T.stratum_inclusion) := by
    have hx : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion :=
      h.valid.locally_finite_type_13
    rw [tower_last_proj_composes_to_original T]
    exact hx
  have smooth_hom : AlgebraicGeometry.Smooth
      ((trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary).proj
        (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary).length ≫ T.stratum_inclusion) := by
    have hx : AlgebraicGeometry.Smooth T.stratum_inclusion := h.valid.smooth
    rw [tower_last_proj_composes_to_original T]
    exact hx
  have h_list_drop : List.drop 0
      ((trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary).boundary
        (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary).length) = [] :=
    (congrArg (List.drop 0)
        (trivial_tower_boundary_eq_E T.stratum_inclusion T.ideal T.mult T.boundary
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary).length)).trans
      ((congrArg (List.drop 0) homogeneous_poly_eval_bound_galois_valuation_analytic_structure).trans rfl)
  have h_extend_scheme : (extend_scheme_def T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) h_locally_finite_type_21
      [AlgebraicGeometry.Scheme.Hom.ker e] 0).boundary
      = [AlgebraicGeometry.Scheme.Hom.ker e] := by
    rw [extend_scheme_boundary_eq, h_list_drop]
    exact List.append_nil [AlgebraicGeometry.Scheme.Hom.ker e]
  have h_extend_scheme_5 : extend_scheme_def T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) h_locally_finite_type_21
      [AlgebraicGeometry.Scheme.Hom.ker e] 0
      = T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e] :=
    state_congruence
      (extend_preserves_underlying_scheme T h_locally_finite_type_21 [AlgebraicGeometry.Scheme.Hom.ker e] 0)
      (extend_preserves_ideal T h.valid.charZero h_nonzero_conductor h_locally_finite_type_21 smooth_hom
        [AlgebraicGeometry.Scheme.Hom.ker e] 0)
      ((extend_preserves_mult T h_nonzero_conductor h_locally_finite_type_21
        [AlgebraicGeometry.Scheme.Hom.ker e] 0).trans h_nonzero_conductor.symm)
      h_extend_scheme
  have h_d_in_adjoin := recursive_construction_valid h_nonzero_points_sum T h.valid h.invariant_preservation_second h_locally_finite_type_21
    [AlgebraicGeometry.Scheme.Hom.ker e] 0
    (T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]) h_extend_scheme_5 hV
  have hpb := tower_ordering_congruence.tale_cover_preserves_ordering opaque_X_property_from_group_data P hmono (A 0) B (hspec 0)
    (T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]) hV h.dim_bound h.invariant_preservation_second h_d_in_adjoin
    (Nat.succ_pos 0) (atlas_chart_object T h.valid).scheme (atlas_chart_object T h.valid).stratum_inclusion
    (atlas_transition_morphism T h.valid) (atlas_transition_etale T h.valid) hqc
    (atlas_chart_structure_map T h.valid).symm (fun x _ => hsurj.1 x)
  have extend_scheme_def_2 : (extend_scheme_def (atlas_chart_object T h.valid)
      (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
        (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (atlas_transition_morphism T h.valid)]
      (atlas_chart_object T h.valid).boundary.length).boundary
      = [(AlgebraicGeometry.Scheme.Hom.ker e).comap (atlas_transition_morphism T h.valid)] :=
    extend_sets_boundary_to_extra (atlas_chart_object T h.valid) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (atlas_transition_morphism T h.valid)]
  have restrict_eq_2 : extend_scheme_def (atlas_chart_object T h.valid)
      (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
        (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (atlas_transition_morphism T h.valid)]
      (atlas_chart_object T h.valid).boundary.length
      = (T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_structure
          (atlas_chart_object T h.valid).scheme (atlas_chart_object T h.valid).stratum_inclusion
          (atlas_transition_morphism T h.valid) :=
    state_congruence
      (extend_preserves_underlying_scheme (atlas_chart_object T h.valid) hft
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (atlas_transition_morphism T h.valid)]
        (atlas_chart_object T h.valid).boundary.length)
      ((extend_preserves_ideal (atlas_chart_object T h.valid) char_zero_base chart_mult_one hft aeval_homogeneous_scaling_span_integrality_transcendence
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (atlas_transition_morphism T h.valid)]
        (atlas_chart_object T h.valid).boundary.length).trans h_ideal_eq_7)
      ((extend_preserves_mult (atlas_chart_object T h.valid) chart_mult_one hft
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (atlas_transition_morphism T h.valid)]
        (atlas_chart_object T h.valid).boundary.length).trans h_nonzero_conductor.symm)
      extend_scheme_def_2
  have h_mul_le_12 := recursive_construction_valid h_nonzero_points_sum (atlas_chart_object T h.valid) h_good_hypotheses_7
    h_ideal_mult_bound hft
    [(AlgebraicGeometry.Scheme.Hom.ker e).comap (atlas_transition_morphism T h.valid)]
    (atlas_chart_object T h.valid).boundary.length
    ((T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_structure
      (atlas_chart_object T h.valid).scheme (atlas_chart_object T h.valid).stratum_inclusion
      (atlas_transition_morphism T h.valid)) restrict_eq_2 hpb.1
  have extend_scheme_3 : (extend_scheme_def (atlas_chart_object T h.valid)
      (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
        (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary) hft
      [divisor_cover_construction.final_ideal_sheaf_data
        (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
          (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
        (atlas_ideal_sheaf_data T h.valid)]
      (atlas_chart_object T h.valid).boundary.length).boundary
      = [divisor_cover_construction.final_ideal_sheaf_data
        (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
          (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
        (atlas_ideal_sheaf_data T h.valid)] :=
    extend_sets_boundary_to_extra (atlas_chart_object T h.valid) hft
      [divisor_cover_construction.final_ideal_sheaf_data
        (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
          (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
        (atlas_ideal_sheaf_data T h.valid)]
  have distance_triangle_ineq : extend_scheme_def (atlas_chart_object T h.valid)
      (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
        (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary) hft
      [divisor_cover_construction.final_ideal_sheaf_data
        (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
          (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
        (atlas_ideal_sheaf_data T h.valid)]
      (atlas_chart_object T h.valid).boundary.length
      = ((T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_structure
          (atlas_chart_object T h.valid).scheme (atlas_chart_object T h.valid).stratum_inclusion
          (atlas_transition_morphism T h.valid)).set_boundary
        [divisor_cover_construction.final_ideal_sheaf_data
          (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
            (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
          (atlas_ideal_sheaf_data T h.valid)] :=
    state_congruence
      (extend_preserves_underlying_scheme (atlas_chart_object T h.valid) hft
        [divisor_cover_construction.final_ideal_sheaf_data
          (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
            (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
          (atlas_ideal_sheaf_data T h.valid)]
        (atlas_chart_object T h.valid).boundary.length)
      ((extend_preserves_ideal (atlas_chart_object T h.valid) char_zero_base chart_mult_one hft aeval_homogeneous_scaling_span_integrality_transcendence
        [divisor_cover_construction.final_ideal_sheaf_data
          (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
            (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
          (atlas_ideal_sheaf_data T h.valid)]
        (atlas_chart_object T h.valid).boundary.length).trans h_ideal_eq_7)
      ((extend_preserves_mult (atlas_chart_object T h.valid) chart_mult_one hft
        [divisor_cover_construction.final_ideal_sheaf_data
          (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
            (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
          (atlas_ideal_sheaf_data T h.valid)]
        (atlas_chart_object T h.valid).boundary.length).trans h_nonzero_conductor.symm)
      extend_scheme_3
  have hV₂ : ((((T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_structure
        (atlas_chart_object T h.valid).scheme (atlas_chart_object T h.valid).stratum_inclusion
        (atlas_transition_morphism T h.valid)).set_boundary
      [divisor_cover_construction.final_ideal_sheaf_data
        (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
          (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
        (atlas_ideal_sheaf_data T h.valid)])).good_hypotheses := by
    rw [← distance_triangle_ineq]
    exact hVc
  have hcmp : AlgebraicGeometry.LocallyOfFiniteType (atlas_transition_morphism T h.valid ≫ T.stratum_inclusion) := by
    rw [← atlas_chart_structure_map T h.valid]
    exact h_finite_type_2
  have h_valid_params : ideal_sheaf_local_covering_condition T.base T.stratum_inclusion T.ideal 1
      (AlgebraicGeometry.Scheme.Hom.ker e) := by
    have hx := hadm
    rw [h_nonzero_conductor] at hx
    exact hx
  have v_le_bound_expr := ideal_sheaf_local_covering_condition.relation_pullback_smooth T.stratum_inclusion h_valid_params
    (atlas_transition_morphism T h.valid) (open_cover_pullback.thickening_map_is_quasi_compact T h.valid)
  have hA1 : ∀ m : ℕ, m = 1 →
      @ideal_sheaf_local_covering_condition T.base _ (atlas_chart_object T h.valid).scheme
        (atlas_chart_object T h.valid).stratum_inclusion h_finite_type_2
        (T.ideal.comap (atlas_transition_morphism T h.valid)) m
        ((AlgebraicGeometry.Scheme.Hom.ker e).comap (atlas_transition_morphism T h.valid)) := by
    rintro m rfl
    exact @ideal_sheaf_data_congruence T.base _ (atlas_chart_object T h.valid).scheme
      (atlas_transition_morphism T h.valid ≫ T.stratum_inclusion) (atlas_chart_object T h.valid).stratum_inclusion hcmp h_finite_type_2
      (T.ideal.comap (atlas_transition_morphism T h.valid)) (T.ideal.comap (atlas_transition_morphism T h.valid))
      ((AlgebraicGeometry.Scheme.Hom.ker e).comap (atlas_transition_morphism T h.valid))
      ((AlgebraicGeometry.Scheme.Hom.ker e).comap (atlas_transition_morphism T h.valid)) 1
      (atlas_chart_structure_map T h.valid).symm rfl rfl v_le_bound_expr
  have hbase := stratification_ideal_multiplicity.regularity_from_valid_data h_nonzero_points_sum P T h
  have h_mult_eq : ∀ m : ℕ, (atlas_chart_object T h.valid).mult = m →
      ideal_sheaf_local_covering_condition (atlas_chart_object T h.valid).base
        ((trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
            (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary).proj
          (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
            (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary).length ≫
          (atlas_chart_object T h.valid).stratum_inclusion)
        ((trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
            (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary).ideal
          (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
            (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary).length) m
        (divisor_cover_construction.final_ideal_sheaf_data
          (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
            (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
          (atlas_ideal_sheaf_data T h.valid)) := by
    rintro m rfl
    exact boundary_chain_ideal_sheaf_data_step h_nonzero_points_sum (atlas_chart_object T h.valid) h_good_hypotheses_7 h_ideal_mult_bound
      (atlas_ideal_sheaf_data T h.valid) hbase
      (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
        (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
      (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
        (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary).length le_rfl
  have hA2 : ∀ m : ℕ, m = 1 →
      @ideal_sheaf_local_covering_condition T.base _ (atlas_chart_object T h.valid).scheme
        (atlas_chart_object T h.valid).stratum_inclusion h_finite_type_2
        (T.ideal.comap (atlas_transition_morphism T h.valid)) m
        (divisor_cover_construction.final_ideal_sheaf_data
          (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
            (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
          (atlas_ideal_sheaf_data T h.valid)) := by
    rintro m rfl
    exact @ideal_sheaf_data_congruence T.base _ (atlas_chart_object T h.valid).scheme
      ((trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
          (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary).proj
        (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
          (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary).length ≫
        (atlas_chart_object T h.valid).stratum_inclusion)
      (atlas_chart_object T h.valid).stratum_inclusion hft h_finite_type_2
      ((trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
          (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary).ideal
        (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
          (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary).length)
      (T.ideal.comap (atlas_transition_morphism T h.valid))
      (divisor_cover_construction.final_ideal_sheaf_data
        (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
          (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
        (atlas_ideal_sheaf_data T h.valid))
      (divisor_cover_construction.final_ideal_sheaf_data
        (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
          (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
        (atlas_ideal_sheaf_data T h.valid)) 1
      (tower_last_proj_composes_to_original (atlas_chart_object T h.valid))
      ((trivial_tower_ideal_eq_I (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
        (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary
        (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
          (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary).length).trans
        h_ideal_eq_7)
      rfl (h_mult_eq 1 chart_mult_one)
  have h_boundary_pullback : P ((T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_structure
      (atlas_chart_object T h.valid).scheme (atlas_chart_object T h.valid).stratum_inclusion
      (atlas_transition_morphism T h.valid)).dim :=
    hmono _ _ (h_nonzero_points_sum.restricted_scheme_dim_le_total T h.valid) h.dim_bound
  have image_subset_2 : ∀ x : ↥(((T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_structure
      (atlas_chart_object T h.valid).scheme (atlas_chart_object T h.valid).stratum_inclusion
      (atlas_transition_morphism T h.valid)).scheme),
      ideal_sheaf_order (((T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_structure
        (atlas_chart_object T h.valid).scheme (atlas_chart_object T h.valid).stratum_inclusion
        (atlas_transition_morphism T h.valid)).ideal) x ≤
      (((((T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_structure
        (atlas_chart_object T h.valid).scheme (atlas_chart_object T h.valid).stratum_inclusion
        (atlas_transition_morphism T h.valid)).mult) : ℕ) : ℕ∞) := by
    intro x
    show ideal_sheaf_order (T.ideal.comap (atlas_transition_morphism T h.valid)) x ≤ ((T.mult : ℕ) : ℕ∞)
    rw [smooth_comap_ideal_sheaf_stalk_eq T.base T.stratum_inclusion (atlas_transition_morphism T h.valid) T.ideal x]
    exact h.invariant_preservation_second _
  have h_pullback_struct_2 : (((T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_structure
      (atlas_chart_object T h.valid).scheme (atlas_chart_object T h.valid).stratum_inclusion
      (atlas_transition_morphism T h.valid)).mult) = 1 := h_nonzero_conductor
  have pullback_structure_2 : (((T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_structure
      (atlas_chart_object T h.valid).scheme (atlas_chart_object T h.valid).stratum_inclusion
      (atlas_transition_morphism T h.valid)).boundary)
      = [(AlgebraicGeometry.Scheme.Hom.ker e).comap (atlas_transition_morphism T h.valid)] := rfl
  have h_multiplicity_one := tower_extension_multiplicity_one opaque_X_property_from_group_data P hmono (A 0) B (hspec 0)
    ((T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_structure
      (atlas_chart_object T h.valid).scheme (atlas_chart_object T h.valid).stratum_inclusion (atlas_transition_morphism T h.valid))
    hpb.1 h_boundary_pullback image_subset_2 h_pullback_struct_2
    ((AlgebraicGeometry.Scheme.Hom.ker e).comap (atlas_transition_morphism T h.valid))
    (divisor_cover_construction.final_ideal_sheaf_data
      (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
        (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
      (atlas_ideal_sheaf_data T h.valid))
    pullback_structure_2 h_mul_le_12 hV₂ (hA1 T.mult h_nonzero_conductor) (hA2 T.mult h_nonzero_conductor)
  have q_exists : (pullback_state T h.valid hinv (blowup_boundary_convergence.constant_family_selector A T)).to_sphereLike.filtration_isomorphic
      (A 0 (extend_scheme_def (atlas_chart_object T h.valid)
        (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
          (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary) hft
        [divisor_cover_construction.final_ideal_sheaf_data
          (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
            (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
          (atlas_ideal_sheaf_data T h.valid)]
        (atlas_chart_object T h.valid).boundary.length)).toblowup_sequence := by
    rw [heq]
    refine blowup_sequence.filtration_isomorphic.trans
      (iterate_preserves_termination_bound (atlas_chart_object T h.valid).stratum_inclusion
        (atlas_chart_object T h.valid).ideal (atlas_chart_object T h.valid).mult
        (atlas_chart_object T h.valid).boundary
        ((scheme_tower.to_diagram (A 0 (extend_scheme_def (atlas_chart_object T h.valid)
            (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
              (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary) hft
            [divisor_cover_construction.final_ideal_sheaf_data
              (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
                (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
              (atlas_ideal_sheaf_data T h.valid)]
            (atlas_chart_object T h.valid).boundary.length)).toblowup_sequence).build_tower_object
          ((trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
              (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary).proj
            (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
              (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary).length ≫
            (atlas_chart_object T h.valid).stratum_inclusion)
          ((trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
              (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary).ideal
            (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
              (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary).length)
          (atlas_chart_object T h.valid).mult
          ((trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
              (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary).boundary
            (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
              (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary).length) main_conjunction_third_group_holds)
        hinv) ?_
    exact scheme_tower.chain_membership_witness _
  have heq_extend : HEq ((A 0 (extend_scheme_def (atlas_chart_object T h.valid)
        (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
          (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary) hft
        [divisor_cover_construction.final_ideal_sheaf_data
          (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
            (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
          (atlas_ideal_sheaf_data T h.valid)]
        (atlas_chart_object T h.valid).boundary.length)).toblowup_sequence)
      ((A 0 (((T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).pullback_structure
          (atlas_chart_object T h.valid).scheme (atlas_chart_object T h.valid).stratum_inclusion
          (atlas_transition_morphism T h.valid)).set_boundary
        [divisor_cover_construction.final_ideal_sheaf_data
          (trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
            (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary)
          (atlas_ideal_sheaf_data T h.valid)])).toblowup_sequence) := by
    rw [distance_triangle_ineq]
  have hcast := eq_of_heq heq_extend
  rw [hcast] at q_exists
  exact hpb.2.tower_morphism_iso_source (h_multiplicity_one.trans q_exists.symm)

theorem tower_lift_closed_immersion
    (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T : torsion_data.{u}) (h : blowup_boundary_convergence.valid_induction_hypothesis P T)
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : T.boundary = []) (h_nonzero_conductor : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hadm : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion],
      ideal_sheaf_local_covering_condition T.base T.stratum_inclusion T.ideal T.mult
        (AlgebraicGeometry.Scheme.Hom.ker e))
    (hV : (T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).good_hypotheses) :
    morphism_respects_complexes (atlas_transition_morphism T h.valid)
      (pullback_state T h.valid hinv (blowup_boundary_convergence.constant_family_selector A T)).to_sphereLike
      (A 0 (T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e])).toblowup_sequence := by
  have h_exists_bound : (atlas_chart_object T h.valid).boundary = [] :=
    (pullback_boundary_eq_map_comap_atlas_tower_lift_construction T h.valid).trans
      ((congrArg
          (List.map (fun D : T.scheme.IdealSheafData => D.comap (atlas_transition_morphism T h.valid)))
          homogeneous_poly_eval_bound_galois_valuation_analytic_structure).trans List.map_nil)
  have boundary_length_zero : (atlas_chart_object T h.valid).boundary.length = 0 := congrArg List.length h_exists_bound
  have hs : stratification_ideal_multiplicity.boundary_chain_full_length T h.valid hinv A
      = trivial_tower_data (atlas_chart_object T h.valid).stratum_inclusion (atlas_chart_object T h.valid).ideal
          (atlas_chart_object T h.valid).mult (atlas_chart_object T h.valid).boundary := by
    show divisor_cover_construction.recursive_boundary_sequence hinv T (blowup_boundary_convergence.constant_family_selector A T)
        (atlas_chart_object T h.valid) ((atlas_chart_object T h.valid).boundary.length) = _
    rw [boundary_length_zero]
    exact iterate_zero_eq hinv T (blowup_boundary_convergence.constant_family_selector A T) _
  obtain ⟨hft, hVc, _, main_conjunction_third_group_holds, heq, _⟩ :=
    stratification_ideal_multiplicity.main_existence_finite_type_tower h_nonzero_points_sum hinv P hmono A B hspec T h
  exact tower_lift_with_sequence h_nonzero_points_sum opaque_X_property_from_group_data hinv P hmono A B hspec T h homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_nonzero_conductor
    e hadm hV (stratification_ideal_multiplicity.boundary_chain_full_length T h.valid hinv A) hs hft hVc main_conjunction_third_group_holds heq

theorem tower_lift_locally_principal_kernel
    (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T : torsion_data.{u}) (h : blowup_boundary_convergence.valid_induction_hypothesis P T)
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : T.boundary = []) (h_nonzero_conductor : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (eventually_near_zero_2 : ∀ x : ↥T.scheme, x ∈ (AlgebraicGeometry.Scheme.Hom.ker e).support →
      ∃ (U : T.scheme.Opens) (n : ℕ) (c : tale_chart_data T.stratum_inclusion U n) (j : Fin n),
        x ∈ U ∧ ideal_sheaf_data_restrict (AlgebraicGeometry.Scheme.Hom.ker e) U =
          c.pullback_ideal ({j} : Finset (Fin n)))
    (hle : AlgebraicGeometry.Scheme.Hom.ker e ≤ T.ideal)
    (hV : (T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).good_hypotheses) :
    morphism_respects_complexes (atlas_transition_morphism T h.valid)
      (pullback_state T h.valid hinv (blowup_boundary_convergence.constant_family_selector A T)).to_sphereLike
      (A 0 (T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e])).toblowup_sequence := by
  have := h.valid.locally_finite_type_13
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  refine tower_lift_closed_immersion h_nonzero_points_sum opaque_X_property_from_group_data hinv P hmono A B hspec T h homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    h_nonzero_conductor e ?_ hV
  intro h_intro_117
  have : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion := h_intro_117
  rw [h_nonzero_conductor]
  exact locally_principal_ideal_relation T.stratum_inclusion T.ideal
    (AlgebraicGeometry.Scheme.Hom.ker e) eventually_near_zero_2 hle

theorem tower_lift_pullback_ideal
    (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T : torsion_data.{u}) (h : blowup_boundary_convergence.valid_induction_hypothesis P T)
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : T.boundary = []) (h_nonzero_conductor : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (gauss_valuation_on_polynomials : ideal_sheaf_smooth_over_field T.stratum_inclusion (AlgebraicGeometry.Scheme.Hom.ker e))
    (J : Y.IdealSheafData) (left_kernel_of_one_minus_eps : T.ideal = pushforward_ideal e J)
    (hV : (T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e]).good_hypotheses) :
    morphism_respects_complexes (atlas_transition_morphism T h.valid)
      (pullback_state T h.valid hinv (blowup_boundary_convergence.constant_family_selector A T)).to_sphereLike
      (A 0 (T.set_boundary [AlgebraicGeometry.Scheme.Hom.ker e])).toblowup_sequence := by
  have := h.valid.locally_finite_type_13
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  refine tower_lift_locally_principal_kernel h_nonzero_points_sum opaque_X_property_from_group_data hinv P hmono A B hspec T h homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_nonzero_conductor
    e ?_ ?_ hV
  · intro x hx
    exact support_local_description T.stratum_inclusion
      (AlgebraicGeometry.Scheme.Hom.ker e) gauss_valuation_on_polynomials x hx
  · rw [left_kernel_of_one_minus_eps, pushforward_ideal_unfold]
    intro U
    exact AlgebraicGeometry.Scheme.Hom.le_ker_comp ..

end atlas_tower_lift_construction

end ideal_sheaf_smooth_resolution
