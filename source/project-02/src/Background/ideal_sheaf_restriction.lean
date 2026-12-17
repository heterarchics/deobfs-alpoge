import Mathlib
import Background.blowup_factorization
import Background.smooth_subscheme_covering
import Background.affine_space_evaluation
import Background.affine_open_ideal_vars
import Background.kahler_differential_basis
import Background.smooth_etale_schemes
import Background.formally_smooth_chart
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_support_2
import Background.det_ideal_kahler
import Background.affine_scheme_ideal_maps
import Background.scheme_structure_morphism
import Background.ideal_sheaf_localization_3
import Background.stalk_ideal_germ
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_power_iteration
import Background.kaehler_differential_scheme
import Background.normalized_blowup_sequence

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

section Compare

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
  {p : X ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]

private theorem presheaf_map_trivial_ideal_sheaf_smooth_resolution_3 (X : Scheme.{u}) {A B : (X.Opens)ᵒᵖ} (g₁ g₂ : A ⟶ B) :
    X.presheaf.map g₁ = X.presheaf.map g₂ :=
  congrArg X.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

private theorem top_iso_compat_hom_of_le {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U)
    (w : Γ(U.toScheme, ⊤)) :
    V.topIso.hom.hom ((X.homOfLE h).appTop.hom w)
      = (X.presheaf.map (homOfLE h).op).hom (U.topIso.hom.hom w) := by
  have key : (X.homOfLE h).appTop ≫ V.topIso.hom
      = U.topIso.hom ≫ X.presheaf.map (homOfLE h).op := by
    simp
    exact Eq.trans (X.presheaf.map_comp _ _).symm
      (Eq.trans (presheaf_map_trivial_ideal_sheaf_smooth_resolution_3 X _ _) (X.presheaf.map_comp _ _))
  have h2 := congrArg (fun f : Γ(U.toScheme, ⊤) ⟶ Γ(X, V) => CommRingCat.Hom.hom f w) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  exact h2

private theorem ideal_sheaf_data_restriction_closed (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (D : X.IdealSheafData)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    {y : Γ(X, U)} (hy : y ∈ D.ideal ⟨U, hU⟩) :
    (X.presheaf.map (homOfLE h).op).hom y ∈ D.ideal ⟨V, hV⟩ := by
  have hcomap : D.ideal ⟨U, hU⟩
      ≤ (D.ideal ⟨V, hV⟩).comap (X.presheaf.map (homOfLE h).op).hom :=
    D.ideal_le_comap_ideal h
  exact hcomap hy

private theorem ideal_le_on_affine_open (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (D E : X.IdealSheafData)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (hDE : D.ideal ⟨U, hU⟩ ≤ E.ideal ⟨U, hU⟩) : D.ideal ⟨V, hV⟩ ≤ E.ideal ⟨V, hV⟩ := by
  let _ : Algebra k Γ(X, U) := structure_morphism_algebra k p U
  have : IsNoetherianRing Γ(X, U) :=
    noetherian_affine_section k p ⟨U, hU⟩ (algebra_map_eq_structure_morphism k p U)
  obtain ⟨s, hs⟩ : (D.ideal ⟨U, hU⟩).FG := IsNoetherian.noetherian _
  have hs' : Ideal.span (↑s : Set Γ(X, U)) = D.ideal ⟨U, hU⟩ := hs
  have h_deformation : D.ideal ⟨V, hV⟩
      = Ideal.span ((X.presheaf.map (homOfLE h).op).hom '' (↑s : Set Γ(X, U))) :=
    ideal_sheaf_data_restriction_span D hU hV h (↑s : Set Γ(X, U)) hs'.symm
  rw [h_deformation, Ideal.span_le]
  rintro _ ⟨y, hy, rfl⟩
  have h_approx_growth : y ∈ D.ideal ⟨U, hU⟩ := by
    rw [← hs']
    exact Ideal.subset_span hy
  exact ideal_sheaf_data_restriction_closed k p E hU hV h (hDE h_approx_growth)

private theorem chart_ideal_determined_by_coordinate {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c c' : tale_chart_data p V n) (j : Fin n) (hypothesis_name : c'.mv_polynomial_var_image j = c.mv_polynomial_var_image j)
    (D : X.IdealSheafData) (hD : ideal_sheaf_data_restrict D V = c.pullback_ideal {j}) :
    ideal_sheaf_data_restrict D V = c'.pullback_ideal {j} := by
  have h1 : D.ideal ⟨V, hV⟩
      = Ideal.span (c.mv_polynomial_var_image '' ((({j} : Finset (Fin n))) : Set (Fin n))) :=
    c.ideal_sheaf_data_span hV D {j} hD
  refine ideal_sheaf_data_from_span hV c' D {j} ?_
  rw [h1, Finset.coe_singleton, Set.image_singleton, Set.image_singleton, hypothesis_name]

theorem admissible_pair_local_chart_existence (A : X.IdealSheafData) {μ : ℕ}
    (hμ : 1 ≤ μ) (N : List X.IdealSheafData) (H₁ H₂ : X.IdealSheafData)
    (h_covering_cond_5 : tale_covering_condition p (H₁ :: N)) (h_covering_7 : tale_covering_condition p (H₂ :: N))
    (hadm₁ : ideal_sheaf_local_covering_condition k p A μ H₁)
    (hadm₂ : ideal_sheaf_local_covering_condition k p A μ H₂)
    (x : X) (hx : x ∈ ideal_sheaf_vanishing_set A μ) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (hxV : x ∈ V) (n : ℕ) (c₁ : tale_chart_data p V n)
      (c₂ : tale_chart_data p V n) (γ : ℕ → Option (Fin n)) (j₀ : Fin n),
      ideal_sheaf_data_restrict H₁ V = c₁.pullback_ideal {j₀} ∧
      ideal_sheaf_data_restrict H₂ V = c₂.pullback_ideal {j₀} ∧
      local_condition_on_chart k p A μ c₁ j₀ ∧
      local_condition_on_chart k p A μ c₂ j₀ ∧
      (X.presheaf.germ V x hxV).hom (c₁.mv_polynomial_var_image j₀) ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ∧
      (X.presheaf.germ V x hxV).hom (c₂.mv_polynomial_var_image j₀) ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ∧
      (∀ j : Fin n, j ≠ j₀ → c₂.mv_polynomial_var_image j = c₁.mv_polynomial_var_image j) ∧
      (∀ i : ℕ, ∀ hi : i < N.length,
        (γ i = none → ideal_sheaf_data_restrict (N[i]'hi) V = ⊤) ∧
          ∀ j : Fin n, γ i = some j → ideal_sheaf_data_restrict (N[i]'hi) V = c₁.pullback_ideal {j}) ∧
      (∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
        γ i = some j → γ i' = some j → i = i') ∧
      (∀ i : ℕ, γ i ≠ some j₀) := by
  classical
  have h_x_in_support : x ∈ H₁.support := hadm₁.support_subset_of_relation hμ hx
  have h_x_in_support_2 : x ∈ H₂.support := hadm₂.support_subset_of_relation hμ hx
  obtain ⟨U₁, hU₁, h_gaussian_emb, h_covering_witness⟩ := (ideal_sheaf_local_covering_iff k p A μ H₁).mp hadm₁ x
  obtain ⟨n₁, d₁, i₁, h_n1_d1_i1, h_last_component_7⟩ :
      ∃ (n : ℕ) (c : tale_chart_data p U₁ n) (j : Fin n),
        ideal_sheaf_data_restrict H₁ U₁ = c.pullback_ideal {j} ∧ local_condition_on_chart k p A μ c j := by
    rcases h_covering_witness with ⟨hdisj, -⟩ | hc
    · exact absurd h_gaussian_emb (Set.disjoint_left.mp hdisj hx)
    · exact hc
  obtain ⟨U₂, hU₂, h_gaussian_emb_2, h_covering_12⟩ := (ideal_sheaf_local_covering_iff k p A μ H₂).mp hadm₂ x
  obtain ⟨n₂, d₂, i₂, n2_d2_i2_exists, h_second_component_23⟩ :
      ∃ (n : ℕ) (c : tale_chart_data p U₂ n) (j : Fin n),
        ideal_sheaf_data_restrict H₂ U₂ = c.pullback_ideal {j} ∧ local_condition_on_chart k p A μ c j := by
    rcases h_covering_12 with ⟨hdisj, -⟩ | hc
    · exact absurd h_gaussian_emb_2 (Set.disjoint_left.mp hdisj hx)
    · exact hc
  have hM₁ : H₁.ideal ⟨U₁, hU₁⟩ ≤ (iterate_ideal_sheaf_op k p A μ).ideal ⟨U₁, hU₁⟩ := by
    have h1 : H₁.ideal ⟨U₁, hU₁⟩
        = Ideal.span (d₁.mv_polynomial_var_image '' ((({i₁} : Finset (Fin n₁))) : Set (Fin n₁))) :=
      d₁.ideal_sheaf_data_span hU₁ H₁ {i₁} h_n1_d1_i1
    rw [h1, Finset.coe_singleton, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact (cover_element_bounded_iff_section_in_scaled_ideal k p A μ hU₁ d₁ i₁).mp h_last_component_7
  have hM₂ : H₂.ideal ⟨U₂, hU₂⟩ ≤ (iterate_ideal_sheaf_op k p A μ).ideal ⟨U₂, hU₂⟩ := by
    have h1 : H₂.ideal ⟨U₂, hU₂⟩
        = Ideal.span (d₂.mv_polynomial_var_image '' ((({i₂} : Finset (Fin n₂))) : Set (Fin n₂))) :=
      d₂.ideal_sheaf_data_span hU₂ H₂ {i₂} n2_d2_i2_exists
    rw [h1, Finset.coe_singleton, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact (cover_element_bounded_iff_section_in_scaled_ideal k p A μ hU₂ d₂ i₂).mp h_second_component_23
  have covering_iff_mp := (tale_covering_condition_iff p (H₁ :: N)).mp h_covering_cond_5
  have h_covering_cond := (tale_covering_condition_iff p (H₂ :: N)).mp h_covering_7
  have h_lpi_comap : locally_principal_ideal H₂ :=
    ((ideal_sheaf_smooth_over_field_iff p H₂).mp (h_covering_cond.1 H₂ (by simp))).1
  obtain ⟨⟨W₂, hW₂⟩, f₂, h_f2, -, h_f2_bound⟩ := h_lpi_comap x
  obtain ⟨W, hxW, m₀, c₀, a, hainj, h_embedding_2, h_gauss_emb_2⟩ := (covering_iff_mp.2 x).elim_2
  obtain ⟨V₀, h_obtain_var, v0_exists, finset_coverage⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxW
  have v_bound : IsAffineOpen V₀ := h_obtain_var
  have h_forall_index : ∀ i : ℕ, ∀ hi : i < (H₁ :: N).length,
      (a i = none → ideal_sheaf_data_restrict ((H₁ :: N)[i]'hi) V₀ = ⊤) ∧
        ∀ j : Fin m₀, a i = some j →
          ideal_sheaf_data_restrict ((H₁ :: N)[i]'hi) V₀ = (c₀.restrict_embedding_to_smaller_subalgebra finset_coverage).pullback_ideal {j} := by
    intro i hi
    refine ⟨fun hn => section_top_restriction_top _ finset_coverage (h_embedding_2 i hi hn), ?_⟩
    intro j hj
    exact section_restriction_compat finset_coverage c₀ _ {j} (h_gauss_emb_2 i hi j hj)
  have algebra_map_injective_2 : ∀ i i' : ℕ, i < (H₁ :: N).length → i' < (H₁ :: N).length →
      ∀ j : Fin m₀, a i = some j → a i' = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    exact hainj i hi i' hi' j h1 h2
  obtain ⟨U', hU', h_x_in_u, n', c', a', h_local_bound_6, coeff_zero_injective, h_last_component_44⟩ :=
    tale_data_local_refinement (H₁ :: N) x V₀ v_bound v0_exists (c₀.restrict_embedding_to_smaller_subalgebra finset_coverage) a h_forall_index algebra_map_injective_2
  have h_finite_family : 0 < (H₁ :: N).length := by simp
  obtain ⟨j₀, sieve_bound⟩ : ∃ t : Fin n', a' 0 = some t := by
    cases h0 : a' 0 with
    | none =>
      exfalso
      have htop := (h_local_bound_6 0 h_finite_family).1 h0
      simp only [List.getElem_cons_zero] at htop
      exact support_avoid_open_with_trivial_ideal H₁ U' htop x h_x_in_u h_x_in_support
    | some t => exact ⟨t, rfl⟩
  have h_restrict_eq_pullback_2 : ideal_sheaf_data_restrict H₁ U' = c'.pullback_ideal {j₀} := by
    have h1 := (h_local_bound_6 0 h_finite_family).2 j₀ sieve_bound
    simpa only [List.getElem_cons_zero] using h1
  obtain ⟨γ, h_gamma_3, h_gamma_exists_6⟩ :
      ∃ γ : ℕ → Option (Fin n'),
        (∀ i : ℕ, i < N.length → γ i = a' (i + 1)) ∧
        (∀ i : ℕ, ¬ i < N.length → γ i = none) :=
    ⟨fun i => if i < N.length then a' (i + 1) else none, fun i hi => if_pos hi,
      fun i hi => if_neg hi⟩
  have h_injective_17 : index_assignment_injective γ N.length := by
    intro i i' hi hi' j hj hj'
    rw [h_gamma_3 i hi] at hj
    rw [h_gamma_3 i' hi'] at hj'
    have h1 : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have h2 : i' + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have h3 := coeff_zero_injective (i + 1) (i' + 1) h1 h2 j hj hj'
    omega
  have gamma_ne_some_j0 : ∀ i : ℕ, γ i ≠ some j₀ := by
    intro i hcon
    by_cases hi : i < N.length
    · rw [h_gamma_3 i hi] at hcon
      have h1 : i + 1 < (H₁ :: N).length := by
        simp only [List.length_cons]
        omega
      have h3 := coeff_zero_injective (i + 1) 0 h1 h_finite_family j₀ hcon sieve_bound
      omega
    · rw [h_gamma_exists_6 i hi] at hcon
      exact Option.some_ne_none j₀ hcon.symm
  have coord_compat : coordinate_assignment_compatible c' γ N := by
    intro i hi
    have h_lt_length_2 : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have exists_index_x : (H₁ :: N)[i + 1]'h_lt_length_2 = N[i]'hi := by simp
    refine ⟨?_, ?_⟩
    · intro hnone
      have ha' : a' (i + 1) = none := by
        rw [← h_gamma_3 i hi]
        exact hnone
      have htop := (h_local_bound_6 (i + 1) h_lt_length_2).1 ha'
      rw [exists_index_x] at htop
      exact htop
    · intro j hj
      have ha' : a' (i + 1) = some j := by
        rw [← h_gamma_3 i hi]
        exact hj
      have h2 := (h_local_bound_6 (i + 1) h_lt_length_2).2 j ha'
      rw [exists_index_x] at h2
      exact h2
  have h_alpha_coord_eq : ∀ i : ℕ, ∀ hi : i < N.length, ∀ j : Fin n',
      γ i = some j → x ∈ (N[i]'hi).support := by
    intro i hi j hj
    have h_lt_length_2 : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have ha' : a' (i + 1) = some j := by
      rw [← h_gamma_3 i hi]
      exact hj
    have h2 := (coord_compat i hi).2 j hj
    have h_ideal_vanishes : (N[i]'hi).ideal ⟨U', hU'⟩ = Ideal.span {c'.mv_polynomial_var_image j} := by
      have h3 := c'.ideal_sheaf_data_span hU' (N[i]'hi) {j} h2
      rwa [Finset.coe_singleton, Set.image_singleton] at h3
    refine mem_support_of_ideal_le_prime (N[i]'hi) hU' h_x_in_u ?_
    rw [h_ideal_vanishes, Ideal.span_le, Set.singleton_subset_iff]
    exact h_last_component_44 (i + 1) h_lt_length_2 j ha'
  obtain ⟨V, h_decomp_component, hxV, h_extra_bound_11⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ U' ⊓ U₁ ⊓ U₂ ⊓ W₂ from ⟨⟨⟨h_x_in_u, h_gaussian_emb⟩, h_gaussian_emb_2⟩, h_f2⟩)
  have hV : IsAffineOpen V := h_decomp_component
  have hVU' : V ≤ U' := le_trans h_extra_bound_11 (le_trans inf_le_left (le_trans inf_le_left inf_le_left))
  have h_v_le_u1 : V ≤ U₁ := le_trans h_extra_bound_11 (le_trans inf_le_left (le_trans inf_le_left inf_le_right))
  have h_subset_trans : V ≤ U₂ := le_trans h_extra_bound_11 (le_trans inf_le_left inf_le_right)
  have h_v_le_w2 : V ≤ W₂ := le_trans h_extra_bound_11 inf_le_right
  have restrict_eq_x : ideal_sheaf_data_restrict H₁ V = (c'.restrict_embedding_to_smaller_subalgebra hVU').pullback_ideal {j₀} :=
    section_restriction_compat hVU' c' H₁ {j₀} h_restrict_eq_pullback_2
  have almost_every : coordinate_assignment_compatible (c'.restrict_embedding_to_smaller_subalgebra hVU') γ N := by
    intro i hi
    refine ⟨?_, ?_⟩
    · intro hnone
      exact section_top_restriction_top (N[i]'hi) hVU' ((coord_compat i hi).1 hnone)
    · intro j hj
      exact section_restriction_compat hVU' c' (N[i]'hi) {j} ((coord_compat i hi).2 j hj)
  obtain ⟨g, hg⟩ : ∃ g : Γ(X, V), H₂.ideal ⟨V, hV⟩ = Ideal.span {g} := by
    refine ⟨(X.presheaf.map (homOfLE h_v_le_w2).op).hom f₂, ?_⟩
    have h2 := ideal_sheaf_data_restriction_span H₂ hW₂ hV h_v_le_w2 ({f₂} : Set Γ(X, W₂)) h_f2_bound
    rwa [Set.image_singleton] at h2
  obtain ⟨integrated_counting_function, counting_fn_prop, h_integ_count⟩ :=
    ideal_sheaf_data_algebra_instance hV (c'.restrict_embedding_to_smaller_subalgebra hVU') hxV N γ
      H₂ g almost_every h_injective_17 (h_covering_cond.2 x) hg h_x_in_support_2 h_alpha_coord_eq
  have h_goal_4 :
      partial_derivative_via_chart hV (c'.restrict_embedding_to_smaller_subalgebra hVU') integrated_counting_function g ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := h_integ_count
  obtain ⟨c'', h_chart_data, chart_witness, hpd⟩ : ∃ c'' : tale_chart_data p V n',
      c''.mv_polynomial_var_image j₀ = (c'.restrict_embedding_to_smaller_subalgebra hVU').mv_polynomial_var_image j₀ ∧
      (∀ j : Fin n', (∃ i : ℕ, i < N.length ∧ γ i = some j) →
        c''.mv_polynomial_var_image j = (c'.restrict_embedding_to_smaller_subalgebra hVU').mv_polynomial_var_image j) ∧
      partial_derivative_via_chart hV c'' j₀ g ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by
    by_cases h0 : partial_derivative_via_chart hV (c'.restrict_embedding_to_smaller_subalgebra hVU') j₀ g ∈
        (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
    · have kernel_nonzero : j₀ ≠ integrated_counting_function := by
        intro hh
        rw [hh] at h0
        exact h_goal_4 h0
      obtain ⟨c'', -, h_deriv_bound_11, hderiv, -⟩ :=
        dual_basis_row_operation hV (c'.restrict_embedding_to_smaller_subalgebra hVU') j₀ integrated_counting_function kernel_nonzero (1 : k)
      refine ⟨c'', h_deriv_bound_11 j₀ kernel_nonzero, ?_, ?_⟩
      · rintro j ⟨i, hi, h_lt_self⟩
        refine h_deriv_bound_11 j ?_
        intro h_j_def
        exact counting_fn_prop i hi (by rw [h_lt_self, h_j_def])
      · rw [hderiv g, map_one, one_mul]
        intro hmem
        apply h_goal_4
        have heq : partial_derivative_via_chart hV (c'.restrict_embedding_to_smaller_subalgebra hVU') integrated_counting_function g
            = partial_derivative_via_chart hV (c'.restrict_embedding_to_smaller_subalgebra hVU') j₀ g
              - (partial_derivative_via_chart hV (c'.restrict_embedding_to_smaller_subalgebra hVU') j₀ g
                 - partial_derivative_via_chart hV (c'.restrict_embedding_to_smaller_subalgebra hVU') integrated_counting_function g) := by ring
        rw [heq]
        exact Submodule.sub_mem _ h0 hmem
    · exact ⟨c'.restrict_embedding_to_smaller_subalgebra hVU', rfl, fun j _ => rfl, h0⟩
  have ideal_sheaf_eq : ideal_sheaf_data_restrict H₁ V = c''.pullback_ideal {j₀} :=
    chart_ideal_determined_by_coordinate hV (c'.restrict_embedding_to_smaller_subalgebra hVU') c'' j₀ h_chart_data H₁ restrict_eq_x
  have h_coord_compat : coordinate_assignment_compatible c'' γ N := by
    intro i hi
    refine ⟨(almost_every i hi).1, ?_⟩
    intro j hj
    exact chart_ideal_determined_by_coordinate hV (c'.restrict_embedding_to_smaller_subalgebra hVU') c'' j
      (chart_witness j ⟨i, hi, hj⟩) (N[i]'hi) ((almost_every i hi).2 j hj)
  obtain ⟨V', hV', h_v'_property, h_x_in_set, c₂, h_fourth_component_11, witness_property⟩ :=
    algebra_instance_with_element hV c'' hxV j₀ g hpd
  have ideal_sheaf_restrict_2 : ideal_sheaf_data_restrict H₁ V' = (c''.restrict_embedding_to_smaller_subalgebra h_v'_property).pullback_ideal {j₀} :=
    section_restriction_compat h_v'_property c'' H₁ {j₀} ideal_sheaf_eq
  have h_ideal_span_2 : H₁.ideal ⟨V', hV'⟩ = Ideal.span {(c''.restrict_embedding_to_smaller_subalgebra h_v'_property).mv_polynomial_var_image j₀} := by
    have h1 := (c''.restrict_embedding_to_smaller_subalgebra h_v'_property).ideal_sheaf_data_span hV' H₁ {j₀} ideal_sheaf_restrict_2
    rwa [Finset.coe_singleton, Set.image_singleton] at h1
  have h_ideal_eq_span_2 : H₂.ideal ⟨V', hV'⟩ = Ideal.span {c₂.mv_polynomial_var_image j₀} := by
    have h2 := ideal_sheaf_data_restriction_span H₂ hV hV' h_v'_property ({g} : Set Γ(X, V)) hg
    rw [Set.image_singleton] at h2
    rw [h2, h_fourth_component_11]
  have h_ideal_eq_6 : ideal_sheaf_data_restrict H₂ V' = c₂.pullback_ideal {j₀} := by
    refine ideal_sheaf_data_from_span hV' c₂ H₂ {j₀} ?_
    rw [h_ideal_eq_span_2, Finset.coe_singleton, Set.image_singleton]
  have h_local_cond : local_condition_on_chart k p A μ (c''.restrict_embedding_to_smaller_subalgebra h_v'_property) j₀ := by
    rw [cover_element_bounded_iff_section_in_scaled_ideal k p A μ hV' (c''.restrict_embedding_to_smaller_subalgebra h_v'_property) j₀]
    have h1 : H₁.ideal ⟨V', hV'⟩ ≤ (iterate_ideal_sheaf_op k p A μ).ideal ⟨V', hV'⟩ :=
      ideal_le_on_affine_open k p H₁ (iterate_ideal_sheaf_op k p A μ) hU₁ hV'
        (le_trans h_v'_property h_v_le_u1) hM₁
    refine h1 ?_
    rw [h_ideal_span_2]
    exact Ideal.mem_span_singleton_self _
  have h_local_condition : local_condition_on_chart k p A μ c₂ j₀ := by
    rw [cover_element_bounded_iff_section_in_scaled_ideal k p A μ hV' c₂ j₀]
    have h1 : H₂.ideal ⟨V', hV'⟩ ≤ (iterate_ideal_sheaf_op k p A μ).ideal ⟨V', hV'⟩ :=
      ideal_le_on_affine_open k p H₂ (iterate_ideal_sheaf_op k p A μ) hU₂ hV'
        (le_trans h_v'_property h_subset_trans) hM₂
    refine h1 ?_
    rw [h_ideal_eq_span_2]
    exact Ideal.mem_span_singleton_self _
  have h_germ_hom : (X.presheaf.germ V' x h_x_in_set).hom ((c''.restrict_embedding_to_smaller_subalgebra h_v'_property).mv_polynomial_var_image j₀)
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
    have hmem : (c''.restrict_embedding_to_smaller_subalgebra h_v'_property).mv_polynomial_var_image j₀ ∈ H₁.ideal ⟨V', hV'⟩ := by
      rw [h_ideal_span_2]
      exact Ideal.mem_span_singleton_self _
    have h2 := germ_of_section_in_stalk_ideal H₁ x ⟨V', hV'⟩ h_x_in_set hmem
    exact (mem_support_iff_stalk_le_maximal_ideal H₁ x).mp h_x_in_support h2
  have germ_hom_tensor : (X.presheaf.germ V' x h_x_in_set).hom (c₂.mv_polynomial_var_image j₀)
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
    have hmem : c₂.mv_polynomial_var_image j₀ ∈ H₂.ideal ⟨V', hV'⟩ := by
      rw [h_ideal_eq_span_2]
      exact Ideal.mem_span_singleton_self _
    have h2 := germ_of_section_in_stalk_ideal H₂ x ⟨V', hV'⟩ h_x_in_set hmem
    exact (mem_support_iff_stalk_le_maximal_ideal H₂ x).mp h_x_in_support_2 h2
  have h_analytic_at_2 : ∀ j : Fin n', j ≠ j₀ → c₂.mv_polynomial_var_image j = (c''.restrict_embedding_to_smaller_subalgebra h_v'_property).mv_polynomial_var_image j := by
    intro j hj
    rw [witness_property j hj, tale_chart_data.restriction_compatible_with_sheaf_map c'' h_v'_property j]
  have forall_index_2 : ∀ i : ℕ, ∀ hi : i < N.length,
      (γ i = none → ideal_sheaf_data_restrict (N[i]'hi) V' = ⊤) ∧
        ∀ j : Fin n', γ i = some j →
          ideal_sheaf_data_restrict (N[i]'hi) V' = (c''.restrict_embedding_to_smaller_subalgebra h_v'_property).pullback_ideal {j} := by
    intro i hi
    refine ⟨fun hn => section_top_restriction_top (N[i]'hi) h_v'_property ((h_coord_compat i hi).1 hn), ?_⟩
    intro j hj
    exact section_restriction_compat h_v'_property c'' (N[i]'hi) {j} ((h_coord_compat i hi).2 j hj)
  exact ⟨V', hV', h_x_in_set, n', c''.restrict_embedding_to_smaller_subalgebra h_v'_property, c₂, γ, j₀, ideal_sheaf_restrict_2, h_ideal_eq_6, h_local_cond, h_local_condition,
    h_germ_hom, germ_hom_tensor, h_analytic_at_2, forall_index_2, h_injective_17, gamma_ne_some_j0⟩

end Compare

end ideal_sheaf_smooth_resolution
