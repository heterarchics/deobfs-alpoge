import Mathlib
import Background.blowup_factorization
import Background.etale_coordinate_radical
import Background.smooth_subscheme_covering
import Background.stalk_ideal_germs
import Background.etale_regular_localization
import Background.affine_space_evaluation
import Background.affine_open_ideal_vars
import Background.kahler_differential_basis
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_support_2
import Background.going_down_krull_dim
import Background.ideal_sheaf_pullback
import Background.noetherian_affine_morphisms
import Background.normalized_blowup_sequence

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem top_ideal_sheaf_is_top_on_affine {X : Scheme.{u}} (U : X.affineOpens) :
    (⊤ : X.IdealSheafData).ideal U = ⊤ := by simp

private theorem comap_ideal_sheaf_mul {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.affineOpens)
    (V : X.affineOpens) (e : (V : X.Opens) ≤ g ⁻¹ᵁ (U : Y.Opens)) (I J : Y.IdealSheafData) :
    ((I * J).comap g).ideal V = (I.comap g).ideal V * (J.comap g).ideal V := by
  rw [Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict (I * J) g U V e,
    Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict I g U V e,
    Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict J g U V e,
    Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Ideal.map_mul]

private theorem open_immersion_top_le_map {Y : Scheme.{u}} (V : Y.Opens) :
    (⊤ : V.toScheme.Opens) ≤ (Opens.map V.ι.base).obj V := by
  intro x _
  exact x.2

private theorem appLE_top_iso_inv {Y : Scheme.{u}} (V : Y.Opens) :
    V.ι.appLE V ⊤ (open_immersion_top_le_map V) = V.topIso.inv := by
  simp
  rfl

private theorem open_immersion_appLE_bijective_ideal_sheaf_smooth_resolution_4 {Y : Scheme.{u}} (V : Y.Opens) :
    Function.Injective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (open_immersion_top_le_map V))) ∧
      Function.Surjective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (open_immersion_top_le_map V))) := by
  rw [appLE_top_iso_inv]
  exact V.topIso.commRingCatIsoToRingEquiv.symm.bijective

private theorem ideal_sheaf_top_on_affine_open {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (htop : ideal_sheaf_data_restrict D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have key := Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (open_immersion_top_le_map V)
  rw [← ideal_sheaf_data_restrict_eq_comap, htop] at key
  have h0 : ((⊤ : V.toScheme.IdealSheafData).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩) = ⊤ := by
    simp
  rw [h0] at key
  have graded_eigenvector_fixed : Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (open_immersion_top_le_map V)))
      (D.ideal ⟨V, hV⟩) = ⊤ := key.symm
  have hbij := open_immersion_appLE_bijective_ideal_sheaf_smooth_resolution_4 V
  have hcomap : Ideal.comap (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (open_immersion_top_le_map V)))
      (Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (open_immersion_top_le_map V)))
        (D.ideal ⟨V, hV⟩)) = D.ideal ⟨V, hV⟩ := by
    apply Ideal.comap_map_of_bijective
    exact hbij
  rw [graded_eigenvector_fixed, Ideal.comap_top] at hcomap
  exact hcomap.symm

private theorem algebra_map_variable_equals_mv_polynomial_image {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} {m : ℕ} (c : tale_chart_data p V m) (j : Fin m) :
    @algebra_map_X_variable k _ m Γ(X, V) _ c.algebra j = c.mv_polynomial_var_image j := by
  rw [algebra_map_X_variable_unfold, c.chart_algebra_map_eq, c.eval_ring_hom_X_maps_to_coord]

private theorem restriction_map_top_compat {X : Scheme.{u}} {V V' : X.Opens} (h : V' ≤ V) :
    Scheme.Hom.appTop (X.homOfLE h) ≫ V'.topIso.hom =
      V.topIso.hom ≫ X.presheaf.map (homOfLE h).op := by
  simp
  exact (X.presheaf.map_comp _ _).symm.trans
    ((AlgebraicGeometry.Scheme.presheaf_map_eq_of_opens_eq _ _ _).trans (X.presheaf.map_comp _ _))

private theorem presheaf_map_preserves_prime_ideal_membership {X : Scheme.{u}} {V V' : X.Opens}
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (hle : V' ≤ V) (x : ↥X)
    (hxV : x ∈ V) (h_x_in_set : x ∈ V') (s : Γ(X, V))
    (hs : s ∈ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal) :
    (X.presheaf.map (homOfLE hle).op).hom s ∈ (hV'.primeIdealOf ⟨x, h_x_in_set⟩).asIdeal := by
  have hres : X.presheaf.map (homOfLE hle).op ≫ X.presheaf.germ V' x h_x_in_set
      = X.presheaf.germ V x hxV := X.presheaf.germ_res (homOfLE hle) x h_x_in_set
  have germ_eq_f := congrArg
    (fun φ : Γ(X, V) ⟶ X.presheaf.stalk x => CommRingCat.Hom.hom φ s) hres
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at germ_eq_f
  have h1 : X.presheaf.germ V x hxV s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (germ_in_maximal_ideal_iff_prime_ideal hV x hxV s).mpr hs
  refine (germ_in_maximal_ideal_iff_prime_ideal hV' x h_x_in_set _).mp ?_
  show (X.presheaf.germ V' x h_x_in_set).hom ((X.presheaf.map (homOfLE hle).op).hom s) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)
  rw [germ_eq_f]
  exact h1

private theorem ideal_sheaf_data_comap_prod_span {Y W : Scheme.{u}} {k : Type u}
    [Field k] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} (g : Y ⟶ W) (U : W.affineOpens) {V : Y.Opens}
    (hV : IsAffineOpen V) (e : V ≤ g ⁻¹ᵁ (U : W.Opens)) {n : ℕ} (c : tale_chart_data indexed_family_pullback_along_sigma V n) :
    ∀ (F : List W.IdealSheafData) (γ : ℕ → Option (Fin n)),
      (∀ i, ∀ h : i < F.length, γ i = none → ideal_sheaf_data_restrict ((F[i]'h).comap g) V = ⊤) →
      (∀ i, ∀ h : i < F.length, ∀ j, γ i = some j →
        ideal_sheaf_data_restrict ((F[i]'h).comap g) V = c.pullback_ideal {j}) →
      (∀ i i', i < F.length → i' < F.length → ∀ j, γ i = some j → γ i' = some j → i = i') →
      ∃ J : Finset (Fin n),
        (∀ j ∈ J, ∃ i, ∃ _ : i < F.length, γ i = some j) ∧
        (F.prod.comap g).ideal ⟨V, hV⟩ = Ideal.span {∏ j ∈ J, c.mv_polynomial_var_image j} := by
  intro F
  induction F with
  | nil =>
      intro γ _ _ _
      refine ⟨∅, by simp, ?_⟩
      have h1 : (([] : List W.IdealSheafData).prod).comap g = (⊤ : Y.IdealSheafData) := by
        rw [empty_list_prod_eq_top]
        simp
      rw [h1, Finset.prod_empty, Ideal.span_singleton_one]
      exact top_ideal_sheaf_is_top_on_affine _
  | cons D F ih =>
      intro γ hnone hsome hinj
      have hlen : ∀ i, i < F.length → i + 1 < (D :: F).length := by
        intro i hi
        simp only [List.length_cons]
        omega
      have hD0 : (0 : ℕ) < (D :: F).length := by
        simp only [List.length_cons]
        omega
      obtain ⟨J', h_j_prime, hJ'⟩ := ih (fun i => γ (i + 1))
        (fun i h hg => hnone (i + 1) (hlen i h) hg)
        (fun i h j hg => hsome (i + 1) (hlen i h) j hg)
        (fun i i' hi hi' j h1 h2 => by
          have h3 := hinj (i + 1) (i' + 1) (hlen i hi) (hlen i' hi') j h1 h2
          omega)
      have H_product_rule : ((D :: F).prod.comap g).ideal ⟨V, hV⟩
          = (D.comap g).ideal ⟨V, hV⟩ * ((F.prod).comap g).ideal ⟨V, hV⟩ := by
        rw [cons_list_prod]
        exact comap_ideal_sheaf_mul g U ⟨V, hV⟩ e D F.prod
      cases h_diag_bound : γ 0 with
      | none =>
          have hD : (D.comap g).ideal ⟨V, hV⟩ = ⊤ :=
            ideal_sheaf_top_on_affine_open _ hV (hnone 0 hD0 h_diag_bound)
          refine ⟨J', ?_, ?_⟩
          · intro j hj
            obtain ⟨i, hi, h_lt_self⟩ := h_j_prime j hj
            exact ⟨i + 1, hlen i hi, h_lt_self⟩
          · rw [H_product_rule, hD, hJ', Ideal.top_mul]
      | some ring_int_embedding =>
          have hD : (D.comap g).ideal ⟨V, hV⟩ = Ideal.span {c.mv_polynomial_var_image ring_int_embedding} := by
            have h2 := tale_chart_data.ideal_sheaf_data_span c hV (D.comap g) {ring_int_embedding}
              (hsome 0 hD0 ring_int_embedding h_diag_bound)
            rw [Finset.coe_singleton, Set.image_singleton] at h2
            exact h2
          have hj0 : ring_int_embedding ∉ J' := by
            intro intro_hyp_4
            obtain ⟨i, hi, h_lt_self⟩ := h_j_prime ring_int_embedding intro_hyp_4
            have h3 := hinj 0 (i + 1) hD0 (hlen i hi) ring_int_embedding h_diag_bound h_lt_self
            omega
          refine ⟨insert ring_int_embedding J', ?_, ?_⟩
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact ⟨0, hD0, h_diag_bound⟩
            · obtain ⟨i, hi, h_lt_self⟩ := h_j_prime j hj'
              exact ⟨i + 1, hlen i hi, h_lt_self⟩
          · rw [H_product_rule, hD, hJ', Ideal.span_singleton_mul_span_singleton,
              Finset.prod_insert hj0]

theorem smooth_inductive_condition_holds : smooth_inductive_condition.{u} := by
  intro k _ W p _ E Z hE morphism_evaluation_at_points T ht_exists hcomp y
  have h_smooth_23 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    smooth_subscheme_of Z E morphism_evaluation_at_points
  have h_smooth_29 : AlgebraicGeometry.Smooth (T.ι ≫ (Z.subschemeι ≫ p)) := inferInstance
  obtain ⟨V, hV, hyV, n, c, γ, hγ, h_all_indices, hmem⟩ :=
    tale_data_smooth_with_ideal_membership p E hE Z morphism_evaluation_at_points T ht_exists hcomp y
  obtain ⟨U, hyU, hU⟩ : ∃ U : W.Opens, (T.ι ≫ Z.subschemeι).base y ∈ U ∧ IsAffineOpen U := by
    obtain ⟨U, h_min_image_4, hxU, -⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens W)
        (show (T.ι ≫ Z.subschemeι).base y ∈ (⊤ : W.Opens) from trivial)
    exact ⟨U, hxU, h_min_image_4⟩
  have h_mem_inf_preimage : y ∈ (V ⊓ (T.ι ≫ Z.subschemeι) ⁻¹ᵁ U : (T.toScheme).Opens) := ⟨hyV, hyU⟩
  obtain ⟨fs, h_deriv_ne, hyf⟩ := hV.exists_basicOpen_le ⟨y, h_mem_inf_preimage⟩ hyV
  obtain ⟨V', hV', h_v'_property, v_le_u, h_main_13⟩ :
      ∃ V' : (T.toScheme).Opens, IsAffineOpen V' ∧ V' ≤ V ∧
        V' ≤ (T.ι ≫ Z.subschemeι) ⁻¹ᵁ U ∧ y ∈ V' :=
    ⟨T.toScheme.basicOpen fs, hV.basicOpen fs, le_trans h_deriv_ne inf_le_left,
      le_trans h_deriv_ne inf_le_right, hyf⟩
  have hγ' : ∀ i, ∀ h : i < E.length,
      (γ i = none → ideal_sheaf_data_restrict ((E[i]'h).comap (T.ι ≫ Z.subschemeι)) V' = ⊤) ∧
      (∀ j, γ i = some j →
        ideal_sheaf_data_restrict ((E[i]'h).comap (T.ι ≫ Z.subschemeι)) V'
          = (c.restrict_embedding_to_smaller_subalgebra h_v'_property).pullback_ideal {j}) := by
    intro i h
    refine ⟨fun hg => section_top_restriction_top _ h_v'_property ((hγ i h).1 hg), fun j hg => ?_⟩
    exact section_restriction_compat h_v'_property c _ {j} ((hγ i h).2 j hg)
  obtain ⟨J₀, h_j0_exists, hJ₀⟩ :=
    ideal_sheaf_data_comap_prod_span (T.ι ≫ Z.subschemeι) ⟨U, hU⟩ hV' v_le_u
      (c.restrict_embedding_to_smaller_subalgebra h_v'_property) E γ (fun i h => (hγ' i h).1) (fun i h => (hγ' i h).2) h_all_indices
  have h_forall_j_in_j : ∀ j ∈ J₀,
      (c.restrict_embedding_to_smaller_subalgebra h_v'_property).mv_polynomial_var_image j ∈ (hV'.primeIdealOf ⟨y, h_main_13⟩).asIdeal := by
    intro j hj
    obtain ⟨i, hi, h_lt_self⟩ := h_j0_exists j hj
    rw [ideal_sheaf_smooth_resolution.tale_chart_data.restriction_compatible_with_sheaf_map c h_v'_property j]
    exact presheaf_map_preserves_prime_ideal_membership hV hV' h_v'_property y hyV h_main_13 (c.mv_polynomial_var_image j) (hmem i hi j h_lt_self)
  have nontrivial_sheaf : Nontrivial ↥(T.toScheme.presheaf.obj (op V')) := by
    rcases subsingleton_or_nontrivial ↥(T.toScheme.presheaf.obj (op V')) with hs | hs
    · exfalso
      refine (hV'.primeIdealOf ⟨y, h_main_13⟩).isPrime.ne_top ?_
      rw [Ideal.eq_top_iff_one]
      have eval_sum_result_2 : (1 : ↥(T.toScheme.presheaf.obj (op V'))) = 0 := @Subsingleton.elim _ hs 1 0
      rw [eval_sum_result_2]
      exact Submodule.zero_mem _
    · exact hs
  have c_injective : Function.Injective (c.restrict_embedding_to_smaller_subalgebra h_v'_property).mv_polynomial_var_image := by
    have h := @etale_coordinate_map_injective k _ n ↥(T.toScheme.presheaf.obj (op V')) _
      (c.restrict_embedding_to_smaller_subalgebra h_v'_property).algebra ((c.restrict_embedding_to_smaller_subalgebra h_v'_property).chart_algebra_etale_via_instance hV') nontrivial_sheaf
    intro a b hab
    refine h ?_
    simp only [algebra_map_variable_equals_mv_polynomial_image]
    exact hab
  have delta_bound_hypothesis := @etale_product_radical k _ n
    ↥(T.toScheme.presheaf.obj (op V')) _ (c.restrict_embedding_to_smaller_subalgebra h_v'_property).algebra
    ((c.restrict_embedding_to_smaller_subalgebra h_v'_property).chart_algebra_etale_via_instance hV') J₀
  simp only [algebra_map_variable_equals_mv_polynomial_image] at delta_bound_hypothesis
  obtain ⟨N, f, n_f_witness, h_bound_87⟩ :=
    generating_set_from_prime_ideal_membership hV' (c.restrict_embedding_to_smaller_subalgebra h_v'_property) y h_main_13
      J₀ h_forall_j_in_j
  choose ι hι using n_f_witness
  have inj_on_pt : ∀ a ∈ J₀.attach, ∀ b ∈ J₀.attach,
      (fun j : { x // x ∈ J₀ } => ι j.1 j.2) a = (fun j : { x // x ∈ J₀ } => ι j.1 j.2) b →
        a = b := by
    intro a _ b _ hab
    have h1 : (c.restrict_embedding_to_smaller_subalgebra h_v'_property).mv_polynomial_var_image a.1 = (c.restrict_embedding_to_smaller_subalgebra h_v'_property).mv_polynomial_var_image b.1 := by
      rw [← hι a.1 a.2, ← hι b.1 b.2]
      exact congrArg f hab
    exact Subtype.ext (c_injective h1)
  have h_fderiv_product : (∏ i ∈ J₀.attach.image (fun j : { x // x ∈ J₀ } => ι j.1 j.2), f i)
      = ∏ j ∈ J₀, (c.restrict_embedding_to_smaller_subalgebra h_v'_property).mv_polynomial_var_image j := by
    rw [Finset.prod_image inj_on_pt, ← Finset.prod_attach J₀ (fun j => (c.restrict_embedding_to_smaller_subalgebra h_v'_property).mv_polynomial_var_image j)]
    exact Finset.prod_congr rfl fun j _ => hι j.1 j.2
  refine ⟨smooth_map_stalk_regular (T.ι ≫ (Z.subschemeι ≫ p)) y,
    ⟨V', hV'⟩, h_main_13, N, f, J₀.attach.image (fun j : { x // x ∈ J₀ } => ι j.1 j.2), h_bound_87, ?_⟩
  rw [Scheme.IdealSheafData.radical_ideal, hJ₀, delta_bound_hypothesis.radical, h_fderiv_product]

end ideal_sheaf_smooth_resolution

end
