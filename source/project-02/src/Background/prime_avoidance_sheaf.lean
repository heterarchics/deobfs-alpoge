import Mathlib
import Background.blowup_scheme_morphism
import Background.blowup_factorization
import Background.variable_ideal_rees_algebra
import Background.smooth_subscheme_covering
import Background.affine_space_evaluation
import Background.affine_open_ideal_vars
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_localization_3
import Background.stalk_ideal_germ
import Background.irreducible_topology_properties
import Background.closed_immersion_pullback
import Background.ideal_sheaf_cover_invariants
import Background.ideal_sheaf_sup_decomposition
import Background.pullback_torsion_data
import Background.monomial_ideal_ordering
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem basicOpen_iff_not_mem_prime {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    {x : ↥X} (hx : x ∈ V) (f : Γ(X, V)) :
    x ∈ X.basicOpen f ↔ f ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 : hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) = x := hV.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : (hV.primeIdealOf ⟨x, hx⟩) ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen f ↔ x ∈ X.basicOpen f := by
    show hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen f ↔ _
    rw [h1]
  rw [← h2, hV.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen f _

private theorem support_iff_ideal_le_prime_ideal_sheaf_smooth_resolution_3 {X : Scheme.{u}} (I : X.IdealSheafData) {V : X.Opens}
    (hV : IsAffineOpen V) {x : ↥X} (hx : x ∈ V) :
    x ∈ I.support ↔ I.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hx, Scheme.mem_zeroLocus_iff]
  constructor
  · intro h f hf
    by_contra hfP
    exact h f hf ((basicOpen_iff_not_mem_prime hV hx f).mpr hfP)
  · intro h f hf hb
    exact (basicOpen_iff_not_mem_prime hV hx f).mp hb (h (SetLike.mem_coe.mp hf))

private theorem nonzero_divisor_ideal_power {R : Type u} [CommRing R] (I : Ideal R) (g : R)
    (hnzd : ∀ x : R, g * x ∈ I → x ∈ I) :
    ∀ (n : ℕ) (u : R), u * g ^ n ∈ I → u ∈ I := by
  intro n
  induction n with
  | zero =>
      intro u h
      simpa using h
  | succ n ih =>
      intro u h
      refine ih u (hnzd _ ?_)
      have e : g * (u * g ^ n) = u * g ^ (n + 1) := by ring
      rw [e]
      exact h

private theorem prime_avoidance_nonzero_divisor {R : Type u} [CommRing R] (I : Ideal R) (g : R)
    (hnzd : ∀ x : R, g * x ∈ I → x ∈ I)
    (P : Ideal R) (hP : P.IsPrime) (hIP : I ≤ P) :
    ∃ Q : Ideal R, Q.IsPrime ∧ I ≤ Q ∧ Q ≤ P ∧ g ∉ Q := by
  classical
  have h1P : (1 : R) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one P).mpr h)
  let M : Submonoid R :=
    { carrier := {x : R | ∃ (u : R) (n : ℕ), u ∉ P ∧ x = u * g ^ n}
      mul_mem' := by
        rintro x y ⟨u, n, hu, rfl⟩ ⟨v, l, frame_derivative_formula, rfl⟩
        refine ⟨u * v, n + l, ?_, by ring⟩
        intro h
        rcases hP.mem_or_mem h with h' | h'
        · exact hu h'
        · exact frame_derivative_formula h'
      one_mem' := ⟨1, 0, h1P, by ring⟩ }
  have hdisj : Disjoint (I : Set R) (M : Set R) := by
    rw [Set.disjoint_left]
    rintro x hxI ⟨u, n, hu, rfl⟩
    exact hu (hIP (nonzero_divisor_ideal_power I g hnzd n u hxI))
  obtain ⟨Q, hQ, hIQ, le_maximal⟩ := Ideal.exists_le_prime_disjoint I M hdisj
  refine ⟨Q, hQ, hIQ, ?_, ?_⟩
  · intro x hx
    by_contra hxP
    exact Set.disjoint_left.mp le_maximal hx ⟨x, 0, hxP, by ring⟩
  · intro hg
    exact Set.disjoint_left.mp le_maximal hg ⟨1, 1, h1P, by ring⟩

private theorem etale_map_ideal_membership {P A : Type u} [CommRing P] [CommRing A]
    {f : P →+* A} (hf : f.Etale) (I : Ideal P) (w : P)
    (hw : ∀ a b : P ⧸ I,
      (Ideal.Quotient.mk I) w * a = (Ideal.Quotient.mk I) w * b → a = b)
    (x : A) (hx : f w * x ∈ Ideal.map f I) : x ∈ Ideal.map f I := by
  have hg : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale :=
    quotient_map_preserves_etale hf I
  let _ : Algebra (P ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have : Algebra.Etale (P ⧸ I) (A ⧸ Ideal.map f I) := hg
  have : Module.Flat (P ⧸ I) (A ⧸ Ideal.map f I) := inferInstance
  have hy : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map)
        ((Ideal.Quotient.mk I) w) * (Ideal.Quotient.mk (Ideal.map f I)) x = 0 := by
    rw [Ideal.quotientMap_mk, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have aeval_homogeneous_scaling_span_integrality_transcendence : ((Ideal.Quotient.mk I) w) • ((Ideal.Quotient.mk (Ideal.map f I)) x)
      = (0 : A ⧸ Ideal.map f I) := by
    show (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map)
        ((Ideal.Quotient.mk I) w) * (Ideal.Quotient.mk (Ideal.map f I)) x = 0
    exact hy
  have smul_regular_quotient : IsSMulRegular (P ⧸ I) ((Ideal.Quotient.mk I) w) := fun a b h => hw a b h
  have hreg : IsSMulRegular (A ⧸ Ideal.map f I) ((Ideal.Quotient.mk I) w) := smul_regular_quotient.of_flat
  have house_zero_eq_zero_house_function_and_theta_polynomials : (Ideal.Quotient.mk (Ideal.map f I)) x = 0 := by
    refine hreg ?_
    show ((Ideal.Quotient.mk I) w) • ((Ideal.Quotient.mk (Ideal.map f I)) x)
      = ((Ideal.Quotient.mk I) w) • (0 : A ⧸ Ideal.map f I)
    rw [smul_zero]
    exact aeval_homogeneous_scaling_span_integrality_transcendence
  exact Ideal.Quotient.eq_zero_iff_mem.mp house_zero_eq_zero_house_function_and_theta_polynomials

private theorem mvpoly_nonzero_divisor_mod_ideal (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) {s : Fin m} (hs : s ∉ S) (r : MvPolynomial (ULift.{u} (Fin m)) k)
    (h : MvPolynomial.X (ULift.up.{u} s) * r ∈ ideal_spanned_by_vars_in_S k m S) :
    r ∈ ideal_spanned_by_vars_in_S k m S := by
  classical
  obtain ⟨ψ, h_fixes, h_embed_prop⟩ :
      ∃ ψ : MvPolynomial (ULift.{u} (Fin m)) k →+* MvPolynomial (ULift.{u} (Fin m)) k,
        (∀ a : k, ψ (MvPolynomial.C a) = MvPolynomial.C a) ∧
        (∀ j : Fin m, ψ (MvPolynomial.X (ULift.up.{u} j))
          = if j ∈ S then 0 else MvPolynomial.X (ULift.up.{u} j)) := by
    refine ⟨MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : ULift.{u} (Fin m) =>
        if i.down ∈ S then (0 : MvPolynomial (ULift.{u} (Fin m)) k)
        else MvPolynomial.X i), ?_, ?_⟩
    · intro a
      simp
    · intro j
      simp
  have existence_of_differentiable_determinant_function : ideal_spanned_by_vars_in_S k m S ≤ RingHom.ker ψ := by
    rw [ideal_spanned_by_vars_in_S_unfold, Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hz : ψ (MvPolynomial.X (ULift.up.{u} j)) = 0 := by
      rw [h_embed_prop j]
      exact if_pos (Finset.mem_coe.mp hj)
    exact SetLike.mem_coe.mpr (RingHom.mem_ker.mpr hz)
  have key : (Ideal.Quotient.mk (ideal_spanned_by_vars_in_S k m S)).comp ψ
      = Ideal.Quotient.mk (ideal_spanned_by_vars_in_S k m S) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, h_fixes]
    · intro i
      obtain ⟨j⟩ := i
      rw [RingHom.comp_apply, h_embed_prop j]
      by_cases hi : j ∈ S
      · rw [if_pos hi, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (var_in_ideal_of_mem_S k m S hi)).symm
      · rw [if_neg hi]
  have h0 : ψ (MvPolynomial.X (ULift.up.{u} s) * r) = 0 :=
    RingHom.mem_ker.mp (existence_of_differentiable_determinant_function h)
  rw [map_mul, h_embed_prop s, if_neg hs] at h0
  have nonzero_on_ball : (MvPolynomial.X (ULift.up.{u} s) : MvPolynomial (ULift.{u} (Fin m)) k) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  have h_psi_inclusion_eq : ψ r = 0 := by
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 nonzero_on_ball
    · exact h1
  have hfin := DFunLike.congr_fun key r
  rw [RingHom.comp_apply, h_psi_inclusion_eq, map_zero] at hfin
  exact Ideal.Quotient.eq_zero_iff_mem.mp hfin.symm

private theorem support_intersection_contradiction {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} (hV : IsAffineOpen V) {m : ℕ}
    (c : tale_chart_data p V m) (Z D : X.IdealSheafData) (S : Finset (Fin m)) (s : Fin m)
    (hs : s ∉ S) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z V = c.pullback_ideal S)
    (hD : ideal_sheaf_data_restrict D V = c.pullback_ideal {s})
    (ξ : ↥X) (h_intro_var_31 : ξ ∈ V) (xi_not_in_support : ξ ∈ Z.support) (h_in_d_support : ξ ∈ D.support)
    (exists_orthogonal_nilpotent_element : ∀ η : ↥X, η ∈ Z.support → ξ ∈ closure ({η} : Set ↥X) → η ∈ D.support) : False := by
  classical
  have h_gamma_bound : Ideal.map c.away_localization_ring_hom (ideal_spanned_by_vars_in_S k m S) = Z.ideal ⟨V, hV⟩ :=
    c.ideal_map_matches_sheaf_data hV Z S morphism_evaluation_at_points
  have hID : Ideal.map c.away_localization_ring_hom (ideal_spanned_by_vars_in_S k m {s}) = D.ideal ⟨V, hV⟩ :=
    c.ideal_map_matches_sheaf_data hV D {s} hD
  have h_c_in_span : D.ideal ⟨V, hV⟩ = Ideal.span {c.mv_polynomial_var_image s} := by
    rw [← hID, ideal_spanned_by_vars_in_S_unfold, Finset.coe_singleton, Set.image_singleton, Ideal.map_span,
      Set.image_singleton, c.eval_ring_hom_X_maps_to_coord]
  have hnzd : ∀ x : Γ(X, V), c.mv_polynomial_var_image s * x ∈ Z.ideal ⟨V, hV⟩ → x ∈ Z.ideal ⟨V, hV⟩ := by
    intro x hx
    rw [← h_gamma_bound] at hx ⊢
    refine etale_map_ideal_membership (c.chart_algebra_etale hV) (ideal_spanned_by_vars_in_S k m S)
      (MvPolynomial.X (ULift.up.{u} s)) ?_ x ?_
    · intro A B hAB
      obtain ⟨A', rfl⟩ := Ideal.Quotient.mk_surjective A
      obtain ⟨B', rfl⟩ := Ideal.Quotient.mk_surjective B
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at hAB
      exact Ideal.Quotient.eq.mpr (mvpoly_nonzero_divisor_mod_ideal k m S hs (A' - B') hAB)
    · rw [c.eval_ring_hom_X_maps_to_coord]
      exact hx
  have hIP : Z.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf ⟨ξ, h_intro_var_31⟩).asIdeal :=
    (support_iff_ideal_le_prime_ideal_sheaf_smooth_resolution_3 Z hV h_intro_var_31).mp xi_not_in_support
  obtain ⟨Q, hQp, hIQ, hQP, h_last_hyp⟩ :=
    prime_avoidance_nonzero_divisor (Z.ideal ⟨V, hV⟩) (c.mv_polynomial_var_image s) hnzd
      (hV.primeIdealOf ⟨ξ, h_intro_var_31⟩).asIdeal (hV.primeIdealOf ⟨ξ, h_intro_var_31⟩).isPrime hIP
  obtain ⟨q, h_mem_2⟩ : ∃ q : PrimeSpectrum Γ(X, V), q.asIdeal = Q := ⟨⟨Q, hQp⟩, rfl⟩
  have hrange : hV.fromSpec.base q ∈ V := by
    have h0 : hV.fromSpec.base q ∈ Set.range ⇑hV.fromSpec.base := ⟨q, rfl⟩
    rw [hV.range_fromSpec] at h0
    exact h0
  have h_comap_eq_6 : hV.primeIdealOf ⟨hV.fromSpec.base q, hrange⟩ = q := by
    apply hV.fromSpec.isOpenEmbedding.injective
    rw [hV.fromSpec_primeIdealOf]
  have h_eta_support : hV.fromSpec.base q ∈ Z.support := by
    rw [support_iff_ideal_le_prime_ideal_sheaf_smooth_resolution_3 Z hV hrange, h_comap_eq_6, h_mem_2]
    exact hIQ
  have hspec : ξ ∈ closure ({hV.fromSpec.base q} : Set ↥X) := by
    have hle : q.asIdeal ≤ (hV.primeIdealOf ⟨ξ, h_intro_var_31⟩).asIdeal := by
      rw [h_mem_2]
      exact hQP
    have h1 : q ⤳ hV.primeIdealOf ⟨ξ, h_intro_var_31⟩ := (PrimeSpectrum.le_iff_specializes _ _).mp hle
    have h2 := h1.map hV.fromSpec.base.hom.continuous
    rw [hV.fromSpec_primeIdealOf] at h2
    exact specializes_iff_mem_closure.mp h2
  have generic_point_support := exists_orthogonal_nilpotent_element _ h_eta_support hspec
  rw [support_iff_ideal_le_prime_ideal_sheaf_smooth_resolution_3 D hV hrange, h_comap_eq_6, h_c_in_span, h_mem_2] at generic_point_support
  exact h_last_hyp (generic_point_support (Ideal.mem_span_singleton_self _))

private theorem boundary_cover_subsupport_contradiction (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme)
    (hC : C ∈ maximal_irreducible_components T.boundary J) (i : Fin T.boundary.length) (hi : i ∉ J)
    (hsub : C ⊆ ((T.boundary.get i).support : Set ↥T.scheme)) : False := by
  classical
  obtain ⟨hirr, h_c_subset_support, hmax⟩ := hC
  have kernel_nonzero_result : IsIrreducible C := hirr
  have hclosed : IsClosed C :=
    maximal_irreducible_subset_support_is_closed (sup_ideal_from_list T.boundary J) kernel_nonzero_result h_c_subset_support hmax
  have hgen : closure ({kernel_nonzero_result.genericPoint} : Set ↥T.scheme) = C := by
    have h : closure ({kernel_nonzero_result.genericPoint} : Set ↥T.scheme) = closure C :=
      kernel_nonzero_result.genericPoint_closure_eq
    rw [h, hclosed.closure_eq]
  have h_generic_in_c : kernel_nonzero_result.genericPoint ∈ C := IsGenericPoint.mem hgen
  have h_generic_point_in_support_2 : kernel_nonzero_result.genericPoint ∈ (sup_ideal_from_list T.boundary J).support := h_c_subset_support h_generic_in_c
  have h_generic_point_in_support : kernel_nonzero_result.genericPoint ∈ (T.boundary.get i).support := hsub h_generic_in_c
  obtain ⟨U, w_frobenius_twist_mem, m, c, a, hinj, hnone, hsome⟩ := hT.tale_covering_3.2 kernel_nonzero_result.genericPoint
  obtain ⟨V, hV0, h_v_exists_3, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.scheme.isBasis_affineOpens w_frobenius_twist_mem
  have hV : IsAffineOpen V := hV0
  have key : ∀ j : Fin T.boundary.length, kernel_nonzero_result.genericPoint ∈ (T.boundary.get j).support →
      ∃ t : Fin m, a (j : ℕ) = some t ∧
        ideal_sheaf_data_restrict (T.boundary.get j) V = (c.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal {t} := by
    intro j hj
    cases hA : a (j : ℕ) with
    | none =>
        exfalso
        have h1 : ideal_sheaf_data_restrict (T.boundary[(j : ℕ)]'j.isLt) U = ⊤ := hnone (j : ℕ) j.isLt hA
        have h2 : ideal_sheaf_data_restrict (T.boundary.get j) U = ⊤ := by
          rw [List.get_eq_getElem]
          exact h1
        exact support_avoid_open_with_trivial_ideal (T.boundary.get j) U h2
          kernel_nonzero_result.genericPoint w_frobenius_twist_mem hj
    | some t =>
        refine ⟨t, rfl, ?_⟩
        have h1 : ideal_sheaf_data_restrict (T.boundary[(j : ℕ)]'j.isLt) U = c.pullback_ideal {t} :=
          hsome (j : ℕ) j.isLt t hA
        have h2 : ideal_sheaf_data_restrict (T.boundary.get j) U = c.pullback_ideal {t} := by
          rw [List.get_eq_getElem]
          exact h1
        exact section_restriction_compat hVU c (T.boundary.get j) {t} h2
  have h_mem_iff_7 : ∀ j ∈ J, kernel_nonzero_result.genericPoint ∈ (T.boundary.get j).support := by
    intro j hj
    refine Scheme.IdealSheafData.support_antitone ?_ h_generic_point_in_support_2
    rw [sup_ideal_from_list_unfold]
    exact le_biSup T.boundary.get hj
  obtain ⟨pointwise_sum_lift, hsi, d_is_integral⟩ := key i h_generic_point_in_support
  obtain ⟨S, image_in_v⟩ :
      ∃ S : Finset (Fin m), ∀ t : Fin m, t ∈ S ↔ ∃ j ∈ J, a (j : ℕ) = some t :=
    ⟨Finset.univ.filter (fun t : Fin m => ∃ j ∈ J, a (j : ℕ) = some t), by
      intro t
      simp⟩
  have h_sum_lift_not_in_s : pointwise_sum_lift ∉ S := by
    intro hmem
    obtain ⟨j, hj, haj⟩ := (image_in_v pointwise_sum_lift).mp hmem
    have complex_sign_to_zmod2 : (i : ℕ) = (j : ℕ) := hinj (i : ℕ) i.isLt (j : ℕ) j.isLt pointwise_sum_lift hsi haj
    have hij : i = j := Fin.eq_of_val_eq complex_sign_to_zmod2
    exact hi (by rw [hij]; exact hj)
  have h_proper_analytic : ideal_sheaf_data_restrict (sup_ideal_from_list T.boundary J) V = (c.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal S := by
    have main_hypothesis_chain_two_unconditional : ideal_sheaf_data_restrict (sup_ideal_from_list T.boundary J) V
        = ⨆ j ∈ J, ideal_sheaf_data_restrict (T.boundary.get j) V := by
      rw [sup_ideal_from_list_unfold]
      exact ideal_sheaf_sup_decomposition.evaluation_commutes_with_finset_sup V T.boundary.get J
    have hcb : (c.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal S = ⨆ t ∈ S, (c.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal {t} :=
      ideal_sheaf_sup_decomposition.finset_sup_decomposition_ideal_sheaf_sup_decomposition_3 T.stratum_inclusion V m (c.restrict_embedding_to_smaller_subalgebra hVU) S
    rw [main_hypothesis_chain_two_unconditional, hcb]
    refine le_antisymm (iSup₂_le fun j hj => ?_) (iSup₂_le fun t ht => ?_)
    · obtain ⟨t, hat, hres⟩ := key j (h_mem_iff_7 j hj)
      rw [hres]
      exact le_biSup (fun t : Fin m => (c.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal {t})
        ((image_in_v t).mpr ⟨j, hj, hat⟩)
    · obtain ⟨j, hj, hat⟩ := (image_in_v t).mp ht
      obtain ⟨t', h_prob_bound, hres⟩ := key j (h_mem_iff_7 j hj)
      have h_norm_sq_nonneg : t = t' := Option.some.inj (hat.symm.trans h_prob_bound)
      rw [h_norm_sq_nonneg, ← hres]
      exact le_biSup (fun j : Fin T.boundary.length => ideal_sheaf_data_restrict (T.boundary.get j) V) hj
  refine support_intersection_contradiction hV (c.restrict_embedding_to_smaller_subalgebra hVU) (sup_ideal_from_list T.boundary J) (T.boundary.get i)
    S pointwise_sum_lift h_sum_lift_not_in_s h_proper_analytic d_is_integral kernel_nonzero_result.genericPoint h_v_exists_3 h_generic_point_in_support_2 h_generic_point_in_support ?_
  intro η h_eta_support h_eta_2
  have h_irreducible_image_2 : IsIrreducible (closure ({η} : Set ↥T.scheme)) := isIrreducible_singleton.closure
  have hs1 : C ⊆ closure ({η} : Set ↥T.scheme) := by
    rw [← hgen]
    exact closure_minimal (Set.singleton_subset_iff.mpr h_eta_2) isClosed_closure
  have pfaffian_as_determinant_of_submatrix : closure ({η} : Set ↥T.scheme)
      ⊆ ((sup_ideal_from_list T.boundary J).support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr h_eta_support)
      (sup_ideal_from_list T.boundary J).support.2
  have heq : closure ({η} : Set ↥T.scheme) = C := hmax _ h_irreducible_image_2 hs1 pfaffian_as_determinant_of_submatrix
  have generic_pt_in_c : η ∈ C := by
    rw [← heq]
    exact subset_closure (Set.mem_singleton η)
  exact hsub generic_pt_in_c

theorem boundary_cover_subsupport_iff : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ C ∈ maximal_irreducible_components T.boundary J,
        ∀ (i : Fin T.boundary.length),
          C ⊆ ((T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J := by
  intro T hT J C hC i
  constructor
  · intro hsub
    by_contra hi
    exact boundary_cover_subsupport_contradiction T hT J C hC i hi hsub
  · intro hi x hx
    have hle : T.boundary.get i ≤ sup_ideal_from_list T.boundary J := by
      rw [sup_ideal_from_list_unfold]
      exact le_biSup T.boundary.get hi
    exact Scheme.IdealSheafData.support_antitone hle (hC.2.1 hx)

end ideal_sheaf_smooth_resolution

end
