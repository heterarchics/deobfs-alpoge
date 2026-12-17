import Mathlib
import Background.blowup_factorization
import Background.affine_space_evaluation
import Background.affine_open_ideal_vars
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_pullback
import Background.affine_space_smoothness
import Background.normalized_blowup_sequence

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)} {m : ℕ}

theorem smooth_local_on_cover {W Y : Scheme.{u}} (f : W ⟶ Y) {ι : Sort*} (U : ι → W.Opens)
    (hU : iSup U = ⊤) (h : ∀ i, Smooth ((U i).ι ≫ f)) : Smooth f := by
  have choice_lower_bound : HasRingHomProperty (@Smooth.{u})
      (fun {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) => g.Smooth) := inferInstance
  have hloc : IsZariskiLocalAtSource (@Smooth.{u}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ choice_lower_bound
  have h_le_top : (⨆ i : PLift ι, U i.down) = ⊤ := by
    rw [← hU]
    exact le_antisymm (iSup_le fun i => le_iSup U i.down)
      (iSup_le fun i => le_iSup (fun j : PLift ι => U j.down) (PLift.up i))
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top (fun i : PLift ι => U i.down) h_le_top).mpr
    fun i => h i.down

theorem section_restriction_compat {U V : X.Opens} (hVU : V ≤ U) (c : tale_chart_data p U m)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) :
    ideal_sheaf_data_restrict Z V = (c.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal S := by
  have h' : Z.comap U.ι = (coordinate_ideal_sheaf_data k m S).comap c.map := by
    rw [← ideal_sheaf_data_restrict_eq_comap, h, tale_chart_data.pullback_ideal_eq]
  rw [ideal_sheaf_data_restrict_eq_comap, tale_chart_data.pullback_ideal_eq, tale_chart_data.tale_chart_restrict_map_eq,
    Scheme.IdealSheafData.comap_comp, ← h', ← Scheme.IdealSheafData.comap_comp,
    Scheme.homOfLE_ι]

theorem section_top_restriction_top {Y : Scheme.{u}} (Z : Y.IdealSheafData) {U V : Y.Opens}
    (hVU : V ≤ U) (h : ideal_sheaf_data_restrict Z U = ⊤) : ideal_sheaf_data_restrict Z V = ⊤ := by
  rw [ideal_sheaf_localization_compat Z hVU, h, Scheme.IdealSheafData.comap_top]

theorem smooth_subscheme_affine_section (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (c : tale_chart_data p U m) (S : Finset (Fin m))
    (h : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) :
    Smooth ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p)) := by
  have aeval_homogeneous_scaling_span_integrality_transcendence : Smooth (affine_space_structure_morphism k (m - S.card)) := affine_space_smoothness ..
  have het : Etale (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h).map :=
    (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h).etale_map
  have h_t_n_sq_le_p : Smooth (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h).map := inferInstance
  have hc : (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h).map ≫ affine_space_structure_morphism k (m - S.card)
      = (Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p) :=
    (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h).tale_chart_commute
  rw [← hc]
  infer_instance

theorem smooth_subscheme_local_section (Z : X.IdealSheafData)
    (h : ∀ x : X, x ∈ Z.support →
      ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : tale_chart_data p U n) (S : Finset (Fin n)),
        ideal_sheaf_data_restrict Z U = c.pullback_ideal S) :
    Smooth (Z.subschemeι ≫ p) := by
  classical
  have choice_lower_bound : HasRingHomProperty (@Smooth.{u})
      (fun {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) => g.Smooth) := inferInstance
  have hloc : IsZariskiLocalAtSource (@Smooth.{u}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ choice_lower_bound
  have key : ∀ y : ↥Z.subscheme, ∃ W : (Z.subscheme).Opens,
      y ∈ W ∧ Smooth (W.ι ≫ (Z.subschemeι ≫ p)) := by
    intro y
    have hy : Z.subschemeι.base y ∈ Z.support := by
      have hmem : Z.subschemeι.base y ∈ Set.range Z.subschemeι.base := Set.mem_range_self y
      simpa using hmem
    obtain ⟨U, hxU, n, c, S, hS⟩ := h _ hy
    obtain ⟨V, hV, hxV, hVU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxU
    have hV' : IsAffineOpen V := hV
    refine ⟨Z.subschemeι ⁻¹ᵁ V, hxV, ?_⟩
    exact smooth_subscheme_affine_section Z hV' (c.restrict_embedding_to_smaller_subalgebra hVU) S
      (section_restriction_compat hVU c Z S hS)
  choose W hy_witness choose_witness_5 using key
  have hsup : (⨆ y, W y) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    exact Opens.mem_iSup.mpr ⟨y, hy_witness y⟩
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top W hsup).mpr choose_witness_5

theorem smooth_subscheme_of (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (h : locally_generated_by_chart p Z E) : Smooth (Z.subschemeι ≫ p) := by
  unfold locally_generated_by_chart at h
  refine smooth_subscheme_local_section Z ?_
  intro x hx
  obtain ⟨U, hxU, n, c, a, S, -, -, -, hS⟩ := h x hx
  exact ⟨U, hxU, n, c, S, hS⟩

private theorem flat_algebra_map_preserves_nz_divisors {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] [Module.Flat R A] {r : R} (hr : r ∈ nonZeroDivisors R) :
    algebraMap R A r ∈ nonZeroDivisors A := by
  have hreg : IsSMulRegular A r := Module.Flat.isSMulRegular_of_nonZeroDivisors hr
  have key : ∀ x : A, algebraMap R A r * x = 0 → x = 0 := by
    intro x hx
    have aeval_homogeneous_scaling_span_integrality_transcendence : r • x = r • (0 : A) := by
      rw [smul_zero, Algebra.smul_def]
      exact hx
    exact hreg aeval_homogeneous_scaling_span_integrality_transcendence
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

theorem covering_nonzero_divisors {U : X.Opens} (hU : IsAffineOpen U) (c : tale_chart_data p U m)
    (j : Fin m) : c.mv_polynomial_var_image j ∈ nonZeroDivisors ↑(X.presheaf.obj (op U)) := by
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) := c.algebra
  have : Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) :=
    c.chart_algebra_etale_via_instance hU
  have : Module.Flat (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) :=
    inferInstance
  have halg : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)))
      = c.away_localization_ring_hom := c.chart_algebra_map_eq
  have nonzero_on_ball : (MvPolynomial.X (ULift.up.{u} j) : MvPolynomial (ULift.{u} (Fin m)) k) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  have h_x_in_k : (MvPolynomial.X (ULift.up.{u} j) : MvPolynomial (ULift.{u} (Fin m)) k)
      ∈ nonZeroDivisors (MvPolynomial (ULift.{u} (Fin m)) k) :=
    mem_nonZeroDivisors_of_ne_zero nonzero_on_ball
  have key : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)))
      (MvPolynomial.X (ULift.up.{u} j)) ∈ nonZeroDivisors ↑(X.presheaf.obj (op U)) :=
    flat_algebra_map_preserves_nz_divisors h_x_in_k
  rw [halg] at key
  rwa [c.eval_ring_hom_X_maps_to_coord j] at key

private theorem mvpoly_X_j_absorbs_X_s_times_r {σ : Type u} {k : Type u} [Field k]
    {j s : σ} (hjs : j ≠ s) (r : MvPolynomial σ k)
    (hr : MvPolynomial.X s * r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}) :
    r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)} := by
  classical
  obtain ⟨ψ, h_fixes, h_ring_hom, psi_eq_inj_map⟩ : ∃ ψ : MvPolynomial σ k →+* MvPolynomial σ k,
      (∀ a : k, ψ (MvPolynomial.C a) = MvPolynomial.C a) ∧
        ψ (MvPolynomial.X j) = 0 ∧
        ∀ i : σ, i ≠ j → ψ (MvPolynomial.X i) = MvPolynomial.X i := by
    refine ⟨MvPolynomial.eval₂Hom (MvPolynomial.C : k →+* MvPolynomial σ k)
        (fun i : σ => if i = j then (0 : MvPolynomial σ k) else MvPolynomial.X i), ?_, ?_, ?_⟩
    · intro a
      simp
    · simp
    · intro i hi
      simp [hi]
  have mv_poly_x : (MvPolynomial.X j : MvPolynomial σ k)
      ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)} := Ideal.mem_span_singleton_self _
  have key : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)})).comp ψ
      = Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, h_fixes]
    · intro i
      rw [RingHom.comp_apply]
      by_cases h : i = j
      · subst h
        rw [h_ring_hom, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr mv_poly_x).symm
      · rw [psi_eq_inj_map i h]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hr
  have h0 : ψ (MvPolynomial.X s * r) = 0 := by
    rw [ht, map_mul, h_ring_hom, zero_mul]
  rw [map_mul, psi_eq_inj_map s (Ne.symm hjs)] at h0
  have hXs : (MvPolynomial.X s : MvPolynomial σ k) ≠ 0 := MvPolynomial.X_ne_zero _
  have h_psi_inclusion_eq : ψ r = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hXs
    · exact h
  have h3 := DFunLike.congr_fun key r
  rw [RingHom.comp_apply, h_psi_inclusion_eq, map_zero] at h3
  exact Ideal.Quotient.eq_zero_iff_mem.mp h3.symm

private theorem mvpoly_quotient_X_s_cancellation {σ : Type u} {k : Type u} [Field k]
    {j s : σ} (hjs : j ≠ s)
    (a b : MvPolynomial σ k ⧸ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)})
    (h : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}))
            (MvPolynomial.X s) * a
        = (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}))
            (MvPolynomial.X s) * b) : a = b := by
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.mpr (mvpoly_X_j_absorbs_X_s_times_r hjs (a' - b') h)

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
  have hreg : IsSMulRegular (P ⧸ I) ((Ideal.Quotient.mk I) w) := by
    intro a b h
    exact hw a b (by simpa only [smul_eq_mul] using h)
  have h_smul_regular : IsSMulRegular (A ⧸ Ideal.map f I) ((Ideal.Quotient.mk I) w) := hreg.of_flat
  have hy : (Ideal.Quotient.mk I) w • (Ideal.Quotient.mk (Ideal.map f I)) x
      = (Ideal.Quotient.mk I) w • (0 : A ⧸ Ideal.map f I) := by
    rw [smul_zero]
    show (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map) ((Ideal.Quotient.mk I) w) *
        (Ideal.Quotient.mk (Ideal.map f I)) x = 0
    rw [Ideal.quotientMap_mk, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp (h_smul_regular hy)

theorem covering_X_j_absorbs_X_s_times_x {U : X.Opens} (hU : IsAffineOpen U) (c : tale_chart_data p U m)
    {j s : Fin m} (hjs : j ≠ s) (x : ↑(X.presheaf.obj (op U)))
    (hx : c.mv_polynomial_var_image s * x ∈ Ideal.span {c.mv_polynomial_var_image j}) : x ∈ Ideal.span {c.mv_polynomial_var_image j} := by
  classical
  have h_ideal_map_6 : Ideal.map c.away_localization_ring_hom
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)})
      = Ideal.span {c.mv_polynomial_var_image j} := by
    rw [Ideal.map_span, Set.image_singleton, c.eval_ring_hom_X_maps_to_coord]
  have h_j_comp_u : (ULift.up j : ULift.{u} (Fin m)) ≠ ULift.up s := by
    intro h
    exact hjs (congrArg ULift.down h)
  have hu : ∀ a b : MvPolynomial (ULift.{u} (Fin m)) k ⧸
        Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)},
      (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)}))
          (MvPolynomial.X (ULift.up s)) * a
        = (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)}))
          (MvPolynomial.X (ULift.up s)) * b → a = b :=
    fun a b h => mvpoly_quotient_X_s_cancellation h_j_comp_u a b h
  have hx' : c.away_localization_ring_hom (MvPolynomial.X (ULift.up s)) * x
      ∈ Ideal.map c.away_localization_ring_hom
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)}) := by
    rw [h_ideal_map_6, c.eval_ring_hom_X_maps_to_coord]
    exact hx
  have hfin := etale_map_ideal_membership (c.chart_algebra_etale hU)
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)})
      (MvPolynomial.X (ULift.up s)) hu x hx'
  rw [h_ideal_map_6] at hfin
  exact hfin

private theorem mvpoly_X_j_pow_absorbs_X_s_times_r {σ : Type u} {k : Type u} [Field k]
    {j s : σ} (hjs : j ≠ s) :
    ∀ (n : ℕ) (r : MvPolynomial σ k),
      (MvPolynomial.X j : MvPolynomial σ k) ^ n ∣ MvPolynomial.X s * r →
        (MvPolynomial.X j : MvPolynomial σ k) ^ n ∣ r := by
  intro n
  induction n with
  | zero =>
    intro r _
    rw [pow_zero]
    exact one_dvd r
  | succ n ih =>
    intro r hr
    have nonzero_on_ball : (MvPolynomial.X j : MvPolynomial σ k) ≠ 0 := MvPolynomial.X_ne_zero _
    have h1 : (MvPolynomial.X j : MvPolynomial σ k) ∣ MvPolynomial.X s * r :=
      dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) hr
    have h2 : (MvPolynomial.X j : MvPolynomial σ k) ∣ r :=
      Ideal.mem_span_singleton.mp
        (mvpoly_X_j_absorbs_X_s_times_r hjs r (Ideal.mem_span_singleton.mpr h1))
    obtain ⟨r', rfl⟩ := h2
    have h3 : (MvPolynomial.X j : MvPolynomial σ k) * MvPolynomial.X j ^ n ∣
        MvPolynomial.X j * (MvPolynomial.X s * r') := by
      have e1 : (MvPolynomial.X j : MvPolynomial σ k) * (MvPolynomial.X s * r')
          = MvPolynomial.X s * (MvPolynomial.X j * r') := by ring
      have e2 : (MvPolynomial.X j : MvPolynomial σ k) * MvPolynomial.X j ^ n
          = MvPolynomial.X j ^ (n + 1) := by ring
      rw [e1, e2]
      exact hr
    have h4 : (MvPolynomial.X j : MvPolynomial σ k) ^ n ∣ MvPolynomial.X s * r' :=
      (mul_dvd_mul_iff_left nonzero_on_ball).mp h3
    have h5 := ih r' h4
    have eval_one_neg_three_sum_twelve : (MvPolynomial.X j : MvPolynomial σ k) ^ (n + 1)
        = MvPolynomial.X j * MvPolynomial.X j ^ n := by ring
    rw [eval_one_neg_three_sum_twelve]
    exact mul_dvd_mul_left _ h5

private theorem mvpoly_quotient_pow_X_s_cancellation {σ : Type u} {k : Type u} [Field k]
    {j s : σ} (hjs : j ≠ s) (n : ℕ)
    (a b : MvPolynomial σ k ⧸ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k) ^ n})
    (h : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k) ^ n}))
            (MvPolynomial.X s) * a
        = (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k) ^ n}))
            (MvPolynomial.X s) * b) : a = b := by
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
    (mvpoly_X_j_pow_absorbs_X_s_times_r hjs n (a' - b') (Ideal.mem_span_singleton.mp h)))

theorem covering_X_j_pow_absorbs_X_s_times_x {U : X.Opens} (hU : IsAffineOpen U) (c : tale_chart_data p U m)
    {j s : Fin m} (hjs : j ≠ s) (n : ℕ) (x : ↑(X.presheaf.obj (op U)))
    (hx : c.mv_polynomial_var_image s * x ∈ Ideal.span {c.mv_polynomial_var_image j ^ n}) :
    x ∈ Ideal.span {c.mv_polynomial_var_image j ^ n} := by
  classical
  have h_ideal_map_6 : Ideal.map c.away_localization_ring_hom
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n})
      = Ideal.span {c.mv_polynomial_var_image j ^ n} := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, c.eval_ring_hom_X_maps_to_coord]
  have h_j_comp_u : (ULift.up j : ULift.{u} (Fin m)) ≠ ULift.up s := by
    intro h
    exact hjs (congrArg ULift.down h)
  have hu : ∀ a b : MvPolynomial (ULift.{u} (Fin m)) k ⧸
        Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n},
      (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n}))
          (MvPolynomial.X (ULift.up s)) * a
        = (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n}))
          (MvPolynomial.X (ULift.up s)) * b → a = b :=
    fun a b h => mvpoly_quotient_pow_X_s_cancellation h_j_comp_u n a b h
  have hx' : c.away_localization_ring_hom (MvPolynomial.X (ULift.up s)) * x
      ∈ Ideal.map c.away_localization_ring_hom
          (Ideal.span
            {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n}) := by
    rw [h_ideal_map_6, c.eval_ring_hom_X_maps_to_coord]
    exact hx
  have hfin := etale_map_ideal_membership (c.chart_algebra_etale hU)
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n})
      (MvPolynomial.X (ULift.up s)) hu x hx'
  rw [h_ideal_map_6] at hfin
  exact hfin

theorem covering_X_s_not_in_X_j_ideal {U : X.Opens} (hU : IsAffineOpen U) (c : tale_chart_data p U m)
    {j s : Fin m} (hjs : j ≠ s) (kernel_nonzero : Ideal.span {c.mv_polynomial_var_image j} ≠ ⊤) :
    c.mv_polynomial_var_image s ∉ Ideal.span {c.mv_polynomial_var_image j} := by
  intro hmem
  have hmul : c.mv_polynomial_var_image s * 1 ∈ Ideal.span {c.mv_polynomial_var_image j} := by
    rw [mul_one]
    exact hmem
  have h1 : (1 : ↑(X.presheaf.obj (op U))) ∈ Ideal.span {c.mv_polynomial_var_image j} :=
    covering_X_j_absorbs_X_s_times_x hU c hjs 1 hmul
  exact kernel_nonzero ((Ideal.eq_top_iff_one _).mpr h1)

theorem covering_germ_is_unit_at_maximal_ideal {U : X.Opens} (hU : IsAffineOpen U)
    (c : tale_chart_data p U m) {t s : Fin m} (height_one_spectrum_of_maximal : t ≠ s) (y : X) (hy : y ∈ U)
    (h : Ideal.span {(X.presheaf.germ U y hy).hom (c.mv_polynomial_var_image t)}
        = IsLocalRing.maximalIdeal (X.presheaf.stalk y)) :
    IsUnit ((X.presheaf.germ U y hy).hom (c.mv_polynomial_var_image s)) := by
  obtain ⟨z, rfl⟩ : ∃ z : ↥U, (z : X) = y := ⟨⟨y, hy⟩, rfl⟩
  by_contra norm_sq_eq_3
  have hlocal := hU.isLocalization_stalk z
  have halg : (algebraMap ↑(X.presheaf.obj (op U)) ↑(X.presheaf.stalk (z : X)))
      = (X.presheaf.germ U (z : X) hy).hom := rfl
  have hmem : (X.presheaf.germ U (z : X) hy).hom (c.mv_polynomial_var_image s)
      ∈ Ideal.span {(X.presheaf.germ U (z : X) hy).hom (c.mv_polynomial_var_image t)} := by
    rw [h, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact norm_sq_eq_3
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨⟨b, u⟩, hbu⟩ := IsLocalization.surj
      (M := (hU.primeIdealOf z).asIdeal.primeCompl) a
  have key : (X.presheaf.germ U (z : X) hy).hom
        (c.mv_polynomial_var_image s * (u : ↑(X.presheaf.obj (op U))))
      = (X.presheaf.germ U (z : X) hy).hom (b * c.mv_polynomial_var_image t) := by
    rw [map_mul, map_mul, ← ha, ← halg, ← hbu]
    ring
  have algebra_map_stalk : (algebraMap ↑(X.presheaf.obj (op U)) ↑(X.presheaf.stalk (z : X)))
        (c.mv_polynomial_var_image s * (u : ↑(X.presheaf.obj (op U))))
      = (algebraMap ↑(X.presheaf.obj (op U)) ↑(X.presheaf.stalk (z : X))) (b * c.mv_polynomial_var_image t) := by
    rw [halg]
    exact key
  obtain ⟨v, frame_derivative_formula⟩ := IsLocalization.exists_of_eq
      (M := (hU.primeIdealOf z).asIdeal.primeCompl) algebra_map_stalk
  have pair_in_set : c.mv_polynomial_var_image s * ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
      ∈ Ideal.span {c.mv_polynomial_var_image t} := by
    have heq : c.mv_polynomial_var_image s * ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
        = ((v : ↑(X.presheaf.obj (op U))) * b) * c.mv_polynomial_var_image t := by
      calc c.mv_polynomial_var_image s * ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
          = (v : ↑(X.presheaf.obj (op U))) * (c.mv_polynomial_var_image s * (u : ↑(X.presheaf.obj (op U)))) := by
            ring
        _ = (v : ↑(X.presheaf.obj (op U))) * (b * c.mv_polynomial_var_image t) := frame_derivative_formula
        _ = ((v : ↑(X.presheaf.obj (op U))) * b) * c.mv_polynomial_var_image t := by ring
    rw [heq]
    exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
  have hfin := covering_X_j_absorbs_X_s_times_x hU c height_one_spectrum_of_maximal
      ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U)))) pair_in_set
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hfin
  have hunit : IsUnit ((X.presheaf.germ U (z : X) hy).hom
      ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))) := by
    rw [map_mul]
    refine IsUnit.mul ?_ ?_
    · rw [← halg]
      exact IsLocalization.map_units _ v
    · rw [← halg]
      exact IsLocalization.map_units _ u
  have h_germ_hom_2 : (X.presheaf.germ U (z : X) hy).hom
      ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk (z : X)) := by
    rw [← h, ← hw, map_mul]
    exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
  exact (IsLocalRing.maximalIdeal.isMaximal ↑(X.presheaf.stalk (z : X))).ne_top
    (Ideal.eq_top_of_isUnit_mem _ h_germ_hom_2 hunit)

theorem covering_quotient_X_s_nonzero_divisor {U : X.Opens} (hU : IsAffineOpen U)
    (c : tale_chart_data p U m) {j s : Fin m} (hjs : j ≠ s) :
    (Ideal.Quotient.mk (Ideal.span {c.mv_polynomial_var_image j})) (c.mv_polynomial_var_image s) ∈
      nonZeroDivisors (↑(X.presheaf.obj (op U)) ⧸ Ideal.span {c.mv_polynomial_var_image j}) := by
  have key : ∀ x : (↑(X.presheaf.obj (op U)) ⧸ Ideal.span {c.mv_polynomial_var_image j}),
      (Ideal.Quotient.mk (Ideal.span {c.mv_polynomial_var_image j})) (c.mv_polynomial_var_image s) * x = 0 → x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx' : c.mv_polynomial_var_image s * y ∈ Ideal.span {c.mv_polynomial_var_image j} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (covering_X_j_absorbs_X_s_times_x hU c hjs y hx')
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

private theorem scheme_open_immersion_appLE_eq_topIso_inv {Y : Scheme.{u}} (V : Y.Opens)
    (hle : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ hle = V.topIso.inv := by
  simp
  rfl

private theorem scheme_open_immersion_appLE_bijective {Y : Scheme.{u}} (V : Y.Opens)
    (hle : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V) :
    Function.Bijective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle)) := by
  rw [scheme_open_immersion_appLE_eq_topIso_inv V hle]
  exact V.topIso.commRingCatIsoToRingEquiv.symm.bijective

private theorem ideal_sheaf_top_on_affine_open {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (htop : ideal_sheaf_data_restrict D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have hle : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := V.ι_preimage_self.ge
  have key := Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ hle
  rw [← ideal_sheaf_data_restrict_eq_comap, htop] at key
  have h0 : ((⊤ : V.toScheme.IdealSheafData).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩) = ⊤ := by
    simp
  rw [h0] at key
  have graded_eigenvector_fixed : Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle)) (D.ideal ⟨V, hV⟩) = ⊤ :=
    key.symm
  have hcomap : Ideal.comap (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle))
      (Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle)) (D.ideal ⟨V, hV⟩))
      = D.ideal ⟨V, hV⟩ := by
    apply Ideal.comap_map_of_bijective
    exact scheme_open_immersion_appLE_bijective V hle
  rw [← hcomap, graded_eigenvector_fixed, Ideal.comap_top]

theorem ideal_sheaf_data_local_condition_implies_global (D : X.IdealSheafData)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : tale_chart_data p U n),
      ideal_sheaf_data_restrict D U = ⊤ ∨ ∃ j : Fin n, ideal_sheaf_data_restrict D U = c.pullback_ideal {j}) :
    locally_principal_ideal D := by
  intro x
  obtain ⟨U, hxU, n, c, hc⟩ := h x
  obtain ⟨V, hV, hxV, hVU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨f, hf, h_obtained_2⟩ :
      ∃ f : ↑(X.presheaf.obj (op V)), f ∈ nonZeroDivisors ↑(X.presheaf.obj (op V)) ∧
        D.ideal ⟨V, hV⟩ = Ideal.span {f} := by
    rcases hc with htop | ⟨j, hj⟩
    · refine ⟨1, one_mem _, ?_⟩
      rw [ideal_sheaf_top_on_affine_open D hV (section_top_restriction_top D hVU htop),
        Ideal.span_singleton_one]
    · refine ⟨(c.restrict_embedding_to_smaller_subalgebra hVU).mv_polynomial_var_image j, covering_nonzero_divisors hV (c.restrict_embedding_to_smaller_subalgebra hVU) j, ?_⟩
      rw [(c.restrict_embedding_to_smaller_subalgebra hVU).ideal_sheaf_data_span hV D {j}
        (section_restriction_compat hVU c D {j} hj), Finset.coe_singleton,
        Set.image_singleton]
  exact ⟨⟨V, hV⟩, f, hxV, hf, h_obtained_2⟩

private theorem vanishing_locus_complement {Y : Scheme.{u}}
    (I : Y.IdealSheafData) {U : Y.Opens} (h : ideal_sheaf_data_restrict I U = ⊤) {x : Y} (hxU : x ∈ U) :
    x ∉ I.support := by
  intro hx
  have h1 : (⟨x, hxU⟩ : ↥U) ∈ (I.comap U.ι).support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    exact hx
  rw [← ideal_sheaf_data_restrict_eq_comap, h, AlgebraicGeometry.Scheme.IdealSheafData.support_top] at h1
  have h2 : (⟨x, hxU⟩ : ↥U) ∈ ((⊥ : TopologicalSpace.Closeds ↥U) : Set ↥U) := h1
  simp at h2

theorem ideal_sheaf_data_property_from_local_condition (D : X.IdealSheafData)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : tale_chart_data p U n),
      ideal_sheaf_data_restrict D U = ⊤ ∨ ∃ j : Fin n, ideal_sheaf_data_restrict D U = c.pullback_ideal {j}) :
    ideal_sheaf_smooth_over_field p D := by
  rw [ideal_sheaf_smooth_over_field_iff]
  refine ⟨ideal_sheaf_data_local_condition_implies_global D h, smooth_subscheme_local_section D ?_⟩
  intro x hx
  obtain ⟨U, hxU, n, c, hc⟩ := h x
  rcases hc with hc | ⟨j, hj⟩
  · exact absurd hx (vanishing_locus_complement D hc hxU)
  · exact ⟨U, hxU, n, c, {j}, hj⟩

end ideal_sheaf_smooth_resolution
