import Mathlib
import Background.blowup_complement_iso
import Background.ideal_sheaf_comap_support
import Background.lifted_chart_cover
import Background.scheme_presheaf_morphism
import Background.vanishing_ideal_schemes
import Background.smooth_composition_preserved
import Background.ideal_sheaf_operations
import Background.variable_ideal_rees_algebra
import Background.smooth_subscheme_covering
import Background.affine_space_evaluation
import Background.affine_open_ideal_vars
import Background.kahler_differential_basis
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_support_7
import Background.derivation_coefficient_split
import Background.scheme_structure_morphism
import Background.stalk_ideal_transform
import Background.ideal_sheaf_jacobian_2
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

private theorem presheaf_map_equal_on_opens {X : Scheme.{u}} {A B : (X.Opens)ᵒᵖ} (f g : A ⟶ B) :
    X.presheaf.map f = X.presheaf.map g := by
  have h : f = g := Quiver.Hom.unop_inj (Subsingleton.elim f.unop g.unop)
  rw [h]

private theorem presheaf_map_composition_equality {X : Scheme.{u}} {R : CommRingCat.{u}}
    {A B C D : (X.Opens)ᵒᵖ} (f : R ⟶ X.presheaf.obj A)
    (g : A ⟶ B) (g' : B ⟶ D) (e : A ⟶ C) (e' : C ⟶ D) :
    (f ≫ X.presheaf.map g) ≫ X.presheaf.map g' = f ≫ X.presheaf.map e ≫ X.presheaf.map e' := by
  rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, presheaf_map_equal_on_opens (g ≫ g') (e ≫ e')]

private theorem ideal_sheaf_mul_monotone_ideal_sheaf_smooth_resolution_4 {Y : Scheme.{u}} {A B C D : Y.IdealSheafData}
    (h1 : A ≤ B) (h2 : C ≤ D) : A * C ≤ B * D := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_mono (Scheme.IdealSheafData.le_def.mp h1 U)
    (Scheme.IdealSheafData.le_def.mp h2 U)

private theorem ideal_sheaf_mul_le_left_ideal_sheaf_smooth_resolution_4 {Y : Scheme.{u}} (A B : Y.IdealSheafData) :
    A * B ≤ A := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le.mpr fun r hr s _ => Ideal.mul_mem_right _ _ hr

private theorem ideal_sheaf_pow_antitone {Y : Scheme.{u}} (A : Y.IdealSheafData) {i j : ℕ}
    (h : j ≤ i) : A ^ i ≤ A ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  calc A ^ (j + d) = A ^ j * A ^ d := by rw [pow_add]
    _ ≤ A ^ j := ideal_sheaf_mul_le_left_ideal_sheaf_smooth_resolution_4                  _ _

private theorem appLE_hom_bijective {Y : Scheme.{u}} (V : Y.Opens)
    (e : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V) :
    Function.Bijective (V.ι.appLE V ⊤ e).hom := by
  have h : V.ι.appLE V ⊤ e = V.topIso.inv := by
    simp
    exact presheaf_map_equal_on_opens _ _
  rw [h]
  exact ConcreteCategory.bijective_of_isIso _

private theorem ideal_sheaf_data_eq_on_affine_open {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (V : Y.affineOpens) (h : A.comap (V : Y.Opens).ι = B.comap (V : Y.Opens).ι) :
    A.ideal V = B.ideal V := by
  have : IsAffine (V : Y.Opens).toScheme := V.2
  have e : (⊤ : (V : Y.Opens).toScheme.Opens) ≤ (V : Y.Opens).ι ⁻¹ᵁ (V : Y.Opens) := by simp
  have h1 := A.comap_ideal_eq_ideal_map_restrict (V : Y.Opens).ι V ⟨⊤, isAffineOpen_top _⟩ e
  have h2 := B.comap_ideal_eq_ideal_map_restrict (V : Y.Opens).ι V ⟨⊤, isAffineOpen_top _⟩ e
  rw [h, h2] at h1
  have hbij := appLE_hom_bijective (V : Y.Opens) e
  have hbot : Ideal.comap ((V : Y.Opens).ι.appLE (V : Y.Opens) ⊤ e).hom
      (⊥ : Ideal Γ((V : Y.Opens).toScheme, ⊤)) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp hbij.1
  have h3 := congrArg (Ideal.comap ((V : Y.Opens).ι.appLE (V : Y.Opens) ⊤ e).hom) h1
  rw [Ideal.comap_map_of_surjective _ hbij.2, Ideal.comap_map_of_surjective _ hbij.2, hbot,
    sup_bot_eq, sup_bot_eq] at h3
  exact h3.symm

private theorem exists_affine_open_contained {X : Scheme.{u}} (x : ↥X) (W : X.Opens)
    (hx : x ∈ W) : ∃ V : X.affineOpens, x ∈ V.1 ∧ V.1 ≤ W := by
  obtain ⟨U, hU, hxU, hUW⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hx
  exact ⟨⟨U, hU⟩, hxU, hUW⟩

private theorem basic_open_section_in_ideal {Y : Scheme.{u}} (U : Y.affineOpens)
    (f : Γ(Y, U.1)) (J : Ideal Γ(Y, U.1)) (x : Γ(Y, U.1))
    (hx : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom x ∈
      J.map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom) :
    ∃ n : ℕ, f ^ n * x ∈ J := by
  have := U.2.isLocalization_basicOpen f
  have halg : (algebraMap Γ(Y, U.1) Γ(Y, Y.basicOpen f)) =
      (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom := rfl
  rw [← halg] at hx
  obtain ⟨⟨⟨y, hy⟩, ⟨m, hm⟩⟩, hxy⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) Γ(Y, Y.basicOpen f)).mp hx
  simp only at hxy
  rw [← map_mul] at hxy
  obtain ⟨⟨c, hc⟩, hcc⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers f) Γ(Y, Y.basicOpen f)).mp hxy
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hc
  refine ⟨b + a, ?_⟩
  simp only at hcc
  have h2 : f ^ (b + a) * x = f ^ b * y := by rw [← hcc]; ring
  rw [h2]
  exact J.mul_mem_left _ hy

theorem ideal_sheaf_le_local {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : ∀ y : ↥Y, ∃ U : Y.affineOpens, y ∈ U.1 ∧ A.ideal U ≤ B.ideal U) :
    A ≤ B := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  refine of_affine_open_cover (P := fun W : Y.affineOpens => A.ideal W ≤ B.ideal W)
    (fun y : ↥Y => (h y).choose) ?_ U ?_ ?_ ?_
  · rw [eq_top_iff]
    intro y _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨y, (h y).choose_spec.1⟩
  · intro W f hW
    rw [← A.map_ideal_basicOpen W f, ← B.map_ideal_basicOpen W f]
    exact Ideal.map_mono hW
  · intro W s h_deformation hs x hxA
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (B.ideal W) (s : Set Γ(Y, W.1)) h_deformation x ?_
    rintro ⟨f, hf⟩
    have hmem : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom x ∈
        (B.ideal W).map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom := by
      rw [B.map_ideal_basicOpen W f]
      refine hs ⟨f, Finset.mem_coe.mp hf⟩ ?_
      rw [← A.map_ideal_basicOpen W f]
      exact Ideal.mem_map_of_mem _ hxA
    obtain ⟨n, hn⟩ := basic_open_section_in_ideal W f (B.ideal W) x hmem
    exact ⟨n, by simpa [smul_eq_mul] using hn⟩
  · intro y
    exact (h y).choose_spec.2

theorem smooth_differential_operator_pow_succ (k : Type u) [Field k] [CharZero k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    (F J : Y.IdealSheafData) (n : ℕ) :
    ideal_sheaf_integral_closure k q (F ^ (n + 1) * J) ≤ F ^ n * ideal_sheaf_integral_closure k q J := by
  refine le_trans (integral_closure_mul_le k q (F ^ (n + 1)) J) (sup_le ?_ ?_)
  · exact ideal_sheaf_mul_monotone_ideal_sheaf_smooth_resolution_4 (ideal_sheaf_pow_antitone F (Nat.le_succ n)) le_rfl
  · calc J * ideal_sheaf_integral_closure k q (F ^ (n + 1))
        ≤ J * (F ^ n * ideal_sheaf_integral_closure k q F) :=
          ideal_sheaf_mul_monotone_ideal_sheaf_smooth_resolution_4 le_rfl (integral_closure_pow_succ_le k q F n)
      _ = F ^ n * (J * ideal_sheaf_integral_closure k q F) := mul_left_comm _ _ _
      _ ≤ F ^ n * ideal_sheaf_integral_closure k q J :=
          ideal_sheaf_mul_monotone_ideal_sheaf_smooth_resolution_4 le_rfl
            (le_trans (ideal_sheaf_mul_le_left_ideal_sheaf_smooth_resolution_4 J (ideal_sheaf_integral_closure k q F))
              (ideal_sheaf_le_integral_closure k q J))

theorem smooth_differential_operator_pow_general (k : Type u) [Field k] [CharZero k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    (F J : Y.IdealSheafData) (m j : ℕ) (hj : j ≤ m) :
    iterated_integral_closure k q j (F ^ m * J) ≤ F ^ (m - j) * iterated_integral_closure k q j J := by
  revert hj
  induction j with
  | zero =>
    intro _
    rw [iterated_integral_closure_zero, iterated_integral_closure_zero, Nat.sub_zero]
  | succ j ih =>
    intro hj
    have hj' : j ≤ m := Nat.le_of_succ_le hj
    have h1 : m - j = (m - (j + 1)) + 1 := by omega
    rw [iterated_integral_closure_succ, iterated_integral_closure_succ]
    refine le_trans (integral_closure_monotone_ideal_sheaf_smooth_resolution k q (ih hj')) ?_
    rw [h1]
    exact smooth_differential_operator_pow_succ k q F (iterated_integral_closure k q j J) (m - (j + 1))

private theorem order_of_vanishing_independent_of_morphism (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (q q' : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q]
    [LocallyOfFiniteType q'] (hq : q = q') (r : ℕ) (I : X.IdealSheafData) :
    iterated_integral_closure k q r I = iterated_integral_closure k q' r I := by
  subst hq
  rfl

theorem order_of_vanishing_commutes_with_pullback (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [AlgebraicGeometry.Smooth (π ≫ p)] (W : X.Opens)
    [IsIso (AlgebraicGeometry.morphismRestrict π W)] (x : ↥X₁) (hx : x ∈ π ⁻¹ᵁ W)
    (j : ℕ) (I : X.IdealSheafData) :
    ∃ V : X₁.affineOpens, x ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W ∧
      ((iterated_integral_closure k p j I).comap π).ideal V =
        (iterated_integral_closure k (π ≫ p) j (I.comap π)).ideal V := by
  obtain ⟨V, hxV, hVW⟩ := exists_affine_open_contained x (π ⁻¹ᵁ W) hx
  refine ⟨V, hxV, hVW, ?_⟩
  have hfac : (V : X₁.Opens).ι ≫ π
      = X₁.homOfLE hVW ≫ (AlgebraicGeometry.morphismRestrict π W ≫ W.ι) := by
    rw [morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have : IsOpenImmersion ((V : X₁.Opens).ι ≫ π) := by rw [hfac]; infer_instance
  have : AlgebraicGeometry.Smooth ((V : X₁.Opens).ι ≫ π) := inferInstance
  have hcomp : ∀ A : X.IdealSheafData,
      A.comap ((V : X₁.Opens).ι ≫ π) = (A.comap π).comap (V : X₁.Opens).ι := by
    intro A
    simp [Scheme.IdealSheafData.comap_comp]
  have h_final_property : ((V : X₁.Opens).ι ≫ π) ≫ p = (V : X₁.Opens).ι ≫ (π ≫ p) := Category.assoc _ _ _
  have h1 := smooth_rank_stratification_comap k p ((V : X₁.Opens).ι ≫ π) j I
  have h2 := smooth_rank_stratification_comap k (π ≫ p) (V : X₁.Opens).ι j (I.comap π)
  rw [hcomp I] at h1
  rw [order_of_vanishing_independent_of_morphism k (((V : X₁.Opens).ι ≫ π) ≫ p)
      ((V : X₁.Opens).ι ≫ (π ≫ p)) h_final_property j ((I.comap π).comap (V : X₁.Opens).ι)] at h1
  have key : ((iterated_integral_closure k p j I).comap π).comap (V : X₁.Opens).ι
      = (iterated_integral_closure k (π ≫ p) j (I.comap π)).comap (V : X₁.Opens).ι := by
    rw [← hcomp (iterated_integral_closure k p j I), ← h1]
    exact h2
  exact ideal_sheaf_data_eq_on_affine_open V key

theorem smooth_composition_under_vanishing_conditions (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (morphism_evaluation_at_points : locally_generated_by_chart p Z E) (hπ : normalized_blowup π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (j : ℕ) (hj : j ≤ m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_preserved_under_composition_with_condition morphism_evaluation_at_points hπ
    (iterated_integral_closure k p j I).comap π ≤
      ideal_sheaf_data_comap π Z ^ (m - j) *
        iterated_integral_closure k (π ≫ p) j (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z I m hπ hI) := by
  have : AlgebraicGeometry.Smooth (π ≫ p) := smooth_preserved_under_composition_with_condition morphism_evaluation_at_points hπ
  refine ideal_sheaf_le_local ?_
  intro x
  by_cases hxs : π.base x ∈ Z.support
  · obtain ⟨U, hxU, n, c, a, S, -, -, -, hZU⟩ := morphism_evaluation_at_points.elim_2 hxs
    obtain ⟨U₀, hxu_2, affine_open_subset⟩ := exists_affine_open_contained (π.base x) U hxU
    have hle : (U₀ : X.Opens) ≤ U := affine_open_subset
    set c₀ := c.flatness_restrict hle with hc₀
    have ideal_sheaf_restrict_3 : ideal_sheaf_data_restrict Z (U₀ : X.Opens) = c₀.pullback_ideal S := by
      rw [hc₀]
      exact section_restriction_compat hle c Z S hZU
    have hx' : x ∈ π ⁻¹ᵁ (U₀ : X.Opens) := hxu_2
    obtain ⟨s, hs, hxB⟩ := chosen_lifted_charts_cover π c₀ S hπ ideal_sheaf_restrict_3 x hx'
    set centralizer_extension := choose_lifted_chart π c₀ S hπ ideal_sheaf_restrict_3 s hs with hBc
    obtain ⟨V, hxV, affine_open_exists⟩ := exists_affine_open_contained x centralizer_extension.domain hxB
    refine ⟨V, hxV, ?_⟩
    have h_v_le_domain : (V : X₁.Opens) ≤ centralizer_extension.domain := affine_open_exists
    have hVU : (V : X₁.Opens) ≤ π ⁻¹ᵁ (U₀ : X.Opens) := le_trans h_v_le_domain centralizer_extension.domain_le_preimage
    set base_exp_two_b_pow_b := centralizer_extension.fin2_decompose.flatness_restrict h_v_le_domain with c_in_span
    have h_forall_5 : ∀ i : Fin n,
        base_exp_two_b_pow_b.coeff_in_W_of_sum_mem i = (X₁.presheaf.map (homOfLE h_v_le_domain).op).hom (centralizer_extension.fin2_decompose.coeff_in_W_of_sum_mem i) := by
      intro i
      rw [c_in_span]
      exact tale_chart_data.restriction_compatible_with_sheaf_map centralizer_extension.fin2_decompose h_v_le_domain i
    have hE : (ideal_sheaf_data_comap π Z).ideal V = Ideal.span {base_exp_two_b_pow_b.coeff_in_W_of_sum_mem s} := by
      have h1 : ideal_sheaf_data_restrict (ideal_sheaf_data_comap π Z) (V : X₁.Opens) = base_exp_two_b_pow_b.pullback_ideal {s} := by
        rw [c_in_span]
        exact section_restriction_compat h_v_le_domain centralizer_extension.fin2_decompose (ideal_sheaf_data_comap π Z) {s}
          (centralizer_extension.comap_domain_singleton Z hs ideal_sheaf_restrict_3)
      have h2 := tale_chart_data.ideal_sheaf_data_span base_exp_two_b_pow_b V.2 (ideal_sheaf_data_comap π Z) {s} h1
      simpa using h2
    have ideal_sheaf_bound_2 : ∀ (t : ℕ) (C : X₁.IdealSheafData),
        (ideal_sheaf_data_comap π Z ^ t * C).ideal V = Ideal.span {base_exp_two_b_pow_b.coeff_in_W_of_sum_mem s ^ t} * C.ideal V := by
      intro t C
      rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow]
      show (ideal_sheaf_data_comap π Z).ideal V ^ t * C.ideal V
        = Ideal.span {base_exp_two_b_pow_b.coeff_in_W_of_sum_mem s ^ t} * C.ideal V
      rw [hE, Ideal.span_singleton_pow]
    let algebraicity_via_dual_derivations : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, (U₀ : X.Opens)) := c₀.algebra
    let alg_morphism_5 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X₁, (V : X₁.Opens)) := base_exp_two_b_pow_b.algebra
    let alg_struct : Algebra k Γ(X, (U₀ : X.Opens)) := structure_morphism_algebra k p (U₀ : X.Opens)
    let eventually_relation_at_top : Algebra k Γ(X₁, (V : X₁.Opens)) := structure_morphism_algebra k (π ≫ p) (V : X₁.Opens)
    have h_chart_scalar_tower_2 := c₀.chart_scalar_tower
    have h_chart_scalar_tower := base_exp_two_b_pow_b.chart_scalar_tower
    have chart_formally_etale := c₀.chart_algebra_formally_etale U₀.2
    have formal_etale_chart := base_exp_two_b_pow_b.chart_algebra_formally_etale V.2
    let algebra_map_2 : Γ(X, (U₀ : X.Opens)) →ₐ[k] Γ(X₁, (V : X₁.Opens)) :=
      { (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom with
        commutes' := fun a => appLE_element_wise_compatibility k p π _ _ hVU a }
    have hφ : ∀ y : Γ(X, (U₀ : X.Opens)), algebra_map_2 y
        = (X₁.presheaf.map (homOfLE h_v_le_domain).op).hom
            ((π.appLE (U₀ : X.Opens) centralizer_extension.domain centralizer_extension.domain_le_preimage).hom y) := by
      intro y
      show (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom y = _
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ J : Ideal Γ(X, (U₀ : X.Opens)),
        Ideal.map algebra_map_2 J
          = Ideal.map (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom J := fun J => rfl
    have h_forall_index_3 : ∀ i : ULift.{u} (Fin n),
        @integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ algebraicity_via_dual_derivations i
          = c₀.coeff_in_W_of_sum_mem i.down := by
      rintro ⟨i⟩
      exact c₀.chart_aeval_eq i
    have h_indexed : ∀ i : ULift.{u} (Fin n),
        @integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ alg_morphism_5 i
          = base_exp_two_b_pow_b.coeff_in_W_of_sum_mem i.down := by
      rintro ⟨i⟩
      exact base_exp_two_b_pow_b.chart_aeval_eq i
    have h_claim_3 :
        @integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ alg_morphism_5
          (ULift.up s) = base_exp_two_b_pow_b.coeff_in_W_of_sum_mem s := base_exp_two_b_pow_b.chart_aeval_eq s
    have opaque_X_property_from_group_data : ∀ i ∈ lift_finset_to_ulift n S, i ≠ (ULift.up s : ULift.{u} (Fin n)) →
        algebra_map_2 (@integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ algebraicity_via_dual_derivations i)
          = @integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ alg_morphism_5 i *
            @integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ alg_morphism_5
              (ULift.up s) := by
      intro i hi his
      have i_ne_s : i.down ≠ s := fun hh => his (ULift.ext i (ULift.up s) hh)
      have hmem : i.down ∈ S := down_mem_of_mem_lift_finset hi
      rw [h_forall_index_3 i, h_indexed i, h_claim_3]
      rw [hφ, centralizer_extension.eval_pi_map_in_S_not_s i.down hmem i_ne_s, map_mul, h_forall_5, h_forall_5]
    have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : algebra_map_2 (@integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ algebraicity_via_dual_derivations
          (ULift.up s))
        = @integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ alg_morphism_5
            (ULift.up s) := by
      rw [h_forall_index_3 (ULift.up s), h_claim_3]
      rw [hφ, centralizer_extension.eval_pi_map_at_s, h_forall_5]
    have hout : ∀ i ∉ lift_finset_to_ulift n S,
        algebra_map_2 (@integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ algebraicity_via_dual_derivations i)
          = @integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ alg_morphism_5 i := by
      intro i hi
      have fiber_product_construction : i.down ∉ S := fun hh => hi ((mem_lift_finset_to_ulift S i).mpr hh)
      rw [h_forall_index_3 i, h_indexed i]
      rw [hφ, centralizer_extension.eval_pi_map_not_in_S i.down fiber_product_construction, h_forall_5]
    have h_mul_le_16 : (ULift.up s : ULift.{u} (Fin n)) ∈ lift_finset_to_ulift n S := mem_lift_finset_up_of_mem hs
    have hnzd : @integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ alg_morphism_5
        (ULift.up s) ∈ nonZeroDivisors Γ(X₁, (V : X₁.Opens)) := by
      rw [h_claim_3]
      exact covering_nonzero_divisors V.2 base_exp_two_b_pow_b s
    have left_kernel_of_one_minus_eps : Ideal.map algebra_map_2 (I.ideal U₀) ≤
        Ideal.span {(@integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ alg_morphism_5
          (ULift.up s)) ^ m} * (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z I m hπ hI).ideal V := by
      have h1 : Ideal.map (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom (I.ideal U₀)
          ≤ (I.comap π).ideal V :=
        I.ideal_map_restrict_le_comap_ideal π U₀ V hVU
      rw [← integral_closure_mul_eq_comap π Z I m hπ hI,
        ideal_sheaf_bound_2 m (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z I m hπ hI)] at h1
      rw [h_claim_3, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
      exact h1
    have mv_poly_bounded := integral_closure_kahler_differential.differential_ideal_map_iterated k (ULift.{u} (Fin n))
      Γ(X, (U₀ : X.Opens)) Γ(X₁, (V : X₁.Opens)) algebra_map_2 (lift_finset_to_ulift n S) (ULift.up s)
      opaque_X_property_from_group_data aeval_homogeneous_scalar_mul_polynomial_kernel_quotient hout h_mul_le_16 hnzd (I.ideal U₀) ((integral_closure_ideal_ideal_sheaf_smooth_resolution π Z I m hπ hI).ideal V) m left_kernel_of_one_minus_eps j hj
    rw [h_claim_3] at mv_poly_bounded
    rw [(iterated_integral_closure k p j I).comap_ideal_eq_ideal_map_restrict π U₀ V hVU,
      iterated_integral_closure_ideal_apply,
      ideal_sheaf_bound_2 (m - j) (iterated_integral_closure k (π ≫ p) j (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z I m hπ hI)),
      iterated_integral_closure_ideal_apply, ← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
    exact mv_poly_bounded
  · have : IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl) :=
      normalized_blowup_is_isomorphism_on_complement X X₁ π Z hπ
    have hx : x ∈ π ⁻¹ᵁ Z.support.compl := by exact hxs
    obtain ⟨V, hxV, hVW, heq⟩ :=
      order_of_vanishing_commutes_with_pullback k p π Z.support.compl x hx j I
    refine ⟨V, hxV, ?_⟩
    rw [heq]
    have h2 := smooth_differential_operator_pow_general k (π ≫ p) (ideal_sheaf_data_comap π Z)
      (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z I m hπ hI) m j hj
    rw [integral_closure_mul_eq_comap π Z I m hπ hI] at h2
    exact Scheme.IdealSheafData.le_def.mp h2 V

theorem order_of_vanishing_power_bound (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z I : X.IdealSheafData) (E : List X.IdealSheafData) (morphism_evaluation_at_points : locally_generated_by_chart p Z E) (m : ℕ)
    (hI : I ≤ Z ^ m) (j : ℕ) :
    iterated_integral_closure k p j I ≤ Z ^ (m - j) :=
  smooth_ideal_power_from_list p Z (iterated_integral_closure k p j I) E morphism_evaluation_at_points (m - j)
    (Set.Subset.trans (support_subset_vanishing_locus Z I m hI)
      (vanishing_subscheme_inclusion_under_transform k p I j m))

end ideal_sheaf_smooth_resolution
