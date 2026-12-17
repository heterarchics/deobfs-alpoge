import Mathlib
import Background.affine_space_evaluation
import Background.kahler_differential_basis
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.affine_scheme_ideal_maps
import Background.normalized_blowup_sequence

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem unit_in_ideal_from_derivations {k : Type u} [Field k] {B : Type u} [CommRing B]
    [Algebra k B] (I : Ideal B) (y₁ y₂ f a b : B) (δ₁ δ₂ : Derivation k B B)
    (hf : f ∈ I) (hy₁ : y₁ = a * f) (hy₂ : y₂ = b * f)
    (h_block_one : δ₁ y₁ = 1) (h_off_diag_zero : δ₁ y₂ = 0) (frame_e2_minus_e1_nonzero_frame_lambda_nonzero_and_j_invariant : δ₂ y₁ = 0) (block_two_two_one : δ₂ y₂ = 1) :
    (1 : B) ∈ I := by
  have mem_sup_witness : (Ideal.Quotient.mk I) f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  have key : ∀ (δ : Derivation k B B) (c : B),
      (Ideal.Quotient.mk I) (δ (c * f)) =
        (Ideal.Quotient.mk I) c * (Ideal.Quotient.mk I) (δ f) := by
    intro δ c
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, mem_sup_witness,
      zero_mul, add_zero]
  have quotient_mul_eq_one_2 : (Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₁ f) = 1 := by
    rw [← key δ₁ a, ← hy₁, h_block_one, map_one]
  have h_quotient_mul_zero : (Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₂ f) = 0 := by
    rw [← key δ₂ a, ← hy₁, frame_e2_minus_e1_nonzero_frame_lambda_nonzero_and_j_invariant, map_zero]
  have h_quotient_mul_zero_2 : (Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₁ f) = 0 := by
    rw [← key δ₁ b, ← hy₂, h_off_diag_zero, map_zero]
  have quotient_mul_eq_one : (Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₂ f) = 1 := by
    rw [← key δ₂ b, ← hy₂, block_two_two_one, map_one]
  have house_one_le_one_house_function_and_theta_polynomials : (1 : B ⧸ I) = 0 := by
    calc (1 : B ⧸ I)
        = ((Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₁ f)) *
            ((Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₂ f)) := by
          rw [quotient_mul_eq_one_2, quotient_mul_eq_one, one_mul]
      _ = ((Ideal.Quotient.mk I) a * (Ideal.Quotient.mk I) (δ₂ f)) *
            ((Ideal.Quotient.mk I) b * (Ideal.Quotient.mk I) (δ₁ f)) := by ring
      _ = 0 := by rw [h_quotient_mul_zero, h_quotient_mul_zero_2, mul_zero]
  refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
  rw [map_one]
  exact house_one_le_one_house_function_and_theta_polynomials

private theorem unit_in_ideal_formally_etale {k : Type u} [Field k] {m : ℕ} {B : Type u} [CommRing B]
    [Algebra (MvPolynomial (ULift.{u} (Fin m)) k) B] [Algebra k B]
    [IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) B]
    [Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) B]
    (I : Ideal B) (h : B) (hI : I = Ideal.span ({h} : Set B))
    (j₁ j₂ : Fin m) (kernel_nonzero : j₁ ≠ j₂)
    (hm1 : integral_closure_kahler_differential.coeff_in_W_of_sum_mem k (ULift.{u} (Fin m)) B (ULift.up j₁) ∈ I)
    (exponential_inverse_for_level_two : integral_closure_kahler_differential.coeff_in_W_of_sum_mem k (ULift.{u} (Fin m)) B (ULift.up j₂) ∈ I) :
    (1 : B) ∈ I := by
  have hh : h ∈ I := by
    rw [hI]; exact Ideal.mem_span_singleton_self h
  rw [hI] at hm1 exponential_inverse_for_level_two
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hm1
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp exponential_inverse_for_level_two
  have hne' : (ULift.up j₁ : ULift.{u} (Fin m)) ≠ ULift.up j₂ := fun hc =>
    kernel_nonzero (congrArg ULift.down hc)
  exact unit_in_ideal_from_derivations I _ _ h a b
    (integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin m)) B (ULift.up j₁))
    (integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin m)) B (ULift.up j₂))
    hh ha.symm hb.symm
    (integral_closure_kahler_differential.kaehler_differential_derivation_diagonal k (ULift.{u} (Fin m)) B (ULift.up j₁))
    (integral_closure_kahler_differential.kaehler_differential_derivation_off_diagonal k (ULift.{u} (Fin m)) B _ _ hne')
    (integral_closure_kahler_differential.kaehler_differential_derivation_off_diagonal k (ULift.{u} (Fin m)) B _ _ hne'.symm)
    (integral_closure_kahler_differential.kaehler_differential_derivation_diagonal k (ULift.{u} (Fin m)) B (ULift.up j₂))

private theorem ideal_well_defined_on_opens {X : Scheme.{u}} (D : X.IdealSheafData)
    (W₁ W₂ : X.affineOpens) (hW : (W₁ : X.Opens) = (W₂ : X.Opens))
    (h : D.ideal W₁ = ⊥) : D.ideal W₂ = ⊥ := by
  obtain rfl : W₁ = W₂ := Subtype.ext hW
  exact h

private theorem principal_ideal_well_defined {X : Scheme.{u}} (D : X.IdealSheafData)
    (W₁ W₂ : X.affineOpens) (hW : (W₁ : X.Opens) = (W₂ : X.Opens))
    (h : ∃ f, D.ideal W₂ = Ideal.span ({f} : Set Γ(X, (W₂ : X.Opens)))) :
    ∃ f, D.ideal W₁ = Ideal.span ({f} : Set Γ(X, (W₁ : X.Opens))) := by
  obtain rfl : W₁ = W₂ := Subtype.ext hW
  exact h

theorem support_local_description {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (D : X.IdealSheafData) (hD : ideal_sheaf_smooth_over_field p D) (x : X) (hx : x ∈ D.support) :
    ∃ (U : X.Opens) (m : ℕ) (c : tale_chart_data p U m) (j : Fin m),
      x ∈ U ∧ ideal_sheaf_data_restrict D U = c.pullback_ideal ({j} : Finset (Fin m)) := by
  rw [ideal_sheaf_smooth_over_field_iff] at hD
  obtain ⟨h_locally_principal_4, eval_homogeneous_scaling_integral_nullstellensatz⟩ := hD
  have : AlgebraicGeometry.Smooth (D.subschemeι ≫ p) := eval_homogeneous_scaling_integral_nullstellensatz
  obtain ⟨U, m, c, S, hxU, hU, h_mul_le_11⟩ := smooth_ideal_sheaf_local_generator p D x hx
  have h_ideal_vanishes : D.ideal ⟨U, hU⟩ = Ideal.span (c.coeff_in_W_of_sum_mem '' (S : Set (Fin m))) :=
    c.ideal_sheaf_data_span hU D S h_mul_le_11
  obtain ⟨V, f, hxV, h_exists_32, trans_basis_struct⟩ := h_locally_principal_4 x
  obtain ⟨g, g', hgg', hxg⟩ := exists_basicOpen_le_affine_inter hU V.2 x ⟨hxU, hxV⟩
  have affine_open_image : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have h_ideal_map : Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
      (D.ideal ⟨U, hU⟩) = D.ideal ⟨X.basicOpen g, affine_open_image⟩ :=
    D.map_ideal_basicOpen ⟨U, hU⟩ g
  have h_deformation : D.ideal ⟨X.basicOpen g, affine_open_image⟩ =
      Ideal.span ((fun j : Fin m =>
        (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (c.coeff_in_W_of_sum_mem j)) ''
          (S : Set (Fin m))) := by
    rw [← h_ideal_map, h_ideal_vanishes, Ideal.map_span, ← Set.image_comp]
    rfl
  have x_in_basic_open : x ∈ X.basicOpen g' := hgg' ▸ hxg
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := D.map_ideal_basicOpen V g'
  rw [trans_basis_struct, Ideal.map_span, Set.image_singleton] at map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
  have nonempty_set : S.Nonempty := by
    rcases Finset.eq_empty_or_nonempty S with rfl | kernel_nonzero
    · exfalso
      have h0 : D.ideal ⟨X.basicOpen g, affine_open_image⟩ = ⊥ := by
        rw [h_deformation]; simp
      have k_nonneg_2 : D.ideal (X.affineBasicOpen g') = ⊥ :=
        ideal_well_defined_on_opens D ⟨X.basicOpen g, affine_open_image⟩ (X.affineBasicOpen g') hgg' h0
      have hfzero := Ideal.span_singleton_eq_bot.mp (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions.trans k_nonneg_2)
      have h_is_localization_4 : IsLocalization.Away g' Γ(X, X.basicOpen g') :=
        V.2.isLocalization_basicOpen g'
      have bilinear_form_add_left_pointwise_product_bilinear_shift : algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g') f = 0 := hfzero
      obtain ⟨cc, hcc⟩ :=
        (IsLocalization.eq_iff_exists (Submonoid.powers g')
          Γ(X, X.basicOpen g')).mp (show
            algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g') f =
              algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g') 0 by
            rw [bilinear_form_add_left_pointwise_product_bilinear_shift, map_zero])
      have hz : (cc : Γ(X, (V : X.Opens))) = 0 :=
        (mem_nonZeroDivisors_iff.mp h_exists_32).2 _ (by rw [hcc, mul_zero])
      have hunit : IsUnit (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen g')
          (cc : Γ(X, (V : X.Opens)))) :=
        IsLocalization.map_units Γ(X, X.basicOpen g') cc
      rw [hz, map_zero] at hunit
      have height_zero_one_bound : (0 : Γ(X, X.basicOpen g')) = 1 := isUnit_zero_iff.mp hunit
      have eval_sum_result : (0 : X.presheaf.stalk x) = 1 := by
        have hq := congrArg (X.presheaf.germ (X.basicOpen g') x x_in_basic_open).hom height_zero_one_bound
        rwa [map_zero, map_one] at hq
      exact zero_ne_one eval_sum_result
    · exact kernel_nonzero
  have h_card_eq_degree : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂
    by_contra kernel_nonzero
    obtain ⟨h, hI⟩ : ∃ h, D.ideal ⟨X.basicOpen g, affine_open_image⟩ =
        Ideal.span ({h} : Set Γ(X, X.basicOpen g)) :=
      principal_ideal_well_defined D ⟨X.basicOpen g, affine_open_image⟩ (X.affineBasicOpen g') hgg'
        ⟨_, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions.symm⟩
    let alg_instance_8 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g) :=
      (((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom).comp c.away_localization_ring_hom).toAlgebra
    let algebra_inst : Algebra k Γ(X, X.basicOpen g) :=
      ((((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom).comp c.away_localization_ring_hom).comp
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)).toAlgebra
    have h_scalar_tower : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k)
        Γ(X, X.basicOpen g) :=
      IsScalarTower.of_algebraMap_eq fun _ => by
        rw [MvPolynomial.algebraMap_eq]
        rfl
    let mv_poly_alg_2 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
    have formally_etale_poly : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
      c.chart_algebra_formally_etale hU
    have scalar_tower_instance_4 : IsScalarTower (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)
        Γ(X, X.basicOpen g) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h_is_localization_2 : IsLocalization.Away g Γ(X, X.basicOpen g) := hU.isLocalization_basicOpen g
    have formally_etale_5 : Algebra.FormallyEtale Γ(X, U) Γ(X, X.basicOpen g) :=
      Algebra.FormallyEtale.of_isLocalization (Submonoid.powers g)
    have h_formally_etale_8 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k)
        Γ(X, X.basicOpen g) :=
      Algebra.FormallyEtale.comp (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)
        Γ(X, X.basicOpen g)
    have hypothesis_name : ∀ j : Fin m,
        integral_closure_kahler_differential.coeff_in_W_of_sum_mem k (ULift.{u} (Fin m)) Γ(X, X.basicOpen g) (ULift.up j) =
          (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (c.coeff_in_W_of_sum_mem j) := by
      intro j
      rw [integral_closure_kahler_differential.eq_algebraMap_X]
      show (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
          (c.away_localization_ring_hom (MvPolynomial.X (ULift.up j))) = _
      rw [c.eval_ring_hom_X_maps_to_coord]
    have hm1 : integral_closure_kahler_differential.coeff_in_W_of_sum_mem k (ULift.{u} (Fin m)) Γ(X, X.basicOpen g) (ULift.up j₁) ∈
        D.ideal ⟨X.basicOpen g, affine_open_image⟩ := by
      rw [hypothesis_name, h_deformation]
      exact Ideal.subset_span ⟨j₁, hj₁, rfl⟩
    have exponential_inverse_for_level_two : integral_closure_kahler_differential.coeff_in_W_of_sum_mem k (ULift.{u} (Fin m)) Γ(X, X.basicOpen g) (ULift.up j₂) ∈
        D.ideal ⟨X.basicOpen g, affine_open_image⟩ := by
      rw [hypothesis_name, h_deformation]
      exact Ideal.subset_span ⟨j₂, hj₂, rfl⟩
    have house_one_le_one_house_function_and_theta_polynomials : (1 : Γ(X, X.basicOpen g)) ∈ D.ideal ⟨X.basicOpen g, affine_open_image⟩ :=
      unit_in_ideal_formally_etale (D.ideal ⟨X.basicOpen g, affine_open_image⟩) h hI j₁ j₂ kernel_nonzero hm1 exponential_inverse_for_level_two
    have htop : D.ideal ⟨X.basicOpen g, affine_open_image⟩ = ⊤ := (Ideal.eq_top_iff_one _).mpr house_one_le_one_house_function_and_theta_polynomials
    have hle := ideal_sheaf_support_ideal_containment D affine_open_image hxg hx
    rw [htop] at hle
    exact (affine_open_image.primeIdealOf ⟨x, hxg⟩).isPrime.ne_top (top_le_iff.mp hle)
  obtain ⟨j, hj⟩ :=
    Finset.card_eq_one.mp
      (le_antisymm (Finset.card_le_one.mpr h_card_eq_degree) (Finset.card_pos.mpr nonempty_set))
  exact ⟨U, m, c, j, hxU, by rw [h_mul_le_11, hj]⟩

theorem singleton_support {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (D : X.IdealSheafData) (hD : ideal_sheaf_smooth_over_field p D) :
    tale_covering_condition p [D] := by
  rw [tale_covering_condition_iff]
  refine ⟨?_, fun x => ?_⟩
  · intro D' hD'
    simp only [List.mem_singleton] at hD'
    subst hD'
    exact hD
  · by_cases hx : x ∈ D.support
    · obtain ⟨U, m, c, j, hxU, h_mul_le_11⟩ :=
        support_local_description p D hD x hx
      refine ⟨U, hxU, m, c, fun _ => some j, ?_, ?_, ?_⟩
      · intro i hi i' hi' t _ _
        simp only [List.length_singleton] at hi hi'
        omega
      · intro i hi hnone
        simp at hnone
      · intro i hi t ht
        have main_theorem_conjugation_vanishing : t = j := (Option.some.inj ht).symm
        subst main_theorem_conjugation_vanishing
        have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i = 0 := by
          simp only [List.length_singleton] at hi
          omega
        subst kernel_preservation_bounded_height_polynomials_and_eigenform_exi
        simpa using h_mul_le_11
    · obtain ⟨U, m, hxU, hUW, h_affine_open_5, hc⟩ :=
        smooth_point_has_local_etale_chart_in_given_open p x
          (⟨((D.support : Set X))ᶜ, D.support.2.isOpen_compl⟩ : X.Opens) hx
      obtain ⟨c⟩ := hc
      have hbot : (D.comap U.ι).support = ⊥ := by
        rw [Scheme.IdealSheafData.support_comap]
        refine le_antisymm ?_ bot_le
        intro y hy
        have h1 : U.ι.base y ∈ D.support := hy
        have h2 : U.ι.base y ∈ (U : Set ↥X) := by
          rw [← Scheme.Opens.range_ι U]
          exact Set.mem_range_self y
        exact absurd h1 (hUW h2)
      have htop : ideal_sheaf_data_restrict D U = ⊤ := by
        rw [ideal_sheaf_data_restrict_eq_comap]
        exact (Scheme.IdealSheafData.support_eq_bot_iff _).mp hbot
      refine ⟨U, hxU, m, c, fun _ => none, ?_, ?_, ?_⟩
      · intro i hi i' hi' t ht _
        simp at ht
      · intro i hi _
        have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i = 0 := by
          simp only [List.length_singleton] at hi
          omega
        subst kernel_preservation_bounded_height_polynomials_and_eigenform_exi
        simpa using htop
      · intro i hi t ht
        simp at ht

end ideal_sheaf_smooth_resolution
