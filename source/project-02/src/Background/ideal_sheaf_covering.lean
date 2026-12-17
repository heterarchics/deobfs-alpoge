import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.scheme_ideal_coprod
import Background.difference_ideal_sheaf
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.lifted_chart_cover
import Background.scheme_presheaf_morphism
import Background.smooth_composition_preserved
import Background.chart_restrict_ideal
import Background.ideal_sheaf_operations
import Background.variable_ideal_rees_algebra
import Background.smooth_subscheme_covering
import Background.affine_space_evaluation
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_support_2
import Background.det_ideal_kahler
import Background.affine_scheme_ideal_maps
import Background.ideal_sheaf_scheme_properties
import Background.ideal_sheaf_support_7
import Background.ideal_order_pullback_bound
import Background.scheme_structure_morphism
import Background.ideal_sheaf_localization_3
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_power_iteration
import Background.kaehler_differential_scheme
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ideal_sheaf_smooth_resolution

section wit_polynomial_condition

variable (k : Type u) [Field k] {P₁ : Scheme.{u}} (q : P₁ ⟶ Spec (CommRingCat.of k))
  [LocallyOfFiniteType q]

def local_covering_condition_ideal_sheaf_smooth_resolution (A₁ : P₁.IdealSheafData) (m : ℕ) (H₁ : P₁.IdealSheafData) (x : P₁) : Prop :=
  ∃ U : P₁.Opens, IsAffineOpen U ∧ x ∈ U ∧
    ((Disjoint (ideal_sheaf_vanishing_set A₁ m) (U : Set ↥P₁) ∧ ideal_sheaf_data_restrict H₁ U = ⊤) ∨
      (∃ (n : ℕ) (c : tale_chart_data q U n) (j : Fin n),
        ideal_sheaf_data_restrict H₁ U = c.pullback_ideal {j} ∧ local_condition_on_chart k q A₁ m c j))

theorem covering_iff_pointwise (A₁ : P₁.IdealSheafData) (m : ℕ)
    (H₁ : P₁.IdealSheafData) :
    ideal_sheaf_local_covering_condition k q A₁ m H₁ ↔ ∀ x : P₁, local_covering_condition_ideal_sheaf_smooth_resolution k q A₁ m H₁ x :=
  Iff.rfl

end wit_polynomial_condition

section Transport

private theorem ideal_sheaf_data_ext {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : ∀ V : Y.affineOpens, A.ideal V = B.ideal V) : A = B :=
  Scheme.IdealSheafData.ext (funext h)

private theorem ideal_sheaf_mul_le_right_ideal_sheaf_smooth_resolution_2 {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I * J ≤ J := by
  rw [ideal_sheaf_le_iff_pointwise]
  intro x
  rw [stalk_map_mul]
  exact Ideal.mul_le.2 fun r _ s hs => Ideal.mul_mem_left _ _ hs

private theorem ideal_sheaf_mul_le_left_ideal_sheaf_smooth_resolution_2 {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I * J ≤ I := by
  rw [ideal_sheaf_le_iff_pointwise]
  intro x
  rw [stalk_map_mul]
  exact Ideal.mul_le.2 fun r hr s _ => Ideal.mul_mem_right _ _ hr

private theorem ideal_sheaf_restriction_monotone {X : Scheme.{u}} {I J : X.IdealSheafData}
    {U V : X.Opens} (hVU : V ≤ U) (h : ideal_sheaf_data_restrict I U ≤ ideal_sheaf_data_restrict J U) :
    ideal_sheaf_data_restrict I V ≤ ideal_sheaf_data_restrict J V := by
  have hI : ∀ K : X.IdealSheafData,
      ideal_sheaf_data_restrict K V = (ideal_sheaf_data_restrict K U).comap (X.homOfLE hVU) := by
    intro K
    rw [ideal_sheaf_data_restrict_eq_comap, ideal_sheaf_data_restrict_eq_comap, ← Scheme.IdealSheafData.comap_comp,
      Scheme.homOfLE_ι]
  rw [hI I, hI J]
  exact Scheme.IdealSheafData.comap_mono _ h

private theorem ideal_sheaf_quotient_trivial {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    (hqc : QuasiCompact (difference_morphism F T)) (hF : F = ⊤) :
    difference_ideal_sheaf F T = T := by
  have := hqc
  refine ideal_sheaf_data_ext (fun V => ?_)
  refine colon_ideal_eq_T_of_unit F T V 1 ?_ isUnit_one
  rw [hF]
  simp

private theorem comap_ideal_sheaf_agreement {P P₁ : Scheme.{u}} (π : P₁ ⟶ P)
    (Z H : P.IdealSheafData) [QuasiCompact (complement_support_inclusion_morphism π Z H)] (V : P.Opens)
    (h_bound_59 : Z.comap ((π ⁻¹ᵁ V).ι ≫ π) = ⊤) :
    ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z H) (π ⁻¹ᵁ V) = ideal_sheaf_data_restrict (H.comap π) (π ⁻¹ᵁ V) := by
  have hqc : QuasiCompact (difference_morphism (Z.comap ((π ⁻¹ᵁ V).ι ≫ π))
      (H.comap ((π ⁻¹ᵁ V).ι ≫ π))) := by
    rw [← difference_commutes_with_comap]
    exact quasi_compact_colon_ideal_open π Z H (π ⁻¹ᵁ V)
  have h_t_mem_invariant : ideal_sheaf_data_ker_of_morphism ((π ⁻¹ᵁ V).ι ≫ π) Z H = H.comap ((π ⁻¹ᵁ V).ι ≫ π) := by
    rw [difference_ideal_commutes_with_comap]
    exact ideal_sheaf_quotient_trivial _ _ hqc h_bound_59
  rw [pushforward_restrict_open π Z H (π ⁻¹ᵁ V), h_t_mem_invariant, ideal_sheaf_data_restrict_eq_comap,
    Scheme.IdealSheafData.comap_comp]

private noncomputable def atlas_chart_comap {P P₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : P ⟶ Spec (CommRingCat.of k)} (π : P₁ ⟶ P) {V : P.Opens} {n : ℕ}
    (c : tale_chart_data p V n) [IsIso (π ∣_ V)] : tale_chart_data (π ≫ p) (π ⁻¹ᵁ V) n where
  map := (π ∣_ V) ≫ c.map
  tale_chart_commute := by
    rw [Category.assoc, c.tale_chart_commute, ← Category.assoc, morphismRestrict_ι, Category.assoc]
  etale_map := by
    have := c.etale_map
    infer_instance

private theorem atlas_chart_comap_sections {P P₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : P ⟶ Spec (CommRingCat.of k)} (π : P₁ ⟶ P) {V : P.Opens} {n : ℕ}
    (c : tale_chart_data p V n) [IsIso (π ∣_ V)] (T : Finset (Fin n)) :
    (atlas_chart_comap π c).pullback_ideal T = (c.pullback_ideal T).comap (π ∣_ V) := by
  rw [tale_chart_data.pullback_ideal_eq, tale_chart_data.pullback_ideal_eq]
  show (coordinate_ideal_sheaf_data k n T).comap ((π ∣_ V) ≫ c.map) = _
  rw [Scheme.IdealSheafData.comap_comp]

private theorem smooth_local_structure {k : Type u} [Field k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    [AlgebraicGeometry.Smooth p] (A : X.IdealSheafData) (μ : ℕ) (H : X.IdealSheafData)
    (hH : ideal_sheaf_local_covering_condition k p A μ H) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : tale_chart_data p U n),
      ideal_sheaf_data_restrict H U = ⊤ ∨ ∃ j, ideal_sheaf_data_restrict H U = c.pullback_ideal {j} := by
  obtain ⟨U, hU, hxU, p_j_eq_two_false⟩ := hH x
  rcases p_j_eq_two_false with ⟨-, htop⟩ | ⟨n, c, j, h_sub_map_le_sub, -⟩
  · obtain ⟨V, h_product_ne_bot, hxV, hVU, h_affine_open_4, ⟨base_exp_two_b_pow_b⟩⟩ := smooth_point_has_local_etale_chart_in_given_open p x U hxU
    exact ⟨V, hxV, h_product_ne_bot, base_exp_two_b_pow_b, Or.inl (section_top_restriction_top H hVU htop)⟩
  · exact ⟨U, hxU, n, c, Or.inr ⟨j, h_sub_map_le_sub⟩⟩

private theorem smooth_implies_resolution {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]
    (A : X.IdealSheafData) (μ : ℕ) (H : X.IdealSheafData)
    (hH : ideal_sheaf_local_covering_condition k p A μ H) :
    tale_covering_condition p [H] := by
  rw [tale_covering_condition_iff]
  constructor
  · intro D hD
    simp only [List.mem_singleton] at hD
    subst hD
    exact ideal_sheaf_data_property_from_local_condition D
      (fun x => smooth_local_structure p A μ D hH x)
  · intro x
    refine intro_2 ?_
    obtain ⟨U, hxU, n, c, p_j_eq_two_false⟩ := smooth_local_structure p A μ H hH x
    rcases p_j_eq_two_false with htop | ⟨j, hj⟩
    · refine ⟨U, hxU, n, c, (fun _ => none), ?_, ?_, ?_⟩
      · intro i _ i' _ t h1 _
        simp at h1
      · intro i hi _
        have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i = 0 := Nat.lt_one_iff.mp hi
        subst kernel_preservation_bounded_height_polynomials_and_eigenform_exi
        simpa using htop
      · intro i _ t h
        simp at h
    · refine ⟨U, hxU, n, c, (fun i => match i with | 0 => some j | _ => none), ?_, ?_, ?_⟩
      · intro i hi i' hi' t _ _
        have e1 : i = 0 := Nat.lt_one_iff.mp hi
        have e2 : i' = 0 := Nat.lt_one_iff.mp hi'
        omega
      · intro i hi h
        have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i = 0 := Nat.lt_one_iff.mp hi
        subst kernel_preservation_bounded_height_polynomials_and_eigenform_exi
        exact absurd (show (some j : Option (Fin n)) = none from h) (by simp)
      · intro i hi t h
        have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i = 0 := Nat.lt_one_iff.mp hi
        subst kernel_preservation_bounded_height_polynomials_and_eigenform_exi
        have j_plus_one_le_t : j = t := Option.some.inj (show (some j : Option (Fin n)) = some t from h)
        subst j_plus_one_le_t
        simpa using hj

theorem comap_power_ideal_bound (k : Type u) [Field k] [CharZero k] {P P₁ : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (π : P₁ ⟶ P) [IsLocallyNoetherian P₁] [AlgebraicGeometry.Smooth (π ≫ p)]
    [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData) (E : List P.IdealSheafData)
    (morphism_evaluation_at_points : locally_generated_by_chart p Z E) (hπ : normalized_blowup π Z) (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData)
    (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (pred_trace : ideal_sheaf_data_comap π Z ^ μ * A₁ = A.comap π) :
    (iterate_ideal_sheaf_op k p A μ).comap π ≤
      ideal_sheaf_data_comap π Z * iterate_ideal_sheaf_op k (π ≫ p) A₁ μ := by
  have hA1 : integral_closure_ideal_ideal_sheaf_smooth_resolution π Z A μ hπ hA = A₁ :=
    (integral_closure_unique π Z A μ hπ hA A₁ pred_trace).symm
  have h : (iterated_integral_closure k p (μ - 1) A).comap π ≤
      ideal_sheaf_data_comap π Z ^ (μ - (μ - 1)) *
        iterated_integral_closure k (π ≫ p) (μ - 1) (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z A μ hπ hA) :=
    smooth_composition_under_vanishing_conditions k p π Z E morphism_evaluation_at_points hπ A μ hA (μ - 1)
      (Nat.sub_le μ 1)
  rw [hA1] at h
  have hμ1 : μ - (μ - 1) = 1 := by omega
  rw [hμ1, pow_one] at h
  rw [iterate_ideal_sheaf_op_unfold, iterate_ideal_sheaf_op_unfold]
  exact h

theorem support_map_preservation (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (morphism_evaluation_at_points : locally_generated_by_chart p Z E) (hπ : normalized_blowup π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (pred_trace : ideal_sheaf_data_comap π Z ^ μ * A₁ = A.comap π) (y : P₁) (hy : y ∈ ideal_sheaf_vanishing_set A₁ μ) :
    π.base y ∈ ideal_sheaf_vanishing_set A μ := by
  by_contra hcon
  have hsucc : μ - 1 + 1 = μ := by omega
  have hz : ideal_sheaf_order A (π.base y) ≤ ((μ - 1 : ℕ) : ℕ∞) := by
    rw [order_function_le_iff_notin, hsucc]
    exact hcon
  have hA' : A ≤ Z ^ (μ - 1) := by
    refine le_trans hA ?_
    have house_pow_le_pow_house : Z ^ μ = Z ^ (μ - 1) * Z := by
      rw [← pow_succ]
      congr 1
      omega
    rw [house_pow_le_pow_house]
    exact ideal_sheaf_mul_le_left_ideal_sheaf_smooth_resolution_2 _ _
  have subalgebra_le_e : ideal_sheaf_data_comap π Z * A₁ = integral_closure_ideal_ideal_sheaf_smooth_resolution π Z A (μ - 1) hπ hA' := by
    refine integral_closure_unique π Z A (μ - 1) hπ hA' _ ?_
    calc ideal_sheaf_data_comap π Z ^ (μ - 1) * (ideal_sheaf_data_comap π Z * A₁)
        = ideal_sheaf_data_comap π Z ^ (μ - 1 + 1) * A₁ := by rw [pow_succ, mul_assoc]
      _ = A.comap π := by rw [hsucc]; exact pred_trace
  have h1 := order_bound_pullback k p π Z E morphism_evaluation_at_points hπ A (μ - 1) hA' (π.base y) hz y rfl
  rw [← subalgebra_le_e] at h1
  have hle : ideal_sheaf_data_comap π Z * A₁ ≤ A₁ := ideal_sheaf_mul_le_right_ideal_sheaf_smooth_resolution_2 _ _
  have h2 : ideal_sheaf_order A₁ y ≤ ((μ - 1 : ℕ) : ℕ∞) := le_trans (ideal_sheaf_order_antitone hle y) h1
  rw [order_function_le_iff_notin, hsucc] at h2
  exact h2 hy

theorem covering_implies_ideal_bound (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (Z : P.IdealSheafData) (E : List P.IdealSheafData)
    (morphism_evaluation_at_points : locally_generated_by_chart p Z E) (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hsupp : (Z.support : Set ↥P) ⊆ ideal_sheaf_vanishing_set A μ) (H : P.IdealSheafData)
    (hH : ideal_sheaf_local_covering_condition k p A μ H) :
    H ≤ Z := by
  have h1 : (Z.support : Set ↥P) ⊆ (H.support : Set ↥P) :=
    hsupp.trans (hH.support_subset_of_relation hμ)
  have h2 : (Z.support : Set ↥P) ⊆ ideal_sheaf_vanishing_set H 1 := by
    intro x hx
    rw [ideal_sheaf_vanishing_one_iff_support]
    exact h1 hx
  have h3 := smooth_ideal_power_from_list p Z H E morphism_evaluation_at_points 1 h2
  rwa [pow_one] at h3

theorem local_covering_pullback (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (morphism_evaluation_at_points : locally_generated_by_chart p Z E) (hπ : normalized_blowup π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (pred_trace : ideal_sheaf_data_comap π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (complement_support_inclusion_morphism π Z H)] {U' : P.Opens} (hU' : IsAffineOpen U')
    {m : ℕ} (c : tale_chart_data p U' m) (S : Finset (Fin m)) (j₀ : Fin m) (sieve_bound : j₀ ∈ S)
    (hZU : ideal_sheaf_data_restrict Z U' = c.pullback_ideal S)
    (h_sub_map_le_sub : ideal_sheaf_data_restrict H U' = c.pullback_ideal {j₀})
    (hypothesis_name : c.mv_polynomial_var_image j₀ ∈ (iterate_ideal_sheaf_op k p A μ).ideal ⟨U', hU'⟩)
    (x₁ : P₁) (hx₁ : x₁ ∈ π ⁻¹ᵁ U') :
    local_covering_condition_ideal_sheaf_smooth_resolution k (π ≫ p) A₁ μ (ideal_sheaf_data_ker_of_morphism π Z H) x₁ := by
  classical
  obtain ⟨s, hs, h_x_one_2⟩ := chosen_lifted_charts_cover π c S hπ hZU x₁ hx₁
  set B := choose_lifted_chart π c S hπ hZU s hs with b_def
  obtain ⟨V, _, hxV, h_third_2, h_affine_open_4, -⟩ :=
    smooth_point_has_local_etale_chart_in_given_open (π ≫ p) x₁ B.domain h_x_one_2
  have hE : ideal_sheaf_data_restrict (ideal_sheaf_data_comap π Z) B.domain = B.local_deriv_bound.pullback_ideal {s} :=
    B.comap_domain_singleton Z hs hZU
  have h_locally_principal_4 : locally_principal_ideal (B.local_deriv_bound.pullback_ideal {s}) := by
    refine ideal_sheaf_data_local_condition_implies_global (p := B.domain.ι ≫ (π ≫ p)) _ (fun x => ?_)
    exact ⟨⊤, trivial, m, B.local_deriv_bound.chart_restrict_ideal_sheaf_smooth_resolution_2 ⊤,
      Or.inr ⟨s, B.local_deriv_bound.chart_restrict_index_commute ⊤ {s}⟩⟩
  have key : ideal_sheaf_data_restrict (H.comap π) B.domain ≤
      B.local_deriv_bound.pullback_ideal {s} * ideal_sheaf_data_restrict (iterate_ideal_sheaf_op k (π ≫ p) A₁ μ) B.domain := by
    have h1 : ideal_sheaf_data_restrict (H.comap π) B.domain
        ≤ ideal_sheaf_data_restrict ((iterate_ideal_sheaf_op k p A μ).comap π) B.domain := by
      rw [B.comap_domain_eq_comap_resLE H, B.comap_domain_eq_comap_resLE (iterate_ideal_sheaf_op k p A μ)]
      refine Scheme.IdealSheafData.comap_mono _ ?_
      rw [h_sub_map_le_sub]
      exact (ideal_membership_iff_section_in_ideal k p hU' c j₀
        (iterate_ideal_sheaf_op k p A μ)).2 hypothesis_name
    have h2 : ideal_sheaf_data_restrict ((iterate_ideal_sheaf_op k p A μ).comap π) B.domain ≤
        ideal_sheaf_data_restrict (ideal_sheaf_data_comap π Z * iterate_ideal_sheaf_op k (π ≫ p) A₁ μ) B.domain :=
      Scheme.IdealSheafData.comap_mono _
        (comap_power_ideal_bound k p π Z E morphism_evaluation_at_points hπ A A₁ μ hμ hA pred_trace)
    have hmul : ideal_sheaf_data_restrict (ideal_sheaf_data_comap π Z * iterate_ideal_sheaf_op k (π ≫ p) A₁ μ) B.domain =
        ideal_sheaf_data_restrict (ideal_sheaf_data_comap π Z) B.domain *
          ideal_sheaf_data_restrict (iterate_ideal_sheaf_op k (π ≫ p) A₁ μ) B.domain :=
      Scheme.IdealSheafData.comap_mul _ _ _
    rw [hmul, hE] at h2
    exact h1.trans h2
  by_cases hj : j₀ = s
  · have ideal_sheaf_restrict_eq : ideal_sheaf_data_restrict H U' = c.pullback_ideal {s} := by rw [h_sub_map_le_sub, hj]
    have hcomap : ideal_sheaf_data_restrict (H.comap π) B.domain = B.local_deriv_bound.pullback_ideal {s} :=
      B.comap_domain_eq_singleton H ideal_sheaf_restrict_eq
    have hST : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z H) B.domain        = ⊤ :=
      B.ideal_sheaf_map_domain_eq_top Z H hs hZU ideal_sheaf_restrict_eq
    have htop : ideal_sheaf_data_restrict (iterate_ideal_sheaf_op k (π ≫ p) A₁ μ)       B.domain = ⊤ := by
      refine top_le_iff.1 (h_locally_principal_4.ideal_sheaf_mul_cancellation_le ?_)
      rw [Scheme.IdealSheafData.mul_top]
      exact le_trans (le_of_eq hcomap.symm) key
    have hdisj : Disjoint (ideal_sheaf_vanishing_set A₁ μ) ((V : Set ↥P₁)) := by
      rw [Set.disjoint_left]
      intro x hxc hxV
      have hx1 : x ∈ (iterate_ideal_sheaf_op k (π ≫ p) A₁ μ).support  :=
        vanishing_locus_subset_support k (π ≫ p)                              A₁ hμ hxc
      exact support_avoid_open_with_trivial_ideal _ B.domain                         htop x (h_third_2 hxV) hx1
    exact ⟨V, h_affine_open_4, hxV, Or.inl ⟨hdisj, section_top_restriction_top     _ h_third_2 hST⟩⟩
  · have hcomap : ideal_sheaf_data_restrict (H.comap π) B.domain =
        B.local_deriv_bound.pullback_ideal {j₀} * B.local_deriv_bound.pullback_ideal {s} :=
      B.comap_domain_product H j₀ sieve_bound hj h_sub_map_le_sub
    have hST : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z H) B.domain = B.local_deriv_bound.pullback_ideal {j₀} :=
      B.blowup_ideal_sheaf_compat Z H hs hZU j₀ sieve_bound hj h_sub_map_le_sub
    have unitary_inverse_product : B.local_deriv_bound.pullback_ideal {j₀} ≤
        ideal_sheaf_data_restrict (iterate_ideal_sheaf_op k (π ≫ p) A₁ μ) B.domain := by
      refine h_locally_principal_4.ideal_sheaf_mul_cancellation_le ?_
      rw [mul_comm (B.local_deriv_bound.pullback_ideal {s}) (B.local_deriv_bound.pullback_ideal {j₀})]
      exact le_trans (le_of_eq hcomap.symm) key
    have h_ideal_eq_4 : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z H) V =
        (B.local_deriv_bound.restrict_embedding_to_smaller_subalgebra h_third_2).pullback_ideal {j₀} :=
      section_restriction_compat h_third_2 B.local_deriv_bound (ideal_sheaf_data_ker_of_morphism π Z H) {j₀} hST
    refine ⟨V, h_affine_open_4, hxV, Or.inr ⟨m, B.local_deriv_bound.restrict_embedding_to_smaller_subalgebra h_third_2, j₀, h_ideal_eq_4, ?_⟩⟩
    show (B.local_deriv_bound.restrict_embedding_to_smaller_subalgebra h_third_2).pullback_ideal {j₀} ≤
      ideal_sheaf_data_restrict (iterate_ideal_sheaf_op k (π ≫ p) A₁ μ) V
    have h4 : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z H) B.domain ≤
        ideal_sheaf_data_restrict (iterate_ideal_sheaf_op k (π ≫ p) A₁ μ) B.domain := by
      rw [hST]; exact unitary_inverse_product
    have h5 := ideal_sheaf_restriction_monotone h_third_2 h4
    rw [← h_ideal_eq_4]
    exact h5

theorem pullback_smooth_pointwise_support (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (morphism_evaluation_at_points : locally_generated_by_chart p Z E) (hπ : normalized_blowup π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hsupp : (Z.support : Set ↥P) ⊆ ideal_sheaf_vanishing_set A μ) (hA : A ≤ Z ^ μ)
    (pred_trace : ideal_sheaf_data_comap π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (complement_support_inclusion_morphism π Z H)]
    (hH : ideal_sheaf_local_covering_condition k p A μ H) (x₁ : P₁) (hx₁ : π.base x₁ ∈ Z.support) :
    local_covering_condition_ideal_sheaf_smooth_resolution k (π ≫ p) A₁ μ (ideal_sheaf_data_ker_of_morphism π Z H) x₁ := by
  classical
  have h_z_in_analytic : π.base x₁ ∈ ideal_sheaf_vanishing_set A μ := hsupp hx₁
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    smooth_subscheme_of Z E morphism_evaluation_at_points
  have locally_generated_2 : locally_generated_by_chart p Z ([] : List P.IdealSheafData) := smooth_ideal_sheaf_base_case p Z
  have h_intro_var_35 : H ≤ Z := covering_implies_ideal_bound k p Z E morphism_evaluation_at_points A μ hμ hsupp H hH
  have h_regular_embedding_2 : tale_covering_condition p (H :: ([] : List P.IdealSheafData)) :=
    smooth_implies_resolution p A μ H hH
  obtain ⟨U, hU, h_mem_u, m, c, approximation_step_frobenius_approximation_convergence, S, m', c', ring_int_embedding, extend_indexed_option, hZU, h_sub_map_le_sub, almost_every, _, coord_compatible, hj0⟩ :=
    exists_coordinate_decomposition p Z H [] h_regular_embedding_2 locally_generated_2 h_intro_var_35 (π.base x₁) hx₁
  have tensor_lsmul_in_ideal_2 : ∀ i ∈ S, c.mv_polynomial_var_image i ∈ (hU.primeIdealOf ⟨π.base x₁, h_mem_u⟩).asIdeal := by
    intro i hi
    have h1 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.mv_polynomial_var_image '' (S : Set (Fin m))) :=
      c.ideal_sheaf_data_span hU Z S hZU
    have h2 : c.mv_polynomial_var_image i ∈ Z.ideal ⟨U, hU⟩ := by
      rw [h1]
      exact Ideal.subset_span ⟨i, hi, rfl⟩
    exact ideal_sheaf_support_ideal_containment Z hU h_mem_u hx₁ h2
  obtain ⟨a, hcoeff, j, h_mem_filter_10, haj, -⟩ :=
    smooth_ideal_sheaf_coefficient_existence p hU h_mem_u c approximation_step_frobenius_approximation_convergence S c' ring_int_embedding extend_indexed_option Z H [] hx₁ almost_every hZU h_sub_map_le_sub coord_compatible
      hj0 h_intro_var_35
  obtain ⟨V, hV, hVU, hzV, base_exp_two_b_pow_b, h_tensor_nonzero, hcj, uj_nonzero⟩ :=
    smooth_coordinate_restriction_unit p hU c h_mem_u S a j h_mem_filter_10 tensor_lsmul_in_ideal_2 haj
  have h_proper_analytic : ideal_sheaf_data_restrict Z V = base_exp_two_b_pow_b.pullback_ideal S := by
    refine ideal_sheaf_data_from_span hV base_exp_two_b_pow_b Z S ?_
    have h1 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.mv_polynomial_var_image '' (S : Set (Fin m))) :=
      c.ideal_sheaf_data_span hU Z S hZU
    have h2 := ideal_sheaf_data_restriction_span Z hU hV hVU (c.mv_polynomial_var_image '' (S : Set (Fin m))) h1
    rw [h2, Set.image_image]
    rw [← ideal_span_update_unit
      (fun i => (P.presheaf.map (homOfLE hVU).op).hom (c.mv_polynomial_var_image i)) S
      (fun i => (P.presheaf.map (homOfLE hVU).op).hom (a i)) j h_mem_filter_10 uj_nonzero]
    congr 1
    refine Set.image_congr ?_
    intro i hi
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, hcj, map_sum]
      exact Finset.sum_congr rfl (fun t _ => (map_mul _ _ _).symm)
    · rw [Function.update_of_ne hij, h_tensor_nonzero i hij]
  have special_repr_impl : ideal_sheaf_data_restrict H V = base_exp_two_b_pow_b.pullback_ideal {j} := by
    refine ideal_sheaf_data_from_span hV base_exp_two_b_pow_b H {j} ?_
    have h1 : H.ideal ⟨U, hU⟩ =
        Ideal.span (c'.mv_polynomial_var_image '' ((({ring_int_embedding} : Finset (Fin m')) : Set (Fin m')))) :=
      c'.ideal_sheaf_data_span hU H {ring_int_embedding} h_sub_map_le_sub
    have h2 := ideal_sheaf_data_restriction_span H hU hV hVU _ h1
    have house_one_le_one_house_function_and_theta_polynomials : (P.presheaf.map (homOfLE hVU).op).hom (c'.mv_polynomial_var_image ring_int_embedding) = base_exp_two_b_pow_b.mv_polynomial_var_image j := by
      rw [hcoeff, hcj]
    rw [h2]
    simp only [Finset.coe_singleton, Set.image_singleton, house_one_le_one_house_function_and_theta_polynomials]
  obtain ⟨W, hW, h_witness_141, p_j_eq_two_false⟩ := hH (π.base x₁)
  have h_restrict_le : ideal_sheaf_data_restrict H W ≤ ideal_sheaf_data_restrict (iterate_ideal_sheaf_op k p A μ) W := by
    rcases p_j_eq_two_false with ⟨hdisj, -⟩ | ⟨h_w_le_n, power_of_two_bound_approximation_framework, E_ring_hom_W_to_O, le_of_kernel, h_remainder_26⟩
    · exact absurd h_witness_141 (Set.disjoint_left.mp hdisj h_z_in_analytic)
    · rw [le_of_kernel]
      exact h_remainder_26
  obtain ⟨V', _, h_z_in_v, subspace_exists, h_v_exists_2, -⟩ :=
    smooth_point_has_local_etale_chart_in_given_open p (π.base x₁) (V ⊓ W) ⟨hzV, h_witness_141⟩
  have h_v'_property : V' ≤ V := fun y hy => (subspace_exists hy).1
  have h_v'_le_w : V' ≤ W := fun y hy => (subspace_exists hy).2
  have h_ideal_sheaf_eq : ideal_sheaf_data_restrict Z V' = (base_exp_two_b_pow_b.restrict_embedding_to_smaller_subalgebra h_v'_property).pullback_ideal S :=
    section_restriction_compat h_v'_property base_exp_two_b_pow_b Z S h_proper_analytic
  have h_restrict_eq_3 : ideal_sheaf_data_restrict H V' = (base_exp_two_b_pow_b.restrict_embedding_to_smaller_subalgebra h_v'_property).pullback_ideal {j} :=
    section_restriction_compat h_v'_property base_exp_two_b_pow_b H {j} special_repr_impl
  have tensor_in_ideal_sheaf : (base_exp_two_b_pow_b.restrict_embedding_to_smaller_subalgebra h_v'_property).mv_polynomial_var_image j ∈ (iterate_ideal_sheaf_op k p A μ).ideal ⟨V', h_v_exists_2⟩ := by
    refine (ideal_membership_iff_section_in_ideal k p h_v_exists_2 (base_exp_two_b_pow_b.restrict_embedding_to_smaller_subalgebra h_v'_property) j
      (iterate_ideal_sheaf_op k p A μ)).1 ?_
    rw [← h_restrict_eq_3]
    exact ideal_sheaf_restriction_monotone h_v'_le_w h_restrict_le
  exact local_covering_pullback k p π Z E morphism_evaluation_at_points hπ A A₁ μ hμ hA pred_trace H
    h_v_exists_2 (base_exp_two_b_pow_b.restrict_embedding_to_smaller_subalgebra h_v'_property) S j h_mem_filter_10 h_ideal_sheaf_eq h_restrict_eq_3 tensor_in_ideal_sheaf x₁ h_z_in_v

theorem pullback_smooth_pointwise_nonsupport (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (morphism_evaluation_at_points : locally_generated_by_chart p Z E) (hπ : normalized_blowup π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (pred_trace : ideal_sheaf_data_comap π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (complement_support_inclusion_morphism π Z H)]
    (hH : ideal_sheaf_local_covering_condition k p A μ H) (x₁ : P₁) (hx₁ : π.base x₁ ∉ Z.support) :
    local_covering_condition_ideal_sheaf_smooth_resolution k (π ≫ p) A₁ μ (ideal_sheaf_data_ker_of_morphism π Z H) x₁ := by
  classical
  obtain ⟨U, hU, hxU, p_j_eq_two_false⟩ := hH (π.base x₁)
  have hxc : π.base x₁ ∈ Z.support.compl := hx₁
  obtain ⟨V, _, hxV, h_approx_bound_11, h_affine_open_4, -⟩ :=
    smooth_point_has_local_etale_chart_in_given_open p (π.base x₁) (U ⊓ Z.support.compl) ⟨hxU, hxc⟩
  have hVU : V ≤ U := fun y hy => (h_approx_bound_11 hy).1
  have h_mem_preimage : x₁ ∈ π ⁻¹ᵁ V := hxV
  have h_forall_ideal_sheaf : ∀ K : P.IdealSheafData,
      ideal_sheaf_data_restrict (K.comap π) (π ⁻¹ᵁ V) = (ideal_sheaf_data_restrict K V).comap (π ∣_ V) := by
    intro K
    rw [ideal_sheaf_data_restrict_eq_comap, ideal_sheaf_data_restrict_eq_comap, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]
  have h_bound_59 : Z.comap ((π ⁻¹ᵁ V).ι ≫ π) = ⊤ := by
    rw [Scheme.IdealSheafData.comap_comp]
    refine comap_top_of_disjoint_support _ (Z.comap π) (fun y => ?_)
    show (y.1 : ↥P₁) ∉ (Z.comap π).support
    have hy : π.base y.1 ∈ V := y.2
    rw [Scheme.IdealSheafData.support_comap]
    exact (h_approx_bound_11 hy).2
  have hST : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z H) (π ⁻¹ᵁ V) =
      ideal_sheaf_data_restrict (H.comap π) (π ⁻¹ᵁ V) :=
    comap_ideal_sheaf_agreement π Z H V h_bound_59
  rcases p_j_eq_two_false with ⟨hdisj, h_disjoint_2⟩ | ⟨n, c, j₀, h_sub_map_le_sub, unitary_inverse_product⟩
  · obtain ⟨V₁, _, h_v1_prop, h_obtain_component_2, is_affine_open, -⟩ :=
      smooth_point_has_local_etale_chart_in_given_open (π ≫ p) x₁ (π ⁻¹ᵁ V) h_mem_preimage
    refine ⟨V₁, is_affine_open, h_v1_prop, Or.inl ⟨?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      intro y hy hyV
      have h1 : π.base y ∈ ideal_sheaf_vanishing_set A μ :=
        support_map_preservation k p π Z E morphism_evaluation_at_points hπ A A₁ μ hμ hA pred_trace y hy
      have h2 : π.base y ∈ V := h_obtain_component_2 hyV
      exact (Set.disjoint_left.mp hdisj h1) (hVU h2)
    · have h3 : ideal_sheaf_data_restrict (H.comap π) (π ⁻¹ᵁ V) = ⊤ :=
        ideal_sheaf_top_comap π V H (section_top_restriction_top H hVU h_disjoint_2)
      have h4 : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z H) (π ⁻¹ᵁ V) = ⊤ := by rw [hST, h3]
      exact section_top_restriction_top _ h_obtain_component_2 h4
  · have special_repr_impl : ideal_sheaf_data_restrict H V = (c.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal {j₀} :=
      section_restriction_compat hVU c H {j₀} h_sub_map_le_sub
    have h_proper_analytic : Z.comap V.ι = ⊤ := by
      refine comap_top_of_disjoint_support V.ι Z (fun y => ?_)
      show (y.1 : ↥P) ∉ Z.support
      exact (h_approx_bound_11 y.2).2
    have pi_is_iso : IsIso (π ∣_ V) := by
      have hb := hπ.restrict_embedding_to_smaller_subalgebra V
      rw [h_proper_analytic] at hb
      exact hb.is_iso_of_top_admissible
    have h_ideal_eq_4 : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z H) (π ⁻¹ᵁ V) =
        (atlas_chart_comap π (c.restrict_embedding_to_smaller_subalgebra hVU)).pullback_ideal {j₀} := by
      rw [hST, h_forall_ideal_sheaf H, special_repr_impl, atlas_chart_comap_sections]
    have h_pullback_le : (atlas_chart_comap π (c.restrict_embedding_to_smaller_subalgebra hVU)).pullback_ideal {j₀} ≤
        ideal_sheaf_data_restrict (iterate_ideal_sheaf_op k (π ≫ p) A₁ μ) (π ⁻¹ᵁ V) := by
      have h1 : ideal_sheaf_data_restrict H V ≤ ideal_sheaf_data_restrict (iterate_ideal_sheaf_op k p A μ) V := by
        refine ideal_sheaf_restriction_monotone hVU ?_
        rw [h_sub_map_le_sub]
        exact unitary_inverse_product
      have h2 : (atlas_chart_comap π (c.restrict_embedding_to_smaller_subalgebra hVU)).pullback_ideal {j₀} ≤
          ideal_sheaf_data_restrict ((iterate_ideal_sheaf_op k p A μ).comap π) (π ⁻¹ᵁ V) := by
        rw [atlas_chart_comap_sections, h_forall_ideal_sheaf (iterate_ideal_sheaf_op k p A μ), ← special_repr_impl]
        exact Scheme.IdealSheafData.comap_mono _ h1
      refine h2.trans ?_
      refine Scheme.IdealSheafData.comap_mono _ ?_
      refine le_trans (comap_power_ideal_bound k p π Z E morphism_evaluation_at_points hπ A A₁ μ hμ hA pred_trace) ?_
      exact ideal_sheaf_mul_le_right_ideal_sheaf_smooth_resolution_2 _ _
    obtain ⟨V₁, _, h_v1_prop, h_obtain_component_2, is_affine_open, -⟩ :=
      smooth_point_has_local_etale_chart_in_given_open (π ≫ p) x₁ (π ⁻¹ᵁ V) h_mem_preimage
    have h_sheaf_restrict : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z H) V₁ =
        ((atlas_chart_comap π (c.restrict_embedding_to_smaller_subalgebra hVU)).restrict_embedding_to_smaller_subalgebra h_obtain_component_2).pullback_ideal {j₀} :=
      section_restriction_compat h_obtain_component_2 (atlas_chart_comap π (c.restrict_embedding_to_smaller_subalgebra hVU))
        (ideal_sheaf_data_ker_of_morphism π Z H) {j₀} h_ideal_eq_4
    refine ⟨V₁, is_affine_open, h_v1_prop,
      Or.inr ⟨n, (atlas_chart_comap π (c.restrict_embedding_to_smaller_subalgebra hVU)).restrict_embedding_to_smaller_subalgebra h_obtain_component_2, j₀, h_sheaf_restrict, ?_⟩⟩
    show ((atlas_chart_comap π (c.restrict_embedding_to_smaller_subalgebra hVU)).restrict_embedding_to_smaller_subalgebra h_obtain_component_2).pullback_ideal {j₀} ≤
      ideal_sheaf_data_restrict (iterate_ideal_sheaf_op k (π ≫ p) A₁ μ) V₁
    have h4 : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z H) (π ⁻¹ᵁ V) ≤
        ideal_sheaf_data_restrict (iterate_ideal_sheaf_op k (π ≫ p) A₁ μ) (π ⁻¹ᵁ V) := by
      rw [h_ideal_eq_4]
      exact h_pullback_le
    have h5 := ideal_sheaf_restriction_monotone h_obtain_component_2 h4
    rw [← h_sheaf_restrict]
    exact h5

theorem pullback_smooth_global_support (k : Type u) [Field k]
    [CharZero k] {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData) (E : List P.IdealSheafData)
    (morphism_evaluation_at_points : locally_generated_by_chart p Z E) (hπ : normalized_blowup π Z) (A : P.IdealSheafData)
    (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hsupp : (Z.support : Set ↥P) ⊆ ideal_sheaf_vanishing_set A μ)
    (pred_trace : ideal_sheaf_data_comap π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (complement_support_inclusion_morphism π Z H)]
    (hH : ideal_sheaf_local_covering_condition k p A μ H) :
    ideal_sheaf_local_covering_condition k (π ≫ p) A₁ μ (ideal_sheaf_data_ker_of_morphism π Z H) := by
  have : AlgebraicGeometry.Smooth (π ≫ p) := smooth_preserved_under_composition_with_condition morphism_evaluation_at_points hπ
  have hA : A ≤ Z ^ μ := smooth_ideal_power_from_list p Z A E morphism_evaluation_at_points μ hsupp
  intro x₁
  by_cases hx : π.base x₁ ∈ Z.support
  · exact pullback_smooth_pointwise_support k p π Z E morphism_evaluation_at_points hπ A A₁ μ hμ hsupp hA
      pred_trace H hH x₁ hx
  · exact pullback_smooth_pointwise_nonsupport k p π Z E morphism_evaluation_at_points hπ A A₁ μ hμ hA
      pred_trace H hH x₁ hx

theorem pullback_smooth_global_finite_order (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁] [LocallyOfFiniteType (π ≫ p)]
    (Z : P.IdealSheafData) (E : List P.IdealSheafData) (morphism_evaluation_at_points : locally_generated_by_chart p Z E)
    (hπ : normalized_blowup π Z) (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (ideal_sheaf_bounded : ∀ x : P, ideal_sheaf_order A x ≤ (μ : ℕ∞))
    (hsupp : (Z.support : Set ↥P) ⊆ ideal_sheaf_vanishing_set A μ)
    (pred_trace : ideal_sheaf_data_comap π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData) :
    ideal_sheaf_local_covering_condition k p A μ H →
      ideal_sheaf_local_covering_condition k (π ≫ p) A₁ μ (ideal_sheaf_data_ker_of_morphism π Z H) := by
  intro hH
  exact pullback_smooth_global_support k p π Z E morphism_evaluation_at_points hπ A A₁ μ hμ
    hsupp pred_trace H hH

end Transport

end ideal_sheaf_smooth_resolution
