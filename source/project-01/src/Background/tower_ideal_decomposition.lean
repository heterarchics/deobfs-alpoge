import Mathlib
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_operations
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_support_7
import Background.stalk_ideal_germ
import Background.smooth_ideal_order
import Background.ideal_sheaf_comap_stalk
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_power_iteration
import Background.closed_immersion_pullback
import Background.boundary_pair_structure
import Background.ideal_sheaf_global_bound
import Background.ideal_closure_equivalence
import Background.ideal_tower_pullback
import Background.ideal_sheaf_decomposition
import Background.iterated_comap_ideal_sheaf
import Background.monomial_ideal_ordering
import Background.monomial_ideal_sheaf
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.iterated_blowup_schemes
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

section fiberwise_deformation

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

def tower_with_ideal_data.tower_n_part (t : tower_with_ideal_data p J μ E) (N : X.IdealSheafData) (c : ℕ) :
    ∀ i : ℕ, (t.blowup_sequence_term i).IdealSheafData
  | 0 => N.comap t.isoZero.hom
  | i + 1 =>
      scale_lattice_mod_M ((tower_with_ideal_data.tower_n_part t N c i).comap (t.blowup_sequence_step i)) (t.next_ideal_sheaf_data i) c

@[simp]
theorem tower_with_ideal_data.tower_n_part_zero (t : tower_with_ideal_data p J μ E) (N : X.IdealSheafData)
    (c : ℕ) : tower_with_ideal_data.tower_n_part t N c 0 = N.comap t.isoZero.hom :=
  rfl

@[simp]
theorem tower_with_ideal_data.tower_n_part_succ (t : tower_with_ideal_data p J μ E) (N : X.IdealSheafData)
    (c i : ℕ) :
    tower_with_ideal_data.tower_n_part t N c (i + 1) =
      scale_lattice_mod_M ((tower_with_ideal_data.tower_n_part t N c i).comap (t.blowup_sequence_step i)) (t.next_ideal_sheaf_data i) c :=
  rfl

def tower_with_ideal_data.tower_m_part (t : tower_with_ideal_data p J μ E) (M : X.IdealSheafData) (a c : ℕ) :
    ∀ i : ℕ, (t.blowup_sequence_term i).IdealSheafData
  | 0 => M.comap t.isoZero.hom
  | i + 1 =>
      scale_lattice_mod_M ((tower_with_ideal_data.tower_m_part t M a c i).comap (t.blowup_sequence_step i) * t.next_ideal_sheaf_data i ^ c)
        (t.next_ideal_sheaf_data i) a

@[simp]
theorem tower_with_ideal_data.tower_m_part_zero (t : tower_with_ideal_data p J μ E) (M : X.IdealSheafData)
    (a c : ℕ) : tower_with_ideal_data.tower_m_part t M a c 0 = M.comap t.isoZero.hom :=
  rfl

@[simp]
theorem tower_with_ideal_data.tower_m_part_succ (t : tower_with_ideal_data p J μ E) (M : X.IdealSheafData)
    (a c i : ℕ) :
    tower_with_ideal_data.tower_m_part t M a c (i + 1) =
      scale_lattice_mod_M ((tower_with_ideal_data.tower_m_part t M a c i).comap (t.blowup_sequence_step i) * t.next_ideal_sheaf_data i ^ c)
        (t.next_ideal_sheaf_data i) a :=
  rfl

end fiberwise_deformation

section section_name_6

theorem power_join_valid_and_bounded {T : torsion_data.{u}} (hT : T.good_hypotheses)
    {N : T.scheme.IdealSheafData} {s : ℕ} (hs : 1 ≤ s)
    (add_order_eq_n_2 : ∀ x ∈ ideal_sheaf_vanishing_set T.ideal T.mult, ideal_sheaf_order N x ≤ (s : ℕ∞)) :
    (T.with_ideal_mult (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).good_hypotheses ∧
      ∀ x : ↥T.scheme, ideal_sheaf_order (N ^ T.mult ⊔ T.ideal ^ s) x ≤ ((T.mult * s : ℕ) : ℕ∞) := by
  have hcz : CharZero T.base := hT.charZero
  have eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth T.stratum_inclusion := hT.smooth
  have hle : ∀ x : ↥T.scheme,
      ideal_sheaf_order (N ^ T.mult ⊔ T.ideal ^ s) x ≤ ((T.mult * s : ℕ) : ℕ∞) := fun x =>
    val_pow_sup_smooth_bound T.base T.stratum_inclusion N T.ideal T.mult s add_order_eq_n_2 x
  have hsub : (↑(N ^ T.mult ⊔ T.ideal ^ s).support : Set ↥T.scheme) ⊆
      (↑T.ideal.support : Set ↥T.scheme) := by
    intro x hx
    by_contra hc
    have h0 : ideal_sheaf_order T.ideal x = 0 := (multiplicity_zero_iff_not_support T.ideal x).2 hc
    have h1 : (1 : ℕ∞) ≤ ideal_sheaf_order (N ^ T.mult ⊔ T.ideal ^ s) x :=
      (multiplicity_pos_iff_support (N ^ T.mult ⊔ T.ideal ^ s) x).2 hx
    rw [val_pow_sup_smooth T.base T.stratum_inclusion N T.ideal T.mult s x] at h1
    have h2 : (1 : ℕ∞) ≤ (s : ℕ∞) * ideal_sheaf_order T.ideal x := le_trans h1 (min_le_right _ _)
    rw [h0, mul_zero] at h2
    simp at h2
  have hnz : gen_generic_preservation (N ^ T.mult ⊔ T.ideal ^ s) := by
    rw [ideal_sheaf_avoids_irreducible_components_iff]
    intro Z morphism_evaluation_at_points h_morphism_eval
    exact (ideal_sheaf_avoids_irreducible_components_iff T.ideal).1 hT.generic_preservation_2 Z morphism_evaluation_at_points (h_morphism_eval.trans hsub)
  have h_nonzero_conductor : 1 ≤ T.mult * s := by
    have h := Nat.mul_le_mul hT.one_le_mult hs
    simpa using h
  exact ⟨{ charZero := hT.charZero
           locally_finite_type_13 := hT.locally_finite_type_13
           generic_preservation_2 := hnz
           one_le_mult := h_nonzero_conductor
           quasi_compact_hyp := hT.quasi_compact_hyp
           smooth := hT.smooth
           tale_covering_3 := hT.tale_covering_3 }, hle⟩

theorem tower_ideal_decomposition (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    {M N : T.scheme.IdealSheafData} (hsplit : factorization_with_support_condition T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (add_order_eq_n_2 : ∀ x ∈ ideal_sheaf_vanishing_set T.ideal T.mult, ideal_sheaf_order N x ≤ (s : ℕ∞))
    (t : tower_with_ideal_data T.stratum_inclusion (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (i : ℕ) (hi : i ≤ t.length) :
    t.ideal i =
        tower_with_ideal_data.tower_n_part t N s i ^ T.mult ⊔
          tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult i ^ s ∧
      factorization_with_support_condition (t.boundary i) (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult i)
        (tower_with_ideal_data.tower_m_part t M T.mult s i) (tower_with_ideal_data.tower_n_part t N s i) ∧
      ∀ x ∈ ideal_sheaf_vanishing_set (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult i) T.mult,
        ideal_sheaf_order (tower_with_ideal_data.tower_n_part t N s i) x ≤ (s : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  have h_freeness : generic_freeness_condition_ideal_sheaf_smooth_resolution.{u} := generic_freeness_condition_holds
  have h_geom_sum : ideal_pullback_compatibility.{u} :=
    ideal_pullback_compat_from_hypothesis hG.boundary_theory_cls
  have hm : 1 ≤ T.mult := hT.one_le_mult
  have hT' := (power_join_valid_and_bounded hT hs add_order_eq_n_2).1
  have key : ∀ j : ℕ, j ≤ t.length →
      (t.ideal j = tower_with_ideal_data.tower_n_part t N s j ^ T.mult ⊔
          tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult j ^ s ∧
        factorization_with_support_condition (t.boundary j) (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult j)
          (tower_with_ideal_data.tower_m_part t M T.mult s j) (tower_with_ideal_data.tower_n_part t N s j) ∧
        ∀ x ∈ ideal_sheaf_vanishing_set (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult j) T.mult,
          ideal_sheaf_order (tower_with_ideal_data.tower_n_part t N s j) x ≤ (s : ℕ∞)) := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨?_, ?_, ?_⟩
        · rw [t.derivation_closed_ideal_is_zero, tower_with_ideal_data.tower_n_part_zero, tower_with_ideal_data.iterated_comap_variant_zero,
            Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_pow,
            Scheme.IdealSheafData.comap_pow]
        · rw [t.boundary_zero, tower_with_ideal_data.iterated_comap_variant_zero, tower_with_ideal_data.tower_m_part_zero,
            tower_with_ideal_data.tower_n_part_zero]
          exact hsplit.split_map_iso t.isoZero
        · intro x hx
          have h1 : (T.mult : ℕ∞) ≤ ideal_sheaf_order (T.ideal.comap t.isoZero.hom) x :=
            (ideal_sheaf_vanishing_set_mem _ _ _).1 hx
          rw [ideal_sheaf_comap_iso_ideal_sheaf_smooth_resolution] at h1
          have h2 := add_order_eq_n_2 _ ((ideal_sheaf_vanishing_set_mem _ _ _).2 h1)
          show ideal_sheaf_order (N.comap t.isoZero.hom) x ≤ (s : ℕ∞)
          rw [ideal_sheaf_comap_iso_ideal_sheaf_smooth_resolution]
          exact h2
    | succ n ih =>
        intro hn
        have hn' : n < t.length := hn
        obtain ⟨ih1, ih2, ih3⟩ := ih (le_of_lt hn')
        have hbl : normalized_blowup (t.blowup_sequence_step n) (t.center n) := t.cosimplicial_object_succ_center_commutative n hn'
        have h_extra_49 : ideal_sheaf_data_comap (t.blowup_sequence_step n) (t.center n) = t.next_ideal_sheaf_data n := by
          rw [tower_with_ideal_data.next_ideal_eq_comap, ideal_sheaf_data_comap_eq]
        have h_locally_principal_2 : locally_principal_ideal (t.next_ideal_sheaf_data n) := by
          rw [← h_extra_49]
          exact invertible_pullback hbl
        have nilpotent_approx_bound := torsion_data.good_hypotheses.step_three h_freeness hT' t n (le_of_lt hn')
        have : AlgebraicGeometry.Smooth (tower_with_ideal_data.composed_projection t n) :=
          tower_with_ideal_data.strat_morphisms_are_smooth h_freeness hT' t n (le_of_lt hn')
        have : AlgebraicGeometry.Smooth (tower_with_ideal_data.composed_projection t (n + 1)) :=
          tower_with_ideal_data.strat_morphisms_are_smooth h_freeness hT' t (n + 1) hn
        have : AlgebraicGeometry.IsNoetherian (t.blowup_sequence_term (n + 1)) :=
          tower_with_ideal_data.tower_object_noetherian h_freeness hT' t (n + 1) hn
        have h_smooth_21 : AlgebraicGeometry.Smooth
            ((t.center n).subschemeι ≫ tower_with_ideal_data.composed_projection t n) := by
          rw [tower_with_ideal_data.composed_projection_unfold]
          exact t.boundary_chart_smooth_morphism n hn'
        have h_loc_gen_chart : locally_generated_by_chart (tower_with_ideal_data.composed_projection t n) (t.center n) (t.boundary n) := by
          rw [tower_with_ideal_data.composed_projection_unfold]
          exact t.boundary_chart_satisfies_condition n hn'
        have hcos : ideal_sheaf_vanishing_set (t.ideal n) (T.mult * s)
            = ideal_sheaf_vanishing_set (tower_with_ideal_data.tower_n_part t N s n) s ∩
              ideal_sheaf_vanishing_set (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult n) T.mult := by
          rw [ih1]
          exact nonvanishing_locus_pow_sup_smooth T.base (tower_with_ideal_data.composed_projection t n) _ _ hm hs
        have center_support_prop : ∀ x ∈ (t.center n).support,
            ideal_sheaf_order (tower_with_ideal_data.tower_n_part t N s n) x = (s : ℕ∞) := by
          intro x hx
          have hx1 := t.h_tower_cond n hn' hx
          rw [hcos] at hx1
          exact le_antisymm (ih3 x hx1.2) ((ideal_sheaf_vanishing_set_mem _ _ _).1 hx1.1)
        have h_bound_43 : (↑(t.center n).support : Set ↥(t.blowup_sequence_term n))
            ⊆ ideal_sheaf_vanishing_set (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult n) T.mult := by
          intro x hx
          have hx1 := t.h_tower_cond n hn' hx
          rw [hcos] at hx1
          exact hx1.2
        have h_subset_span : tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult n ≤ t.center n ^ T.mult :=
          smooth_ideal_power_from_list (tower_with_ideal_data.composed_projection t n) (t.center n) _ (t.boundary n)
            h_loc_gen_chart T.mult h_bound_43
        have h_single_le_sum : tower_with_ideal_data.tower_n_part t N s n ≤ t.center n ^ s := by
          refine smooth_ideal_power_from_list (tower_with_ideal_data.composed_projection t n) (t.center n) _
            (t.boundary n) h_loc_gen_chart s ?_
          intro x hx
          exact (ideal_sheaf_vanishing_set_mem _ _ _).2 (le_of_eq (center_support_prop x hx).symm)
        have exists_ideal_sheaf : ∃ B : (t.blowup_sequence_term (n + 1)).IdealSheafData, t.next_ideal_sheaf_data n ^ T.mult * B
            = (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult n).comap (t.blowup_sequence_step n) := by
          refine (h_locally_principal_2.pow T.mult).field_closure_element_factorization ?_
          rw [← h_extra_49]
          exact comap_power_le_pullback_power (t.blowup_sequence_step n) h_subset_span
        have ideal_sheaf_exists : ∃ B : (t.blowup_sequence_term (n + 1)).IdealSheafData, t.next_ideal_sheaf_data n ^ s * B
            = (tower_with_ideal_data.tower_n_part t N s n).comap (t.blowup_sequence_step n) := by
          refine (h_locally_principal_2.pow s).field_closure_element_factorization ?_
          rw [← h_extra_49]
          exact comap_power_le_pullback_power (t.blowup_sequence_step n) h_single_le_sum
        have h_ideal_sheaf_3 : t.next_ideal_sheaf_data n ^ T.mult *
            tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult (n + 1)
            = (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult n).comap (t.blowup_sequence_step n) := by
          rw [tower_with_ideal_data.iterated_comap_variant_succ]
          exact ideal_quotient_by_power_spec _ _ _ exists_ideal_sheaf
        have h_next_ideal_sheaf : t.next_ideal_sheaf_data n ^ s * tower_with_ideal_data.tower_n_part t N s (n + 1)
            = (tower_with_ideal_data.tower_n_part t N s n).comap (t.blowup_sequence_step n) := by
          rw [tower_with_ideal_data.tower_n_part_succ]
          exact ideal_quotient_by_power_spec _ _ _ ideal_sheaf_exists
        have h_ideal_sheaf_comap_2 : ideal_sheaf_data_comap (t.blowup_sequence_step n) (t.center n) ^ T.mult *
            tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult (n + 1)
            = (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult n).comap (t.blowup_sequence_step n) := by
          rw [h_extra_49]
          exact h_ideal_sheaf_3
        have h_ideal_sheaf_comap_3 : ideal_sheaf_data_comap (t.blowup_sequence_step n) (t.center n) ^ s *
            tower_with_ideal_data.tower_n_part t N s (n + 1)
            = (tower_with_ideal_data.tower_n_part t N s n).comap (t.blowup_sequence_step n) := by
          rw [h_extra_49]
          exact h_next_ideal_sheaf
        have integral_valuation_lift_exists : ∃ integral_valuation_lift : (t.blowup_sequence_term (n + 1)).IdealSheafData,
            ideal_sheaf_data_comap (t.blowup_sequence_step n) (t.center n) ^ T.mult * integral_valuation_lift
              = (tower_with_ideal_data.tower_m_part t M T.mult s n).comap (t.blowup_sequence_step n) *
                ideal_sheaf_data_comap (t.blowup_sequence_step n) (t.center n) ^ s :=
          existence_of_intermediate_ideal hG _ nilpotent_approx_bound (t.center n) h_smooth_21 h_loc_gen_chart _
            (t.blowup_sequence_step n) hbl _ _ _ T.mult s ih2 h_bound_43 center_support_prop _ h_ideal_sheaf_comap_2 _ h_ideal_sheaf_comap_3
        have tower_m_part_bound : t.next_ideal_sheaf_data n ^ T.mult * tower_with_ideal_data.tower_m_part t M T.mult s (n + 1)
            = (tower_with_ideal_data.tower_m_part t M T.mult s n).comap (t.blowup_sequence_step n) *
              t.next_ideal_sheaf_data n ^ s := by
          rw [tower_with_ideal_data.tower_m_part_succ]
          refine ideal_quotient_by_power_spec _ _ _ ?_
          obtain ⟨integral_valuation_lift, h_divisibility_4⟩ := integral_valuation_lift_exists
          refine ⟨integral_valuation_lift, ?_⟩
          rw [← h_extra_49]
          exact h_divisibility_4
        have h_ideal_comap_2 : ideal_sheaf_data_comap (t.blowup_sequence_step n) (t.center n) ^ T.mult *
            tower_with_ideal_data.tower_m_part t M T.mult s (n + 1)
            = (tower_with_ideal_data.tower_m_part t M T.mult s n).comap (t.blowup_sequence_step n) *
              ideal_sheaf_data_comap (t.blowup_sequence_step n) (t.center n) ^ s := by
          rw [h_extra_49]
          exact tower_m_part_bound
        refine ⟨?_, ?_, ?_⟩
        · have ideal_sheaf_power : t.next_ideal_sheaf_data n ^ (T.mult * s) * t.ideal (n + 1)
              = (t.ideal n).comap (t.blowup_sequence_step n) := by
            rw [← h_extra_49]
            exact t.tower_index_bound n hn'
          have left_cancellation_x : t.next_ideal_sheaf_data n ^ (T.mult * s) * t.ideal (n + 1)
              = t.next_ideal_sheaf_data n ^ (T.mult * s) *
                (tower_with_ideal_data.tower_n_part t N s (n + 1) ^ T.mult ⊔
                  tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult (n + 1) ^ s) := by
            rw [ideal_sheaf_power, ih1, Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_pow,
              Scheme.IdealSheafData.comap_pow, ← h_next_ideal_sheaf, ← h_ideal_sheaf_3, mul_pow, mul_pow, ← pow_mul,
              ← pow_mul, Scheme.IdealSheafData.mul_inf, Nat.mul_comm s T.mult]
          exact (h_locally_principal_2.pow (T.mult * s)).ideal_sheaf_mul_cancellation_eq left_cancellation_x
        · rw [t.h_tower n hn']
          exact boundary_splitting_pullback hG _ nilpotent_approx_bound (t.center n) h_smooth_21 h_loc_gen_chart _
            (t.blowup_sequence_step n) hbl _ _ _ T.mult s ih2 h_bound_43 center_support_prop _ h_ideal_sheaf_comap_2 _ h_ideal_sheaf_comap_3 _ h_ideal_comap_2
        · intro x hx
          by_cases hxE : x ∈ (ideal_sheaf_data_comap (t.blowup_sequence_step n) (t.center n)).support
          · exact hG.good_hyp_impl _ nilpotent_approx_bound (t.center n) h_smooth_21 h_loc_gen_chart _
              (t.blowup_sequence_step n) hbl _ s center_support_prop _ h_ideal_sheaf_comap_3 x hxE
          · have hcs : ideal_sheaf_vanishing_set (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult (n + 1)) T.mult
                ⊆ ⇑(t.blowup_sequence_step n) ⁻¹'
                  ideal_sheaf_vanishing_set (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult n) T.mult :=
              support_inclusion_under_pullback h_geom_sum _ nilpotent_approx_bound (t.center n) _ (t.blowup_sequence_step n)
                hbl _ T.mult h_bound_43 _ h_ideal_sheaf_comap_2 T.mult le_rfl
            have hxP : (t.blowup_sequence_step n) x ∈
                ideal_sheaf_vanishing_set (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult n) T.mult := hcs hx
            have second_component := ih3 _ hxP
            have hoff := hG.boundary_theory_cls.field_cond _ nilpotent_approx_bound _
              (t.blowup_sequence_step n) (t.center n) hbl x hxE (tower_with_ideal_data.tower_n_part t N s n)
            have h_y_bound_3 : ideal_sheaf_order ((tower_with_ideal_data.tower_n_part t N s n).comap (t.blowup_sequence_step n)) x
                = ideal_sheaf_order (tower_with_ideal_data.tower_n_part t N s n) ((t.blowup_sequence_step n) x) := hoff
            have hx0 : ideal_sheaf_order (t.next_ideal_sheaf_data n) x = 0 := by
              rw [← h_extra_49]
              exact (multiplicity_zero_iff_not_support _ _).2 hxE
            have h_placeholder :
                ideal_sheaf_order ((tower_with_ideal_data.tower_n_part t N s n).comap (t.blowup_sequence_step n)) x
                  = ideal_sheaf_order (tower_with_ideal_data.tower_n_part t N s (n + 1)) x := by
              rw [← h_next_ideal_sheaf, order_function_additive T.base (tower_with_ideal_data.composed_projection t (n + 1)),
                order_function_power T.base (tower_with_ideal_data.composed_projection t (n + 1)), hx0, mul_zero, zero_add]
            rw [← h_placeholder, h_y_bound_3]
            exact second_component
  exact key i hi

theorem tower_center_support_and_factorization (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    {M N : T.scheme.IdealSheafData} (hsplit : factorization_with_support_condition T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (add_order_eq_n_2 : ∀ x ∈ ideal_sheaf_vanishing_set T.ideal T.mult, ideal_sheaf_order N x ≤ (s : ℕ∞))
    (t : tower_with_ideal_data T.stratum_inclusion (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (i : ℕ) (hi : i < t.length) :
    (∀ x ∈ (t.center i).support,
        ideal_sheaf_order (tower_with_ideal_data.tower_n_part t N s i) x = (s : ℕ∞)) ∧
      (↑(t.center i).support : Set ↥(t.blowup_sequence_term i)) ⊆
        ideal_sheaf_vanishing_set (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult i) T.mult ∧
      (∃ A : (t.blowup_sequence_term (i + 1)).IdealSheafData,
        t.next_ideal_sheaf_data i ^ T.mult * A =
          (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult i).comap (t.blowup_sequence_step i)) ∧
      (∃ B : (t.blowup_sequence_term (i + 1)).IdealSheafData,
        t.next_ideal_sheaf_data i ^ s * B =
          (tower_with_ideal_data.tower_n_part t N s i).comap (t.blowup_sequence_step i)) ∧
      (∃ C : (t.blowup_sequence_term (i + 1)).IdealSheafData,
        t.next_ideal_sheaf_data i ^ T.mult * C =
          (tower_with_ideal_data.tower_m_part t M T.mult s i).comap (t.blowup_sequence_step i) *
            t.next_ideal_sheaf_data i ^ s) := by
  classical
  have h_freeness : generic_freeness_condition_ideal_sheaf_smooth_resolution.{u} := generic_freeness_condition_holds
  have h_degree_le_n : (T.with_ideal_mult (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).good_hypotheses :=
    (power_join_valid_and_bounded hT hs add_order_eq_n_2).1
  have h_snd_eq_zero : ((T.with_ideal_mult (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).step_three t i).good_hypotheses :=
    torsion_data.good_hypotheses.step_three h_freeness h_degree_le_n t i (le_of_lt hi)
  have hchar : CharZero T.base := hT.charZero
  have hsmooth : AlgebraicGeometry.Smooth (t.composed_projection i) :=
    tower_with_ideal_data.strat_morphisms_are_smooth h_freeness h_degree_le_n t i (le_of_lt hi)
  have infimum_bound : AlgebraicGeometry.IsNoetherian (t.blowup_sequence_term (i + 1)) :=
    tower_with_ideal_data.tower_object_noetherian h_freeness h_degree_le_n t (i + 1) hi
  obtain ⟨h_witness_18, obtain_result_4, h_third_component_10⟩ :=
    tower_ideal_decomposition hG hT hsplit hs add_order_eq_n_2 t i (le_of_lt hi)
  have h_extra_49 : t.next_ideal_sheaf_data i = ideal_sheaf_data_comap (t.blowup_sequence_step i) (t.center i) := by
    rw [tower_with_ideal_data.next_ideal_eq_comap, ideal_sheaf_data_comap_eq]
  have hbl : normalized_blowup (t.blowup_sequence_step i) (t.center i) := t.cosimplicial_object_succ_center_commutative i hi
  have locally_generated : locally_generated_by_chart (t.composed_projection i) (t.center i) (t.boundary i) := by
    rw [tower_with_ideal_data.composed_projection_unfold]
    exact t.boundary_chart_satisfies_condition i hi
  have eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth ((t.center i).subschemeι ≫ t.composed_projection i) := by
    rw [tower_with_ideal_data.composed_projection_unfold]
    exact t.boundary_chart_smooth_morphism i hi
  have key : ∀ x ∈ (t.center i).support,
      ideal_sheaf_order (tower_with_ideal_data.tower_n_part t N s i) x = (s : ℕ∞) ∧
        (T.mult : ℕ∞) ≤ ideal_sheaf_order (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult i) x := by
    intro x hx
    have hx0 : ((T.mult * s : ℕ) : ℕ∞) ≤ ideal_sheaf_order (t.ideal i) x :=
      (ideal_sheaf_vanishing_set_mem _ _ _).1 (t.h_tower_cond i hi hx)
    rw [h_witness_18, val_pow_sup_smooth T.base (t.composed_projection i) _ _ _ _ x, le_min_iff,
      Nat.cast_mul] at hx0
    obtain ⟨h1, h2⟩ := hx0
    have h_coeff_eq_13 : (s : ℕ∞) ≤ ideal_sheaf_order (tower_with_ideal_data.tower_n_part t N s i) x :=
      (ennreal_mul_cancel_left hT.one_le_mult s _).1 h1
    have h2' : (T.mult : ℕ∞) ≤ ideal_sheaf_order (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult i) x := by
      refine (ennreal_mul_cancel_left hs T.mult _).1 ?_
      rwa [mul_comm ((s : ℕ∞)) ((T.mult : ℕ∞))]
    exact ⟨le_antisymm (h_third_component_10 x ((ideal_sheaf_vanishing_set_mem _ _ _).2 h2')) h_coeff_eq_13, h2'⟩
  have h_bound_43 : (↑(t.center i).support : Set ↥(t.blowup_sequence_term i)) ⊆
      ideal_sheaf_vanishing_set (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult i) T.mult := by
    intro x hx
    exact (ideal_sheaf_vanishing_set_mem _ _ _).2 (key x hx).2
  have center_support_prop : (↑(t.center i).support : Set ↥(t.blowup_sequence_term i)) ⊆
      ideal_sheaf_vanishing_set (tower_with_ideal_data.tower_n_part t N s i) s := by
    intro x hx
    exact (ideal_sheaf_vanishing_set_mem _ _ _).2 (le_of_eq (key x hx).1.symm)
  have h_subset_span : tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult i ≤ t.center i ^ T.mult :=
    smooth_ideal_power_from_list (t.composed_projection i) (t.center i)
      (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult i) (t.boundary i) locally_generated T.mult h_bound_43
  have h_single_le_sum : tower_with_ideal_data.tower_n_part t N s i ≤ t.center i ^ s :=
    smooth_ideal_power_from_list (t.composed_projection i) (t.center i)
      (tower_with_ideal_data.tower_n_part t N s i) (t.boundary i) locally_generated s center_support_prop
  obtain ⟨B', hB', -⟩ := comap_factorization_exists_unique_flat (t.blowup_sequence_step i) (t.center i)
    (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult i) T.mult hbl h_subset_span
  obtain ⟨A', hA', -⟩ := comap_factorization_exists_unique_flat (t.blowup_sequence_step i) (t.center i)
    (tower_with_ideal_data.tower_n_part t N s i) s hbl h_single_le_sum
  obtain ⟨C', hC'⟩ := existence_of_intermediate_ideal hG _ h_snd_eq_zero
    (t.center i) eval_homogeneous_scaling_integral_nullstellensatz locally_generated (t.blowup_sequence_term (i + 1)) (t.blowup_sequence_step i) hbl
    (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult i)
    (tower_with_ideal_data.tower_m_part t M T.mult s i)
    (tower_with_ideal_data.tower_n_part t N s i) T.mult s obtain_result_4 h_bound_43
    (fun x hx => (key x hx).1) B' hB' A' hA'
  refine ⟨fun x hx => (key x hx).1, h_bound_43, ⟨B', ?_⟩, ⟨A', ?_⟩, ⟨C', ?_⟩⟩
  · rw [h_extra_49]
    exact hB'
  · rw [h_extra_49]
    exact hA'
  · rw [h_extra_49]
    exact hC'

private theorem tower_ideal_part_equals_abstract {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}
    (s : tower_with_ideal_data p J μ E) (I : X.IdealSheafData) (m i : ℕ) :
    tower_with_ideal_data.iterated_comap_variant s I m i
      = ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i := by
  induction i with
  | zero =>
      exact (scheme_tower.iterated_ideal_base_case ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower) I m).symm
  | succ n ih =>
      have h2 := scheme_tower.iterated_ideal_succ_case ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower) I m n
      refine Eq.trans ?_ h2.symm
      exact congrArg
        (fun h_ideal_sheaf_5 : (s.blowup_sequence_term n).IdealSheafData =>
          scale_lattice_mod_M (h_ideal_sheaf_5.comap (s.blowup_sequence_step n)) (s.next_ideal_sheaf_data n) m) ih

private theorem tower_ideal_part_comap_coherence {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}
    (s : tower_with_ideal_data p J μ E) (I : X.IdealSheafData) (m i : ℕ) :
    (tower_with_ideal_data.iterated_comap_variant s I m i).comap (s.blowup_sequence_step i)
      = (((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i).comap
          (((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower).map i) :=
  congrArg (fun h_ideal_sheaf_5 : (s.blowup_sequence_term i).IdealSheafData => h_ideal_sheaf_5.comap (s.blowup_sequence_step i))
    (tower_ideal_part_equals_abstract s I m i)

theorem tower_satisfies_boundary_condition (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}}
    (hT : T.good_hypotheses) {M N : T.scheme.IdealSheafData}
    (hsplit : factorization_with_support_condition T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (add_order_eq_n_2 : ∀ x ∈ ideal_sheaf_vanishing_set T.ideal T.mult, ideal_sheaf_order N x ≤ (s : ℕ∞))
    (t : tower_with_ideal_data T.stratum_inclusion (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary) :
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data t).toscheme_tower.tower_conditions T.stratum_inclusion T.ideal T.mult
      T.boundary := by
  have homogeneous_component_id := (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data t).chain_satisfies_tower_condition
  refine ⟨?_, ?_, homogeneous_component_id.boundary_chart_smooth_morphism, homogeneous_component_id.boundary_chart_satisfies_condition⟩
  · intro i hi
    have hi' : i < t.length := hi
    obtain ⟨A, hA⟩ := (tower_center_support_and_factorization hG hT hsplit hs add_order_eq_n_2 t i hi').2.2.1
    exact ⟨A, hA.trans (tower_ideal_part_comap_coherence t T.ideal T.mult i)⟩
  · intro i hi
    have hi' : i < t.length := hi
    have hsub := (tower_center_support_and_factorization hG hT hsplit hs add_order_eq_n_2 t i hi').2.1
    intro x hx
    have h1 : (T.mult : ℕ∞) ≤ ideal_sheaf_order (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult i) x :=
      (ideal_sheaf_vanishing_set_mem _ _ _).1 (hsub hx)
    have he : ideal_sheaf_order (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult i) x
        = ideal_sheaf_order (((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data t).toscheme_tower).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution T.ideal T.mult i) x :=
      congrArg (fun h_ideal_sheaf_5 : (t.blowup_sequence_term i).IdealSheafData => ideal_sheaf_order h_ideal_sheaf_5 x)
        (tower_ideal_part_equals_abstract t T.ideal T.mult i)
    exact (ideal_sheaf_vanishing_set_mem _ _ _).2 (he ▸ h1)

theorem boundary_split_decomposition (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}}
    (hT : T.good_hypotheses) {M N : T.scheme.IdealSheafData}
    (hsplit : factorization_with_support_condition T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (add_order_eq_n_2 : ∀ x ∈ ideal_sheaf_vanishing_set T.ideal T.mult, ideal_sheaf_order N x ≤ (s : ℕ∞))
    (t : tower_with_ideal_data T.stratum_inclusion (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (hTop : (T.subst (t.blowup_sequence_term t.length) (t.composed_projection t.length)
      (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult t.length) (t.boundary t.length)).good_hypotheses) :
    decomposition_second_component (t.boundary t.length)
        (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult t.length) =
        tower_with_ideal_data.tower_n_part t N s t.length ∧
      decomposition_first_component (t.boundary t.length)
        (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult t.length) =
        tower_with_ideal_data.tower_m_part t M T.mult s t.length := by
  have h_splits_3 := (tower_ideal_decomposition hG hT hsplit hs add_order_eq_n_2 t t.length le_rfl).2.1
  exact ⟨hG.unique_pair_from_relation _ hTop _ _ h_splits_3, hG.boundary_ideal_decomposition_M_unique _ hTop _ _ h_splits_3⟩

theorem boundary_valuation_strict_bound (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    {M N : T.scheme.IdealSheafData} (hsplit : factorization_with_support_condition T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (add_order_eq_n_2 : ∀ x ∈ ideal_sheaf_vanishing_set T.ideal T.mult, ideal_sheaf_order N x ≤ (s : ℕ∞))
    (t : tower_with_ideal_data T.stratum_inclusion (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (hempty : ideal_sheaf_vanishing_set (t.ideal t.length) (T.mult * s) = ∅) :
    ∀ x ∈ ideal_sheaf_vanishing_set (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult t.length) T.mult,
      ideal_sheaf_order (tower_with_ideal_data.tower_n_part t N s t.length) x < (s : ℕ∞) := by
  classical
  have h_freeness : generic_freeness_condition_ideal_sheaf_smooth_resolution.{u} := generic_freeness_condition_holds
  have h_degree_le_n : (T.with_ideal_mult (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).good_hypotheses :=
    (power_join_valid_and_bounded hT hs add_order_eq_n_2).1
  have hchar : CharZero T.base := hT.charZero
  have hsmooth : AlgebraicGeometry.Smooth (t.composed_projection t.length) :=
    tower_with_ideal_data.strat_morphisms_are_smooth h_freeness h_degree_le_n t t.length le_rfl
  obtain ⟨h_ideal_vanishes, -, -⟩ := tower_ideal_decomposition hG hT hsplit hs add_order_eq_n_2 t t.length le_rfl
  rw [h_ideal_vanishes] at hempty
  exact (nonvanishing_locus_pow_sup_empty_iff T.base (t.composed_projection t.length)
      (tower_with_ideal_data.tower_n_part t N s t.length)
      (tower_with_ideal_data.iterated_comap_variant t T.ideal T.mult t.length) hT.one_le_mult hs).1 hempty

end section_name_6

end ideal_sheaf_smooth_resolution

end
