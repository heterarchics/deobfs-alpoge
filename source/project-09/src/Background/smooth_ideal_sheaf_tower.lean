import Mathlib
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support
import Background.smooth_composition_preserved
import Background.ideal_sheaf_operations
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_support_7
import Background.stalk_ideal_germ
import Background.stalk_ideal_transform
import Background.ideal_sheaf_jacobian_2
import Background.ideal_sheaf_power_iteration
import Background.closed_immersion_pullback
import Background.ideal_sheaf_pullback_iso
import Background.etale_ideal_chain_extension
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def smooth_ideal_sheaf_inequality_prop : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X₁ : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p]
      (π : X₁ ⟶ X) (Z : X.IdealSheafData) (E : List X.IdealSheafData),
      locally_generated_by_chart p Z E → normalized_blowup π Z →
      ∀ [AlgebraicGeometry.IsLocallyNoetherian X₁] [AlgebraicGeometry.Smooth (π ≫ p)]
        [AlgebraicGeometry.LocallyOfFiniteType (π ≫ p)]
        (A : X.IdealSheafData) (μ : ℕ), 1 ≤ μ → A ≤ Z ^ μ →
      ∀ A₁ : X₁.IdealSheafData,
        ideal_sheaf_data_comap π Z ^ μ * A₁ = A.comap π →
        (iterate_ideal_sheaf_op k p A μ).comap π ≤
          ideal_sheaf_data_comap π Z * iterate_ideal_sheaf_op k (π ≫ p) A₁ μ

theorem composed_strat_morphism_smooth {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth q] {A : V.IdealSheafData}
    {μ : ℕ} {E : List V.IdealSheafData} (u : tower_with_ideal_data q A μ E) (i : ℕ)
    (hi : i ≤ u.length) : AlgebraicGeometry.Smooth (u.stratum_inclusion i ≫ q) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have h0 : u.stratum_inclusion 0 ≫ q = u.isoZero.hom ≫ q := by
      rw [blowup_sequence.tower_iso_zero_at_zero]
    rw [h0]
    infer_instance
  | succ j ih =>
    intro hj1
    have hj : j < u.length := hj1
    have := ih hj.le
    have hsucc : u.stratum_inclusion (j + 1) ≫ q = u.blowup_sequence_step j ≫ (u.stratum_inclusion j ≫ q) := by
      rw [blowup_sequence.cosimplicial_object_succ_zeroth_map, Category.assoc]
    rw [hsucc]
    exact smooth_preserved_under_composition_with_condition (u.boundary_chart_satisfies_condition j hj) (u.cosimplicial_object_succ_center_commutative j hj)

private theorem ideal_le_first_power {X : Scheme.{u}} {b Z : X.IdealSheafData} (h : b ≤ Z) :
    b ≤ Z ^ 1 := by
  rw [pow_one]; exact h

private theorem respects_equality_ideal_sheaf_smooth_resolution_2 {k : Type u} [Field k] {X : Scheme.{u}}
    (p p' : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType p']
    (hp : p = p') (I J : X.IdealSheafData) (hI : I = J) (m : ℕ) :
    iterate_ideal_sheaf_op k p I m = iterate_ideal_sheaf_op k p' J m := by
  subst hp
  subst hI
  rfl

namespace tower_with_ideal_data

def step_ideal_extension {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : tower_with_ideal_data q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.blowup_sequence_term j))
    (i : ℕ) (hi : i < u.length) (b : (u.blowup_sequence_term i).IdealSheafData) (hb : b ≤ u.center i) :
    (u.blowup_sequence_term (i + 1)).IdealSheafData :=
  haveI : AlgebraicGeometry.IsLocallyNoetherian (u.blowup_sequence_term (i + 1)) := hN (i + 1) hi
  integral_closure_ideal_ideal_sheaf_smooth_resolution (u.blowup_sequence_step i) (u.center i) b 1 (u.cosimplicial_object_succ_center_commutative i hi)
    (ideal_le_first_power hb)

theorem step_ideal_extension_comap_eq {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : tower_with_ideal_data q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.blowup_sequence_term j))
    (i : ℕ) (hi : i < u.length) (b : (u.blowup_sequence_term i).IdealSheafData) (hb : b ≤ u.center i) :
    ideal_sheaf_data_comap (u.blowup_sequence_step i) (u.center i) * u.step_ideal_extension hN i hi b hb =
      b.comap (u.blowup_sequence_step i) := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.blowup_sequence_term (i + 1)) := hN (i + 1) hi
  have h := integral_closure_mul_eq_comap (u.blowup_sequence_step i) (u.center i) b 1
    (u.cosimplicial_object_succ_center_commutative i hi) (ideal_le_first_power hb)
  rw [pow_one] at h
  exact h

theorem step_ideal_extension_unique {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : tower_with_ideal_data q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.blowup_sequence_term j))
    (i : ℕ) (hi : i < u.length) (b : (u.blowup_sequence_term i).IdealSheafData) (hb : b ≤ u.center i)
    (c : (u.blowup_sequence_term (i + 1)).IdealSheafData)
    (hc : ideal_sheaf_data_comap (u.blowup_sequence_step i) (u.center i) * c = b.comap (u.blowup_sequence_step i)) :
    c = u.step_ideal_extension hN i hi b hb := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.blowup_sequence_term (i + 1)) := hN (i + 1) hi
  have h : ideal_sheaf_data_comap (u.blowup_sequence_step i) (u.center i) ^ 1 * c = b.comap (u.blowup_sequence_step i) := by
    rw [pow_one]; exact hc
  exact integral_closure_unique (u.blowup_sequence_step i) (u.center i) b 1 (u.cosimplicial_object_succ_center_commutative i hi)
    (ideal_le_first_power hb) c h

theorem step_ideal_multiplicity_bound {k : Type u} [Field k] [CharZero k]
    {V : Scheme.{u}} {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (reduce_polynomial_identity_to_S : smooth_ideal_sheaf_inequality_prop.{u})
    (u : tower_with_ideal_data q A μ E) (hμ : 1 ≤ μ)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.blowup_sequence_term j))
    (i : ℕ) (hi : i < u.length)
    [AlgebraicGeometry.Smooth (u.stratum_inclusion i ≫ q)]
    [AlgebraicGeometry.LocallyOfFiniteType (u.stratum_inclusion i ≫ q)]
    [AlgebraicGeometry.Smooth (u.stratum_inclusion (i + 1) ≫ q)]
    [AlgebraicGeometry.LocallyOfFiniteType (u.stratum_inclusion (i + 1) ≫ q)]
    (b : (u.blowup_sequence_term i).IdealSheafData) (hb : b ≤ u.center i)
    (main_result_assembled_ultrametric_germ_davenport : b ≤ iterate_ideal_sheaf_op k (u.stratum_inclusion i ≫ q) (u.ideal i) μ) :
    u.step_ideal_extension hN i hi b hb ≤
      iterate_ideal_sheaf_op k (u.stratum_inclusion (i + 1) ≫ q) (u.ideal (i + 1)) μ := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.blowup_sequence_term (i + 1)) := hN (i + 1) hi
  have h_final_property : u.blowup_sequence_step i ≫ (u.stratum_inclusion i ≫ q) = u.stratum_inclusion (i + 1) ≫ q := by
    rw [← Category.assoc, ← blowup_sequence.cosimplicial_object_succ_zeroth_map]
  have : AlgebraicGeometry.Smooth (u.blowup_sequence_step i ≫ (u.stratum_inclusion i ≫ q)) := by
    rw [h_final_property]; infer_instance
  have : AlgebraicGeometry.LocallyOfFiniteType (u.blowup_sequence_step i ≫ (u.stratum_inclusion i ≫ q)) := by
    rw [h_final_property]; infer_instance
  have h_single_le_sum : u.ideal i ≤ u.center i ^ μ :=
    smooth_ideal_power_from_list (u.stratum_inclusion i ≫ q) (u.center i) (u.ideal i) (u.boundary i)
      (u.boundary_chart_satisfies_condition i hi) μ (u.h_tower_cond i hi)
  have h_index_bound_2 := reduce_polynomial_identity_to_S k (u.blowup_sequence_term i) (u.blowup_sequence_term (i + 1)) (u.stratum_inclusion i ≫ q) (u.blowup_sequence_step i)
    (u.center i) (u.boundary i) (u.boundary_chart_satisfies_condition i hi) (u.cosimplicial_object_succ_center_commutative i hi)
    (u.ideal i) μ hμ h_single_le_sum (u.ideal (i + 1)) (u.tower_index_bound i hi)
  have hM : iterate_ideal_sheaf_op k (u.blowup_sequence_step i ≫ (u.stratum_inclusion i ≫ q)) (u.ideal (i + 1)) μ =
      iterate_ideal_sheaf_op k (u.stratum_inclusion (i + 1) ≫ q) (u.ideal (i + 1)) μ :=
    respects_equality_ideal_sheaf_smooth_resolution_2 _ _ h_final_property _ _ rfl μ
  rw [hM] at h_index_bound_2
  have h1 : ideal_sheaf_data_comap (u.blowup_sequence_step i) (u.center i) * u.step_ideal_extension hN i hi b hb =
      b.comap (u.blowup_sequence_step i) := step_ideal_extension_comap_eq u hN i hi b hb
  have hF : locally_principal_ideal (ideal_sheaf_data_comap (u.blowup_sequence_step i) (u.center i)) :=
    ((ideal_sheaf_smooth_over_field_iff (u.blowup_sequence_step i ≫ (u.stratum_inclusion i ≫ q)) _).1
      (smooth_pair_preserved_under_composition (u.boundary_chart_satisfies_condition i hi) (u.cosimplicial_object_succ_center_commutative i hi))).1
  refine hF.ideal_sheaf_mul_cancellation_le ?_
  rw [h1]
  exact le_trans (Scheme.IdealSheafData.comap_mono (u.blowup_sequence_step i) main_result_assembled_ultrametric_germ_davenport) h_index_bound_2

end tower_with_ideal_data

private def global_ideal_sequence {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : tower_with_ideal_data q A' μ E')
    (hN : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.blowup_sequence_term i)) :
    ∀ i : ℕ, (u.blowup_sequence_term i).IdealSheafData := fun i =>
  Nat.rec (motive := fun j => (u.blowup_sequence_term j).IdealSheafData)
    ((iterate_ideal_sheaf_op k q A' μ).comap u.isoZero.hom)
    (fun j multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 =>
      if h : j + 1 ≤ u.length then
        @ideal_sheaf_colon (u.blowup_sequence_term (j + 1)) (hN (j + 1) h) (multilinear_expansion_multilinear_expansion_and_weighted_bounds_2.comap (u.blowup_sequence_step j))
          (ideal_sheaf_data_comap (u.blowup_sequence_step j) (u.center j))
      else ⊤) i

private theorem global_ideal_sequence_succ {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : tower_with_ideal_data q A' μ E')
    (hN : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.blowup_sequence_term i)) (i : ℕ) :
    global_ideal_sequence u hN (i + 1) =
      if h : i + 1 ≤ u.length then
        @ideal_sheaf_colon (u.blowup_sequence_term (i + 1)) (hN (i + 1) h)
          ((global_ideal_sequence u hN i).comap (u.blowup_sequence_step i))
          (ideal_sheaf_data_comap (u.blowup_sequence_step i) (u.center i))
      else ⊤ := rfl

private def multiplicity_ideal_at_step {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : tower_with_ideal_data q A' μ E') (i : ℕ) (hi : i ≤ u.length) : (u.blowup_sequence_term i).IdealSheafData :=
  haveI := composed_strat_morphism_smooth u i hi
  iterate_ideal_sheaf_op k (u.stratum_inclusion i ≫ q) (u.ideal i) μ

theorem smooth_ideal_sheaf_inequality_implies_ideal_extension (h : smooth_ideal_sheaf_inequality_prop.{u}) :
    chain_ideal_extension.{u} := by
  intro k _ _ V q _ _ A' μ hμ E' u hN center_eq_comap_3
  have char_coeff_map_range : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.Smooth (u.stratum_inclusion i ≫ q) :=
    fun i hi => composed_strat_morphism_smooth u i hi
  have h_locally_principal_4 : ∀ i : ℕ, i < u.length →
      locally_principal_ideal (ideal_sheaf_data_comap (u.blowup_sequence_step i) (u.center i)) := by
    intro i hi
    have := char_coeff_map_range i hi.le
    exact ((ideal_sheaf_smooth_over_field_iff (u.blowup_sequence_step i ≫ (u.stratum_inclusion i ≫ q)) _).1
      (smooth_pair_preserved_under_composition (u.boundary_chart_satisfies_condition i hi) (u.cosimplicial_object_succ_center_commutative i hi))).1
  have forall_lt_length_2 : ∀ i : ℕ, (hi : i < u.length) →
      global_ideal_sequence u hN i ≤ multiplicity_ideal_at_step u i hi.le → global_ideal_sequence u hN i ≤ u.center i := by
    intro i hi hM
    have := char_coeff_map_range i hi.le
    refine center_eq_comap_3 i hi (global_ideal_sequence u hN i) ?_
    have h1 : (((u.center i).support : Set ↥(u.blowup_sequence_term i))) ⊆ ideal_sheaf_vanishing_set (u.ideal i) μ :=
      u.h_tower_cond i hi
    have h2 : (((multiplicity_ideal_at_step u i hi.le).support : Set ↥(u.blowup_sequence_term i))) = ideal_sheaf_vanishing_set (u.ideal i) μ := by
      show (((iterate_ideal_sheaf_op k (u.stratum_inclusion i ≫ q) (u.ideal i) μ).support :
        Set ↥(u.blowup_sequence_term i))) = _
      rw [iterate_ideal_sheaf_op_unfold]
      exact support_truncation_equals_order_locus k (u.stratum_inclusion i ≫ q) (u.ideal i) hμ
    have h3 : (((multiplicity_ideal_at_step u i hi.le).support : Set ↥(u.blowup_sequence_term i))) ⊆
        (((global_ideal_sequence u hN i).support : Set ↥(u.blowup_sequence_term i))) := by
      exact_mod_cast Scheme.IdealSheafData.support_antitone hM
    rw [h2] at h3
    exact fun x hx => h3 (h1 hx)
  have heq' : ∀ i : ℕ, i < u.length → global_ideal_sequence u hN i ≤ u.center i →
      ideal_sheaf_data_comap (u.blowup_sequence_step i) (u.center i) * global_ideal_sequence u hN (i + 1) =
        (global_ideal_sequence u hN i).comap (u.blowup_sequence_step i) := by
    intro i hi hb
    have hi' : i + 1 ≤ u.length := hi
    have : AlgebraicGeometry.IsLocallyNoetherian (u.blowup_sequence_term (i + 1)) := hN (i + 1) hi'
    have hI : (global_ideal_sequence u hN i).comap (u.blowup_sequence_step i) ≤
        ideal_sheaf_data_comap (u.blowup_sequence_step i) (u.center i) ^ 1 :=
      comap_power_le_pullback_power (u.blowup_sequence_step i) (ideal_le_first_power hb)
    rw [pow_one] at hI
    have hc : global_ideal_sequence u hN (i + 1) =
        @ideal_sheaf_colon (u.blowup_sequence_term (i + 1)) (hN (i + 1) hi')
          ((global_ideal_sequence u hN i).comap (u.blowup_sequence_step i))
          (ideal_sheaf_data_comap (u.blowup_sequence_step i) (u.center i)) := by
      rw [global_ideal_sequence_succ, dif_pos hi']
    rw [hc]
    exact (h_locally_principal_4 i hi).locally_principal_colon_mul_eq hI
  have main : ∀ i : ℕ, (hi : i ≤ u.length) → global_ideal_sequence u hN i ≤ multiplicity_ideal_at_step u i hi := by
    intro i
    induction i with
    | zero =>
      intro hi
      have := char_coeff_map_range 0 hi
      have : AlgebraicGeometry.Smooth u.isoZero.hom := inferInstance
      have : AlgebraicGeometry.Smooth (u.isoZero.hom ≫ q) := inferInstance
      show global_ideal_sequence u hN 0 ≤ iterate_ideal_sheaf_op k (u.stratum_inclusion 0 ≫ q) (u.ideal 0) μ
      have e1 : iterate_ideal_sheaf_op k (u.stratum_inclusion 0 ≫ q) (u.ideal 0) μ =
          iterate_ideal_sheaf_op k (u.isoZero.hom ≫ q) (A'.comap u.isoZero.hom) μ :=
        respects_equality_ideal_sheaf_smooth_resolution_2 _ _ (by rw [blowup_sequence.tower_iso_zero_at_zero]) _ _ u.derivation_closed_ideal_is_zero μ
      have e2 : iterate_ideal_sheaf_op k (u.isoZero.hom ≫ q) (A'.comap u.isoZero.hom) μ =
          (iterate_ideal_sheaf_op k q A' μ).comap u.isoZero.hom := by
        simp only [iterate_ideal_sheaf_op_unfold]
        exact smooth_rank_stratification_comap k q u.isoZero.hom (μ - 1) A'
      rw [e1, e2]
      exact le_rfl
    | succ j ih =>
      intro hj1
      have hj : j < u.length := hj1
      have h_sup_bound_2 := ih hj.le
      have hb := forall_lt_length_2 j hj h_sup_bound_2
      have hw : global_ideal_sequence u hN (j + 1) = u.step_ideal_extension hN j hj (global_ideal_sequence u hN j) hb :=
        tower_with_ideal_data.step_ideal_extension_unique u hN j hj (global_ideal_sequence u hN j) hb
          (global_ideal_sequence u hN (j + 1)) (heq' j hj hb)
      have := char_coeff_map_range j hj.le
      have := char_coeff_map_range (j + 1) hj1
      rw [hw]
      exact tower_with_ideal_data.step_ideal_multiplicity_bound h u hμ hN j hj
        (global_ideal_sequence u hN j) hb h_sup_bound_2
  exact ⟨global_ideal_sequence u hN, rfl, fun i hi => heq' i hi (forall_lt_length_2 i hi (main i hi.le)),
    fun i hi => forall_lt_length_2 i hi (main i hi.le)⟩

end ideal_sheaf_smooth_resolution

end
