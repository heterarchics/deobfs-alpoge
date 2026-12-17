import Mathlib
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.difference_ideal_sheaf
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.stalk_ideal_transform
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_power_iteration
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_restriction_3
import Background.ideal_sheaf_pullback_tower
import Background.divisor_cover_construction
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.resolution_singularity_inductive
import Background.ideal_sheaf_congruence
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace scheme_tower

theorem decomposition_tower_diagram_isomorphism {X : Scheme.{u}} (d : scheme_tower X)
    (L : List X.IdealSheafData) (i : ℕ) :
    d.iterated_boundary_list L i = L.map (d.image_indices i) ++ d.iterated_boundary_list ([] : List X.IdealSheafData) i := by
  have h := d.pullback_ideal_sheaf_data_append L ([] : List X.IdealSheafData) i
  rwa [List.append_nil] at h

private theorem support_subset_of_compatible_sequence {X : Scheme.{u}} (d : scheme_tower X)
    (D : X.IdealSheafData)
    (K : ∀ t : ℕ, (d.obj t).IdealSheafData) (h0 : K 0 = D.comap d.isoZero.hom)
    (reduce_polynomial_identity_to_S : ∀ t, t < d.length →
      K (t + 1) = ideal_sheaf_data_ker_of_morphism (d.map t) (d.center t) (K t) ∨
        K (t + 1) = (K t).comap (d.map t))
    (hsupp : ∀ (i : ℕ), i < d.length → ∀ (A B : (d.obj i).IdealSheafData),
      ((A.support : Set ↥(d.obj i)) ⊆ (B.support : Set ↥(d.obj i))) →
      ((ideal_sheaf_data_ker_of_morphism (d.map i) (d.center i) A).support : Set ↥(d.obj (i + 1))) ⊆
        ((ideal_sheaf_data_ker_of_morphism (d.map i) (d.center i) B).support : Set ↥(d.obj (i + 1))))
    (t : ℕ) (ht : t ≤ d.length) :
    ((d.image_indices t D).support : Set ↥(d.obj t)) ⊆ ((K t).support : Set ↥(d.obj t)) := by
  have key : ∀ s, s ≤ d.length →
      ((d.image_indices s D).support : Set ↥(d.obj s)) ⊆ ((K s).support : Set ↥(d.obj s)) := by
    intro s
    induction s with
    | zero =>
        intro _ x hx
        have hz : K 0 = d.image_indices 0 D := by rw [h0, pullback_ideal_sheaf_data_zero]
        rw [hz]
        exact hx
    | succ n ih =>
        intro hn
        have hlt : n < d.length := hn
        have hle := ih (Nat.le_of_lt hlt)
        rcases reduce_polynomial_identity_to_S n hlt with hh | hh
        · rw [hh, pullback_ideal_sheaf_data_succ]
          exact hsupp n hlt (d.image_indices n D) (K n) hle
        · rw [hh, pullback_ideal_sheaf_data_succ]
          intro y hy
          have h1 := transform_support_subset_preimage (d.map n) (d.center n)
            (d.image_indices n D) hy
          have h2 := hle h1
          exact (multiplicity_pos_iff_support ((K n).comap (d.map n)) y).1
            (le_trans ((multiplicity_pos_iff_support (K n) _).2 h2)
              (comap_ideal_sheaf_stalk_le (d.map n) (K n) y))
  exact key t ht

theorem support_subset_noetherian {X : Scheme.{u}} (d : scheme_tower X)
    (hN : ∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i))
    (D : X.IdealSheafData) (K : ∀ t : ℕ, (d.obj t).IdealSheafData)
    (h0 : K 0 = D.comap d.isoZero.hom)
    (reduce_polynomial_identity_to_S : ∀ t, t < d.length →
      K (t + 1) = ideal_sheaf_data_ker_of_morphism (d.map t) (d.center t) (K t) ∨
        K (t + 1) = (K t).comap (d.map t))
    (t : ℕ) (ht : t ≤ d.length) :
    ((d.image_indices t D).support : Set ↥(d.obj t)) ⊆ ((K t).support : Set ↥(d.obj t)) := by
  refine support_subset_of_compatible_sequence d D K h0 reduce_polynomial_identity_to_S ?_ t ht
  intro i hi A B hAB
  have := hN (i + 1) hi
  have := ideal_sheaf_smooth_resolution.pullback_ideal_quasi_compact_locally_noetherian (d.map i) (d.center i) A
  have := ideal_sheaf_smooth_resolution.pullback_ideal_quasi_compact_locally_noetherian (d.map i) (d.center i) B
  rw [ideal_sheaf_map_support_eq_closure, ideal_sheaf_map_support_eq_closure]
  exact closure_mono (Set.sdiff_subset_sdiff_left (Set.preimage_mono hAB))

end scheme_tower

namespace stratification_ideal_multiplicity

private theorem empty_support_implies_top (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : 1 ≤ m)
    (hempty : ideal_sheaf_vanishing_set A m = ∅) : iterate_ideal_sheaf_op k p A m = ⊤ := by
  have hlt : m - 1 < m := by omega
  have h := support_truncation_shift k p A (r := m - 1) (m := m) hlt
  rw [show m - (m - 1) = 1 from by omega, hempty] at h
  refine (Scheme.IdealSheafData.eq_top_iff_support_empty _).2 ?_
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have hy' : y ∈ ideal_sheaf_vanishing_set (iterated_integral_closure k p (m - 1) A) 1 := by
    refine (ideal_sheaf_vanishing_one_iff_support _ y).2 ?_
    rw [← iterate_ideal_sheaf_op_unfold]
    exact hy
  rw [h] at hy'
  exact hy'

private theorem prod_ideal_powers_bound (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (c : ℕ → ℕ)
    (hc : factorial_times_lcm μ ≤ ∑ j ∈ Finset.range μ, (μ - j) * c j) :
    (List.map (fun j => iterated_integral_closure k p j A ^ c j) (List.range μ)).prod ≤
      optimal_ideal_sheaf k p A μ := by
  unfold ideal_sheaf_smooth_resolution.optimal_ideal_sheaf ideal_sheaf_smooth_resolution.ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2
  exact le_iSup
    (fun d : {e : ℕ → ℕ // factorial_times_lcm μ ≤ ∑ j ∈ Finset.range μ, (μ - j) * e j} =>
      (List.map (fun j => iterated_integral_closure k p j A ^ d.1 j) (List.range μ)).prod) ⟨c, hc⟩

private theorem prod_support_full_if_each_full {X : Scheme.{u}} (x : ↥X) :
    ∀ L : List X.IdealSheafData, (∀ I ∈ L, stalk_ideal I x = ⊤) → stalk_ideal L.prod x = ⊤ := by
  intro L
  induction L with
  | nil =>
      intro _
      have h0 := stalk_map_pow (⊤ : X.IdealSheafData) 0 x
      rw [pow_zero, pow_zero] at h0
      rw [List.prod_nil, h0, Ideal.one_eq_top]
  | cons I L ih =>
      intro h
      rw [List.prod_cons, stalk_map_mul, h I (by simp),
        ih (fun J left_kernel_of_one_minus_eps => h J (by simp [left_kernel_of_one_minus_eps]))]
      simp

private theorem empty_vanishing_locus_preserved (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hempty : ideal_sheaf_vanishing_set A μ = ∅) : ideal_sheaf_vanishing_set (optimal_ideal_sheaf k p A μ) (factorial_times_lcm μ) = ∅ := by
  have hE : 1 ≤ factorial_times_lcm μ := mult_positive μ
  have unitary_inverse_product : iterate_ideal_sheaf_op k p A μ = ⊤ :=
    empty_support_implies_top k p A μ hμ hempty
  have h_stalk_ideal_eq : ∀ y : ↥P, stalk_ideal (iterated_integral_closure k p (μ - 1) A) y = ⊤ := by
    intro y
    rw [← iterate_ideal_sheaf_op_unfold, unitary_inverse_product]
    exact stalk_ideal_top_is_top y
  have hsum : (∑ j ∈ Finset.range μ, (μ - j) * (if j = μ - 1 then factorial_times_lcm μ else 0))
      = factorial_times_lcm μ := by
    rw [Finset.sum_eq_single (μ - 1)]
    · simp [show μ - (μ - 1) = 1 from by omega]
    · intro b _ hb
      simp [hb]
    · intro hcon
      exact absurd (Finset.mem_range.mpr (show μ - 1 < μ from by omega)) hcon
  have hle : (List.map
      (fun j => iterated_integral_closure k p j A ^ (if j = μ - 1 then factorial_times_lcm μ else 0))
      (List.range μ)).prod ≤ optimal_ideal_sheaf k p A μ :=
    prod_ideal_powers_bound k p A μ
      (fun j => if j = μ - 1 then factorial_times_lcm μ else 0) (le_of_eq hsum.symm)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have H_product_rule : stalk_ideal (List.map
      (fun j => iterated_integral_closure k p j A ^ (if j = μ - 1 then factorial_times_lcm μ else 0))
      (List.range μ)).prod x = ⊤ := by
    refine prod_support_full_if_each_full x _ ?_
    intro I hI
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hI
    simp only [stalk_map_pow]
    split_ifs with j_eq_j_prime
    · rw [j_eq_j_prime, h_stalk_ideal_eq x, ← Ideal.one_eq_top, one_pow]
    · rw [pow_zero]
      exact Ideal.one_eq_top
  have hmono := stalk_ideal_monotone hle x
  rw [H_product_rule] at hmono
  have htop : stalk_ideal (optimal_ideal_sheaf k p A μ) x = ⊤ := top_le_iff.mp hmono
  have hx1 : x ∈ ideal_sheaf_vanishing_set (optimal_ideal_sheaf k p A μ) 1 :=
    ideal_sheaf_vanishing_antitone (optimal_ideal_sheaf k p A μ) hE hx
  have hxs : x ∈ (optimal_ideal_sheaf k p A μ).support := (ideal_sheaf_vanishing_one_iff_support _ x).1 hx1
  exact ((mem_support_iff_stalk_ne_top _ x).1 hxs) htop

theorem transfer_ideal_property_stratification_ideal_multiplicity (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (add_order_eq_n : ∀ x : ↥P, ideal_sheaf_order A x ≤ (μ : ℕ∞)) (H : P.IdealSheafData)
    (hH : ideal_sheaf_local_covering_condition k p A μ H) :
    ideal_sheaf_local_covering_condition k p (optimal_ideal_sheaf k p A μ) (factorial_times_lcm μ) H := by
  by_cases kernel_nonzero : (ideal_sheaf_vanishing_set A μ).Nonempty
  · have hmax : ideal_sheaf_bounded_and_nonvanishing A μ := ⟨(ideal_sheaf_bounded_by_iff A μ).2 add_order_eq_n, kernel_nonzero⟩
    have hcs : ideal_sheaf_vanishing_set (optimal_ideal_sheaf k p A μ) (factorial_times_lcm μ) = ideal_sheaf_vanishing_set A μ :=
      (h_nonzero_points_sum.resolution_hypothesis_7.invariant_preservation_property_proof k P p A μ hμ hmax (factorial_times_lcm μ)
        (mult_positive μ)).1
    have hmi : iterate_ideal_sheaf_op k p (optimal_ideal_sheaf k p A μ) (factorial_times_lcm μ) = iterate_ideal_sheaf_op k p A μ :=
      h_nonzero_points_sum.resolution_hypothesis_7.boundary_ideal_identity_main_result k P p A μ hμ hmax (factorial_times_lcm μ)
        (mult_positive μ)
    intro x
    obtain ⟨U, h_affine_open_5, hxU, p_j_eq_two_false⟩ := hH x
    refine ⟨U, h_affine_open_5, hxU, ?_⟩
    rcases p_j_eq_two_false with ⟨hdisj, htop⟩ | ⟨n, c, j, hypothesis_name, term_hwrngj⟩
    · refine Or.inl ⟨?_, htop⟩
      rw [hcs]
      exact hdisj
    · refine Or.inr ⟨n, c, j, hypothesis_name, ?_⟩
      intro i
      rw [hmi]
      exact term_hwrngj i
  · rw [Set.not_nonempty_iff_eq_empty] at kernel_nonzero
    have hcs : ideal_sheaf_vanishing_set (optimal_ideal_sheaf k p A μ) (factorial_times_lcm μ) = ∅ :=
      empty_vanishing_locus_preserved k p A μ hμ kernel_nonzero
    have h1 : iterate_ideal_sheaf_op k p A μ = ⊤ :=
      empty_support_implies_top k p A μ hμ kernel_nonzero
    have h2 : iterate_ideal_sheaf_op k p (optimal_ideal_sheaf k p A μ) (factorial_times_lcm μ) = ⊤ :=
      empty_support_implies_top k p (optimal_ideal_sheaf k p A μ) (factorial_times_lcm μ)
        (mult_positive μ) hcs
    intro x
    obtain ⟨U, h_affine_open_5, hxU, p_j_eq_two_false⟩ := hH x
    refine ⟨U, h_affine_open_5, hxU, ?_⟩
    rcases p_j_eq_two_false with ⟨hdisj, htop⟩ | ⟨n, c, j, hypothesis_name, term_hwrngj⟩
    · refine Or.inl ⟨?_, htop⟩
      rw [hcs]
      exact Set.disjoint_left.2 (fun y hy => ((Set.mem_empty_iff_false y).mp hy).elim)
    · refine Or.inr ⟨n, c, j, hypothesis_name, ?_⟩
      intro i
      rw [h2, ← h1]
      exact term_hwrngj i

theorem locally_of_finite_type_2 (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.LocallyOfFiniteType (s.proj i ≫ S.stratum_inclusion) := by
  have h := (h_nonzero_points_sum.resolution_hypothesis_2 S hV s.to_ideal_sheaf_data i hi).locally_finite_type_13
  simp at h
  with_unfolding_all exact h

theorem smooth_3 (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.Smooth (s.proj i ≫ S.stratum_inclusion) := by
  have h := (h_nonzero_points_sum.resolution_hypothesis_2 S hV s.to_ideal_sheaf_data i hi).smooth
  simp at h
  with_unfolding_all exact h

theorem eval_eq_tower_map {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (H : X.IdealSheafData) (i : ℕ) :
    divisor_cover_construction.iterate_ideal_sheaf_along_sequence s H i = s.toscheme_tower.image_indices i H := by
  induction i with
  | zero =>
      rewrite [divisor_cover_construction.iterate_ideal_sheaf_zero, scheme_tower.pullback_ideal_sheaf_data_zero]
      rfl
  | succ n ih =>
      rewrite [divisor_cover_construction.iterate_ideal_sheaf_succ, scheme_tower.pullback_ideal_sheaf_data_succ, ih]
      rfl

theorem first_projection_preserves_property (S : torsion_data.{u})
    (u : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary) (H : S.scheme.IdealSheafData)
    (hH : tale_covering_condition S.stratum_inclusion [H]) :
    tale_covering_condition (u.proj 0 ≫ S.stratum_inclusion) [divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H 0] := by
  have h_vf_bound : u.proj 0 = u.isoZero.hom := u.proj_zero
  have h := stratification_invariant_under_iso S.stratum_inclusion u.isoZero [H] hH
  rw [divisor_cover_construction.iterate_ideal_sheaf_zero u H, h_vf_bound]
  exact h

private theorem prod_list_trivial_tail {X : Scheme.{u}} (f : ℕ → X.IdealSheafData)
    (hf : ∀ j, j ≠ 0 → f j = 1) (n : ℕ) :
    (List.map f (List.range (n + 1))).prod = f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      simp [hf (m + 1) (Nat.succ_ne_zero m)]

private theorem support_power_subset_support {X : Scheme.{u}} (A : X.IdealSheafData) (e : ℕ) :
    ((A ^ e).support : Set ↥X) ⊆ (A.support : Set ↥X) := by
  intro x hx
  have hx' : stalk_ideal (A ^ e) x ≠ ⊤ := (mem_support_iff_stalk_ne_top (A ^ e) x).1 hx
  refine (mem_support_iff_stalk_ne_top A x).2 ?_
  intro htop
  exact hx' (by rw [stalk_map_pow, htop, ← Ideal.one_eq_top, one_pow])

private theorem ideal_power_le_constructed (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) :
    A ^ factorial_times_lcm μ ≤ optimal_ideal_sheaf k p A μ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, μ = n + 1 := ⟨μ - 1, by omega⟩
  have moller_character_formula : iterated_integral_closure k p 0 A = A := rfl
  have hsum : (∑ j ∈ Finset.range (n + 1),
      ((n + 1) - j) * (if j = 0 then factorial_times_lcm (n + 1) else 0)) = (n + 1) * factorial_times_lcm (n + 1) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hcon
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hcon
  have hc : factorial_times_lcm (n + 1) ≤ ∑ j ∈ Finset.range (n + 1),
      ((n + 1) - j) * (if j = 0 then factorial_times_lcm (n + 1) else 0) := by
    rw [hsum]
    calc factorial_times_lcm (n + 1) = 1 * factorial_times_lcm (n + 1) := (one_mul _).symm
      _ ≤ (n + 1) * factorial_times_lcm (n + 1) :=
          Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) (le_refl _)
  have hle := prod_ideal_powers_bound k p A (n + 1)
    (fun j => if j = 0 then factorial_times_lcm (n + 1) else 0) hc
  have hf : ∀ j : ℕ, j ≠ 0 →
      iterated_integral_closure k p j A ^ (if j = 0 then factorial_times_lcm (n + 1) else 0) = 1 := by
    intro j hj
    simp [hj]
  have hA : A ^ factorial_times_lcm (n + 1) ≤
      (List.map (fun j => iterated_integral_closure k p j A ^ (if j = 0 then factorial_times_lcm (n + 1) else 0))
        (List.range (n + 1))).prod := by
    rw [prod_list_trivial_tail
      (fun j => iterated_integral_closure k p j A ^ (if j = 0 then factorial_times_lcm (n + 1) else 0)) hf n]
    simp [moller_character_formula]
  exact le_trans hA hle

theorem validity_preserved_under_construction (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (h_regular_embedding_2 : tale_covering_condition (s.proj s.length ≫ S.stratum_inclusion)
      (extra ++ (s.boundary s.length).drop keep)) :
    (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).good_hypotheses := by
  have h_pos_zero_two := h_nonzero_points_sum.resolution_hypothesis_2 S hV s.to_ideal_sheaf_data s.length (le_refl s.length)
  constructor
  case charZero => exact hV.charZero
  case locally_finite_type_13 =>
    rw [atlas_tower_lift_construction.extend_scheme_base_eq]
    exact hft
  case one_le_mult =>
    rw [atlas_tower_lift_construction.extend_scheme_mult_eq]
    exact mult_positive S.mult
  case quasi_compact_hyp =>
    have h := h_pos_zero_two.quasi_compact_hyp
    rw [atlas_tower_lift_construction.extend_scheme_base_eq]
    simp at h
    with_unfolding_all exact h
  case smooth =>
    rw [atlas_tower_lift_construction.extend_scheme_base_eq]
    exact smooth_3 h_nonzero_points_sum S hV s s.length (le_refl s.length)
  case tale_covering_3 =>
    rw [atlas_tower_lift_construction.extend_scheme_base_eq, atlas_tower_lift_construction.extend_scheme_boundary_eq]
    exact h_regular_embedding_2
  case generic_preservation_2 =>
    have nonvanishing_period := h_pos_zero_two.generic_preservation_2
    have hsupp : ((stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction S s hft).support : Set ↥(s.obj s.length)) ⊆
        ((s.ideal s.length).support : Set ↥(s.obj s.length)) := by
      have : CharZero S.base := hV.charZero
      have : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.stratum_inclusion) :=
        smooth_3 h_nonzero_points_sum S hV s s.length (le_refl s.length)
      have := hft
      have house_pow_le_pow_house := ideal_power_le_constructed S.base (s.proj s.length ≫ S.stratum_inclusion)
        (s.ideal s.length) S.mult hV.one_le_mult
      exact Set.Subset.trans (Scheme.IdealSheafData.support_antitone house_pow_le_pow_house)
        (support_power_subset_support (s.ideal s.length) (factorial_times_lcm S.mult))
    rw [stratification_lift_construction.blowup_ideal_eq_target]
    unfold ideal_sheaf_smooth_resolution.gen_generic_preservation
    intro T hT hsub
    exact nonvanishing_period T hT (Set.Subset.trans hsub hsupp)

theorem locally_noetherian_after_construction (h_resolution_hyp : inductive_hypothesis_for_resolution.{u}) (S : torsion_data.{u})
    (_hV : S.good_hypotheses) (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).good_hypotheses)
    (u : stratification_lift_construction.thickening_data S s hft extra keep) (i : ℕ) (hi : i ≤ u.length) :
    AlgebraicGeometry.IsLocallyNoetherian ((scheme_tower.to_diagram u.toblowup_sequence).obj i) := by
  have hi' : i ≤ u.toblowup_sequence.length := hi
  have hN : AlgebraicGeometry.IsNoetherian (u.toblowup_sequence.blowup_sequence_term i) :=
    tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds hVc u i hi'
  exact inferInstanceAs (AlgebraicGeometry.IsLocallyNoetherian (u.toblowup_sequence.blowup_sequence_term i))

abbrev extract_stratification_sequence (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (u : stratification_lift_construction.thickening_data S s hft extra keep)
    (main_conjunction_third_group_holds : (scheme_tower.to_diagram u.toblowup_sequence).tower_conditions (s.proj s.length ≫ S.stratum_inclusion)
      (s.ideal s.length) S.mult (s.boundary s.length)) :
    deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length) S.mult
      (s.boundary s.length) :=
  (scheme_tower.to_diagram u.toblowup_sequence).build_tower_object (s.proj s.length ≫ S.stratum_inclusion)
    (s.ideal s.length) S.mult (s.boundary s.length) main_conjunction_third_group_holds

theorem restricted_stratum_nonempty (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (P : ℕ → Prop) (T : torsion_data.{u})
    (h : blowup_boundary_convergence.valid_induction_hypothesis P T) :
    (atlas_tower_lift_construction.atlas_chart_object T h.valid).good_hypotheses :=
  h_nonzero_points_sum.h_inductive_hypothesis T h.valid h.invariant_preservation_second
    (atlas_tower_lift_construction.constructed_derivative_bound_satisfies_property T h.valid
      (h_nonzero_points_sum.ih_for_resolution T h.valid h.invariant_preservation_second))

theorem ideal_multiplicity_bound_stratification_ideal_multiplicity (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (P : ℕ → Prop) (T : torsion_data.{u})
    (h : blowup_boundary_convergence.valid_induction_hypothesis P T) :
    ∀ x : ↥(atlas_tower_lift_construction.atlas_chart_object T h.valid).scheme,
      ideal_sheaf_order (atlas_tower_lift_construction.atlas_chart_object T h.valid).ideal x ≤
        ((atlas_tower_lift_construction.atlas_chart_object T h.valid).mult : ℕ∞) := by
  have := h.valid.locally_finite_type_13
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  have hμ : 1 ≤ T.mult := h.valid.one_le_mult
  have hmax : ideal_sheaf_bounded_and_nonvanishing T.ideal T.mult :=
    ⟨(ideal_sheaf_bounded_by_iff T.ideal T.mult).2 h.invariant_preservation_second, h.vanishing_set_nonempty⟩
  have H := h_nonzero_points_sum.resolution_hypothesis_7.invariant_preservation_property_proof T.base T.scheme T.stratum_inclusion T.ideal
    T.mult hμ hmax (factorial_times_lcm T.mult) (mult_positive T.mult)
  intro x
  exact (smooth_comap_ideal_sheaf_stalk_eq T.base T.stratum_inclusion (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
    (atlas_tower_lift_construction.ideal_sup_weighted_product T h.valid) x).trans_le (H.2 _)

theorem regularity_from_valid_data (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (P : ℕ → Prop)
    (T : torsion_data.{u}) (h : blowup_boundary_convergence.valid_induction_hypothesis P T) :
    @ideal_sheaf_local_covering_condition (atlas_tower_lift_construction.atlas_chart_object T h.valid).base _
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).scheme
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion
      (restricted_stratum_nonempty h_nonzero_points_sum P T h).locally_finite_type_13
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).ideal
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid) := by
  have hft : AlgebraicGeometry.LocallyOfFiniteType
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion :=
    (restricted_stratum_nonempty h_nonzero_points_sum P T h).locally_finite_type_13
  have key := h_nonzero_points_sum.resolution_hypothesis_4 T h.valid
    (atlas_tower_lift_construction.constructed_derivative_bound_satisfies_property T h.valid
      (h_nonzero_points_sum.ih_for_resolution T h.valid h.invariant_preservation_second))
  rw [atlas_tower_lift_construction.pullback_mult_simp]
  exact key

theorem membership_from_valid_data (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (P : ℕ → Prop) (T : torsion_data.{u})
    (h : blowup_boundary_convergence.valid_induction_hypothesis P T) :
    tale_covering_condition (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion
      [atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid] :=
  h_nonzero_points_sum.resolution_hypothesis_6 T h.valid
    (atlas_tower_lift_construction.constructed_derivative_bound_satisfies_property T h.valid
      (h_nonzero_points_sum.ih_for_resolution T h.valid h.invariant_preservation_second))

end stratification_ideal_multiplicity

end ideal_sheaf_smooth_resolution

end
