module
public import Proofs.homogeneous_vanishing_relations
public import Proofs.transcendence_degree_bound_2
public import Proofs.derivation_span_preservation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.divisibility_closure_condition
open MvPolynomial gluing_data_structure_derivation_height_main
variable (S : number_field_setup)

def bounded_transcendence_degree_homogeneous_vanishing_and_relations (A : Set (S.G.pointed_stalk_hom S.E)) (d : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (W : S.G.pointed_stalk_hom L),
    S.vanishing_condition_transcendence_setup A W → ∀ (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L), W.compatibility_condition_extension_data_boundedness y → S.ω.base_point_condition b y →
      Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)) ≤ d

theorem exists_bounded_transcendence_degree (A : Set (S.G.pointed_stalk_hom S.E)) (hA : (0 : S.G.pointed_stalk_hom S.E) ∈ A) :
    ∃ (d : ℕ) (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L) (_ : IsScalarTower S.k S.E L)
      (W : S.G.pointed_stalk_hom L) (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L), S.ω.base_point_condition b y ∧ W.compatibility_condition_extension_data_boundedness y ∧ S.vanishing_condition_transcendence_setup A W ∧
      (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)) ∧ bounded_transcendence_degree_homogeneous_vanishing_and_relations S A d := by
  classical
  let P : ℕ → Prop := fun n => ∃ (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L)
    (_ : IsScalarTower S.k S.E L) (W : S.G.pointed_stalk_hom L) (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L),
      S.ω.base_point_condition b y ∧ W.compatibility_condition_extension_data_boundedness y ∧ S.vanishing_condition_transcendence_setup A W ∧ (n : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y))
  have hP0 : P 0 := by
    obtain ⟨b, y, hy, hW⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous (0 : S.G.pointed_stalk_hom S.E)
    exact ⟨S.E, inferInstance, inferInstance, inferInstance, inferInstance, 0, b, y, hy, hW,
      fun q e hq h => h 0 hA, by simp⟩
  have h_subset_span : ∀ n, P n → n ≤ S.r + 1 := by
    rintro n ⟨L, _, _, _, _, W, b, y, -, -, -, hn⟩
    exact_mod_cast hn.trans (def_main_prop_8.adjoin_trdeg_bound S.E y)
  have h_divides_2 : P (Nat.findGreatest P (S.r + 1)) := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  obtain ⟨L, _, _, _, _, W, b, y, hy, hW, h_complexity_bound_3, hd⟩ := h_divides_2
  refine ⟨Nat.findGreatest P (S.r + 1), L, inferInstance, inferInstance, inferInstance, inferInstance, W, b, y, hy,
    hW, h_complexity_bound_3, hd, ?_⟩
  intro L' _ _ _ _ W' w'_hyp b' y' hW' hc'
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1
    ((def_main_prop_8.adjoin_trdeg_bound S.E y').trans_lt Cardinal.natCast_lt_aleph0)
  rw [hm] at hlt
  have hdm : Nat.findGreatest P (S.r + 1) < m := by exact_mod_cast hlt
  have hP1 : P (Nat.findGreatest P (S.r + 1) + 1) :=
    ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, W', b', y', hc', hW', w'_hyp, by
      rw [hm]; exact_mod_cast hdm⟩
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h_subset_span _ hP1) hP1

theorem membership_transfer_via_span {A : Set (S.G.pointed_stalk_hom S.E)} (hA : ∀ p : S.G.pointed_stalk_hom S.E, S.vanishing_condition_transcendence_setup A p → p ∈ A) {K : Type}
    [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] {P : S.G.pointed_stalk_hom K} (hP : S.vanishing_condition_transcendence_setup A P)
    {p : S.G.pointed_stalk_hom S.E} (hp : p ∈ S.frobenius_twisted_vector P) : p ∈ A :=
  hA p fun q e hq h0 => hp q e hq (hP q e hq h0)

theorem constant_map_span_self {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (p : S.G.pointed_stalk_hom S.E) : p.structure_equivalence_under_substitution S.E (S.const L p) :=
  pointed_stalk_hom.eq_of_alg_hom_image (AlgHom.id S.E S.E) Function.injective_id (Algebra.ofId S.E L) p.1.rep
    (pointed_stalk_hom.representative_satisfies_representative_relation p) (S.G.base_change_map_ideal_hom_spec S.homogeneous _ (pointed_stalk_hom.representative_satisfies_representative_relation p))

theorem additive_combination_in_span (H : AddSubgroup (S.G.pointed_stalk_hom S.E))
    (hH : ∀ p : S.G.pointed_stalk_hom S.E, S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) p → p ∈ H) {d : ℕ}
    (hd : bounded_transcendence_degree_homogeneous_vanishing_and_relations S (H : Set (S.G.pointed_stalk_hom S.E)) d) {K K' : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] [Field K'] [Algebra S.k K'] [Algebra S.E K'] [IsScalarTower S.k S.E K']
    {Z : S.G.pointed_stalk_hom K} (morphism_evaluation_at_points : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) Z) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K}
    (hy : Z.compatibility_condition_extension_data_boundedness y) (hb : S.ω.base_point_condition b y) (h_d_exists : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y))) {η : S.G.pointed_stalk_hom K'}
    (hη : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) η) {z w c : S.G.pointed_stalk_hom S.E} (hz : z ∈ S.frobenius_twisted_vector Z)
    (hw : w ∈ S.frobenius_twisted_vector η) (hc : c ∈ S.frobenius_twisted_vector η) : z + w - c ∈ S.frobenius_twisted_vector Z := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hwH : w ∈ H := membership_transfer_via_span S hH hη hw
  have is_unit_preserved_under_ring_map : ∀ t : S.G.pointed_stalk_hom S.E, S.const S.E t = t := fun t => S.G.map_scalar_tower_self_is_id S.homogeneous t
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := tensor_product_transcendence_degree.embed_two_extensions_into_common_field S.k S.E K K'
  have hZ' : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) (Z + S.const K w) := add_const_preserves_relation S H morphism_evaluation_at_points hwH
  have hX := tensor_product_difference_relation S H i i' hi hZ' hη
  have hXZ : (S.G.map S.homogeneous (i.restrictScalars S.k) (Z + S.const K w) -
      S.G.map S.homogeneous (i'.restrictScalars S.k) η).structure_equivalence_under_substitution S.E Z := by
    have h1 : (Z + S.const K w).structure_equivalence_under_substitution S.E (Z + S.const K w) := fun _ _ _ h => h
    have h2 : η.structure_equivalence_under_substitution S.E (S.const K w) := pointed_stalk_hom.structure_equivalence_under_substitution.trans hw (constant_map_span_self S w)
    have := S.G.difference_of_maps_in_ideal S.homogeneous i i' hi h1 h2
    rwa [add_sub_cancel_right] at this
  set X := S.G.map S.homogeneous (i.restrictScalars S.k) (Z + S.const K w) -
    S.G.map S.homogeneous (i'.restrictScalars S.k) η with h_ratio_quantity_eq
  have kernel_nonzero : X.1.rep b ≠ 0 := hXZ.ne_zero_of_equiv (pointed_stalk_hom.representative_satisfies_representative_relation X) hy (by rw [hb.2.1]; exact one_ne_zero)
  have h_compat_bounded_8 : X.compatibility_condition_extension_data_boundedness ((X.1.rep b)⁻¹ • X.1.rep) := (pointed_stalk_hom.representative_satisfies_representative_relation X).smul (inv_ne_zero kernel_nonzero)
  have tail_in_ball : ((X.1.rep b)⁻¹ • X.1.rep) b = 1 := by simp [inv_mul_cancel₀ kernel_nonzero]
  have h_complex_lift : S.ω.base_point_condition b ((X.1.rep b)⁻¹ • X.1.rep) :=
    ⟨hb.1, tail_in_ball, fun j => h_compat_bounded_8.system_aeval_vanishing S.homogeneous j⟩
  have h_subset_4 : Z.structure_equivalence_under_substitution S.E X :=
    hXZ.eq_of_specialization_with_trdeg_bound h_compat_bounded_8 hy tail_in_ball hb.2.1 ((hd K₂ X hX b _ h_compat_bounded_8 h_complex_lift).trans h_d_exists)
  have h3 : (Z + S.const K w).structure_equivalence_under_substitution S.E (z + w) := by
    have := number_field_setup.specialization_equivalence.congruence_add_const S hz w
    rwa [is_unit_preserved_under_ring_map] at this
  have h4 := S.G.difference_of_maps_in_ideal S.homogeneous i i' hi h3 hc
  exact h_subset_4.trans h4

end valuation_height_bounds_4.derivation_height_main.divisibility_closure_condition
