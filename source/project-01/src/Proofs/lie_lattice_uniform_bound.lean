import Proofs.abelian_variety_l_function
import Proofs.complex_torus_lattice_mono

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice
open abelian_variety_computability Module Matrix CategoryTheory MonObj
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure lie_lattice_structured_proposition : Prop where
  lattice_span : bounded_isomorphism_conjecture
  num : ackermann_growth_bounds_3
  homogeneous_independent_count_bound : property_with_bound
  bas : axiom_height_growth_bound
  subfield_gen : bounded_set_finiteness
  main_result_6_2 : dense_implies_nonempty_extension
  map_aeval_2 : ranking_property
  nilpotent_ideal_membership : L_function_equivalence
  dual_torsion_pairing_from_product_properties : dual_torsion_pairing
  up : ultrafilter_limit_structure_probabilistic_independence_bounds_2
  p_torsion_main_result : dual_universal_cover_pairing
  restricted_product_implies_bounded_finite_field : bounded_finite_dimensional_field
  res : all_embeddings_extend
  affine_transform : existence_of_Hodge_point
  tendsto_coe_completion : dual_implies_ring_property
  bounded_dual_bound_trivial : bounded_dual_bound
  cross_dual_property_holds : cross_dual_property
  tsub : subgroup_dual_property
  namespace_main_result : embedding_dual_bound
  main_result_under_hypothesis : canonical_dual_property

theorem up_preserves_property_complex_torus_lattice {K : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} {g} (Φ : dual_basis_structure_galois_valuation_descent A g) (u) : exact_character_property (Φ.up u) := fun n =>
  ⟨u.injective.comp (Φ.unit_product_from_list n).1, fun P => by
    obtain ⟨Q, rfl⟩ := u.surjective P
    rw [← map_pow, u.map_eq_one_iff, ← (Φ.unit_product_from_list n).2]
    exact exists_congr fun _ => u.injective.eq_iff⟩

namespace lie_lattice_structured_proposition
variable (o : lie_lattice_structured_proposition) {g d R : ℕ} (s : Sc (32 * (g + 1) ^ 2) R)
include o s

omit o in
theorem le : 4 * g ≤ R := (s.2 g (by nlinarith)).2.2

theorem nth_element {K : intermediate_field_Q_abelian_variety_classification} [NumberField K] (A B : proper_integral_group_scheme K) (e : algebraic_closure_Q_abelian_variety_classification →+* ℂ) (l : finrank ℚ K ≤ d)
    (a : A.topological_krull_dim_nat_ramification_uniformization ≤ g) (b : B.topological_krull_dim_nat_ramification_uniformization ≤ g) {Φ : dual_basis_structure_galois_valuation_descent A A.topological_krull_dim_nat_ramification_uniformization} {Φ' : dual_basis_structure_galois_valuation_descent B B.topological_krull_dim_nat_ramification_uniformization} (p : Real e Φ)
    (p' : Real e Φ') : ∃ (k : field_structure_def) (r : lie_algebra_slice_axioms_bundle k →* stabilizer_of_intermediate_field K) (c : _), approximation_data_structure_inner_product_convergence e r ∧ star_compatible_homomorphism c ∧ full_data_structure_complex_torus_lattice Φ.L Φ'.L r c (power_sum_product_bound 61 R d) := by
  have q := le s
  obtain ⟨k₁, f₁, d₁, m₁, h₁⟩ := o.restricted_product_implies_bounded_finite_field K A A e _ Φ R p s.1 (by omega)
  obtain ⟨k₂, f₂, d₂, -, h₂⟩ := o.restricted_product_implies_bounded_finite_field K B B e _ Φ' R p' s.1 (by omega)
  obtain ⟨k, l₁, l₂, f, prod_map_scalar_id, c, hc⟩ := o.subfield_gen k₁ k₂ f₁ f₂
  obtain ⟨r, hr⟩ := o.res K e k fun x => l₁ (m₁ x)
  obtain ⟨χ, hχ⟩ := o.map_aeval_2 K
  refine ⟨k, r, c, hr, hc, (o.lattice_span _ _ _ Φ.L Φ'.L g R k r c χ (by simp; omega) (by simp; omega) s f hc
    ⟨hχ A e _ Φ p, o.nilpotent_ideal_membership K A A e _ _ Φ Φ p p, h₁ k l₁ r hr⟩ ⟨hχ B e _ Φ' p', o.nilpotent_ideal_membership K B B e _ _ Φ' Φ' p' p', h₂ k l₂ r hr⟩
    (o.nilpotent_ideal_membership K A B e _ _ Φ Φ' p p') (o.nilpotent_ideal_membership K B A e _ _ Φ' Φ p' p)).mono
    (o.num.1 60 2 61 R _ _ s.1 (by omega) (by omega) (prod_map_scalar_id.trans (le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul
      (d₁.trans (Nat.mul_le_mul_left _ l)) (d₂.trans (Nat.mul_le_mul_left _ l))) 2)
      ((o.num.2.1 0 R d s.1).2.2 0 (Nat.zero_le _)).2.2)))⟩

theorem sequence_selector_def (h : power_sum_product_bound 99 R d ≤ bound g d) : power_sum_product_bound 61 R d ≤ bound g d ∧ power_sum_product_bound 1 R (power_sum_product_bound 61 R d) ≤ bound g d :=
  ⟨(o.num.1 61 0 99 R _ _ s.1 (by omega) (by omega) (o.num.2.1 0 R _ s.1).1).trans h,
    (o.num.1 1 61 99 R _ _ s.1 (by omega) (by omega) le_rfl).trans h⟩
end lie_lattice_structured_proposition

theorem encard_subset_finset_bound {α : Type} {S T : Set α} {a b : ℕ} (h : T.encard ≤ a) (l : a ≤ b) (s : S ⊆ T) :
    ∃ F : Finset α, F.card ≤ b ∧ ∀ x, x ∈ F ↔ x ∈ S := by
  have f := (Set.finite_of_encard_le_coe h).subset s
  refine ⟨f.toFinset, le_trans (ENat.natCast_le_natCast.1 ?_) l, fun _ => f.mem_toFinset⟩
  rw [← f.encard_eq_coe_toFinset_card]
  exact (Set.encard_le_encard s).trans h

theorem main_struct_implies_complex_torus_lattice_2 (o : lie_lattice_structured_proposition) : uniform_ring_bound := fun g d => by
  rcases d.eq_zero_or_pos with rfl | d₀
  · exact ⟨∅, Nat.zero_le _, by simp, fun K _ A l => absurd l finrank_pos.not_ge⟩
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.sequence_selector_def s (h d d₀)
  have q := lie_lattice_structured_proposition.le s
  obtain ⟨S, c, m⟩ := encard_subset_finset_bound (S := {O | Order (power_sum_product_bound 61 R d) O ∧ truncation_cone_approximation O.toAddSubgroup})
    (o.homogeneous_independent_count_bound (Fin g ⊕ Fin g) R (power_sum_product_bound 61 R d) s.1 (by simp; omega)).1 z.2 fun _ b => ⟨b.1.1, b.2⟩
  refine ⟨S, c, fun O b => ((m O).1 b).1.mono z.1, ?_⟩
  rintro K _ A l rfl
  obtain ⟨e, -⟩ := (o.affine_transform K A A (Classical.arbitrary _)).1
  obtain ⟨Φ, p⟩ := o.main_result_6_2 K A A e
  obtain ⟨u, hu⟩ := o.up K A A
  obtain ⟨k, r, c, -, -, P⟩ := o.nth_element s A A e l le_rfl le_rfl p p
  obtain ⟨v, O, a₁, a₂, a₃⟩ := P.ord ⊥
  obtain ⟨v', O', b₁, b₂, b₃⟩ := P.ord ⊤
  exact ⟨⟨O, (m O).2 ⟨a₁, a₂⟩, o.tendsto_coe_completion _ _ _ _ _ _ v O (up_preserves_property_complex_torus_lattice Φ u) (o.p_torsion_main_result K A A e _ _ Φ Φ u u p p hu hu) a₃⟩,
    O', (m O').2 ⟨b₁, b₂⟩, o.tendsto_coe_completion _ _ _ A.toGrp _ _ v' O' Φ.unit_product_from_list (o.dual_torsion_pairing_from_product_properties K A A e _ _ Φ Φ p p) b₃⟩

theorem main_struct_implies_complex_torus_lattice_3 (o : lie_lattice_structured_proposition) : uniform_lie_algebra_bound := fun g d => by
  rcases d.eq_zero_or_pos with rfl | d₀
  · exact ⟨∅, Nat.zero_le _, by simp, fun K _ A l => absurd l finrank_pos.not_ge⟩
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.sequence_selector_def s (h d d₀)
  have q := lie_lattice_structured_proposition.le s
  obtain ⟨S, c, m⟩ := encard_subset_finset_bound (o.homogeneous_independent_count_bound (Fin g ⊕ Fin g) R (power_sum_product_bound 61 R d) s.1 (by simp; omega)).2 z.2 subset_rfl
  refine ⟨S, c, fun x b => theta_structure_torus_fourier_theta_series.mono z.1 ((m x).1 b), ?_⟩
  rintro K _ A l rfl σ
  obtain ⟨⟨e, rfl⟩, a, b⟩ := o.affine_transform K A A σ
  refine ⟨a, fun Λ hΛ => ?_⟩
  obtain ⟨Φ, p⟩ := o.main_result_6_2 K A A e
  obtain ⟨k, r, c, -, -, P⟩ := o.nth_element s A A e l le_rfl le_rfl p p
  obtain ⟨v, j, E, a₁, a₂, a₃⟩ := P.main_theorem_assembly_3
  obtain ⟨Q, hQ⟩ := b e _ Φ Λ p hΛ
  exact ⟨_, j, E, o.bas _ _ Λ Q _ j v hQ a₁, a₂, (m _).2 a₃⟩

theorem main_result_covering_existence_bounds (o : lie_lattice_structured_proposition) : galois_automorphisms_alg_closure := fun g d K _ A B l a b => by
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.sequence_selector_def s (h d (finrank_pos.trans_le l))
  have q := lie_lattice_structured_proposition.le s
  obtain ⟨e, -⟩ := (o.affine_transform K A A (Classical.arbitrary _)).1
  obtain ⟨Φ, p⟩ := o.main_result_6_2 K A A e
  obtain ⟨Φ', p'⟩ := o.main_result_6_2 K B B e
  obtain ⟨u, hu⟩ := o.up K A A
  obtain ⟨u', hu'⟩ := o.up K B B
  obtain ⟨k, r, c, hr, hc, P⟩ := o.nth_element s A B e l a b p p'
  have w : power_sum_product_bound 61 R d ^ card (matrix_quadratic_forms_2.frobenius_energy_measure A.topological_krull_dim_nat_ramification_uniformization) ≤ bound g d :=
    ((o.num.2.1 0 R _ s.1).2.2 _ (by simp; omega)).2.1.trans z.2
  have P' := P.mono z.1
  have D := o.dual_torsion_pairing_from_product_properties K A B e _ _ Φ Φ' p p'
  have D₀ := o.dual_torsion_pairing_from_product_properties K A A e _ _ Φ Φ p p
  have T := o.namespace_main_result K A A e _ Φ k r c _ _ hr hc w P.tor
  exact ⟨⟨o.bounded_dual_bound_trivial _ _ _ _ A.toGrp B.toGrp _ _ _ _ _ Φ.unit_product_from_list Φ'.unit_product_from_list D w (P.iso ⊤),
    o.bounded_dual_bound_trivial _ _ _ _ _ _ _ _ _ _ _ (up_preserves_property_complex_torus_lattice Φ u) (up_preserves_property_complex_torus_lattice Φ' u') (o.p_torsion_main_result K A B e _ _ Φ Φ' u u' p p' hu hu') w (P.iso ⊥)⟩,
    (o.cross_dual_property_holds K A B _ _ Φ Φ' _).1 D P'.main_result_four_hypotheses, o.tsub K A A _ Φ _ D₀ P'.sub P'.from_2, (o.cross_dual_property_holds K A B _ _ Φ Φ' _).2 D₀ P'.mapped_sub,
    T, o.main_result_under_hypothesis K A A Φ _ T⟩

end complex_torus_lattice
