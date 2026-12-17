import Proofs.bounded_integral_coefficients
import Proofs.integral_closure_valuation_2

set_option autoImplicit false
open MvPolynomial NumberField
namespace derivation_frame_existence
open completion_lipschitz_norm_bounds
theorem valuation_height_bound_chain_implication : nullstellensatz_certificates_exist → subst_operational_identities → integral_model_coefficient_characterization → main_frame_existence_theorem → height_bound_algebraic_independent_specialization_derivation_frame_existence_3 → height_bound_properties_derivation_frame_existence → bivariate_eval_subalgebra → degree_at_least_three_specialization_property := by
  intro e_anticommutation pointwise_subset_of_family_eq gi fb paired_weight_bracket_h_e_op_o sh sp n d K _ _ x d3 top
  obtain ⟨e⟩ := e_anticommutation n d
  obtain ⟨ψ, gt_implies_trivial_gt⟩ : ∃ ψ : Fin e.s → MvPolynomial (bounded_multi_indices n d) ℚ, ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : bounded_multi_indices n d → F), O.valuation (d : F) = 1 →
      (ramification_condition_ramification_uniformization O (degree_bounded_polynomial y) ↔ (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) := ⟨fun l => val (degree_bounded_polynomial X) (e.φ l), fun F _ _ O y h => by
    refine (gi n d e F O (degree_bounded_polynomial y) (hom y) h).trans (and_congr lift_mv_poly (exists_congr fun l => Eq.congr_left (congrArg _ ?_)))
    refine Eq.trans (congrArg (val · _) ?_) (((pointwise_subset_of_family_eq n _ (degree_bounded_polynomial X)).2.2.2.2.2.1 F (aeval y : MvPolynomial _ ℚ →ₐ[ℚ] F).toRingHom).2.2.2.1 _)
    exact ((map_sum _ _ _).trans (Finset.sum_congr rfl fun α _ => (map_monomial _ _ _).trans (congrArg _ (aeval_X y α)))).symm⟩
  have commute_with_ring_hom : ∀ {F : Type} [Field F] {a : F}, a ≠ 0 → (⊤ : ValuationSubring F).valuation a = 1 := fun h => valuation_one_iff_unit.2 ⟨h, trivial, trivial⟩
  have d0 : d ≠ 0 := by omega
  by_cases z : ∃ l, aeval x (ψ l) ≠ 0
  swap
  · refine ⟨1, by simp, fun r => ⟨0, fun F _ _ N y _ theta_nonvanishing_bound go h _ => ?_⟩⟩
    obtain ⟨l, u⟩ := ((gt_implies_trivial_gt F ⊤ y (commute_with_ring_hom (Nat.cast_ne_zero.2 d0))).1 (go ⊤ (commute_with_ring_hom (Nat.cast_ne_zero.2 theta_nonvanishing_bound.ne')))).2
    exact (z ⟨l, mt (h _) (valuation_one_iff_unit.1 u).1⟩).elim
  have tt : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔
      (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := fun O o => by
    simp only [Set.exists_mem_image, Set.insert_subset_iff, Set.range_subset_iff, valuation_one_iff_unit]
    exact ⟨fun ⟨l, a, b, c⟩ => ⟨c, l, a, mem_2 o c _, b⟩, fun ⟨c, l, a, _, b⟩ => ⟨l, a, b, c⟩⟩
  obtain ⟨F₀, lift_upper_half_plane, sum_is_type_fn⟩ := (gt_implies_trivial_gt K ⊤ x (commute_with_ring_hom (Nat.cast_ne_zero.2 d0))).2 ⟨fun _ => trivial, z.imp fun _ => commute_with_ring_hom⟩
  replace sum_is_type_fn := ((pointwise_subset_of_family_eq n _ F₀).2.2.2.2.2.1 K (⊤ : ValuationSubring K).subtype).2.2.2.2 sum_is_type_fn
  rw [lift_upper_half_plane] at sum_is_type_fn
  obtain ⟨p, m, τ, f, g, ind, pair_zero_eq_eq, al, fr⟩ := fb n d ℚ K (degree_bounded_polynomial x) _ d3 (hom x) sum_is_type_fn ((Set.toFinite _).image _) fun T u O o v => ⟨degree_bounded_polynomial x, 1,
    (gt_implies_trivial_gt K O x (valuation_one_iff_unit.2 ⟨Nat.cast_ne_zero.2 d0, natCast_mem O d, by simpa using o (d : ℚ)⁻¹⟩)).2 ((tt O o).1 ⟨T, u, v⟩), (pointwise_subset_of_family_eq n _ _).1.symm⟩
  obtain ⟨u₀, w, u0, hw, h1⟩ := paired_weight_bracket_h_e_op_o K _ e.s p m x ψ τ f top z ind pair_zero_eq_eq fun O o => by
    simpa only [tt O o] using fr O o
  choose Q hQ using fun α => den (k := ℚ) (al α)
  obtain ⟨u, u1, h2⟩ := sp n d p K x τ g Q u₀ w top hw hQ
  refine ⟨u * u₀, by rw [map_mul]; exact mul_ne_zero u1 u0, fun r => ?_⟩
  obtain ⟨a, h1⟩ := h1 r
  obtain ⟨b, h2⟩ := h2 r
  obtain ⟨c, span_2, h3⟩ := le_of_le_default a (Nat.pos_of_ne_zero d0) b
  refine ⟨c, fun F _ _ N y hr theta_nonvanishing_bound go h ne => ?_⟩
  obtain ⟨H, H1, l1, sum_type_cardinality_bound⟩ := h3 N |(discr F : ℝ)| theta_nonvanishing_bound (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have equiv_fin_to_finsupp : ∀ {L : Type} [Field L] {A B : ℝ} {t : L}, A ≤ B → size_bound_class A t → size_bound_class B t := fun l s => ⟨s.1.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩, fun ι => (s.2 ι).trans l⟩
  obtain ⟨L, _, _, _, g', rk, s⟩ := h2 F y H hr H1 h ne fun j => equiv_fin_to_finsupp (l1 _ (h1 F y (N * d) hr (Nat.mul_pos theta_nonvanishing_bound (Nat.pos_of_ne_zero d0)) h
    (right_ne_zero_of_mul (map_mul (aeval y) u u₀ ▸ ne)) (fun O v => (gt_implies_trivial_gt F O y (value_group_invariant_under_reindexing (mul_comm N d ▸ v))).1 (go O (value_group_invariant_under_reindexing v))) j)) (sh F _).1
  exact ⟨L, _, ‹_›, _, g', rk.trans span_2, fun α => equiv_fin_to_finsupp sum_type_cardinality_bound (s α)⟩
end derivation_frame_existence
