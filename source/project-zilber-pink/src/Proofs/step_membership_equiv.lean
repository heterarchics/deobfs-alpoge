module
public import Proofs.galois_ideal_short_vector
import Proofs.matrix_map_height_identities
import Proofs.step_integral_lattice
import Proofs.step_integral_minimizer
import Proofs.step_function_lattice_metric
import Proofs.subobject_sup_inf_closure
import Proofs.bilinear_form_valuation_bound
import Proofs.reduction_map_monotonicity
import Proofs.reduction_map_commutes
import Proofs.lattice_step_range_map
import Proofs.adapted_element_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.equivariant_group_action_distance
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

namespace field_step_membership_approximation

def field_step_membership {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (y : W.M.F) : Prop := ∀ c, y.step c ∈ W.step_family

theorem field_step_membership_of_element {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.exact_normal_structure) : field_step_membership W (W.F x) :=
  fun c => ⟨x, c, hx, rfl⟩

theorem field_step_membership.quantize_step {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {y : W.M.F} (h : field_step_membership W y) (δ θ : ℝ)
    (hδ : 0 < δ) : field_step_membership W (y.quantize_step δ θ hδ) :=
  fun a => h _

theorem field_step_membership.is_rat_trunc {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {y : W.M.F} (h : field_step_membership W y) (R : ℝ≥0) :
    field_step_membership W (y.is_rat_trunc R) := by
  intro a
  show (if a ≤ -(R : ℝ) then ⊤ else if a ≤ (R : ℝ) then y.step a else ⊥) ∈ W.step_family
  split_ifs
  · exact W.top_in
  · exact h a
  · exact W.bot_in

theorem finite_step_dense_approximation {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (hm : lift_sum_formula (W.M.Sub Unit) = 1) {y : W.M.F}
    (h : field_step_membership W y) {ε : ℝ} (hε : 0 < ε) :
    ∃ y' : W.M.F, (Set.range y'.step).Finite ∧ field_step_membership W y' ∧ dist y y' < ε := by
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (step_function_structure_entropy_decomposition_determinant.shift_approximates_x (y.quantize_step (ε / 2) 0 hδ))).2 (ε / 2) hδ).exists
  refine ⟨(y.quantize_step (ε / 2) 0 hδ).is_rat_trunc n, step_function_structure_entropy_decomposition_determinant.has_finite_step_range y 0 hδ n, (h.quantize_step _ _ _).is_rat_trunc _, ?_⟩
  have h1 : dist y (y.quantize_step (ε / 2) 0 hδ) ≤ ε / 2 := by
    simpa [hm] using step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (θ := 0) hδ y
  calc dist y ((y.quantize_step (ε / 2) 0 hδ).is_rat_trunc n)
      ≤ dist y (y.quantize_step (ε / 2) 0 hδ) + dist (y.quantize_step (ε / 2) 0 hδ) ((y.quantize_step (ε / 2) 0 hδ).is_rat_trunc n) :=
        dist_triangle _ _ _
    _ < ε := by linarith

end field_step_membership_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L) (p : transcendental_witness L) {y z : h.W.M.F}

theorem equivariant_finite_step_commute (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : h.W.M.F) (hy : (Set.range y.step).Finite) :
    (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).step_function_map (h.W.map_submodule_by_linear g y) = (h.universal_parametrization_main p).eval_preserves_domain g ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).step_function_map y) := by
  have alg_hom_result : (Set.range (h.W.map_submodule_by_linear g y).step).Finite := by
    have e : Set.range (h.W.map_submodule_by_linear g y).step = (fun S => (h.W.act.hom g).app Unit S) '' Set.range y.step := by
      ext U; simp [h.W.step_commutes_with_group_action_admissible_group_action]
    rw [e]; exact hy.image _
  have hu := (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).range_finite_2 y hy
  have hw := (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).range_finite_2 _ alg_hom_result
  have h_unit_coeff_in_c : ∀ (S : h.W.M.Sub Unit) (β : ℝ), (h.fromBlocks_2 p).T.nat_poly_bound_growth_bound_predicates β ((h.fromBlocks_2 p).conjugate_tau S) ∈ (h.fromBlocks_2 p).T.C Unit :=
    fun S β => (h.fromBlocks_2 p).T.power_in_span β _ ((h.fromBlocks_2 p).approx_dual_basis S).1.1
  have key : ∀ β : ℝ, (h.fromBlocks_2 p).T.nat_poly_bound_growth_bound_predicates (-β) ((h.fromBlocks_2 p).conjugate_tau ((h.W.map_submodule_by_linear g y).step β)) =
      (h.universal_parametrization_main p).app g ((h.fromBlocks_2 p).T.nat_poly_bound_growth_bound_predicates (-β) ((h.fromBlocks_2 p).conjugate_tau (y.step β))) := by
    intro β
    rw [h.W.step_commutes_with_group_action_admissible_group_action, ← h.equivariance_under_rank_preserving_action p g]
    exact ((h.universal_parametrization_main p).nat_poly_bound_growth_bound_predicates g (-β) _ ((h.fromBlocks_2 p).approx_dual_basis _).1.1).symm
  set u := ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).step_function_map y).pt.1 with h_u_exists_2
  set w := ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).step_function_map (h.W.map_submodule_by_linear g y)).pt.1 with h_w_def
  have complex_span_of_rational_lattice : u ∈ (h.fromBlocks_2 p).T.C Unit := (h.fromBlocks_2 p).T.pointwise_bound Unit ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).step_function_map y).pt.2
  have tau_shifted_sum : w ∈ (h.fromBlocks_2 p).T.C Unit := (h.fromBlocks_2 p).T.pointwise_bound Unit ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).step_function_map (h.W.map_submodule_by_linear g y)).pt.2
  have padic_val_bound : w ≤ (h.universal_parametrization_main p).app g u := by
    refine hw.2 ?_
    rintro _ ⟨β, rfl⟩
    show (h.fromBlocks_2 p).T.nat_poly_bound_growth_bound_predicates (-β) ((h.fromBlocks_2 p).conjugate_tau ((h.W.map_submodule_by_linear g y).step β)) ≤ _
    rw [key, (h.universal_parametrization_main p).iff_not_succ g (h_unit_coeff_in_c _ _) complex_span_of_rational_lattice]
    exact hu.1 ⟨β, rfl⟩
  have mem_component : (h.universal_parametrization_main p).app g⁻¹ w ∈ (h.fromBlocks_2 p).T.C Unit := (h.universal_parametrization_main p).mem g⁻¹ _ tau_shifted_sum
  have h_card_sum : (h.universal_parametrization_main p).app g u ≤ w := by
    have e := (h.universal_parametrization_main p).group_action_right_inverse g tau_shifted_sum
    have : u ≤ (h.universal_parametrization_main p).app g⁻¹ w := by
      refine hu.2 ?_
      rintro _ ⟨β, rfl⟩
      show (h.fromBlocks_2 p).T.nat_poly_bound_growth_bound_predicates (-β) ((h.fromBlocks_2 p).conjugate_tau (y.step β)) ≤ _
      rw [← (h.universal_parametrization_main p).iff_not_succ g (h_unit_coeff_in_c _ _) mem_component, e, ← key]
      exact hw.1 ⟨β, rfl⟩
    rw [← e]
    exact ((h.universal_parametrization_main p).iff_not_succ g complex_span_of_rational_lattice mem_component).2 this
  have heq : w = (h.universal_parametrization_main p).app g u := le_antisymm padic_val_bound h_card_sum
  exact chain_of_boxes.ext (Subtype.ext heq)

theorem equivariant_bilinear_form_commute (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : h.W.M.F) (n : (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) :
    (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (h.W.map_submodule_by_linear g y) = (h.universal_parametrization_main p).eval_preserves_domain g ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one y) ∧
      (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (h.W.map_submodule_by_linear g y) ((h.universal_parametrization_main p).eval_preserves_domain g n) = (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y n := by
  refine (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).isometry_preserves_projection_and_bilinear_form ((h.universal_parametrization_main p).eval_preserves_domain g) ((h.universal_parametrization_main p).action_is_isometry_group_action_on_points g) (h.W.map_submodule_by_linear g)
    (h.W.action_isometry_admissible_group_action g).continuous (fun ξ y => h.W.action_commutes_with_smul g ξ y) (fun y => ?_)
    (fun y hy => equivariant_finite_step_commute h p g y hy) y n
  show h.W.map_submodule_by_linear g (y.translate_step (-y.step_mean)) = (h.W.map_submodule_by_linear g y).translate_step (-(h.W.map_submodule_by_linear g y).step_mean)
  rw [h.W.commutes_with_group_action, h.W.invariant_under_group_action_admissible_group_action_2]

theorem equivariant_linear_map (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : h.W.M.F) :
    (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (h.W.map_submodule_by_linear g y) = (h.universal_parametrization_main p).eval_preserves_domain g ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one y) :=
  (equivariant_bilinear_form_commute h p g y chain_of_boxes.o).1

theorem field_ext_b_invariant (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (z : h.W.M.F) (n : (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) :
    (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (h.W.map_submodule_by_linear g z) ((h.universal_parametrization_main p).eval_preserves_domain g n) = (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b z n :=
  (equivariant_bilinear_form_commute h p g z n).2

theorem distance_preservation_under_projection {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.exact_normal_structure) (hx' : x'.exact_normal_structure) :
    dist ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (h.W.F x)) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (h.W.F x')) = dist (h.W.F x).is_rat_of (h.W.F x').is_rat_of := by
  set v := h.valuation_subring_from_prime_ideal_valuation_galois_descent p with boolean_component_weight
  have hex : ∀ {a b : h.W.M.F}, field_step_membership_approximation.field_step_membership h.W a → field_step_membership_approximation.field_step_membership h.W b → ∀ c c',
      v.conjugate_tau (a.step c ⊔ b.step c') = v.conjugate_tau (a.step c) ⊔ v.conjugate_tau (b.step c') := by
    intro a b ha hb c c'
    exact h.avg_sup_additive p _ (ha c) _ (hb c')
  have ha : field_step_membership_approximation.field_step_membership h.W (h.W.F x).is_rat_of := fun c => field_step_membership_approximation.field_step_membership_of_element hx _
  have hb : field_step_membership_approximation.field_step_membership h.W (h.W.F x').is_rat_of := fun c => field_step_membership_approximation.field_step_membership_of_element hx' _
  show dist (v.step_function_map (h.W.F x).is_rat_of) (v.step_function_map (h.W.F x').is_rat_of) = _
  have minimizer_stability : ∀ y z : h.W.M.F, dist (v.step_function_map y) (v.step_function_map z) ≤ dist y z := fun y z => by
    simpa using v.lipschitz_one.dist_le_mul y z
  refine le_antisymm (minimizer_stability _ _) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨a', fa, pa, derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities⟩ := field_step_membership_approximation.finite_step_dense_approximation v.sub_unit_trivial ha (ε := ε / 4) (by positivity)
  obtain ⟨b', fb, pb, fourier_transform_sum_b_identity⟩ := field_step_membership_approximation.finite_step_dense_approximation v.sub_unit_trivial hb (ε := ε / 4) (by positivity)
  have e := adapted_step_submodule_bounds.dist_preserved_under_map v fa fb (hex pa pb)
  have l1 := minimizer_stability (h.W.F x).is_rat_of a'
  have choice_q_H_pi_bound := minimizer_stability (h.W.F x').is_rat_of b'
  have t1 := dist_triangle4 (h.W.F x).is_rat_of a' b' (h.W.F x').is_rat_of
  have t2 := dist_triangle4 (v.step_function_map a') (v.step_function_map (h.W.F x).is_rat_of) (v.step_function_map (h.W.F x').is_rat_of) (v.step_function_map b')
  have c1 := dist_comm (v.step_function_map a') (v.step_function_map (h.W.F x).is_rat_of)
  have c2 := dist_comm b' (h.W.F x').is_rat_of
  linarith

theorem distance_bound_by_bilinear_form (y z : h.W.M.F) : fin_sum_inclusion y.is_rat_of z.is_rat_of ≤ (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one z) :=
  ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).inner_product_and_distance_inequality y z).1

theorem distance_monotonicity_under_map (y z : h.W.M.F) : fin_sum_inclusion y.is_rat_of z.is_rat_of ≤ fin_sum_inclusion (h.field_map p y).is_rat_of (h.field_map p z).is_rat_of := by
  have e := reduction_data_field_valuation_galois.integral_monotone_in_distance (h.res p) y.is_rat_of z.is_rat_of
  rw [reduction_data_field_valuation_galois.lift_proj_commutes, reduction_data_field_valuation_galois.lift_proj_commutes] at e
  exact e

end additive_combinatorics_sieve.Field.equivariant_group_action_distance
