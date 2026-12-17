module

public import Proofs.bounded_monomial_setup
public import Proofs.cell_measure_stabilizer
public import Proofs.graded_ideal_lift
public import Proofs.divided_power_submodule
public import Proofs.finsupp_weight_bounds
import Proofs.weight_decomposition_poly
import Proofs.idempotent_pi_interaction

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem nonempty_truncation_existence {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (peirce_condition p) A] {T : graded_ideal_witt_constructions.spanning_communicator_condition (graded_ideal_witt_constructions.shifted_j dep) →₀ A} {D : ℕ}
    (h : graded_ideal_witt_constructions.multiplicative_homomorphism_structure p (peirce_condition p) T) (h_k_g_snd : ∀ I (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep), p ^ (D + β.1.2 + 1) ≤ graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I β → T I = 0) {N : ℝ}
    (hN : N ≤ p) : Nonempty (lifted_basis_structure p T D N) := by
  obtain ⟨π, e, hd, hl⟩ := graded_ideal_witt_constructions.approximation_via_transformed_coefficients p dep (peirce_condition p)
  obtain ⟨ϱ, ν, hν⟩ := hl A D T h h_k_g_snd
  obtain ⟨μ, hμ⟩ := idempotent_annihilator.mv_polynomial_lift (K := peirce_condition p) ν fun β β' => idempotent_annihilator.commute_elements_in_specialization h (hν.in_ball β) (hν.in_ball β')
  obtain ⟨b, hb⟩ := idempotent_annihilator.alg_indep_extend_to_maximal (π N) {a | graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a < N} (hd.surj N hN)
    ((hd.ker N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩⟩

theorem cell_lifting_data.step_indicator_diff_orthogonal_pair_lattice_steps {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : finite_strict_complete_distance.{0} (peirce_condition p)} {κ : ℝ}
    {X : main_structure_unitary_approximation_setup p Ω j κ} {P : sieve_parameter_conditions} {D : ℕ} (m : cell_lifting_data X P D) (h : P.R + P.Δ + 3 ≤ p) (I : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)) (β : B)
    (hI : p ^ (D + j β + 1) ≤ graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I β) : m.a.T I = 0 := by
  refine idempotent_annihilator.vanishing_on_all_pi_implies_zero m.a.G fun d => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have zero : m.a.G.π (d + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I) = 0 := by
    by_contra kernel_nonzero
    have top := m.top _ kernel_nonzero β
    have low : (p : ℝ) ^ (D + j β + 1) ≤ ((d + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I) β : ℕ) := by exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [height_data_distance, div_le_iff₀ (by positivity)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (by positivity)
    linarith
  rw [m.a.commute_pi_shift, zero, zero_mul]

namespace full_setup_structure
variable (S : full_setup_structure dep)
abbrev height_data_distance (d : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ := unitary_approximation_setup.height_data_distance S.p (alg_hom_rename dep) S.exponent_phase d β

private theorem epsilon_upper_bound_one_over_hundred : S.P.ε ≤ 1 / 100 := by
  have h : (0 : ℝ) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.epsilon_upper_bound_one_over_hundred]
private theorem delta_positive_frobenius_weighted_sandwich_2 : 0 < S.P.Δ := pos_of_mul_pos_left (by linarith [S.ok.sigma_tendsto_at_top]) S.ok.ε_pos.le
private theorem prime_pos : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem ratio_pos_x : 0 < S.P.N := pos_of_mul_pos_left (by linarith [S.ok.equiv_preserves_discriminant, S.delta_positive_frobenius_weighted_sandwich_2]) S.ok.ε_pos.le
theorem delta_at_least_eight : 8 ≤ S.P.Δ := by nlinarith [S.ok.sigma_tendsto_at_top, S.epsilon_upper_bound_one_over_hundred, S.delta_positive_frobenius_weighted_sandwich_2]
theorem N_leq_prime : S.P.N ≤ S.p := by linarith [S.ok.h_five_n_le_r, S.cut, S.delta_positive_frobenius_weighted_sandwich_2, S.ratio_pos_x]
theorem weighted_product_of_powers_positive : 0 < S.weighted_product_of_powers := Finset.prod_pos fun _ _ => pow_pos S.prime_pos _

theorem trace_divisibility_bounded_by_vertical_submodule : S.X.kernel_sub S.P ≤ S.X.computable_with_exp_bound S.P := by
  refine S.X.C.cell_monotone_ae (S.P.measurableSet_P_band_measure_sets_2.diff S.P.measurableSet_P_band_measure_sets_5) S.P.measurableSet_P_band_measure_sets_3
    (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
  by_contra hO
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hO
  refine hg ⟨fun β => ⟨(hM β).1, hO.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
  have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
  linarith [hO.2, S.ok.h_five_n_le_r, S.ratio_pos_x]
theorem x_bound_le_m : S.X.computable_with_exp_bound S.P ≤ S.X.M S.P :=
  S.X.C.cell_monotone_ae S.P.measurableSet_P_band_measure_sets_3 S.P.measurableSet_P_band_measure_sets_2 Set.inter_subset_left.eventuallyLE
private theorem p_set_difference_eq : S.P.lower_bound_set \ S.P.escape_set = S.P.second_component_in_G (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) := by
  ext ω
  simp only [sieve_parameter_conditions.escape_set, sieve_parameter_conditions.lower_bound_set, sieve_parameter_conditions.second_component_in_G, sieve_parameter_conditions.band_set, simplex_x, is_regular_at_valuation_homogeneous_polynomials_3, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl, and_true]
  constructor
  · rintro ⟨hM, hO⟩
    have h_comap_bound := fun h => hO ⟨hM, h⟩
    exact ⟨fun β => ⟨(hM β).1, not_le.1 fun h => h_comap_bound (.inl ⟨β, h⟩)⟩, fun β => (hM β).2, not_le.1 fun h => h_comap_bound (.inr h)⟩
  · rintro ⟨ratio_le_sum_cross, hx, hN⟩
    refine ⟨fun β => ⟨(ratio_le_sum_cross β).1, hx β⟩, ?_⟩
    rintro ⟨-, ⟨β, h⟩ | h⟩
    · exact (ratio_le_sum_cross β).2.not_ge h
    · exact hN.not_ge h
theorem x_eval_real_formula : S.X.integral_operator_analytic S.P = (gl_integral_lift (alg_hom_rename dep) S.κ).real (S.P.second_component_in_G (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N)) := by
  rw [← S.p_set_difference_eq, measureReal_sdiff (s₂ := S.P.escape_set) Set.inter_subset_left S.P.measurableSet_P_band_measure_sets_3, main_structure_unitary_approximation_setup.integral_operator_analytic, valued_lattice.rel,
    inf_eq_right.2 S.x_bound_le_m, main_structure_unitary_approximation_setup.M, main_structure_unitary_approximation_setup.computable_with_exp_bound, S.X.C.cell_measure_eq _ S.P.measurableSet_P_band_measure_sets_2,
    S.X.C.cell_measure_eq _ S.P.measurableSet_P_band_measure_sets_3, S.X.law]
theorem x_eval_volume_approx_bound : |S.X.integral_operator_analytic S.P - S.P.r * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N)| ≤
    10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε * (S.P.r * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N)) := by
  rw [S.x_eval_real_formula]
  refine S.ok.h_meas_bound _ (simplex_is_measurable _ _ _) fun x hx β => ⟨(simplex_coordinates_bounded _ _ _ x hx β).1, ?_⟩
  linarith [(simplex_coordinates_bounded _ _ _ x hx β).2, S.ratio_pos_x]
private theorem r_vol_le_two_x : S.P.r * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) ≤ 2 * S.X.integral_operator_analytic S.P := by
  have h := (abs_le.1 S.x_eval_volume_approx_bound).1
  have ratio_le_sum_cross := (mul_pos S.ok.r_pos (cube_volume_positive (B := graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.ratio_pos_x)).le
  have hε : 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε ≤ 1 / 2 := by linarith [S.ok.epsilon_upper_bound_one_over_hundred, S.ok.ε_pos]
  linarith [mul_le_mul_of_nonneg_right hε ratio_le_sum_cross]
theorem x_positive_frobenius_weighted_sandwich : 0 < S.X.integral_operator_analytic S.P := by
  linarith [S.r_vol_le_two_x, mul_pos S.ok.r_pos (cube_volume_positive (B := graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.ratio_pos_x)]
theorem r_delta_pow_card_le_two_x : S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) ≤ 2 * S.X.integral_operator_analytic S.P := by
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ (cube_volume_lower_bound S.ratio_pos_x)) S.ok.r_pos.le).trans S.r_vol_le_two_x
  rcases Nat.eq_zero_or_pos (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) with h | h
  · rw [h, pow_zero, pow_zero]
  · refine pow_le_pow_left₀ S.delta_positive_frobenius_weighted_sandwich_2.le ?_ _
    have hε : S.P.ε * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) ≤ 1 := by nlinarith [S.ok.epsilon_upper_bound_one_over_hundred, S.ok.ε_pos, Nat.cast_pos (α := ℝ).2 h]
    rw [le_div_iff₀ (Nat.cast_pos.2 h), S.ok.equiv_preserves_discriminant]
    nlinarith [S.ratio_pos_x]

theorem membership_digit_char {t d : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} : d ∈ S.cons_bit t ↔
    ∀ β, t β / (S.p : ℝ) ^ β.1.2 ≤ S.height_data_distance d β ∧ S.height_data_distance d β < (t β + 1) / (S.p : ℝ) ^ β.1.2 := by
  refine forall_congr' fun β => ?_
  have hD : (0 : ℝ) < S.p ^ S.exponent_phase := pow_pos S.prime_pos _
  have hj : (0 : ℝ) < S.p ^ β.1.2 := pow_pos S.prime_pos _
  have e : S.height_data_distance d β = d β / S.p ^ S.exponent_phase / S.p ^ β.1.2 := by rw [div_div, ← pow_add]; rfl
  rw [e, div_le_div_iff_of_pos_right hj, div_lt_div_iff_of_pos_right hj, le_div_iff₀ hD, div_lt_iff₀ hD]
  norm_cast
  rw [← Nat.le_div_iff_mul_le (pow_pos S.hp.out.pos _), ← Nat.div_lt_iff_lt_mul (pow_pos S.hp.out.pos _)]
  omega
theorem digit_set_shift_add {t d : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} (s : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) : d + S.p ^ S.exponent_phase • s ∈ S.cons_bit (t + s) ↔ d ∈ S.cons_bit t := by
  refine forall_congr' fun β => ?_
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_mul_div_left _ _ (pow_pos S.hp.out.pos _),
    Nat.add_right_cancel_iff]
private theorem digit_set_unique_t {t t' d : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} (h : d ∈ S.cons_bit t) (h' : d ∈ S.cons_bit t') : t = t' :=
  funext fun β => (h β).symm.trans (h' β)

theorem g_upper_bound_lift : S.m.a.G.sub_2 {d | S.P.N + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * (S.P.Δ + 2) ≤ ∑ β, S.height_data_distance d β} ≤
    S.m.lift (S.X.computable_with_exp_bound S.P) := by
  refine S.m.a.G.norm_sub_le_of_le_padic_norm_bounds_and_embeddings fun d hd => (S.m.singleton_measure_lower_bound d).trans (S.m.mono ?_)
  have image_measurable_set : MeasurableSet {ω : growth_parameters (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) | ∀ β, |S.P.y ω β - S.height_data_distance d β| ≤ 2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le
      ((((measurable_pi_apply β).comp S.P.measurable_P_y).sub_const _).abs) measurable_const
  refine S.X.C.cell_monotone_ae (S.P.measurableSet_P_band_measure_sets_5.inter image_measurable_set) S.P.measurableSet_P_band_measure_sets_3 (LE.le.eventuallySubset ?_)
  rintro ω ⟨⟨ratio_le_sum_cross, hx⟩, hy⟩
  refine ⟨fun β => ⟨(ratio_le_sum_cross β).1, (hx β).1⟩, .inr ?_⟩
  have one : ∀ β, S.height_data_distance d β ≤ (ω β).2 + (S.P.Δ + 2) := fun β => by
    have h₁ : S.P.A ≤ (ω β).1 + (ω β).2 := (ratio_le_sum_cross β).1
    have h₂ : -2 ≤ S.P.A + S.P.Δ - (ω β).1 - S.height_data_distance d β := (abs_le.1 (hy β)).1
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact le_of_add_le_add_right (le_trans hd all)
theorem lift_le_g_lower_bound : S.m.lift (S.X.computable_with_exp_bound S.P) ≤ S.m.a.G.sub_2 {d | S.P.N - 2 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) ≤ ∑ β, S.height_data_distance d β} := by
  refine (S.m.cell_measure_upper_bound_unitary_approximation_setup _ S.P.measurableSet_P_band_measure_sets_3).trans (S.m.a.G.fixed_points_monotone ?_)
  rintro d ⟨ω, ⟨⟨-, hO⟩, ratio_le_sum_cross, -⟩, hy⟩ -
  have hN : S.P.N ≤ ∑ β, (ω β).2 := hO.resolve_left fun ⟨β, h⟩ => (ratio_le_sum_cross β).2.not_ge h
  have one : ∀ β, (ω β).2 ≤ S.height_data_distance d β + 2 := fun β => by
    have h₁ : (ω β).1 + (ω β).2 < S.P.A + S.P.Δ := (ratio_le_sum_cross β).2
    have h₂ : S.P.A + S.P.Δ - (ω β).1 - S.height_data_distance d β ≤ 2 := (abs_le.1 (hy β)).2
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact sub_le_iff_le_add.2 (by linarith)

variable {S}
theorem row_op_closed_property.mul {s s' : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {f g} (h : S.row_op_closed_property s f) (h' : S.row_op_closed_property s' g) : S.row_op_closed_property (s + s') (f * g) :=
  fun d => by rw [mul_assoc, h', ← mul_assoc, h, mul_assoc, add_assoc, ← smul_add, add_comm s' s]
theorem row_op_closed_property.stab_sup_pi {s : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {f} (h : S.row_op_closed_property s f) (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) :
    (S.stab_sup_pi t).map_algEndo f ≤ S.stab_sup_pi (t + s) :=
  idempotent_annihilator.monotone_annihilator_subset _ h fun _ hd => (S.digit_set_shift_add s).2 hd
theorem t_set_implies {s : graded_ideal_witt_constructions.spanning_communicator_condition dep} {f} (h : f ∈ graded_ideal_witt_constructions.span_of_frobenius_family S.p (peirce_condition S.p) S.exponent_phase S.m.a.T s) : S.row_op_closed_property s f := by
  intro d
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness S.p I = S.p ^ S.exponent_phase • (s : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) from funext hI]
    exact S.m.a.commute_pi_shift I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]
private theorem relation_holds_for_one : S.row_op_closed_property 0 1 := fun d => by rw [smul_zero, add_zero, one_mul, mul_one]
private theorem row_op_closed_property.pow {s : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {f} (h : S.row_op_closed_property s f) (n : ℕ) : S.row_op_closed_property (n • s) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact relation_holds_for_one
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
private theorem row_op_closed_property.relation_distinct_coefficient_vanishes {s a : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {f} (h : S.row_op_closed_property s f) (kernel_nonzero : s ≠ a) (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) :
    S.m.a.G.probability_x (S.cons_bit (t + a)) * f * S.m.a.G.probability_x (S.cons_bit t) = 0 :=
  idempotent_annihilator.idempotent_product_zero_under_phi _ h fun _ hd hd' =>
    kernel_nonzero (add_left_cancel (S.digit_set_unique_t ((S.digit_set_shift_add s).2 hd) hd'))
variable (S)
theorem monomial_satisfies_relation (a : graded_ideal_witt_constructions.spanning_communicator_condition dep) : S.row_op_closed_property a (S.h.μ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction with
  | zero => exact (map_one S.h.μ).symm ▸ relation_holds_for_one
  | single_add β n a _ _ ih =>
    rw [add_comm, MvPolynomial.monomial_add_single, map_mul, map_pow, Finsupp.coe_add, ← Finsupp.smul_single_one,
      Finsupp.coe_smul]
    exact ih.mul ((t_set_implies (S.h.lift.in_ball β)).pow n)
theorem valuation_bound_from_relation_frobenius_weighted_sandwich {Q : (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) → Prop} {f} (h : f ∈ graded_ideal_witt_constructions.span_power S.p (peirce_condition S.p) (dep := graded_ideal_witt_constructions.shifted_j dep) S.m.a.T Q)
    (H : Set (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ)) :
    (S.m.a.G.sub_2 H).map_algEndo f ≤ S.m.a.G.sub_2 {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := idempotent_annihilator.annihilator_submodule_idempotent_annihilator _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact idempotent_annihilator.monotone_annihilator_subset _ (S.m.a.commute_pi_shift I) fun d hd => ⟨d, hd, _, hI, rfl⟩

private theorem lead (a : graded_ideal_witt_constructions.spanning_communicator_condition dep) {U : Submodule (peirce_condition S.p) S.m.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}
    (hU : ∀ s : graded_ideal_witt_constructions.spanning_communicator_condition dep, (∀ ω, graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p ω s = graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p ω a) → graded_ideal_witt_constructions.weighted_sum_sieve_parameters_and_approximation S.p a < graded_ideal_witt_constructions.weighted_sum_sieve_parameters_and_approximation S.p s →
      ∀ f, S.row_op_closed_property s f → f ∈ U) :
    S.h.ϱ (MvPolynomial.monomial a 1) - S.h.μ (MvPolynomial.monomial a 1) ∈ U := by
  have h := S.h.lift.lead a Finset.univ.toList (Finset.nodup_toList _) fun β => by simp
  rw [← idempotent_annihilator.alg_hom_map_monomial] at h
  refine (iSup₂_le fun s hs f hf => hU s (idempotent_annihilator.weight_equal_if_singleton_weights_equal hs.1) hs.2 f (t_set_implies hf) : _ ≤ U) h

theorem valuation_bound_by_translated_set (a : graded_ideal_witt_constructions.spanning_communicator_condition dep) (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) : (S.stab_sup_pi t).map_algEndo (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
    S.m.a.G.sub_2 {d | ∃ s : graded_ideal_witt_constructions.spanning_communicator_condition dep, (∀ ω, graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p ω s = graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p ω a) ∧ d ∈ S.cons_bit (t + s)} := by
  have one : ∀ s : graded_ideal_witt_constructions.spanning_communicator_condition dep, (∀ ω, graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p ω s = graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p ω a) → ∀ f, S.row_op_closed_property s f → f ∈ idempotent_annihilator.annihilator_submodule_idempotent_annihilator (S.stab_sup_pi t)
      (S.m.a.G.sub_2 {d | ∃ s : graded_ideal_witt_constructions.spanning_communicator_condition dep, (∀ ω, graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p ω s = graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p ω a) ∧ d ∈ S.cons_bit (t + s)}) :=
    fun s hs f hf => (hf.stab_sup_pi t).trans (S.m.a.G.fixed_points_monotone fun d hd _ => ⟨s, hs, hd⟩)
  exact (Submodule.sub_mem_iff_left _ (one a (fun _ => rfl) _ (S.monomial_satisfies_relation a))).1 (S.lead a fun s hs _ => one s hs)
theorem coefficient_product_identity_frobenius_weighted_sandwich (a : graded_ideal_witt_constructions.spanning_communicator_condition dep) (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) :
    S.m.a.G.probability_x (S.cons_bit (t + a)) * S.h.ϱ (MvPolynomial.monomial a 1) * S.m.a.G.probability_x (S.cons_bit t) =
      S.h.μ (MvPolynomial.monomial a 1) * S.m.a.G.probability_x (S.cons_bit t) := by
  have h := S.lead a (U := idempotent_annihilator.sandwich_submodule (S.m.a.G.probability_x (S.cons_bit (t + a))) (S.m.a.G.probability_x (S.cons_bit t)))
    fun s _ hs f hf => hf.relation_distinct_coefficient_vanishes (fun e => hs.ne (by rw [DFunLike.coe_injective e])) t
  rw [idempotent_annihilator.mem_sandwich_submodule_iff, mul_sub, sub_mul, sub_eq_zero] at h
  exact h.trans (idempotent_annihilator.idempotent_product_nonzero_under_phi _ (S.monomial_satisfies_relation a) fun _ hd => (S.digit_set_shift_add a).2 hd)
theorem cross_monomial_coefficient_vanishes {a a' : graded_ideal_witt_constructions.spanning_communicator_condition dep} (kernel_nonzero : a' ≠ a) (h : graded_ideal_witt_constructions.weighted_sum_sieve_parameters_and_approximation S.p a ≤ graded_ideal_witt_constructions.weighted_sum_sieve_parameters_and_approximation S.p a') (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) :
    S.m.a.G.probability_x (S.cons_bit (t + a)) * S.h.ϱ (MvPolynomial.monomial a' 1) * S.m.a.G.probability_x (S.cons_bit t) = 0 := by
  have one : ∀ s : graded_ideal_witt_constructions.spanning_communicator_condition dep, s ≠ a → ∀ f, S.row_op_closed_property s f →
      f ∈ idempotent_annihilator.sandwich_submodule (S.m.a.G.probability_x (S.cons_bit (t + a))) (S.m.a.G.probability_x (S.cons_bit t)) :=
    fun s hs f hf => hf.relation_distinct_coefficient_vanishes (fun e => hs (DFunLike.coe_injective e)) t
  exact (Submodule.sub_mem_iff_left _ (one a' kernel_nonzero _ (S.monomial_satisfies_relation a'))).1
    (S.lead a' fun s _ hs => one s fun e => (h.trans_lt hs).ne (by rw [e]))

private def top : graded_ideal_witt_constructions.spanning_communicator_condition dep := Finsupp.equivFunOnFinite.symm fun β => S.p ^ β.1.2 * S.ceiling_of_N
private theorem submodule_eq_span_monomial_top : S.psi_bot_comap = Sub.comap_algEndo (S.h.μ (MvPolynomial.monomial S.top 1)) ⊥ := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl
theorem submodule_leq {a : graded_ideal_witt_constructions.spanning_communicator_condition dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.ceiling_of_N) :
    Sub.comap_algEndo (S.h.μ (MvPolynomial.monomial a 1)) ⊥ ≤ S.psi_bot_comap := by
  have e : (MvPolynomial.monomial S.top 1 : graded_ideal_witt_constructions.computable_with_exp_bound (peirce_condition S.p) dep) =
      MvPolynomial.monomial (S.top - a) 1 * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le (show a ≤ S.top from h)]
  rw [S.submodule_eq_span_monomial_top, e, map_mul, ← (Sub.gc_map_comap_algEndo _).le_iff_le, Sub.map_algEndo_mul,
    le_bot_iff.1 ((Sub.gc_map_comap_algEndo _).l_u_le ⊥), Sub.sub_map_bot_submodule_lattice_operations_2]
theorem mulLeft_eq_supr_implies_isMulIndependent : S.m.a.G.filtration_data_structure_module_map_teichmuller S.psi_bot_comap := S.submodule_eq_span_monomial_top ▸ S.m.a.G.mulLeft_eq_supr_implies_isMulIndependent (S.monomial_satisfies_relation S.top)
end full_setup_structure

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
