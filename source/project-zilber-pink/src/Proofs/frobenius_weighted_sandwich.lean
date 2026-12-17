module

public import Proofs.bounded_weight_p_adic_setup
public import Proofs.adelic_measure_cells
public import Proofs.derivation_lift_existence
public import Proofs.graded_witt_derivations
public import Proofs.weight_bound_finitely_supported
import Proofs.mv_poly_hom_basis
import Proofs.indicator_projection_idempotent

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem nonempty_truncated_object {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (peirce_condition p) A]
    {T : graded_ideal_witt_constructions.spanning_communicator_condition (graded_ideal_witt_constructions.shifted_j dep) →₀ A} {D : ℕ}
    (h : graded_ideal_witt_constructions.multiplicative_homomorphism_structure p (peirce_condition p) T)
    (h_k_g_snd : ∀ I (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep),
      p ^ (D + β.1.2 + 1) ≤ graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I β → T I = 0) {N : ℝ}
    (hN : N ≤ p) : Nonempty (p_adic_hodge_data p T D N) := by
  obtain ⟨π, e, hd, hl⟩ := graded_ideal_witt_constructions.lift_existence_for_derivations p dep (peirce_condition p)
  obtain ⟨ϱ, ν, hL⟩ := hl A D T h h_k_g_snd
  obtain ⟨μ, hμ⟩ := idempotent_annihilator.mv_polynomial_algebra_hom_ext (K := peirce_condition p) ν fun β γ =>
    idempotent_annihilator.commuting_elements_in_set h (hL.g_maps_into_B β) (hL.g_maps_into_B γ)
  obtain ⟨b, hb⟩ := idempotent_annihilator.predicates_coprime_pair_wronskian_formula (π N) {a | graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a < N}
    (hd.surj N hN) (by
      rw [hd.ker N hN, graded_ideal_witt_constructions.weight_ge_submodule_graded_ideal_witt_constructions_3]
      congr 1
      ext a
      simp [not_lt])
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ : (fun β => μ (MvPolynomial.X β)) = ν) ▸ hL, b, hb⟩⟩
theorem cell_lifting_data.predicate_monotone_in_radius_v2 {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
    {Ω : finite_strict_complete_distance.{0} (peirce_condition p)} {κ : ℝ}
    {X : main_structure_unitary_approximation_setup p Ω j κ} {P : valid_params_probabilistic_independence_bounds} {D : ℕ} (m : cell_lifting_data X P D) (h : P.R + P.Δ + 3 ≤ p)
    (I : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j)) (β : B)
    (hI : p ^ (D + j β + 1) ≤ graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I β) : m.a.T I = 0 := by
  refine idempotent_annihilator.vanishing_against_all_projections_implies_zero m.a.G fun d => ?_
  by_cases kernel_nonzero : m.a.G.π (d + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I) = 0
  · rw [m.a.commute_pi_shift I d, kernel_nonzero, zero_mul]
  have h1 := m.top _ kernel_nonzero β
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [height_data_distance, div_le_iff₀ (pow_pos hp _)] at h1
  have h2 : (p : ℝ) ^ (D + j β + 1) ≤ (d + graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I) β := by
    exact_mod_cast hI.trans (Nat.le_add_left _ _)
  rw [pow_succ] at h2
  nlinarith [pow_pos hp (D + j β)]
namespace full_setup_structure
variable (S : full_setup_structure dep)
abbrev height_data_distance (d : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ :=
  unitary_approximation_setup.height_data_distance S.p (alg_hom_rename dep) S.indicator_vec d β

private theorem epsilon_at_most_one_over_hundred : S.P.ε ≤ 1 / 100 := by
  have h0 : (0 : ℝ) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := Nat.cast_nonneg _
  nlinarith [S.ok.epsilon_at_most_one_over_hundred, S.ok.ε_pos, mul_nonneg h0 S.ok.ε_pos.le]
private theorem delta_positive_frobenius_weighted_sandwich_3 : 0 < S.P.Δ := by
  by_contra h
  nlinarith [S.ok.tower_one_lower_bound, S.ok.ε_pos]
private theorem prime_positive : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem ratio_pos_x : 0 < S.P.N := by
  by_contra h
  nlinarith [S.ok.equiv_preserves_discriminant, S.delta_positive_frobenius_weighted_sandwich_3, S.ok.ε_pos]
theorem delta_at_least_eight : 8 ≤ S.P.Δ := by nlinarith [S.ok.tower_one_lower_bound, S.epsilon_at_most_one_over_hundred, S.delta_positive_frobenius_weighted_sandwich_3]
theorem N_leq_p : S.P.N ≤ S.p := by linarith [S.ok.h_five_n_le_r, S.cut, S.ratio_pos_x, S.delta_positive_frobenius_weighted_sandwich_3]
theorem positive_frobenius_weighted_sandwich : 0 < S.weighted_product_of_powers := Finset.prod_pos fun _ _ => pow_pos S.prime_positive _
theorem leq_frobenius_weighted_sandwich : S.X.kernel_sub S.P ≤ S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P := by
  refine S.X.C.cell_monotone_ae_subset (S.P.measurable_set_band_measure_sets_2.diff S.P.measurable_set_band_measure_sets_5) S.P.measurable_set_band_measure_sets_3
    (HasSubset.Subset.eventuallyLE ?_)
  rintro ω ⟨hM, hg⟩
  refine ⟨hM, ?_⟩
  by_cases boolean_component_weight : ∃ β, S.P.A + S.P.Δ ≤ abs_ev ω β
  · exact Or.inl boolean_component_weight
  push_neg at boolean_component_weight
  obtain ⟨β, hβ⟩ := not_forall.1 fun (h' : ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < S.P.R) =>
    hg ⟨fun β => ⟨(hM β).1, boolean_component_weight β⟩, h'⟩
  have := Finset.single_le_sum (fun γ _ => (hM γ).2) (Finset.mem_univ β)
  exact Or.inr (show S.P.N ≤ ∑ γ, (ω γ).2 by
    linarith [not_lt.1 (not_and.1 hβ (hM β).2), S.ok.h_five_n_le_r, S.ratio_pos_x])
theorem leq_M : S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P ≤ S.X.M S.P :=
  S.X.C.cell_monotone_ae_subset S.P.measurable_set_band_measure_sets_3 S.P.measurable_set_band_measure_sets_2
    (HasSubset.Subset.eventuallyLE Set.inter_subset_left)
private theorem set_difference_decomposition :
    S.P.matrix_is_real \ S.P.escape_set = S.P.second_component_in_G (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) := by
  ext ω
  simp [valid_params_probabilistic_independence_bounds.matrix_is_real, valid_params_probabilistic_independence_bounds.escape_set, valid_params_probabilistic_independence_bounds.second_component_in_G, valid_params_probabilistic_independence_bounds.band_set, simplex_x, structure_morphism, forall_and]
  tauto
private theorem constructed_set_measurable : MeasurableSet (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) := by
  simp only [simplex_x, structure_morphism, Set.setOf_and, Set.setOf_forall]
  refine (MeasurableSet.iInter fun β => measurableSet_le measurable_const
    (measurable_pi_apply β)).inter ((measurableSet_lt (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const))
theorem x_equals_real_of_image : S.X.p_adic_prime_nonzero S.P =
    (shifted_finsupp_construction (alg_hom_rename dep) S.κ).real (S.P.second_component_in_G (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N)) := by
  have hO := S.P.measurable_set_band_measure_sets_3 (B := graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)
  have hM := S.P.measurable_set_band_measure_sets_2 (B := graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)
  have hsub : (S.P.escape_set : Set (OpSubgroupStructure (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))) ⊆ S.P.matrix_is_real := Set.inter_subset_left
  rw [main_structure_unitary_approximation_setup.p_adic_prime_nonzero, valued_lattice.rel, main_structure_unitary_approximation_setup.M, main_structure_unitary_approximation_setup.main_hypotheses_bundle_automorphic_transfer_framework_2, ← S.X.C.cell_inter_inf _ _ hM hO, Set.inter_eq_right.2 hsub,
    S.X.C.cell_measure_eq _ hM, S.X.C.cell_measure_eq _ hO, ← measureReal_sdiff hsub hO, set_difference_decomposition, S.X.law]
private theorem element_bounded_by_four_n {x : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ}
    (hx : x ∈ simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) (β) : 0 ≤ x β ∧ x β ≤ 4 * S.P.N :=
  ⟨hx.1 β, by
    linarith [Finset.single_le_sum (fun γ _ => hx.1 γ) (Finset.mem_univ β), hx.2.1, S.ratio_pos_x]⟩
theorem x_approximates_r_times_volume : |S.X.p_adic_prime_nonzero S.P - S.P.r * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N)| ≤
    10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε *
      (S.P.r * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N)) := by
  rw [S.x_equals_real_of_image]
  exact S.ok.h_meas_bound _ S.constructed_set_measurable fun x hx => S.element_bounded_by_four_n hx
private theorem cube_le_pow_two :
    S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) ≤ 2 * S.X.p_adic_prime_nonzero S.P := by
  have h0 : (0 : ℝ) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := Nat.cast_nonneg _
  have hb : (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * S.P.Δ < S.P.N := by
    rw [S.ok.equiv_preserves_discriminant]
    nlinarith [S.ok.epsilon_at_most_one_over_hundred, S.ok.ε_pos, S.ratio_pos_x, mul_nonneg h0 S.ok.ε_pos.le]
  have hG : Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) S.P.Δ) ⊆
      simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N := fun x hx => by
    simp at hx
    refine ⟨fun β => (hx β).1, ?_, by simp⟩
    have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (hx β).2.le
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have boolean_component_weight : volume.real (Set.pi Set.univ fun _ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => Set.Ico (0 : ℝ) S.P.Δ) =
      S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := by
    rw [measureReal_def, Real.volume_pi_Ico_toReal fun _ => S.delta_positive_frobenius_weighted_sandwich_3.le]
    simp
  have h := (abs_le.1 (S.ok.h_meas_bound _ (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    fun x hx => S.element_bounded_by_four_n (hG hx))).1
  rw [boolean_component_weight] at h
  have hm : (shifted_finsupp_construction (alg_hom_rename dep) S.κ).real (S.P.second_component_in_G (Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) S.P.Δ)) ≤
      S.X.p_adic_prime_nonzero S.P := by
    rw [S.x_equals_real_of_image]
    exact measureReal_mono (Set.inter_subset_inter_right _ fun ω h => hG h)
  nlinarith [S.ok.epsilon_at_most_one_over_hundred, S.ok.ε_pos, mul_nonneg h0 S.ok.ε_pos.le,
    mul_pos S.ok.r_pos (pow_pos S.delta_positive_frobenius_weighted_sandwich_3 (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)))]
theorem x_of_p_strictly_positive : 0 < S.X.p_adic_prime_nonzero S.P := by
  linarith [S.cube_le_pow_two,
    mul_pos S.ok.r_pos (pow_pos S.delta_positive_frobenius_weighted_sandwich_3 (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)))]
theorem r_delta_pow_card_le_two_x_public : S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) ≤ 2 * S.X.p_adic_prime_nonzero S.P :=
  S.cube_le_pow_two
theorem lie_algebra_galois_descent {t d : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} : d ∈ S.cons_bit t ↔
    ∀ β, t β / (S.p : ℝ) ^ β.1.2 ≤ S.height_data_distance d β ∧ S.height_data_distance d β < (t β + 1) / (S.p : ℝ) ^ β.1.2 := by
  simp only [cons_bit, Set.mem_setOf_eq, height_data_distance, unitary_approximation_setup.height_data_distance]
  refine forall_congr' fun β => ?_
  have hr : (0 : ℝ) < (S.p : ℝ) ^ β.1.2 := pow_pos S.prime_positive _
  rw [← Nat.floor_div_eq_div (K := ℝ), Nat.floor_eq_iff (by positivity), pow_add, ← div_div,
    div_le_div_iff_of_pos_right hr, div_lt_div_iff_of_pos_right hr]
  push_cast
  exact Iff.rfl
theorem digit_shift_additivity {t d : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} (s : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) :
    d + S.p ^ S.indicator_vec • s ∈ S.cons_bit (t + s) ↔ d ∈ S.cons_bit t := by
  simp [cons_bit, Nat.add_mul_div_left _ _ (pow_pos S.hp.out.pos S.indicator_vec)]
theorem measure_lower_bound_large_sum : S.m.a.G.sub_2 {d | S.P.N + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * (S.P.Δ + 2) ≤
      ∑ β, S.height_data_distance d β} ≤ S.m.lift (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P) := by
  refine S.m.a.G.tag_submodule_bounded_by_filtration fun d hd => (S.m.lower_bound_single_approximation d).trans (S.m.mono (S.X.C.cell_monotone_ae_subset
    (S.P.measurable_set_band_measure_sets_5.inter ?_) S.P.measurable_set_band_measure_sets_3 (HasSubset.Subset.eventuallyLE ?_)))
  · simp only [valid_params_probabilistic_independence_bounds.y, Set.setOf_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rintro ω ⟨⟨boolean_component_weight, hx⟩, hy⟩
  simp only [valid_params_probabilistic_independence_bounds.y, valid_params_probabilistic_independence_bounds.band_set, abs_ev, abs_le, Set.mem_setOf_eq] at boolean_component_weight hy
  refine ⟨fun β => ⟨(boolean_component_weight β).1, (hx β).1⟩, Or.inr (show S.P.N ≤ _ from ?_)⟩
  have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => show
    unitary_approximation_setup.height_data_distance S.p (alg_hom_rename dep) S.indicator_vec d β ≤ (ω β).2 + (S.P.Δ + 2) by linarith [(boolean_component_weight β).1, (hy β).1]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have hd' : _ ≤ ∑ β, unitary_approximation_setup.height_data_distance S.p (alg_hom_rename dep) S.indicator_vec d β := hd
  linarith
theorem measure_upper_bound_small_sum : S.m.lift (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P) ≤
    S.m.a.G.sub_2 {d | S.P.N - 2 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) ≤ ∑ β, S.height_data_distance d β} := by
  refine (S.m.upper_bound_measurable_set _ S.P.measurable_set_band_measure_sets_3).trans
    (S.m.a.G.indicator_submodule_mono fun d ⟨ω, ⟨⟨_, neg_low_s⟩, boolean_component_weight, _⟩, hy⟩ _ => ?_)
  simp only [valid_params_probabilistic_independence_bounds.y, valid_params_probabilistic_independence_bounds.band_set, abs_ev, abs_le, Set.mem_setOf_eq] at boolean_component_weight hy
  have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => show
    (ω β).2 ≤ unitary_approximation_setup.height_data_distance S.p (alg_hom_rename dep) S.indicator_vec d β + 2 by linarith [(boolean_component_weight β).2, (hy β).2]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  rcases neg_low_s with ⟨β, hβ⟩ | h
  · exact absurd (boolean_component_weight β).2 (not_lt.2 hβ)
  · show _ ≤ ∑ β, unitary_approximation_setup.height_data_distance S.p (alg_hom_rename dep) S.indicator_vec d β
    have h' : S.P.N ≤ ∑ β, (ω β).2 := h
    linarith

variable {S}
theorem row_op_closed_property.mul {s s' : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {f g} (h : S.row_op_closed_property s f) (h' : S.row_op_closed_property s' g) :
    S.row_op_closed_property (s + s') (f * g) := fun d => by
  rw [mul_assoc, h' d, ← mul_assoc, h, smul_add, add_comm (S.p ^ S.indicator_vec • s), add_assoc, mul_assoc]
theorem row_op_closed_property.div_nat_map {s : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {f} (h : S.row_op_closed_property s f)
    (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) :
    (S.div_nat_map t).sub_map_by_endomorphism f ≤ S.div_nat_map (t + s) :=
  idempotent_annihilator.support_inclusion_inequality S.m.a.G h fun _ hi => (S.digit_shift_additivity s).2 hi
theorem taylor_set_implies {s : graded_ideal_witt_constructions.spanning_communicator_condition dep} {f}
    (h : f ∈ graded_ideal_witt_constructions.span_of_frobenius_family S.p (peirce_condition S.p) S.indicator_vec S.m.a.T s) : S.row_op_closed_property s f := by
  refine Submodule.span_induction (fun x ⟨I, hI, e⟩ d => e ▸ (S.m.a.commute_pi_shift I d).trans
    (congrArg (fun x => S.m.a.G.π x * S.m.a.T I) (funext fun β => congrArg (d β + ·) (hI β))))
    (fun d => by simp) (fun x y _ _ hx hy d => by rw [add_mul, mul_add, hx, hy])
    (fun c x _ hx d => by rw [smul_mul_assoc, hx, mul_smul_comm]) h
private theorem zero_represents_one : S.row_op_closed_property 0 1 := fun d => by simp
private theorem row_op_closed_property.pow {s : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {f} (h : S.row_op_closed_property s f) (n : ℕ) :
    S.row_op_closed_property (n • s) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact zero_represents_one
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
private theorem row_op_closed_property.relation_orthogonality {s a : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {f} (h : S.row_op_closed_property s f) (kernel_nonzero : s ≠ a)
    (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) :
    S.m.a.G.probability_x (S.cons_bit (t + a)) * f * S.m.a.G.probability_x (S.cons_bit t) = 0 :=
  idempotent_annihilator.disjoint_support_product_zero S.m.a.G h fun _ hi hi' =>
    kernel_nonzero (add_left_cancel (funext fun β => (((S.digit_shift_additivity s).2 hi) β).symm.trans (hi' β)))
variable (S)
theorem relation_monomial_mu (a : graded_ideal_witt_constructions.spanning_communicator_condition dep) : S.row_op_closed_property a (S.h.μ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← MvPolynomial.C_apply, MvPolynomial.C_1, map_one, Finsupp.coe_zero]
    exact zero_represents_one
  | add f g hf hg =>
    rw [← one_mul (1 : peirce_condition S.p), ← MvPolynomial.monomial_mul_monomial, map_mul, Finsupp.coe_add]
    exact hf.mul hg
  | single β n =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow, ← Finsupp.smul_single_one, Finsupp.coe_smul]
    exact (taylor_set_implies (S.h.lift.g_maps_into_B β)).pow n
theorem valuation_bound_shifted_set {Q : (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) → Prop} {f}
    (h : f ∈ graded_ideal_witt_constructions.span_power S.p (peirce_condition S.p) (dep := graded_ideal_witt_constructions.shifted_j dep) S.m.a.T Q)
    (H : Set (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ)) :
    (S.m.a.G.sub_2 H).sub_map_by_endomorphism f ≤ S.m.a.G.sub_2 {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  show f ∈ idempotent_annihilator.annihilator_submodule_idempotent_annihilator _ _
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact idempotent_annihilator.support_inclusion_inequality S.m.a.G (S.m.a.commute_pi_shift I) fun d hd => ⟨d, hd, _, hI, rfl⟩
private theorem lead (a : graded_ideal_witt_constructions.spanning_communicator_condition dep) {U : Submodule (peirce_condition S.p) S.m.N.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}
    (hU : ∀ s : graded_ideal_witt_constructions.spanning_communicator_condition dep,
      (∀ ω, graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p ω s = graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p ω a) →
      graded_ideal_witt_constructions.weighted_sum_sieve_parameters_and_approximation S.p a < graded_ideal_witt_constructions.weighted_sum_sieve_parameters_and_approximation S.p s → ∀ f, S.row_op_closed_property s f → f ∈ U) :
    S.h.ϱ (MvPolynomial.monomial a 1) - S.h.μ (MvPolynomial.monomial a 1) ∈ U := by
  have h := S.h.lift.lead a Finset.univ.toList (Finset.nodup_toList _)
    fun β => Finset.mem_toList.2 (Finset.mem_univ β)
  beta_reduce at h
  rw [← idempotent_annihilator.algebra_hom_monomial_product] at h
  refine (iSup₂_le ?_ : _ ≤ U) h
  intro s hs f hf
  exact hU s (idempotent_annihilator.single_index_agreement_implies_full hs.1) hs.2 f (taylor_set_implies hf)
theorem valuation_rho_bound (a : graded_ideal_witt_constructions.spanning_communicator_condition dep) (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) :
    (S.div_nat_map t).sub_map_by_endomorphism (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
    S.m.a.G.sub_2 {d | ∃ s : graded_ideal_witt_constructions.spanning_communicator_condition dep,
      (∀ ω, graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p ω s = graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p ω a) ∧ d ∈ S.cons_bit (t + s)} := by
  show S.h.ϱ _ ∈ idempotent_annihilator.annihilator_submodule_idempotent_annihilator (S.div_nat_map t) _
  rw [← sub_add_cancel (S.h.ϱ _) (S.h.μ (MvPolynomial.monomial a 1))]
  refine add_mem (S.lead a fun s hs _ f hf => ?_) ?_
  · exact (hf.div_nat_map t).trans (S.m.a.G.indicator_submodule_mono fun d hd _ => ⟨s, hs, hd⟩)
  · exact ((S.relation_monomial_mu a).div_nat_map t).trans (S.m.a.G.indicator_submodule_mono fun d hd _ => ⟨a, fun _ => rfl, hd⟩)
theorem rho_mu_factorization (a : graded_ideal_witt_constructions.spanning_communicator_condition dep) (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) :
    S.m.a.G.probability_x (S.cons_bit (t + a)) * S.h.ϱ (MvPolynomial.monomial a 1) * S.m.a.G.probability_x (S.cons_bit t) =
      S.h.μ (MvPolynomial.monomial a 1) * S.m.a.G.probability_x (S.cons_bit t) := by
  have h := S.lead a (U := idempotent_annihilator.sandwich_submodule (S.m.a.G.probability_x (S.cons_bit (t + a))) (S.m.a.G.probability_x (S.cons_bit t)))
    fun s _ hh f hf => idempotent_annihilator.membership_iff_triple_product_zero.2 (hf.relation_orthogonality (fun e =>
      hh.ne' (congrArg (graded_ideal_witt_constructions.weighted_sum_sieve_parameters_and_approximation S.p) (DFunLike.coe_injective e))) t)
  rw [idempotent_annihilator.membership_iff_triple_product_zero, mul_sub, sub_mul, sub_eq_zero] at h
  rw [h]
  exact idempotent_annihilator.indicator_absorption_under_mapping S.m.a.G (S.relation_monomial_mu a) fun _ hi => (S.digit_shift_additivity a).2 hi
theorem cross_monomial_vanishing {a a' : graded_ideal_witt_constructions.spanning_communicator_condition dep} (kernel_nonzero : a' ≠ a)
    (h : graded_ideal_witt_constructions.weighted_sum_sieve_parameters_and_approximation S.p a ≤ graded_ideal_witt_constructions.weighted_sum_sieve_parameters_and_approximation S.p a') (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) :
    S.m.a.G.probability_x (S.cons_bit (t + a)) * S.h.ϱ (MvPolynomial.monomial a' 1) * S.m.a.G.probability_x (S.cons_bit t) = 0 := by
  show S.h.ϱ _ ∈ idempotent_annihilator.sandwich_submodule _ _
  rw [← sub_add_cancel (S.h.ϱ _) (S.h.μ (MvPolynomial.monomial a' 1))]
  exact add_mem (S.lead a' fun s _ hh f hf => hf.relation_orthogonality (fun e => (h.trans_lt hh).ne'
    (congrArg (graded_ideal_witt_constructions.weighted_sum_sieve_parameters_and_approximation S.p) (DFunLike.coe_injective e))) t)
    ((S.relation_monomial_mu a').relation_orthogonality (fun e => kernel_nonzero (DFunLike.coe_injective e)) t)
private def top : graded_ideal_witt_constructions.spanning_communicator_condition dep :=
  Finsupp.equivFunOnFinite.symm fun β => S.p ^ β.1.2 * S.exists_le_A_k_R
private theorem target_equals_span_mu_top : S.equiv_extension_pointwise_iff = Sub.sub_comap_by_endomorphism (S.h.μ (MvPolynomial.monomial S.top 1)) ⊥ := by
  rw [full_setup_structure.equiv_extension_pointwise_iff, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp only [full_setup_structure.top, Finsupp.coe_equivFunOnFinite_symm]
theorem span_mu_monomial_leq_target {a : graded_ideal_witt_constructions.spanning_communicator_condition dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.exists_le_A_k_R) :
    Sub.sub_comap_by_endomorphism (S.h.μ (MvPolynomial.monomial a 1)) ⊥ ≤ S.equiv_extension_pointwise_iff := by
  have g_inverse_lipschitz : MvPolynomial.monomial S.top (1 : peirce_condition S.p) =
      MvPolynomial.monomial (S.top - a) 1 * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le]
    exact fun β => by simpa [full_setup_structure.top] using h β
  rw [S.target_equals_span_mu_top, g_inverse_lipschitz, map_mul, ← Sub.gc_map_comap_algEndo, Sub.sub_map_by_endomorphism_mul]
  exact ((Sub.gc_map_comap_algEndo _).monotone_l ((Sub.gc_map_comap_algEndo _).l_u_le ⊥)).trans (Sub.gc_map_comap_algEndo _).l_bot.le
theorem target_is_finite_gen : S.m.a.G.growth_data_exponential_sum_lattice_energy S.equiv_extension_pointwise_iff :=
  S.target_equals_span_mu_top ▸ S.m.a.G.target_is_finite_gen (S.relation_monomial_mu S.top)
end full_setup_structure

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
