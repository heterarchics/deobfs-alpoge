module

public import Proofs.frobenius_weighted_sandwich
import Proofs.submodule_seminorm_lattice
import Proofs.modular_lattice_metric_2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

private theorem valuation_bound_on_meet {L : Type*} [valued_complete_lattice L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (one_point_weighted_sum_probabilistic_independence_bounds : Z ≤ Y ⊔ V' ⊔ T) :
    val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have poly_degree_bound : V ⊓ (Y ⊔ V') ≤ Y :=
    (inf_le_inf_left V (sup_le (hY.le.trans (sup_le_sup_left inf_le_right _))
      le_sup_right)).trans (by
      rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, inf_comm V', hV.inf_eq_bot, sup_bot_eq]
      exact inf_le_left)
  have e₁ := valued_lattice.val_add_modular (E ⊓ (Y ⊔ V' ⊔ T)) (Y ⊔ V')
  rw [inf_assoc, inf_eq_right.2 (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)] at e₁
  linarith [valued_lattice.val_add_modular (Y ⊔ V') T, valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 ((Y ⊔ V') ⊓ T),
    valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_inf_left E one_point_weighted_sum_probabilistic_independence_bounds),
    valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (le_inf inf_le_left ((inf_le_inf_right _ hE).trans poly_degree_bound) : E ⊓ (Y ⊔ V') ≤ E ⊓ Y),
    valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (sup_le inf_le_right le_sup_left : E ⊓ (Y ⊔ V' ⊔ T) ⊔ (Y ⊔ V') ≤ Y ⊔ V' ⊔ T)]
section h_section_13
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

private theorem aeval_preserves_weight {g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {f : Polynomial K} (hf : f.coeff 0 = 1)
    {n : ℕ} {A : M.Sub Unit} (hA : A ≤ Sub.sub_comap_by_endomorphism (g ^ n) ⊥) :
    theta_log_map (A.sub_map_by_endomorphism (Polynomial.aeval g f) : M.Sub Unit) = theta_log_map A := by
  obtain ⟨Q, H, hp⟩ := ((Polynomial.irreducible_X (R := K)).coprime_iff_not_dvd.2
    (by rw [Polynomial.X_dvd_iff, hf]; exact one_ne_zero)).pow_left (m := n)
  have e := congrArg (Polynomial.aeval g) hp
  simp only [map_add, map_mul, map_one, Polynomial.aeval_X_pow] at e
  refine le_antisymm (finite_strict_complete_distance.rank_annihilator_le_rank _ _)
    ((rank_monotone_in_naturals ?_).trans (finite_strict_complete_distance.rank_annihilator_le_rank (Polynomial.aeval g H) _))
  rw [← Sub.sub_map_by_endomorphism_mul]
  nth_rw 1 [← Sub.sub_map_by_endomorphism_one A, ← e]
  refine (Sub.sub_map_by_endomorphism_add_le _ _ A).trans (sup_le ?_ le_rfl)
  rw [Sub.sub_map_by_endomorphism_mul]
  exact ((Sub.monotone_in_sub_submodule_rank_support _ ((Sub.gc_map_comap_algEndo _).l_le hA)).trans (Sub.submodule_map_bot_is_bot _).le).trans bot_le
private theorem aeval_bounded_by_filtration {g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.sub_comap_by_endomorphism (g ^ n) ⊥) (h : ∀ i ≤ n, A.sub_map_by_endomorphism (g ^ i) ≤ B) :
    A.sub_map_by_endomorphism (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.seminorm_finset_sum_le fun i _ => (Sub.submodule_map_smul_le_submodule_lattice_operations_2 _ _ _).trans ?_
  rcases le_or_gt i n with hi | hi
  · exact h i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  rw [add_comm, pow_add, Sub.sub_map_by_endomorphism_mul]
  exact (Sub.monotone_in_sub_submodule_rank_support _ ((Sub.gc_map_comap_algEndo _).l_le hA)).trans ((Sub.submodule_map_bot_is_bot _).trans_le bot_le)
end h_section_13

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace full_setup_structure
variable (S : full_setup_structure dep)

private theorem s_bound_lt_n_plus_one_frobenius_weighted_sandwich_3 : (S.exists_le_A_k_R : ℝ) < S.P.N + 1 := by
  exact Nat.ceil_lt_add_one S.ratio_pos_x.le
private theorem dimension_at_least_eight : 8 ≤ S.P.N := by
  have := S.delta_at_least_eight
  rw [S.ok.equiv_preserves_discriminant] at this
  nlinarith [S.ok.epsilon_at_most_one_over_hundred, S.ratio_pos_x,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))]
private theorem measurable_set_uniform_bound (c : ℝ) :
    MeasurableSet (S.P.PerfectoidData ∩ {ω | ∀ β' : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, S.P.y ω β' ≤ c}) := by
  refine S.P.measurable_set_band_measure_sets_5.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le ((measurable_pi_apply β).comp S.P.measurable_y_map) measurable_const
private theorem y_component_bounds {ω : OpSubgroupStructure (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)} (h : ω ∈ S.P.PerfectoidData)
    (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : 0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have := (h.1 β).2
  unfold abs_ev at this
  exact ⟨(h.2 β).1, by unfold valid_params_probabilistic_independence_bounds.y; linarith⟩
private theorem cell_meet_y_bound_frobenius_weighted_sandwich_3 (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :
    theta_log_map (S.X.C.cell (S.P.PerfectoidData ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.exists_le_A_k_R + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.exists_le_A_k_R)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))) := by
  have hN := S.dimension_at_least_eight
  have hn := S.s_bound_lt_n_plus_one_frobenius_weighted_sandwich_3
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.exists_le_A_k_R - 2) _ S.P.s (S.measurable_set_uniform_bound _) S.ok.s_nonneg_2
    fun ω h => ?_).trans ?_
  · obtain ⟨hR, hy⟩ := h
    have hx := S.y_component_bounds hR β
    have hk : (1 : ℝ) ≤ alg_hom_rename dep β + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have e : (alg_hom_rename dep β * (ω β).1 + (ω β).2 : ℝ) / (alg_hom_rename dep β + 1) +
        (S.P.A + S.P.Δ) / (alg_hom_rename dep β + 1) = (ω β).1 + ((ω β).2 + S.P.y ω β) / (alg_hom_rename dep β + 1) := by
      unfold valid_params_probabilistic_independence_bounds.y
      field_simp
      ring
    have := div_le_self (a := (ω β).2 + S.P.y ω β) (by linarith) hk
    have h_directed : S.P.y ω β = S.P.A + S.P.Δ - (ω β).1 := rfl
    exact ⟨by linarith [hy β], by linarith [hy β, S.ok.val_power_bound β]⟩
  have hf := (abs_le.1 (S.ok.h_meas_bound (Set.Icc 0 fun _ => 3 * S.P.N) measurableSet_Icc fun x hx β =>
    ⟨hx.1 β, (hx.2 β).trans (by linarith : 3 * S.P.N ≤ 4 * S.P.N)⟩)).2
  rw [measureReal_def (μ := volume), Real.volume_Icc_pi_toReal fun _ => by simp; linarith] at hf
  simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ] at hf
  rw [S.X.law]
  refine (mul_le_mul_of_nonneg_left
    (measureReal_mono (s₂ := S.P.second_component_in_G (Set.Icc 0 fun _ => 3 * S.P.N)) fun ω h =>
      ⟨h.1.1, fun β => (S.y_component_bounds h.1 β).1, fun β => show (ω β).2 ≤ 3 * S.P.N by
        linarith [(S.y_component_bounds h.1 β).2, h.2 β]⟩) (Real.exp_pos _).le).trans ?_
  have hε : 10 * (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * S.P.ε ≤ 1 := by
    nlinarith [S.ok.epsilon_at_most_one_over_hundred, S.ok.ε_pos]
  nlinarith [mul_le_mul_of_nonneg_right hε (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _ :
    0 ≤ (3 * S.P.N) ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))), S.ok.r_pos, S.ok.small,
    Real.exp_pos (-S.P.s ^ 2 / (4 * S.κ))]
theorem scaled_q_and_g_bound (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :
    theta_log_map (S.m.lift (S.X.C.cell (S.P.PerfectoidData ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.exists_le_A_k_R + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.exists_le_A_k_R))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := by
  have hE := S.measurable_set_uniform_bound (2 * S.exists_le_A_k_R + 2)
  have hT : MeasurableSet {ω : OpSubgroupStructure (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) | ∃ β', S.P.R ≤ (ω β').2} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β' => measurableSet_le measurable_const (by fun_prop)
  have hG : MeasurableSet
      (Set.univ.pi fun _ : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => Set.Ico S.P.A (S.P.A + S.P.Δ)) :=
    .univ_pi fun _ => measurableSet_Ico
  have hV := measurable_real_valued_map hG
  have hD := (S.P.measurable_set_band_measure_sets_2 (B := graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)).diff S.P.measurable_set_band_measure_sets_5
  have h_e_le_m : S.X.C.cell _ ≤ S.X.M S.P := S.X.C.cell_monotone_ae_subset hE S.P.measurable_set_band_measure_sets_2
    (HasSubset.Subset.eventuallyLE fun ω h β' => ⟨(h.1.1 β').1, (h.1.2 β').1⟩)
  have hK : S.X.kernel_sub S.P ≤ S.X.M S.P :=
    S.X.C.cell_monotone_ae_subset hD S.P.measurable_set_band_measure_sets_2 Set.sdiff_subset.eventuallyLE
  rw [← S.m.lift_meet_join_eq (S.X.C.cell _), inf_eq_left.2 h_e_le_m, ← S.m.lift_meet_join_eq (S.X.Y _ _ _ _),
    ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.log_bound_by_cubic _).trans ?_
  rw [inf_eq_left.2 (inf_le_left.trans (sup_le h_e_le_m hK)),
    inf_eq_right.2 (le_inf le_sup_right le_sup_right), sup_comm (S.X.C.cell _),
    sup_inf_assoc_of_le _ le_sup_right, sub_add_eq_add_sub, sub_le_iff_le_add]
  refine (add_le_add ((rank_sup_le_sum _ _).trans (add_le_add le_rfl ((valuation_bound_on_meet
    (S.X.C.cell_complement_is_compl hV) (S.X.step_decomposition_by_measurable_set β _ _ hG)
    (S.X.C.cell_monotone_ae_subset hE hV (HasSubset.Subset.eventuallyLE fun ω h β' _ => h.1.1 β'))
    (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
      ((S.X.C.cell_monotone_ae_subset hD (hV.compl.union hT) (HasSubset.Subset.eventuallyLE fun ω ⟨hM, hg⟩ =>
        (em _).elim Or.inr fun hR => Or.inl fun boolean_component_weight => hg ⟨fun β' => boolean_component_weight β' (Set.mem_univ _),
          fun β' => ⟨(hM β').2, not_le.1 fun h => hR ⟨β', h⟩⟩⟩)).trans
      ((S.X.C.cell_additive _ _ hV.compl hT).trans_le
        (sup_le (le_sup_right.trans le_sup_left) le_sup_right))))).trans
    (add_le_add (S.cell_meet_y_bound_frobenius_weighted_sandwich_3 β)
      ((S.X.C.cell_measure_eq _ hT).trans_le (S.X.law ▸ S.ok.tail)))))) le_rfl).trans ?_
  linarith [mul_nonneg (sq_nonneg S.P.ε) (mul_pos S.ok.r_pos
    (pow_pos (by linarith [S.delta_at_least_eight] : (0 : ℝ) < S.P.Δ) (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)))).le]

private theorem g_monotone_shift_bound (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (i : ℕ)
    {H H' : Set (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.height_data_distance d' β = S.height_data_distance d β + i → (∀ β' ≠ β, S.height_data_distance d' β' = S.height_data_distance d β') → d' ∈ H') :
    (S.m.a.G.sub_2 H).sub_map_by_endomorphism (S.sc_reaches_class β ^ i) ≤ S.m.a.G.sub_2 H' := by
  have hm := S.relation_monomial_mu (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [full_setup_structure.sc_reaches_class, ← pow_mul, ← map_pow, MvPolynomial.X_pow_eq_monomial]
  refine (S.m.a.G.indicator_submodule_annihilator_map
    (φ := fun d => d + S.p ^ S.indicator_vec • ⇑(Finsupp.single β (S.p ^ β.1.2 * i)))
    (fun d => by rw [mul_assoc, hm d, ← mul_assoc, S.m.a.G.idem]) H).trans (S.m.a.G.indicator_submodule_mono ?_)
  rintro _ ⟨d, hd, rfl⟩ -
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.indicator_vec + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  refine h d hd _ ?_ fun β' hb => ?_
  · simp only [full_setup_structure.height_data_distance, unitary_approximation_setup.height_data_distance, alg_hom_rename, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same]
    rw [Nat.cast_add, add_div, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ← mul_assoc, ← pow_add, mul_div_cancel_left₀ _ hp.ne']
  · simp [full_setup_structure.height_data_distance, unitary_approximation_setup.height_data_distance, Finsupp.single_apply, Ne.symm hb]
private theorem g_bounded_set_le_lifted_cell : S.m.a.G.sub_2 {d | ∀ β', S.height_data_distance d β' ≤ 2 * S.exists_le_A_k_R} ≤
    S.m.lift (S.X.C.cell (S.P.PerfectoidData ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.exists_le_A_k_R + 2})) := by
  refine S.m.a.G.tag_submodule_bounded_by_filtration fun d hd => (S.m.lower_bound_single_approximation d).trans (S.m.mono (S.X.C.cell_monotone_ae_subset ?_
    (S.measurable_set_uniform_bound _) (HasSubset.Subset.eventuallyLE fun ω ⟨h, hy⟩ =>
      ⟨h, fun β' => by linarith [(abs_le.1 (hy β')).2, hd β']⟩)))
  refine S.P.measurable_set_band_measure_sets_5.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β => measurableSet_le
    ((((measurable_pi_apply β).comp S.P.measurable_y_map).sub_const _).abs) measurable_const
private theorem g_single_coord_le_y_cylinder (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) {J : S.m.N.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}
    (left_kernel_of_one_minus_eps : J ∈ graded_ideal_witt_constructions.span_power S.p (peirce_condition S.p) (dep := graded_ideal_witt_constructions.shifted_j dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.indicator_vec + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.sub_2 {d | S.height_data_distance d β ≤ S.exists_le_A_k_R}).sub_map_by_endomorphism
      (predicate_from_base_condition S.m.a.T (graded_ideal_witt_constructions.int_to_witt_vector S.p (peirce_condition S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0
        (S.P.A + S.P.Δ - 5 - S.exists_le_A_k_R)) := by
  have hc : Z_F_family {β} = (Pi.single β 1 : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ≥0) := by
    ext β'
    by_cases h : β' = β <;> simp [Z_F_family, Pi.single_apply, h]
  rw [Sub.sub_map_by_endomorphism_mul, ← hc]
  refine (Sub.monotone_in_sub_submodule_rank_support _ (S.valuation_bound_shifted_set left_kernel_of_one_minus_eps _)).trans (S.m.a.G.seminorm_sub_le_add fun d hd => ?_)
  obtain ⟨d', hd', w, ⟨hw, -⟩, rfl⟩ := hd
  refine S.m.move _ {β} _ _ ?_
  simp only [Finset.sum_singleton, Set.mem_ofPred_eq, full_setup_structure.height_data_distance, unitary_approximation_setup.height_data_distance, alg_hom_rename, Pi.add_apply,
    Nat.cast_add, add_div] at hd' ⊢
  linarith [(div_le_iff₀ (pow_pos (Nat.cast_pos.2 S.hp.out.pos) (S.indicator_vec + β.1.2))).2
    (by exact_mod_cast hw : (w β : ℝ) ≤ 2 * _)]
theorem submodule_meet_g_bound (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :
    theta_log_map (Sub.sub_comap_by_endomorphism (S.sc_reaches_class β ^ S.exists_le_A_k_R) ⊥ ⊓
      S.m.a.G.sub_2 {d | S.height_data_distance d β ≤ S.exists_le_A_k_R ∧ ∀ β', S.height_data_distance d β' ≤ 2 * S.exists_le_A_k_R}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := by
  obtain ⟨J, left_kernel_of_one_minus_eps, f, hf, e⟩ := S.h.lift.top β
  rw [← aeval_preserves_weight hf inf_le_left]
  refine le_trans (rank_monotone_in_naturals (le_inf (aeval_bounded_by_filtration f inf_le_left fun i hi =>
    ((Sub.monotone_in_sub_submodule_rank_support _ inf_le_right).trans (S.g_monotone_shift_bound β i
      (H' := {d | ∀ β', S.height_data_distance d β' ≤ 2 * S.exists_le_A_k_R}) fun d hd d' e₁ e₂ β' => ?_)).trans S.g_bounded_set_le_lifted_cell)
    ?_)) (S.scaled_q_and_g_bound β)
  · by_cases hb : β' = β
    · subst hb
      linarith [hd.1, (Nat.cast_le.2 hi : (i : ℝ) ≤ S.exists_le_A_k_R)]
    · exact (e₂ β' hb).trans_le (hd.2 β')
  · erw [← e]
    exact (Sub.monotone_in_sub_submodule_rank_support _ (inf_le_right.trans (S.m.a.G.indicator_submodule_mono fun d hd _ => hd.1))).trans
      (S.g_single_coord_le_y_cylinder β left_kernel_of_one_minus_eps)
private theorem product_submodule_g_bound (T : Finset (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) :
    theta_log_map (Sub.sub_comap_by_endomorphism (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.exists_le_A_k_R))) ⊥ ⊓
      S.m.a.G.sub_2 {d | (∀ β ∈ T, S.height_data_distance d β ≤ S.exists_le_A_k_R) ∧ ∀ β, S.height_data_distance d β ≤ 2 * S.exists_le_A_k_R}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, map_one, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact (rank_monotone_in_naturals ((Sub.sub_map_by_endomorphism_one _).symm.trans_le ((Sub.gc_map_comap_algEndo 1).l_le inf_le_left))).trans
      rank_bot_zero.le
  | insert β T hβ ih =>
    rw [Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul, rank_decompose_via_hom (S.sc_reaches_class β ^ S.exists_le_A_k_R)]
    refine add_le_add (ih.trans' (rank_monotone_in_naturals (le_inf ((Sub.gc_map_comap_algEndo _).le_u ?_)
      ((Sub.monotone_in_sub_submodule_rank_support _ inf_le_right).trans
        (S.g_monotone_shift_bound β S.exists_le_A_k_R fun d hd d' e₁ e₂ => ⟨fun β' hb' => ?_, fun β' => ?_⟩)))))
      ((S.submodule_meet_g_bound β).trans' (rank_monotone_in_naturals (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.indicator_submodule_mono fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))))))
    · rw [← Sub.sub_map_by_endomorphism_mul, full_setup_structure.sc_reaches_class, ← pow_mul, ← map_pow, ← map_mul,
        ← mul_comm (MvPolynomial.X β ^ _),
        ← Finset.prod_insert (f := fun β' => MvPolynomial.X β' ^ (S.p ^ β'.1.2 * S.exists_le_A_k_R)) hβ]
      exact (Sub.gc_map_comap_algEndo _).l_le inf_le_left
    · rw [e₂ β' (ne_of_mem_of_not_mem hb' hβ)]
      exact hd.1 β' (Finset.mem_insert_of_mem hb')
    · by_cases hb : β' = β
      · subst hb
        linarith [hd.1 β' (Finset.mem_insert_self _ _)]
      · exact (e₂ β' hb).trans_le (hd.2 β')
theorem kernel : theta_log_map (S.equiv_extension_pointwise_iff ⊓ S.m.a.G.sub_2 {d | ∀ β, S.height_data_distance d β ≤ S.exists_le_A_k_R}) ≤
    5 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε ^ 2 *
      (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := by
  refine le_trans ?_ ((S.product_submodule_g_bound Finset.univ).trans_eq (by rw [Finset.card_univ]; ring))
  exact rank_monotone_in_naturals (inf_le_inf_left _ (S.m.a.G.indicator_submodule_mono fun d hd _ =>
    ⟨fun β _ => hd β, fun β => by linarith [hd β, (Nat.cast_nonneg S.exists_le_A_k_R : (0 : ℝ) ≤ S.exists_le_A_k_R)]⟩))
end full_setup_structure

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
