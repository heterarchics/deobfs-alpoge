module

public import Proofs.frobenius_weighted_sandwich
import Proofs.submodule_map_lattice
import Proofs.lattice_val_pair_ineq

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

private theorem val_meet_bound {L : Type*} [valued_complete_lattice L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (morphism_evaluation_at_points : Z ≤ Y ⊔ V' ⊔ T) : val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' := sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := valued_lattice.val_monotone_modular_lattice_metric_2 (inf_le_inf_left E morphism_evaluation_at_points)
  have h₂ := valued_lattice.val_meet_diff_le_val_diff E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := valued_lattice.val_add_lattice (Y ⊔ V') T
  have h₄ := valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_2 ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    valued_lattice.val_monotone_modular_lattice_metric_2 (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith

section h_section_3
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

private theorem aeval_preserves_norm {g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {f : Polynomial K} (hf : f.coeff 0 = 1) {n : ℕ} {A : M.Sub Unit}
    (hA : A ≤ Sub.comap_algEndo (g ^ n) ⊥) : log_cubed_bound (A.map_algEndo (Polynomial.aeval g f) : M.Sub Unit) = log_cubed_bound A := by
  have frobenius_composition : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have h := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at h
    linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := frobenius_composition.pow_right (n := n)
  have one : Polynomial.aeval g a * Polynomial.aeval g f + Polynomial.aeval g b * g ^ n = 1 := by
    simpa using congrArg (Polynomial.aeval g) hab
  have bot : A ⊓ Sub.comap_algEndo (Polynomial.aeval g f) ⊥ = ⊥ := by
    refine le_bot_iff.1 ((Sub.map_algEndo_one _).ge.trans ?_)
    rw [← one]
    refine (Sub.map_algEndo_add_le _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.map_algEndo_mul] <;>
      refine (Sub.sub_map_le_of_le _ ((Sub.gc_map_comap_algEndo _).l_le ?_)).trans (Sub.sub_map_bot_submodule_lattice_operations_2 _).le
    exacts [inf_le_right, inf_le_left.trans hA]
  rw [entropy_comap_add (Polynomial.aeval g f) A, bot, val_bot_eq_zero_matroid_filtration_valuation, add_zero]

private theorem aeval_norm_bound_unitary_approximation_setup {g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.comap_algEndo (g ^ n) ⊥) (h : ∀ i ≤ n, A.map_algEndo (g ^ i) ≤ B) : A.map_algEndo (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.sub_map_finset_sum_le fun i _ => (Sub.sub_map_smul_le_submodule_lattice_operations_2 _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.map_algEndo_mul]
    exact ((Sub.sub_map_le_of_le _ ((Sub.gc_map_comap_algEndo _).l_le hA)).trans (Sub.sub_map_bot_submodule_lattice_operations_2 _).le).trans bot_le
end h_section_3

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace full_setup_structure
variable (S : full_setup_structure dep)

private theorem s_bound_lt_n_plus_one_frobenius_weighted_sandwich_2 : (S.ceiling_of_N : ℝ) < S.P.N + 1 := Nat.ceil_lt_add_one S.ratio_pos_x.le

private theorem n_at_least_eight : 8 ≤ S.P.N := by
  have h₁ := S.delta_at_least_eight
  have h₂ := S.ok.epsilon_upper_bound_one_over_hundred
  have h₃ := S.ok.ε_pos
  have h₄ : (0 : ℝ) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε := by positivity
  rw [S.ok.equiv_preserves_discriminant] at h₁
  nlinarith [S.ratio_pos_x]

private theorem measurable_set_y_bounded (c : ℝ) :
    MeasurableSet (S.P.band_bounded_set ∩ {ω | ∀ β' : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, S.P.y ω β' ≤ c}) := by
  have := S.P.measurable_P_y (B := graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)
  refine S.P.measurableSet_P_band_measure_sets_5.inter ?_
  measurability

private theorem y_value_positive_and_bounded {ω : Schanuel_constants (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)} (h : ω ∈ S.P.band_bounded_set) (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :
    0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have h₁ := (h.1 β).2
  simp only [psi_beta] at h₁
  exact ⟨(h.2 β).1, by simp only [sieve_parameter_conditions.y]; linarith⟩

private theorem measure_y_bounded_cell_bound : (product_gaussian_measure (alg_hom_rename dep) S.κ).real (S.P.band_bounded_set ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.ceiling_of_N + 2}) ≤
    2 * (S.P.r * (3 * S.P.N) ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := by
  have hN := S.n_at_least_eight
  have h_n_inl := S.s_bound_lt_n_plus_one_frobenius_weighted_sandwich_2
  let G : Set (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℝ) := Set.Icc 0 fun _ => 3 * S.P.N
  have sub : S.P.band_bounded_set ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.ceiling_of_N + 2} ⊆ S.P.second_component_in_G G := fun ω h =>
    ⟨h.1.1, fun β => (S.y_value_positive_and_bounded h.1 β).1, fun β => by linarith [(S.y_value_positive_and_bounded h.1 β).2, h.2 β]⟩
  have atom_2 : volume.real G = (3 * S.P.N) ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal fun _ => by simp only [Pi.zero_apply]; linarith]
    simp
  have flat := S.ok.h_meas_bound G measurableSet_Icc fun x hx β => ⟨hx.1 β, by linarith [hx.2 β]⟩
  rw [atom_2] at flat
  have pos : 0 ≤ S.P.r * (3 * S.P.N) ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := by have := S.ok.r_pos; positivity
  have small : 10 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε ≤ 1 := by nlinarith [S.ok.epsilon_upper_bound_one_over_hundred, S.ok.ε_pos]
  refine (measureReal_mono sub).trans ?_
  nlinarith [(abs_le.1 flat).2, mul_le_mul_of_nonneg_right small pos]

private theorem cell_meet_y_bound_frobenius_weighted_sandwich_2 (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :
    log_cubed_bound (S.X.C.cell (S.P.band_bounded_set ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.ceiling_of_N + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.ceiling_of_N)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))) := by
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.ceiling_of_N - 2) _ S.P.s (S.measurable_set_y_bounded _) S.ok.s_nonneg
    fun ω h => ⟨?_, ?_⟩).trans ?_
  · have := h.2 β
    simp only [sieve_parameter_conditions.y] at this
    linarith
  · obtain ⟨h₀, h₁⟩ := S.y_value_positive_and_bounded h.1 β
    have distance_p1X_2L := S.ok.distance_p1X_2L β
    simp only [sieve_parameter_conditions.y] at h₁
    have hj : (0 : ℝ) < (alg_hom_rename dep β : ℝ) + 1 := by positivity
    have key : (ω β).1 + (alg_hom_rename dep β * (ω β).1 + (ω β).2) / (alg_hom_rename dep β + 1) + (S.P.A + S.P.Δ) / (alg_hom_rename dep β + 1) ≤
        2 * (S.P.A + S.P.Δ) := by
      rw [add_assoc, ← add_div, ← le_sub_iff_add_le', div_le_iff₀ hj]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (alg_hom_rename dep β)) (h₀.trans h₁.le)]
    linarith [S.s_bound_lt_n_plus_one_frobenius_weighted_sandwich_2, S.ratio_pos_x]
  · rw [S.X.law]
    refine (mul_le_mul_of_nonneg_left S.measure_y_bounded_cell_bound (Real.exp_pos _).le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left S.ok.small S.ok.r_pos.le]

theorem leq_linear_bound (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :
    log_cubed_bound (S.m.lift (S.X.C.cell (S.P.band_bounded_set ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.ceiling_of_N + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.ceiling_of_N))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := by
  have meet := S.cell_meet_y_bound_frobenius_weighted_sandwich_2 β
  set E := S.X.C.cell (S.P.band_bounded_set ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.ceiling_of_N + 2}) with hE
  set Y := S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.ceiling_of_N) with hY
  let T : Set (Schanuel_constants (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := {ω | ∃ β, S.P.R ≤ (ω β).2}
  have hT : MeasurableSet T := by measurability
  have hV := S.P.measurableSet_P_band_measure_sets_4 (B := graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)
  have hK : S.X.kernel_sub S.P ≤ S.X.C.cell S.P.band_setᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.cell_additive _ _ hV.compl hT]
    refine S.X.C.cell_monotone_ae (S.P.measurableSet_P_band_measure_sets_2.diff S.P.measurableSet_P_band_measure_sets_5) (hV.compl.union hT)
      (LE.le.eventuallySubset fun ω h => ?_)
    by_contra hω
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, T, Set.mem_ofPred_eq, not_exists, not_le] at hω
    exact h.2 ⟨hω.1, fun β' => ⟨(h.1 β').2, hω.2 β'⟩⟩
  have keep : Y = Y ⊓ S.X.C.cell S.P.band_set ⊔ Y ⊓ S.X.C.cell S.P.band_setᶜ :=
    S.X.step_function_cell_decomposition β _ {v | ∀ β', S.P.A ≤ v β' ∧ v β' < S.P.A + S.P.Δ} (by measurability)
  have ev_join_meet_defect : log_cubed_bound (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.kernel_sub S.P)) ≤ log_cubed_bound (E ⊓ Y) + val (S.X.C.cell T) :=
    val_meet_bound (S.X.C.cell_complement_isCompl hV) keep
      (S.X.C.cell_monotone_ae (S.measurable_set_y_bounded _) hV (LE.le.eventuallySubset fun ω h => h.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left hK)
  rw [S.X.C.cell_measure_eq T hT, S.X.law] at ev_join_meet_defect
  rw [← S.m.lift_meet_join_eq Y, ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.valuation_linear_upper_bound _).trans ?_
  have pos : 0 ≤ S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := measureReal_nonneg.trans S.ok.tail
  linarith [rank_mono_x (inf_le_left : E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.kernel_sub S.P) ⊓ S.X.M S.P ≤ _), S.ok.tail,
    rank_nonneg_matrix_rank_submodule (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.kernel_sub S.P) ⊓ S.X.kernel_sub S.P)]

private theorem power_equals_moment (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (i : ℕ) :
    S.frobenius_element β ^ i = S.h.μ (MvPolynomial.X β ^ (S.p ^ β.1.2 * i)) := by
  rw [frobenius_element, ← pow_mul, map_pow]

private theorem moment_shift_bound (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (i : ℕ) {H H' : Set (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.height_data_distance d' β = S.height_data_distance d β + i → (∀ β' ≠ β, S.height_data_distance d' β' = S.height_data_distance d β') → d' ∈ H') :
    (S.m.a.G.sub_2 H).map_algEndo (S.frobenius_element β ^ i) ≤ S.m.a.G.sub_2 H' := by
  have mv := S.monomial_satisfies_relation (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [← MvPolynomial.X_pow_eq_monomial, ← power_equals_moment] at mv
  refine (S.m.a.G.mulLeft_le_supr_image (fun d => (?_ : _ = _ * S.m.a.G.π d).trans (congrArg (· * _) (mv d))) H).trans
    (S.m.a.G.fixed_points_monotone ?_)
  · rw [mul_assoc, S.m.a.G.idem]
  · rintro _ ⟨d, hd, rfl⟩ -
    refine h d hd _ ?_ fun β' hβ => ?_
    · have hp : (S.p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.hp.out.ne_zero
      simp only [unitary_approximation_setup.height_data_distance, Pi.add_apply, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp [unitary_approximation_setup.height_data_distance, Finsupp.single_eq_of_ne hβ]

private theorem moment_bounded_by_lifted_cell : S.m.a.G.sub_2 {d | ∀ β', S.height_data_distance d β' ≤ 2 * S.ceiling_of_N} ≤
    S.m.lift (S.X.C.cell (S.P.band_bounded_set ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.ceiling_of_N + 2})) := by
  refine S.m.a.G.le_supr_of_le_singleton fun d hd => (S.m.singleton_measure_lower_bound d).trans (S.m.mono (S.X.C.cell_monotone_ae ?_ (S.measurable_set_y_bounded _)
    (LE.le.eventuallySubset fun ω h => ⟨h.1, fun β' => ?_⟩)))
  · have := S.P.measurable_P_y (B := graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)
    refine S.P.measurableSet_P_band_measure_sets_5.inter ?_
    measurability
  · linarith [(abs_le.1 (h.2 β')).2, hd β']

private theorem moment_times_J_bounded_by_y (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) {J : S.m.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}
    (left_kernel_of_one_minus_eps : J ∈ graded_ideal_witt_constructions.chart_scheme S.p (alg_closure_zmod_p_unitary_approximation_setup S.p) (dep := graded_ideal_witt_constructions.shifted_j dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.generator_difference + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.sub_2 {d | S.height_data_distance d β ≤ S.ceiling_of_N}).map_algEndo
      (option_elim_selector S.m.a.T (graded_ideal_witt_constructions.int_to_witt_vector S.p (alg_closure_zmod_p_unitary_approximation_setup S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.ceiling_of_N)) := by
  have filtration_decomposition_formula : finset_sum_zf {β} = Pi.single β 1 := by
    funext β'
    simp [finset_sum_zf, Pi.single_apply]
  rw [Sub.map_algEndo_mul, ← filtration_decomposition_formula]
  refine (Sub.sub_map_le_of_le _ (S.valuation_bound_from_relation_frobenius_weighted_sandwich left_kernel_of_one_minus_eps _)).trans (S.m.a.G.sub_map_sub_le ?_)
  rintro _ ⟨d, hd, w, hw, rfl⟩
  refine S.m.move _ _ _ _ ?_
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.generator_difference + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  have hw' : (w β : ℝ) / (S.p : ℝ) ^ (S.generator_difference + β.1.2) ≤ 2 := (div_le_iff₀ hp).2 (by exact_mod_cast hw.1)
  have add : S.height_data_distance (d + w) β = S.height_data_distance d β + (w β : ℝ) / (S.p : ℝ) ^ (S.generator_difference + β.1.2) := by
    simp only [unitary_approximation_setup.height_data_distance, Pi.add_apply, Nat.cast_add, add_div]
  rw [Finset.sum_singleton]
  linarith [show S.height_data_distance d β ≤ S.ceiling_of_N from hd]

theorem kernel_meet_degree_bound (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :
    log_cubed_bound (Sub.comap_algEndo (S.frobenius_element β ^ S.ceiling_of_N) ⊥ ⊓ S.m.a.G.sub_2 {d | S.height_data_distance d β ≤ S.ceiling_of_N ∧ ∀ β', S.height_data_distance d β' ≤ 2 * S.ceiling_of_N}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := by
  obtain ⟨J, left_kernel_of_one_minus_eps, f, hf, e⟩ := S.h.lift.top β
  replace e : _ = Polynomial.aeval (S.frobenius_element β) f := e
  rw [← aeval_preserves_norm hf inf_le_left]
  refine (rank_mono_x (le_inf ?_ ?_)).trans (S.leq_linear_bound β)
  · refine (aeval_norm_bound_unitary_approximation_setup f inf_le_left fun i hi => ?_).trans S.moment_bounded_by_lifted_cell
    refine (Sub.sub_map_le_of_le _ inf_le_right).trans (S.moment_shift_bound β i fun d hd d' h₁ h₂ β' => ?_)
    rcases eq_or_ne β' β with rfl | hβ
    · linarith [hd.1, (Nat.cast_le (α := ℝ)).2 hi]
    · exact (h₂ β' hβ).trans_le (hd.2 β')
  · rw [← e]
    exact (Sub.sub_map_le_of_le _ (inf_le_right.trans (S.m.a.G.fixed_points_monotone fun d hd _ => hd.1))).trans (S.moment_times_J_bounded_by_y β left_kernel_of_one_minus_eps)

private theorem kernel_meet_product_bound (T : Finset (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) :
    log_cubed_bound (Sub.comap_algEndo (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.ceiling_of_N))) ⊥ ⊓
      S.m.a.G.sub_2 {d | (∀ β ∈ T, S.height_data_distance d β ≤ S.ceiling_of_N) ∧ ∀ β, S.height_data_distance d β ≤ 2 * S.ceiling_of_N}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))) := by
  induction T using Finset.induction_on with
  | empty =>
    have bot : Sub.comap_algEndo (1 : S.m.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (⊥ : S.m.N.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.map_algEndo_one _).ge.trans ((Sub.gc_map_comap_algEndo _).l_u_le _))
    simp [bot, val_bot_eq_zero_matroid_filtration_valuation]
  | insert β T hβ ih =>
    rw [entropy_comap_add (S.frobenius_element β ^ S.ceiling_of_N), Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul,
      Finset.prod_insert hβ, mul_comm (MvPolynomial.X β ^ _), map_mul, ← power_equals_moment]
    refine add_le_add ((rank_mono_x (le_inf ?_ ?_)).trans ih) ((rank_mono_x (le_inf inf_le_right ?_)).trans (S.kernel_meet_degree_bound β))
    · refine (Sub.gc_map_comap_algEndo _).le_u ?_
      rw [← Sub.map_algEndo_mul]
      exact (Sub.gc_map_comap_algEndo _).l_le inf_le_left
    · refine (Sub.sub_map_le_of_le _ inf_le_right).trans
        (S.moment_shift_bound β _ fun d hd d' h₁ h₂ => ⟨fun β' h => ?_, fun β' => ?_⟩)
      · exact (h₂ β' (ne_of_mem_of_not_mem h hβ)).trans_le (hd.1 β' (Finset.mem_insert_of_mem h))
      · rcases eq_or_ne β' β with rfl | h
        · linarith [hd.1 β' (Finset.mem_insert_self _ _)]
        · exact (h₂ β' h).trans_le (hd.2 β')
    · exact inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.fixed_points_monotone fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))

theorem kernel : log_cubed_bound (S.psi_bot_comap ⊓ S.m.a.G.sub_2 {d | ∀ β, S.height_data_distance d β ≤ S.ceiling_of_N}) ≤
    5 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) := by
  refine le_trans (rank_mono_x (inf_le_inf_left _ (S.m.a.G.fixed_points_monotone fun d hd _ => ?_)))
    ((S.kernel_meet_product_bound Finset.univ).trans_eq ?_)
  · exact ⟨fun β _ => hd β, fun β => by linarith [hd β, Nat.cast_nonneg (α := ℝ) S.ceiling_of_N]⟩
  · rw [Finset.card_univ]
    ring
end full_setup_structure

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
