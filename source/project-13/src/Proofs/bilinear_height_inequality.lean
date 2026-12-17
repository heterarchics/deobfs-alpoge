import Proofs.sieve_bilinear_implication
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds
import Proofs.extension_inverse_action
import Proofs.orthogonal_pair_projection
import Proofs.evaluation_lipschitz_scaling
import Proofs.normed_cone_structure_laws

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E
open bounded_height_framework.E.ultrafilter_data (canonical_choice)
open bounded_height_framework.G (partition_block is_norm_on_R2)

namespace prime_unit_zmod_and_sigma_equiv

theorem prime_is_unit_mod_prime_pow_prime_unit_zmod_and_sigma_equiv {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have kernel_nonzero : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 kernel_nonzero)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

end prime_unit_zmod_and_sigma_equiv

theorem implication_h_holds_main_estimates_and_descent : implication_h_sieve_bilinear_intersection_axioms := by
  intro h_intro_45 h_intro_var_23 h_degree_bound_8 mid_bound A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨h_first_component, -, -, -, obtain_component, -, -, -, -, -, -, -, -, -, -, -, -, h_component, witness_p,
    -, -, -, -, h_trivial_instance, -, w_trivial_opaque, -⟩ := all_axioms_conjunction_holds
  have h_lift_result_2 : ultraproduct_transfer_framework.independent_extension_existence := ultraproduct_transfer_framework.approximation_transfer_3.zmod_equidistribution_main.independent_extension_over_finite_field_extension_inverse_action_properties all_axioms_conjunction_holds
  have nat_literal_bound := h_intro_var_23 K dep τ hN hS
  have sl := h_degree_bound_8 K dep τ hN hS
  have hπ : 0 < K.π := hN.normalized_squared_norm.1
  let e₀ : is_norm_on_R2 dep × K.C ↪ connected_decomposition_group_action K dep × K.C :=
    Function.Embedding.inr.prodMap (Function.Embedding.refl _)
  have h_trans_basis : realizes_L (R.Z ∘ e₀) (K.shifted_value (S_bound K dep ∘ Sum.inr)) 0 :=
    h_first_component R.Z (K.shifted_value (S_bound K dep)) 0 R.indexed_family_indep e₀
  have weighted_monomial_function := ((mid_bound K hN).2 (R.Z ∘ e₀) (S_bound K dep ∘ Sum.inr) h_trans_basis nat_literal_bound.card.2.2).1
    (fun α => (nat_literal_bound.size (.inr α)).2) 1 le_rfl
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : is_norm_on_R2 dep × K.C → integer_valued_function := fun β ω => canonical_choice (compose_phi_with_projection (polynomial_evaluation_map_main_estimates_and_descent K dep τ u)) R.Z (pair_def K dep τ β.1, β.2) ω
  have twisted_steps_complement_2 : twisted_all_steps_in_complement L (transformed_process g R.F) (K.π / 4) :=
    h_trivial_instance _ _ _ (obtain_component _ _ _ hoff fun (β : is_norm_on_R2 dep × K.C) v => v (pair_def K dep τ β.1, β.2))
  change K.S.almost_every_def 1 _
  refine (h_intro_45 K.S).mono ((h_intro_45 K.S).ne q) le_rfl fun P hP h_pow_bound_2 => ?_
  obtain ⟨E₀, h_disjoint_surj_2⟩ := weighted_monomial_function P hP
  obtain ⟨E, hE, hind⟩ :=
    h_lift_result_2 _ (R.Z ∘ e₀) R.I R.I' E₀ _ (fun α => R.depends_on_z α.1 α.2) R.disjoint_spans_preserved h_disjoint_surj_2
  have hq : IsUnit (((q : ℕ) : ZMod ((P.1 : ℕ) ^ n))) :=
    prime_unit_zmod_and_sigma_equiv.prime_is_unit_mod_prime_pow_prime_unit_zmod_and_sigma_equiv h_pow_bound_2 n
  let U : (ZMod ((P.1 : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : partition_block dep → (index_pair_type_sieve_bilinear_intersection_axioms K dep → ℤ) → ℤ := fun β => (sl.dep_compat u β).choose
  let Y : probabilistic_independence_bounds.independent_family_measure.dependent_fin_family_type R.I → K.C → index_pair_type_sieve_bilinear_intersection_axioms K dep → ℤ :=
    fun c I x => R.Z (.inl x, I) (e_inv_mono R.I c)
  let w : is_norm_on_R2 dep × K.C → (ZMod ((P.1 : ℕ) ^ n))ˣ := fun α =>
    if α.1.2 then 1 else U ^ threshold_count K τ (G.partition_block.fst_2 α.1.1)
  let s : probabilistic_independence_bounds.independent_family_measure.dependent_fin_family_type R.I → is_norm_on_R2 dep × K.C → ZMod ((P.1 : ℕ) ^ n) := fun c α =>
    if α.1.2 then 0 else ((fs α.1.1 (Y c α.2) : ℤ) : ZMod ((P.1 : ℕ) ^ n))
  let e : probabilistic_independence_bounds.independent_family_measure.dependent_fin_family_type R.I →
      (is_norm_on_R2 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) ≃ (is_norm_on_R2 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P.1 : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := probabilistic_independence_bounds.Indep.shear_map hE.1 hind e
  let E₁ : is_norm_on_R2 dep × K.C → product_finite_type → ZMod ((P.1 : ℕ) ^ n) := fun α ω =>
    e (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (e₀ α) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨⟨β, b⟩, I⟩ := β
    cases b
    · have hl := (sl.dep_compat u β).choose_spec (fun α => R.Z (α, I) ω)
      have hY : Y (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds R.I ω) I = (fun α => R.Z (α, I) ω) ∘ Sum.inl :=
        funext fun x => probabilistic_independence_bounds.independent_family_measure.depends_on_reindex_eq (R.depends_on_inl x I) ω
      have hw : ((w ((β, false), I) : (ZMod ((P.1 : ℕ) ^ n))ˣ) : ZMod ((P.1 : ℕ) ^ n)) =
          ((u ^ threshold_count K τ (G.partition_block.fst_2 β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [w, U, u, Bool.false_eq_true, ite_false, Units.val_pow_eq_pow_val,
          IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds R.I ω) ((β, false), I) =
          ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, ite_false, hY]
      calc E₁ ((β, false), I) ω = s (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds R.I ω) ((β, false), I) +
            (w ((β, false), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, false), I) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) +
            ((u ^ threshold_count K τ (G.partition_block.fst_2 β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          rw [hs, hw, h ((β, false), I)]
          rfl
        _ = ((L ((β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          change _ = ((polynomial_evaluation_map_main_estimates_and_descent K dep τ u (fun α => R.Z (α, I) ω) (pair_def K dep τ (β, false)) : ℤ) :
            ZMod ((P.1 : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ ((β, true), I) ω = s (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds R.I ω) ((β, true), I) +
            (w ((β, true), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, true), I) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          simp only [s, w, ite_true, Units.val_one, one_mul, zero_add, h ((β, true), I)]
          rfl
        _ = _ := rfl
  have h_approx_condition : good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) L E₁ ((1 : ℕ) * K.π) := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have h_prob_indep_bound : good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) (transformed_process g R.F) E₁ ((1 : ℕ) * K.π + K.π / 4) :=
    h_component _ _ _ E₁ _ (K.π / 4) h_approx_condition twisted_steps_complement_2
  have hloc : ∀ β, Loc (transformed_process g R.F β) := fun β => (R.indexed_family_indep.1 (pair_def K dep τ β.1, β.2)).loc_rename g
  have w_unipotent := witness_p _ (transformed_process g R.F) E₁ _ h_prob_indep_bound hloc g⁻¹
  have h_rk_apply : transformed_process g⁻¹ (transformed_process g R.F) = R.F := by
    funext β
    change loc_rename (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [h_rk_apply] at w_unipotent
  refine ⟨fun α => loc_rename g⁻¹ (E₁ α), w_trivial_opaque _ _ _ _ _ w_unipotent (by push_cast; linarith), ?_⟩
  have hfix : (fun ω α => loc_rename g ((fun α => loc_rename g⁻¹ (E₁ α)) α) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change loc_rename (g * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [mul_inv_cancel]
    rfl
  rw [hfix]
  exact hI

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space

namespace cardinality_iterate_bounds
variable {A : masking_structure} {q : Nat.Primes}
theorem bilinear_form_lower_bound_midpoint_covering_bilinear_lower_bound (midpoint : distance_squared_lower_bounds) {c : ℝ} (level_weight : cross_axioms A c) {U T : A.M.F} {h : exists_renaming_subgroup}
    {R N : ℕ} {μ : ℝ≥0}
    {B θ η ε : ℝ} (fin : A.finite_step_range_condition U) (approximation_step_frobenius_approximation_convergence : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations U R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hN : (N : ℝ) * θ ^ 4 = 1)
    (hB : μ * norm_from_origin U.shift_by_neg_mean ≤ B) (hη : μ * η ≤ B ^ 2 * θ ^ 4 / 2)
    (c₁ : A.B.Sub_scaled q ((N : ℝ≥0) • U) (h • U) ≤ η)
    (c₂ : A.B.Sub_scaled q ((N : ℝ≥0) • h • U) U ≤ η) (hT : dist T (h • T) ≤ ε) :
    (A.prime_subgroup q).b T ((A.prime_subgroup q).scale_selection (μ • U)) - ε * B - 2 * θ * B * norm_from_origin T.shift_by_neg_mean ≤
      (A.prime_subgroup q).b T ((A.prime_subgroup q).scale_selection ((2⁻¹ * μ) • (U ⊞₂ h • U))) := by
  have valuation_bound_submodule : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have s0 : 0 ≤ μ * norm_from_origin U.shift_by_neg_mean := mul_nonneg μ.2 (norm_nonneg_normed_cone_structure_2 _)
  have valuation_maximal_ideal_adjoin : 0 ≤ B := s0.trans hB
  have indicator_weighted_sum_circuit_complexity_encoding : ∀ y z : A.M.F, (A.prime_subgroup q).scale_selection (h • y) = h • (A.prime_subgroup q).scale_selection y ∧
      (A.prime_subgroup q).b (h • z) (h • (A.prime_subgroup q).scale_selection y) = (A.prime_subgroup q).b z ((A.prime_subgroup q).scale_selection y) :=
          fun y z => A.embed_equivariant q h y z _
  have norm : norm_from_origin (h • U).shift_by_neg_mean = norm_from_origin U.shift_by_neg_mean := by
    rw [← (A.prime_subgroup q).norm_map_distance_to_origin, ← (A.prime_subgroup q).norm_map_distance_to_origin, (indicator_weighted_sum_circuit_complexity_encoding U U).1,
        ← _root_.dist_smul h ((A.prime_subgroup q).scale_selection U),
      (A.degree_scalar_mult q h chain_of_boxes.o).2]
  have cross : ∀ w Θ : A.M.F, A.finite_step_range_condition w → A.finite_step_range_condition Θ → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations w R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations Θ R → norm_from_origin Θ.shift_by_neg_mean =
      norm_from_origin U.shift_by_neg_mean →
      A.B.Sub_scaled q ((N : ℝ≥0) • w) Θ ≤ η → A.B.bilinear_form_difference_local_relation_admissible_filter q (μ • Θ) (μ • w) ≤ B ^ 2 * θ ^ 4 :=
          fun w Θ f f' l l' e hc => by
    refine (level_weight.cross q w Θ R N μ f f' l l' valuation_bound_submodule).trans ?_
    have inv : (2 * N : ℝ)⁻¹ = θ ^ 4 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hc μ.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 hB 2) (pow_pos hθ 4).le
    rw [e, div_eq_mul_inv, inv]
    linarith
  have main := midpoint (A.prime_subgroup q) (μ • U) (μ • h • U) T _
    (cross U (h • U) fin (fin.map_scalar_mult h) approximation_step_frobenius_approximation_convergence (asymptotic_bounds_and_scaling.group_action_preserves_predicate approximation_step_frobenius_approximation_convergence h) norm c₁)
    (cross (h • U) U (fin.map_scalar_mult h) fin (asymptotic_bounds_and_scaling.group_action_preserves_predicate approximation_step_frobenius_approximation_convergence h) approximation_step_frobenius_approximation_convergence rfl c₂)
  have err : √(2 * (B ^ 2 * θ ^ 4) + norm_from_origin (μ • U).shift_by_neg_mean * √(B ^ 2 * θ ^ 4)) ≤ 2 * θ * B := by
    rw [show B ^ 2 * θ ^ 4 = (B * θ ^ 2) ^ 2 by
        ring, Real.sqrt_sq (by positivity), step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, norm_smul_normed_cone_structure]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * θ ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁ (n := 2))
        (show 0 ≤ (θ * B) ^ 2 by positivity)
    nlinarith [sq_nonneg (θ * B)]
  have swap : (μ • h • U : A.M.F) = h • μ • U := (A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul h μ U).symm
  have realized_L_lipschitz := (abs_le.1 (((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds T (h • T)).2.2.2.2 ((A.prime_subgroup q).scale_selection (μ • h • U)) chain_of_boxes.o
    ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds _ T).2.1 (A.prime_subgroup q).rank_of_zero_is_zero)).1
  rw [(A.prime_subgroup q).bilinear_form_at_zero, (A.prime_subgroup q).bilinear_form_at_zero, (A.prime_subgroup q).norm_map_distance_to_origin, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, norm_smul_normed_cone_structure, norm] at realized_L_lipschitz
  have T_r_determine_point : (A.prime_subgroup q).b (h • T) ((A.prime_subgroup q).scale_selection (μ • h • U)) =
      (A.prime_subgroup q).b T ((A.prime_subgroup q).scale_selection (μ • U)) := by
    rw [swap, (indicator_weighted_sum_circuit_complexity_encoding (μ • U) T).1, (indicator_weighted_sum_circuit_complexity_encoding (μ • U) T).2]
  have prod := mul_le_mul ((step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (L := A.M.Sub Unit) A.top_val T (h • T)).trans hT) hB s0
      (dist_nonneg.trans hT)
  have e0 := mul_nonneg (dist_nonneg.trans hT) valuation_maximal_ideal_adjoin
  have := mul_le_mul_of_nonneg_left err (norm_nonneg_normed_cone_structure_2 T.shift_by_neg_mean)
  rw [mul_smul, smul_sup_2 μ]
  linarith
end cardinality_iterate_bounds

theorem implies_logarithmic_height_inequality : implication_i := by
  intro midpoint gram A n ι _ _ K dep τ hN hS R q m hG T ε ε0 hT
  obtain ⟨u₀, succ, frobenius_composition⟩ := R.power_two_le_n
  have all := (gram K dep τ hN hS).all
  have g_at_base : 0 ≤ weighted_distance K.S (index_two K dep τ) 0 := Real.sqrt_nonneg _
  generalize weighted_distance K.S (index_two K dep τ) 0 = g at frobenius_composition all g_at_base
  have vandermonde_and_nonvanishing := hN.Q_pos
  have existence_algebraic_additive_map := hN.sieve_lambda_positive
  have hn_pos_60 := hN.w_pos 60
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.pos
  have hg : g ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_mul_le_mul_left (all.trans_eq ?_) hN.L_pos
    rw [← hN.q_pow_thirteen_times_l_equals_j]
    ring
  have positive_definite_lattice_reduction_holds : 100 * K.scaled_lambda 60 ≤ K.lam := (hN.w_strict_shrink (by norm_num)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.zero_index_equals_lambda
  have lam_upper_bound_2 : K.lam ≤ (K.Q : ℝ) ^ 21 * K.lam := le_mul_of_one_le_left existence_algebraic_additive_map.le (hN.q_pow_ge_one 21)
  have root : ∀ l : ℕ, (1 : ℝ) ≤ √2 ^ l ∧ √2 ^ l * √2 ^ l = 2 ^ l := fun l =>
    ⟨one_le_pow₀ (Real.one_le_sqrt.2 one_le_two), by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]⟩
  have size : ∀ l ≤ K.j₀, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * norm_from_origin (R.U l).shift_by_neg_mean ≤
      m * (g / √2 ^ l + 2 * K.scaled_lambda 60) := fun l hl => by
    have s0 := one_pos.trans_le (root l).1
    refine (mul_le_mul_of_nonneg_left (frobenius_composition l hl).2 (NNReal.coe_nonneg _)).trans_eq ?_
    push_cast
    rw [inv_pow, ← (root l).2]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((K.Q : ℝ) ^ 21 * K.lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (K.Q : ℝ) ^ 25 := ⟨_, rfl⟩
  have theta_nonvanishing_teichmuller_lift_congruence : 0 < θ := hθ ▸ by positivity
  have eta : ∀ l : ℕ, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * K.S.η ≤ B ^ 2 * θ ^ 4 / 2 := fun l => by
    have h₁ : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) ≤ m := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : B ^ 2 * θ ^ 4 = (m * K.scaled_lambda 29) ^ 2 := by
      rw [hB, hθ, growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.w_def_as_lam_over_Q_pow]
      field_simp
    have h₃ : 100 ≤ K.scaled_lambda 29 := le_trans (by linarith [hN.w_ge_one_bounded (i := 30) (by norm_num)])
      (hN.w_strict_shrink (i := 29) (j := 30) (by norm_num))
    have h₄ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans m1)) 2
    have h₅ := mul_le_mul h₁ hN.eta_le_one K.S.h_eta_pos_3.le (zero_le_one.trans m1)
    rw [h₂]
    nlinarith
  have steps : ∀ l ≤ K.j₀, (A.prime_subgroup q).b T (R.scaled_y0 q m) - l * (ε * B + 2 * θ * B * norm_from_origin T.shift_by_neg_mean) ≤
      (A.prime_subgroup q).b T ((A.prime_subgroup q).scale_selection ((2⁻¹ ^ l * m : ℝ≥0) • R.U l)) := fun l hl => by
    induction l with
    | zero => simp [u₀, construction_data_main_estimates_and_descent.scaled_y0]
    | succ l ih =>
      have lt : l < K.j₀ := hl
      have bound : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * norm_from_origin (R.U l).shift_by_neg_mean ≤ B := by
        refine (size l lt.le).trans (hB ▸ mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans m1))
        linarith [div_le_self g_at_base (root l).1]
      have step := cardinality_iterate_bounds.bilinear_form_lower_bound_midpoint_covering_bilinear_lower_bound midpoint K.S.f_is_additive.twist (frobenius_composition l lt.le).1.1
          (frobenius_composition l lt.le).1.2.1 theta_nonvanishing_teichmuller_lift_congruence
        (hθ ▸ (div_le_one (hN.q_pow_pos 25)).2 (hN.q_pow_ge_one 25)) (N := K.Q ^ 100)
        (by rw [hθ]; push_cast; field_simp) bound (eta l) (hG.merge l lt).1 (hG.merge l lt).2
            (hT l lt)
      rw [succ, pow_succ', mul_assoc (2⁻¹ : ℝ≥0), Nat.cast_succ]
      linarith [ih lt.le]
  have last := (abs_le.1 ((A.prime_subgroup q).busemann_b_abs_bound T ((A.prime_subgroup q).scale_selection ((2⁻¹ ^ K.j₀ * m : ℝ≥0) • R.U K.j₀)))).2
  rw [(A.prime_subgroup q).norm_map_distance_to_origin, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, norm_smul_normed_cone_structure] at last
  have deep : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
    rw [(root _).2, ← pow_add]
    exact_mod_cast hN.depth.1
  have small : g / √2 ^ K.j₀ + 2 * K.scaled_lambda 60 ≤ K.lam := by
    have : g / √2 ^ K.j₀ ≤ K.lam / 2 := by
      rw [div_le_iff₀ (one_pos.trans_le (root _).1)]
      nlinarith
    linarith
  have valuation_subring_integral := norm_nonneg_normed_cone_structure_2 T.shift_by_neg_mean
  have ring_int_embedding : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hN.depth.2.2
  have valuation_maximal_ideal_adjoin : 0 ≤ B := hB ▸ by positivity
  have tot : (A.prime_subgroup q).b T (R.scaled_y0 q m) ≤ m *
      ((K.lam + 2 * K.scaled_lambda 2) * norm_from_origin T.shift_by_neg_mean + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left
        ((size _ le_rfl).trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans m1))) valuation_subring_integral
    have h₂ := mul_le_mul_of_nonneg_right ring_int_embedding (show 0 ≤ ε * B + 2 * θ * B * norm_from_origin T.shift_by_neg_mean by positivity)
    have h₃ : (K.Q : ℝ) ^ 2 * (ε * B + 2 * θ * B * norm_from_origin T.shift_by_neg_mean) =
        m * (2 * K.scaled_lambda 2 * norm_from_origin T.shift_by_neg_mean + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
      rw [hB, hθ, growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.w_def_as_lam_over_Q_pow]
      field_simp
      ring
    linarith [steps _ le_rfl]
  have convolution_shift_identity_witt_vector_measure : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hN.root_in_subfield.1]
  have h_n_pos := hN.w_pos 2
  have fst : K.L * (K.lam + 2 * K.scaled_lambda 2) ≤ K.scaled_lambda 11 * K.J := by
    have h₁ : K.L * K.lam = K.scaled_lambda 13 * K.J := by rw [← growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.zero_index_equals_lambda, growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.L_w_shift_by_13]
    have h₂ : K.L * K.scaled_lambda 2 = K.scaled_lambda 15 * K.J := growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.L_w_shift_by_13 2
    have h₃ := mul_le_mul_of_nonneg_right
        (hN.w_strict_shrink (i := 11) (j := 13) (by norm_num)) hN.j_positive.le
    have h₄ := mul_le_mul_of_nonneg_right
        (hN.w_strict_shrink (i := 11) (j := 15) (by norm_num)) hN.j_positive.le
    have h₅ := mul_pos (hN.w_pos 11) hN.j_positive
    linarith
  calc _ ≤ Real.log (q : ℕ) * (m * ((K.lam + 2 * K.scaled_lambda 2) * norm_from_origin T.shift_by_neg_mean +
        (K.Q : ℝ) ^ 23 * K.lam * ε)) :=
        mul_le_mul_of_nonneg_left tot (Real.log_natCast_nonneg _)
    _ ≤ K.L * ((K.lam + 2 * K.scaled_lambda 2) * norm_from_origin T.shift_by_neg_mean + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
        rw [← mul_assoc, mul_comm _ (m : ℝ)]
        exact mul_le_mul_of_nonneg_right convolution_shift_identity_witt_vector_measure (by positivity)
    _ = K.L * (K.lam + 2 * K.scaled_lambda 2) * norm_from_origin T.shift_by_neg_mean + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε := by
        rw [← hN.q_pow_thirteen_times_l_equals_j]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right fst valuation_subring_integral) le_rfl

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.E (twisted_all_steps_in_complement transformed_process)

namespace s_function_inequality

theorem log_linear_bound_by_quadratic {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have nonvanishing_log_representation : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left nonvanishing_log_representation hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

end s_function_inequality

theorem main_result_via_implication_j : implication_j := by
  intro lattice logarithmic_height_inequality_diophantine_approximation_main_5 A n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, -⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.prime_subgroup q).atom_2 (R.scaled_y0 q m) = 0 := ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds _ 0).2.1
  have level_weight := K.S.f_is_additive.twist
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := level_weight.box q (R.scaled_y0 q m) y z K.S.quadratic_fourier_condition hvol K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := s_function_inequality.log_linear_bound_by_quadratic K.S.f_is_additive.nonneg K.S.one_le
    have filter_eval_clear_denominator := hK.entropy_bound_m
    simp only [algebraic_cocycle_data.entropy_bound_m] at filter_eval_clear_denominator
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, h_aeval_eq_5⟩ := hg
    have morphism_evaluation_at_points : transformed_process g (R.Z ∘ Prod.map Sum.inl id) = R.Z ∘ Prod.map Sum.inl id :=
      funext fun x => probabilistic_independence_bounds.Renaming.renaming_fixes_disjoint h_aeval_eq_5 hdisj.symm (R.depends_on_inl x.1 x.2)
    have h_weyl_norm : twisted_all_steps_in_complement (transformed_process g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π := by
      rw [morphism_evaluation_at_points]
      have h0 : twisted_all_steps_in_complement (R.Z ∘ Prod.map Sum.inl id) (R.Z ∘ Prod.map Sum.inl id) 0 := by
        simp [twisted_all_steps_in_complement, probabilistic_independence_bounds.probability_x]
      exact h0.trans hK.normalized_squared_norm.1.le
    have hd := hfix g h_weyl_norm
    have e1 := (level_weight.inv q g (g⁻¹ • R.scaled_y0 q m)).2 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (level_weight.realized_L_lipschitz q (g⁻¹ • R.scaled_y0 q m) (R.scaled_y0 q m) ((A.degree_scalar_mult q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.scaled_y0 q m) (R.scaled_y0 q m) = dist (g • R.scaled_y0 q m) (R.scaled_y0 q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have h_log_inverse_eq : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ norm_from_origin y.shift_by_neg_mean := dist_nonneg
    have positive_definite_lattice_reduction_holds : 0 ≤ K.scaled_lambda 60 := (hK.w_pos 60).le
    have m_ge_three : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
        simpa using hK.hundred_times_pow_Q_le_pow_Q (i := 0) (j := 13) (by norm_num)
      have hL := hK.q_pow_thirteen_times_l_equals_j
      have hLp := hK.L_pos
      have h_three_kl_le : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.root_in_subfield.1]
    have reduce_polynomial_identity_to_S : Real.log ((q : ℕ) : ℝ) * (norm_from_origin y.shift_by_neg_mean * dist (g⁻¹ • R.scaled_y0 q m) (R.scaled_y0 q m)) ≤
        K.scaled_lambda 60 * K.J * norm_from_origin y.shift_by_neg_mean := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (norm_from_origin y.shift_by_neg_mean * dist (g • R.scaled_y0 q m) (R.scaled_y0 q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (norm_from_origin y.shift_by_neg_mean * (m * (3 * K.scaled_lambda 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) h_log_inverse_eq
        _ = K.scaled_lambda 60 * norm_from_origin y.shift_by_neg_mean * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.scaled_lambda 60 * norm_from_origin y.shift_by_neg_mean * K.J := mul_le_mul_of_nonneg_left m_ge_three (mul_nonneg positive_definite_lattice_reduction_holds hn)
        _ = K.scaled_lambda 60 * K.J * norm_from_origin y.shift_by_neg_mean := by ring
    rw [e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y ε hy hε hh
    have hb := logarithmic_height_inequality_diophantine_approximation_main_5 K dep τ hK hS R q m hG y ε hε fun l hl => hh ⟨l, hl⟩
    have hD := A.depth_nonnegative hy.1
    simp only [masking_structure.dual_weighted_def]
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.G (partition_block is_norm_on_R2)

private theorem exists_approximate_solution (hR : decomposition_structure_exists) (hG : decomposition_weight_bounds_exist) (hK' : existence_of_approximation_with_degree_bound) (h_weights_transform : witt_relation_holds_for_all)
    (hB : exponential_pi_parameter_bounds) (hD : approximation_stability_and_error_bounds) {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : main_data_structure_sieve_bilinear_intersection_axioms_3 K dep τ) (hK : K.Std)
    (hS : monomial_kind K dep τ) (s t : partition_block dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.finite_step_range_condition y ∧ K.cubic_dominated y ∧ K.circuit_decomposition_def a.F (K.prodLift_x (is_norm_on_R2 dep)) (G.wt dep s t) y (K.scaled_lambda 60) 100 1 ∧
      A.D y ≤ K.degree_weight_finsupp a.canonical_lift_to_function (G.wt dep s t) + K.scaled_lambda 60 * K.lam * K.J ∧ norm_from_origin y.shift_by_neg_mean ≤ K.Q * K.lam ∧
      A.dual_weighted_def a.q a.Λ y ≤ 2 * K.scaled_lambda 9 * K.lam * K.J := by
  have hN := hK.num
  have hr_applied := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).weight_bound_4 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.Q_pos]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.hundred_times_pow_Q_le_pow_Q (by norm_num)
  obtain ⟨y, y_exists, hrp, weighted_sum_bound⟩ := hK' K hK a.F a.canonical_lift_to_function (G.wt dep s t) a.indexed_family_indep
    (fun α => (a.size α).1) hr_applied.card.2.2 hsum
  have weighted_monomial_function : K.S.good_tuple_structure_truncated_gauge_approximation a.F ((10 : ℕ) * K.π) :=
    ((hB K hN).2 a.F a.canonical_lift_to_function a.indexed_family_indep hr_applied.card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
  have h_red := (hD K hN a.F (K.prodLift_x (is_norm_on_R2 dep)) (G.wt dep s t) (G.wt dep s t) y y (K.scaled_lambda 60) (K.scaled_lambda 60)
    100 100 1 1 weighted_monomial_function hrp hrp (by norm_num) (by norm_num)
    (le_trans (by norm_num) (hN.hundred_times_pow_Q_le_pow_Q_nat (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have h_lie_algebra_data : K.circuit_decomposition_def a.F (K.prodLift_x (is_norm_on_R2 dep)) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.scaled_lambda 50) 10
      (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (h_weights_transform K hN a.F (K.prodLift_x (is_norm_on_R2 dep))).mono _ y _ _ _ _ _ _ hrp (hN.w_antitone (by norm_num))
      (by norm_num) (hN.q_pow_ge_one_nat 10)
  have cl_plus_aj_bound := a.power_param 1 s t y one_pos hst h_lie_algebra_data
  simp only [Nat.cast_one, one_mul] at cl_plus_aj_bound
  have h_div_le_self : K.scaled_lambda 60 ≤ K.lam := (hN.w_antitone (Nat.zero_le 60)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.zero_index_equals_lambda
  have is_homogeneous : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.q_at_least_100, hN.sieve_lambda_positive]
  have h_scaled_lambda_bound : K.scaled_lambda 60 * K.lam * K.J ≤ K.scaled_lambda 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.w_antitone (by norm_num)) hN.sieve_lambda_positive.le) hN.j_positive.le
  refine ⟨y, hrp.1.1, y_exists, hrp, weighted_sum_bound, ?_, ?_⟩
  · have := (abs_le.1 h_red).2
    linarith
  · unfold masking_structure.dual_weighted_def
    linarith

theorem main_result_proposition : prop_hypothesis_chain_5 := by
  intro hR hG hK' h_weights_transform hB hD h_dep_3 hT A n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : partition_block dep → ℝ≥0, ∃ y : A.M.F, A.finite_step_range_condition y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.cubic_dominated y ∧ K.circuit_decomposition_def a.F (K.prodLift_x (is_norm_on_R2 dep)) (G.wt dep s t) y (K.scaled_lambda 60) 100 1 ∧
      A.D y ≤ K.degree_weight_finsupp a.canonical_lift_to_function (G.wt dep s t) + K.scaled_lambda 60 * K.lam * K.J ∧ norm_from_origin y.shift_by_neg_mean ≤ K.Q * K.lam ∧
      A.dual_weighted_def a.q a.Λ y ≤ 2 * K.scaled_lambda 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := exists_approximate_solution hR hG hK' h_weights_transform hB hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (h_dep_3 K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : partition_block dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧
      (l : ℝ) ≤ b * K.sig + 2 * K.scaled_lambda 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.scaled_lambda 4 * K.J) ≤ A.submodule_e a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.w_ge_one_bounded (i := 4) (by norm_num)
      linarith
  choose tag_of h_choose_witness_2 h_tag tag_witness using hl
  exact ⟨⟨x, tag_of, hxf, hxr, fun s t b => ⟨h_choose_witness_2 s t b, h_tag s t b⟩, tag_witness⟩⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
