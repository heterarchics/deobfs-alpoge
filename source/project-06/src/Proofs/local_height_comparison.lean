import Proofs.atlas_covering_extension
import Proofs.logarithmic_height_bound
import Proofs.ideal_norm_log_sum
import Proofs.product_formula_instance
import Proofs.valuation_norm_bound
import Proofs.germ_function_field
import Proofs.regular_valuation_quotient
import Proofs.parametric_height_bound

noncomputable section
namespace bounded_height_framework.transcendence_height_bound_framework
open NumberField Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.distance_completeness

def local_height_comparison {k : Type} [Field k] [NumberField k] {V : smooth_proper_scheme_over_field k} {q s : ℕ} (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (D : V.divisor_data)
    (f : Fin (q + 1) → V.K) (l : V.real_valued_invariant) (M N : ℕ+) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : theory_with_continuous_lub F) (i : Fin (q + 1)),
    P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.singular_locus → (∀ j, w.norm (P.extend_eval_to_K (𝒜.t i j)) ≤ w.bound M) →
      |l F P w + Real.log (w.norm (P.extend_eval_to_K (f i)))| ≤ Real.log (w.bound N)

def elliptic_curve_height_bound_valuation_height_bounds_5_4 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (q s : ℕ) (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (D : V.divisor_data)
    (f : Fin (q + 1) → V.K) (l : V.real_valued_invariant) (M : ℕ+), D.bounded_height_function l → (∀ i, D.ratio_regular_on_affine (𝒜.U i) (f i)) →
      ∃ N, ∀ N', local_height_comparison 𝒜 D f l M (N * N')

def main_inequality_statement_transcendence_height_bound_framework (G : ℕ → ℕ) (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (q s : ℕ) (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (K D A : V.divisor_data)
    (φ : V.K) (κ h a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.size_bound_class g →
    K.good_kahler_form (φ • smooth_proper_scheme_over_field.max_minors_matrix 𝒜.τ) → bounded_dependence_with_constant g 𝒜.τ φ → (∀ i, 𝒜.divisor_condition_divisor_valuation_covering_data g K i (κ i)) →
    D.stalk_condition_at_closed_points → (∀ i, 𝒜.divisor_condition_divisor_valuation_covering_data g D i (h i)) →
    A.auxiliary_sequence_condition m σ → m ≤ g → (∀ l, bounded_dependence_with_constant g 𝒜.τ (σ l)) → (∀ i, 𝒜.divisor_condition_divisor_valuation_covering_data g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    P.pt ∉ K.singular_locus → P.pt ∉ D.singular_locus → P.pt ∉ A.singular_locus →
    has_small_degree_annihilator (G g) (P.extend_eval_to_K ∘ 𝒜.τ) ∨ has_small_degree_annihilator (e g j (finrank ℚ F)) (P.extend_eval_to_K ∘ 𝒜.τ) ∨
    ∀ (def_index_map discr_log_bound_height_bound_monomial_system lambda_slope : V.real_valued_invariant) (S : Finset (theory_with_continuous_lub k)) (N R : ℕ+), local_height_comparison 𝒜 K κ def_index_map (factorial_as_positive_nat_valuation_wronskian_derivation_main (G g)) N →
      local_height_comparison 𝒜 D h discr_log_bound_height_bound_monomial_system (factorial_as_positive_nat_valuation_wronskian_derivation_main (G g)) N → local_height_comparison 𝒜 A a lambda_slope (factorial_as_positive_nat_valuation_wronskian_derivation_main (G g)) N →
      (∀ v ∈ S, v.norm ((R : ℕ) : k) ≠ 1) →
      def_index_map.conductor_sum P + discr_log_bound_height_bound_monomial_system.conductor_sum P ≤ discr_log_bound_height_bound_monomial_system.normalized_height_sum P S + 1 / (j + 1) * lambda_slope.conductor_sum P +
        err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F +
          finrank ℚ k * (8 * Real.log (N : ℕ) + 2 * Real.log (R : ℕ))

theorem holds_transcendence_height_bound_framework_3 : elliptic_curve_height_bound_valuation_height_bounds_5_4 := fun k _ _ V q s 𝒜 D f l M hl hf => by
  obtain ⟨N, hN⟩ := height_norm_convergence_estimate.uniform_log_bound_for_sheaf_data product_formula_axioms_instance_valuation_wronskian_derivation_main (ideal_sheaf_data_main_result product_formula_axioms_instance_valuation_wronskian_derivation_main
    (implication_single_a_valuation_wronskian_derivation_main_3 product_formula_axioms_instance_valuation_wronskian_derivation_main) affine_open_covering_property_instance) 𝒜 D l f hl hf M
  refine ⟨N, fun N' F _ _ _ P w i hU hD hb => (hN F P w i hU hD hb).trans ?_⟩
  have B := (product_formula_axioms_instance_valuation_wronskian_derivation_main F).2.1 w
  have pos : 0 < w.bound N := one_pos.trans_le (B N N').1
  refine Real.log_le_log pos ?_
  rw [(B N N').2.1]
  exact le_mul_of_one_le_right pos.le (B N' N).1

theorem counting_estimate_main {α : Type} {b n exponential_growth_bound_height_bound_thue_siegel weighted_derivative_combination spec_inclusion_localization def_index_map discr_log_bound_height_bound_monomial_system lambda_slope : α → ℝ} {B C E ε : ℝ} (q : α → Prop)
    (of_target : ∀ l f : α → ℝ, f.support.Finite → (∀ w, |l w - f w| ≤ b w) → |∑ᶠ w, l w - ∑ᶠ w, f w| ≤ B)
    (hn : ∀ w, 0 ≤ n w) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (exp_pi_r_log2_over_g : ∀ T : Finset α, (∀ w ∈ T, ¬ q w) → ∑ w ∈ T, n w ≤ C)
    (hK : exponential_growth_bound_height_bound_thue_siegel.support.Finite ∧ ∀ w, |def_index_map w - exponential_growth_bound_height_bound_thue_siegel w| ≤ b w) (hD : weighted_derivative_combination.support.Finite ∧ ∀ w, |discr_log_bound_height_bound_monomial_system w - weighted_derivative_combination w| ≤ b w)
    (hA : spec_inclusion_localization.support.Finite ∧ ∀ w, |lambda_slope w - spec_inclusion_localization w| ≤ b w)
    (H : ∀ T : Finset α, ∑ᶠ w, exponential_growth_bound_height_bound_thue_siegel w + ∑ᶠ w, weighted_derivative_combination w ≤
      (∑ᶠ (w : α) (_ : w ∉ T), min (weighted_derivative_combination w) (n w)) + ∑ w ∈ T, n w + ε * ∑ᶠ w, spec_inclusion_localization w + E) :
    ∑ᶠ w, def_index_map w + ∑ᶠ w, discr_log_bound_height_bound_monomial_system w ≤ (∑ᶠ (w : α) (_ : q w), min (discr_log_bound_height_bound_monomial_system w) (n w)) + ε * ∑ᶠ w, lambda_slope w + E + (4 * B + C) := by
  classical
  have main := H (hD.1.toFinset.filter fun w => ¬ q w)
  have T_r_determine_point : (∑ᶠ (w : α) (_ : w ∉ hD.1.toFinset.filter fun w => ¬ q w), min (weighted_derivative_combination w) (n w)) =
      ∑ᶠ (w : α) (_ : q w), min (weighted_derivative_combination w) (n w) := finsum_congr fun w => by
    by_cases zero : weighted_derivative_combination w = 0
    · simp [zero, min_eq_left (hn w)]
    · simp [zero]
  have count := of_target (fun w => ∑ᶠ _ : q w, min (discr_log_bound_height_bound_monomial_system w) (n w)) (fun w => ∑ᶠ _ : q w, min (weighted_derivative_combination w) (n w))
    (hD.1.subset fun w hw zero => hw (by simp [zero, min_eq_left (hn w)])) fun w => by
      by_cases hq : q w
      · simp only [hq, finsum_true]
        exact (abs_min_sub_min_le_max _ _ _ _).trans (by simpa using hD.2 w)
      · simpa [hq] using (abs_nonneg _).trans (hD.2 w)
  have K := abs_le.1 (of_target _ _ hK.1 hK.2)
  have D := abs_le.1 (of_target _ _ hD.1 hD.2)
  have A := abs_le.1 (of_target _ _ hA.1 hA.2)
  have T := exp_pi_r_log2_over_g (hD.1.toFinset.filter fun w => ¬ q w) fun w hw => (Finset.mem_filter.1 hw).2
  have A' : ε * (∑ᶠ w, spec_inclusion_localization w - ∑ᶠ w, lambda_slope w) ≤ B :=
    (mul_le_mul_of_nonneg_left (by linarith [A.1]) h₀).trans (mul_le_of_le_one_left (by linarith [A.1, A.2]) h₁)
  rw [T_r_determine_point] at main
  linarith [K.2, D.2, (abs_le.1 count).1]

theorem log_norm_support_finite_height_norm_convergence_estimate {F ι : Type} [Field F] [NumberField F] [Finite ι] (x : ι → F) (c : theory_with_continuous_lub F → ι) :
    (fun w : theory_with_continuous_lub F => -Real.log (w.norm (x (c w)))).support.Finite := by
  have one (y : F) : {w : theory_with_continuous_lub F | Real.log (w.norm y) ≠ 0}.Finite := by
    by_cases zero : y = 0
    · refine Set.finite_empty.subset fun w hw => hw ?_
      rw [((product_formula_axioms_instance_valuation_wronskian_derivation_main F).1 w y y).2.2.2.1.2 zero, Real.log_zero]
    · exact ((product_formula_axioms_instance_valuation_wronskian_derivation_main F).2.2.1 y zero).1.subset fun w hw e => hw (by rw [e, Real.log_one])
  exact (Set.finite_iUnion fun i => one (x i)).subset fun w hw => Set.mem_iUnion.2 ⟨c w, neg_ne_zero.1 hw⟩

theorem max_x_inv_ne_one {x : ℝ} (pos : 0 < x) (h : x < 1 ∨ x⁻¹ < 1) : max x x⁻¹ ≠ 1 := by
  rcases h with h | h
  · exact (lt_max_of_lt_right ((one_lt_inv₀ pos).2 h)).ne'
  · exact (lt_max_of_lt_left ((inv_lt_one₀ pos).1 h)).ne'

theorem bound_ne_one_of_norm_ne_one {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] {w : theory_with_continuous_lub F}
    {v : theory_with_continuous_lub k} (above : w.place_compatible v) {R : ℕ+} (h : v.norm ((R : ℕ) : k) ≠ 1) : w.bound R ≠ 1 := by
  obtain ⟨-, inv, nonneg, zero, -⟩ := (product_formula_axioms_instance_valuation_wronskian_derivation_main F).1 w ((R : ℕ) : F) 0
  refine max_x_inv_ne_one (nonneg.lt_of_ne' fun e => Nat.cast_ne_zero.2 R.ne_zero (zero.1 e)) ?_
  refine (lt_or_gt_of_ne h).imp (fun lt => ?_) fun lt => ?_
  · simpa only [map_natCast] using (above _).2 lt
  · have small : v.norm ((R : ℕ) : k)⁻¹ < 1 := by
      rw [((product_formula_axioms_instance_valuation_wronskian_derivation_main k).1 v _ 0).2.1]
      exact inv_lt_one_of_one_lt₀ lt
    simpa only [map_inv₀, map_natCast, inv] using (above _).2 small

theorem growth_bound_implies_main_transcendence_height_bound_framework {G : ℕ → ℕ} {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (uniform_valuation_bound_valuation_bound_construction : simplified_dichotomy G)
    (bound : parametric_height_bound_multivariable e err) : main_inequality_statement_transcendence_height_bound_framework G e err := by
  intro g j k _ _ V q s 𝒜 K D A φ κ h a m σ size h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ F _ _ _ P all h_bad_ring_empty valuation_eq_one_exists a_vanishes_outside
  refine (uniform_valuation_bound_valuation_bound_construction g k V q s 𝒜 size F P all).imp_right fun small => ?_
  refine (bound g j k V q s 𝒜 K D A φ κ h a m σ size h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ F P all).imp_right ?_
  intro H def_index_map discr_log_bound_height_bound_monomial_system lambda_slope S N R lift_affine_point squared_base_times_linear_param A_j_le_F unit
  choose c hc using height_norm_convergence_estimate.atlas_covering_extension 𝒜 P ⟨0, all 0⟩
  have close {E : V.divisor_data} {f : Fin (q + 1) → V.K} {l : V.real_valued_invariant} (hl : local_height_comparison 𝒜 E f l (factorial_as_positive_nat_valuation_wronskian_derivation_main (G g)) N)
      (off : P.pt ∉ E.singular_locus) : (fun w : theory_with_continuous_lub F => -Real.log (w.norm (P.extend_eval_to_K (f (c w))))).support.Finite ∧
        ∀ w, |l F P w - -Real.log (w.norm (P.extend_eval_to_K (f (c w))))| ≤ Real.log (w.bound N) :=
    ⟨log_norm_support_finite_height_norm_convergence_estimate (fun i => P.extend_eval_to_K (f i)) c, fun w => by
      rw [sub_neg_eq_add]
      exact hl F P w (c w) (all _) off (small w _ (hc w))⟩
  have main := counting_estimate_main (b := fun w : theory_with_continuous_lub F => Real.log (w.bound N)) (n := fun w => w.local_height_weight)
    (C := 2 * finrank ℚ F * Real.log (R : ℕ)) (ε := 1 / (j + 1)) (fun w => ∀ v ∈ S, ¬ w.place_compatible v)
    (fun l f hf hl => (height_norm_convergence_estimate.approximate_sum_error_bound product_formula_axioms_instance_valuation_wronskian_derivation_main N l f hf hl).2)
    (fun w => ((product_formula_axioms_instance_valuation_wronskian_derivation_main F).2.1 w N N).2.2.1) (by positivity)
    (div_le_one_of_le₀ (by simp) (by positivity))
    (fun T hT => (Finset.sum_le_sum fun w hw => by
      obtain ⟨v, boolean_component_weight, above⟩ : ∃ v ∈ S, w.place_compatible v :=
        by_contra fun no => hT w hw fun v boolean_component_weight above => no ⟨v, boolean_component_weight, above⟩
      exact ((product_formula_axioms_instance_valuation_wronskian_derivation_main F).2.1 w R R).2.2.2 (bound_ne_one_of_norm_ne_one above (unit v boolean_component_weight))).trans
        (height_norm_convergence_estimate.partial_ideal_norm_log_bound product_formula_axioms_instance_valuation_wronskian_derivation_main R T))
    (close lift_affine_point h_bad_ring_empty) (close squared_base_times_linear_param valuation_eq_one_exists) (close A_j_le_F a_vanishes_outside) fun T => H c T hc
  have pos : (0 : ℝ) < finrank k F := Nat.cast_pos.2 finrank_pos
  have sub_fin_succ : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    rw [← Nat.cast_mul, finrank_mul_finrank]
  unfold smooth_proper_scheme_over_field.real_valued_invariant.conductor_sum smooth_proper_scheme_over_field.real_valued_invariant.normalized_height_sum
  rw [← add_div, div_le_iff₀ pos]
  refine main.trans_eq ?_
  generalize err g j (finrank ℚ F) _ = E
  rw [sub_fin_succ]
  field_simp
  ring

end bounded_height_framework.transcendence_height_bound_framework
