import Proofs.lattice_approximation_construction_2
import Proofs.lift_evaluation_compat
import Proofs.convolution_shift_compat
import Proofs.modular_pair_constructions

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace sobolev_fourier_coefficient_bounds

theorem log_sobolev_inequality {η η' l ρ μ : ℝ} (hl : 0 ≤ l) (hρ : 1 ≤ ρ) (hη : η = η' + 2 / ρ) (hμ : μ ∈ shift_join η' l) :
    l ≤ ρ * (teichmuller_product η l μ : ℝ) := by
  obtain ⟨h₁, h₂⟩ := hμ
  have ρ₀ : 0 < ρ := by linarith
  have key : l / ρ ≤ min (hi_embedding η l - μ) (2 * μ - 2 * lo η l) := by
    simp only [lo, hi_embedding] at h₁ h₂ ⊢
    subst hη
    have e₁ : l * (1 + (η' + 2 / ρ) / 2) = l * (1 + η' / 2) + l / ρ := by ring
    have e₂ : l * (1 - (η' + 2 / ρ) / 4) = l * (1 - η' / 4) - l / ρ / 2 := by ring
    rw [e₁, e₂]
    exact le_min (by linarith) (by linarith)
  rw [teichmuller_product, Real.coe_toNNReal _ ((div_nonneg hl ρ₀.le).trans key)]
  calc l = ρ * (l / ρ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key ρ₀.le

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

theorem bounded_z_le_R {m n : ℕ} {x : reduction_structure_residue_map_module_structure W m} (hx : eqv_and_measurable_structure x) (hle : Le x (kernel_quotient_path_construction W)) {E : product_finite_type → ZMod (p ^ m)} (hE : uniform_random_variable E)
    (hm : m ≤ n) {t : ℝ} (ht : 0 ≤ t) (hn : n * Real.log p ≤ t ^ 2) : norm_from_origin (x E) ≤ t := by
  refine (equiv_map_norm_bound hx hle hE).trans ?_
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)
  have : (m : ℝ) * Real.log p ≤ t ^ 2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) lp).trans hn
  exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq ht)

end sobolev_fourier_coefficient_bounds
open sobolev_fourier_coefficient_bounds

theorem dense_step_approximation_lattice_approximation_construction_2 : sobolev_fourier_coefficient_bounds := by
  intro p _ _ W _ n j l ρ t J η η' D L hN hη eta_bound hρ he hj
  have hp := hN.valuation_bound_abs_norm_power
  obtain ⟨O, hG', -, -⟩ := L.step j
  have hG := L.good j
  have hx₀ : O.Lift (l : ℝ).toNNReal ((shift_join η' l).indicator fun _ => (l : ℝ).toNNReal)
      fun E => (l : ℝ).toNNReal • L.G (j + 1) E := by
    have := hG'.smul eta_bound hG (l : ℝ).toNNReal
    convert this using 1
    · simp
    · funext μ
      by_cases hμ : μ ∈ shift_join η' l <;> simp [interval_indicator_probabilistic_independence_bounds_2, hμ]
  obtain ⟨q, hq, h_k_g_snd⟩ := lift_compatibility_with_evaluation (S := shift_join η' l) O eta_bound hG hη (by exact measurableSet_Ioo) hx₀
  have hx : O.Lift l ((shift_join η' l).indicator fun _ => l) fun E => l • L.G (j + 1) E := by
    simpa only [Real.toNNReal_coe] using hx₀
  simp only [Real.toNNReal_coe] at h_k_g_snd
  have h_one_le_rho : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : 0 ≤ t := by linarith [hN.entropy_entropy_decomposition_determinant.2.1]
  have mono : Le (fun E => l • L.G (j + 1) E) fun E => ρ • q E := by
    refine hx.mono eta_bound hG (hq.smul eta_bound hG ρ) ?_ fun μ _ => ?_
    · have e0 := hη.eta_pos
      have hi₀ : 0 ≤ hi_embedding η l := by rw [hi_embedding]; nlinarith [l.2]
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, residue_field_of_W, Real.coe_toNNReal _ hi₀]
      have a : (l : ℝ) ≤ hi_embedding η l := by rw [hi_embedding]; nlinarith [l.2]
      nlinarith
    · by_cases hμ : μ ∈ shift_join η' l
      · simp only [Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul]
        rw [← NNReal.coe_le_coe, NNReal.coe_mul]
        exact log_sobolev_inequality l.2 h_one_le_rho he hμ
      · simp [Set.indicator_of_notMem hμ]
  have up := hG.G_up_n_properties eta_bound j.le_succ
  have hl := O.lift_at_zero eta_bound hG l
  have hy := O.lift_at_zero eta_bound hG (epsilon_bound_v2 η l)
  refine ⟨q, ⟨⟨hG'.Z_equiv, hG.Z_equiv, hq.Z_equiv⟩, ⟨by simpa using hG'.le, hG.G_le_W eta_bound, hq.le⟩, ?_⟩, mono⟩
  intro Δ A₁ A₂ Z c hA hi hc
  obtain ⟨-, h_indep_bound, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hA
  have shift : approximation_data_height_comparison_framework.convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hx.shift eta_bound hG le_rfl hL
  have convolution_shift_compat : approximation_data_height_comparison_framework.convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds q (fun E => epsilon_bound_v2 η l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hq.shift eta_bound hG le_rfl hL
  have label : ∀ v, approximation_step_frobenius_approximation_convergence (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) A₁ A₂
      (approximation_data_height_comparison_framework.pair_index_to_nat p (degree_triple v)) = l • L.G (j + 1) (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ l • (L.G j).up (j + 1) A₂ :=
    fun v => shift.eval_add_shift_formula hA _
  have base_case_implies_step : approximation_data_height_comparison_framework.pair_index_to_nat p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [approximation_data_height_comparison_framework.pair_index_to_nat]
  have hu := approximation_data_height_comparison_framework.sum_eval_eq_integral_eval label 6
  have ext := (approximation_data_height_comparison_framework.pair_index_injective (approximation_data_height_comparison_framework.injective_nat_to_zmod_p hp)).extend_apply c fun _ => 0
  have add : morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ))
      (fun v => (l • L.G (j + 1) (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ⊞₂ c v) 6 =
      morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) (fun v => l • L.G (j + 1) (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6 ⊞₂
        morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) c 6 := by
    rw [approximation_data_height_comparison_framework.sum_eval_eq_integral_eval (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label v) (ext v), approximation_data_height_comparison_framework.sum_eval_eq_integral_eval ext]
    refine (hx.lift_additivity_over_finset eta_bound hG hA _ hi _ (fun v fatou_component => ?_) _).trans (congrArg (· ⊞₂ _) hu.symm)
    obtain ⟨i, rfl⟩ : ∃ i, approximation_data_height_comparison_framework.pair_index_to_nat p (degree_triple i) = v := by simpa [approximation_data_height_comparison_framework.sl3_generators] using fatou_component
    exact (ext i).symm ▸ hc i
  set U := morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ))
    (fun v => l • L.G (j + 1) (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6
  have h_step_indicator_eq : step_indicator_diff_orthogonal_pair_lattice_steps W (epsilon_bound_probabilistic_independence_bounds η l) U = q (span_scaled_element A₁ A₂ 6) ⊞₂ epsilon_bound_v2 η l • (L.G j).up (j + 1) A₂ := by
    have reduction_coordinate_height_dichotomy : step_indicator_diff_orthogonal_pair_lattice_steps W (epsilon_bound_probabilistic_independence_bounds η l) (map_fiber_function p (small_primes_finset p) (approximation_step_frobenius_approximation_convergence (fun E => l • L.G (j + 1) E)
        (fun E => l • (L.G j).up (j + 1) E) A₁ A₂) ((6 : ZMod p) : OnePoint (ZMod p))) =
        approximation_step_frobenius_approximation_convergence q (fun E => epsilon_bound_v2 η l • (L.G j).up (j + 1) E) A₁ A₂ ((6 : ZMod p) : OnePoint (ZMod p)) := h_k_g_snd A₁ A₂ hA
    rw [← base_case_implies_step, ← approximation_data_height_comparison_framework.image_finset_eq_univ, ← hu, convolution_shift_compat.eval_add_shift_formula hA] at reduction_coordinate_height_dichotomy
    exact reduction_coordinate_height_dichotomy
  obtain ⟨h_basis_ext_3, -, iL⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hA 6)
  have evaluation_norm_bound : is_nonpositive_on_special_set (step_indicator_diff_orthogonal_pair_lattice_steps W (epsilon_bound_probabilistic_independence_bounds η l) U) := h_step_indicator_eq ▸
    (norm_and_null_independent_shift iL (hq.Z_equiv.phi_satisfies_property _ h_basis_ext_3) (hq.Z_equiv.eqv.holds_operator_norm_indicator_properties h_basis_ext_3) (hy.Z_equiv.eqv.holds_operator_norm_indicator_properties h_indep_bound)).2 (hy.Z_equiv.phi_satisfies_property _ h_indep_bound)
  have base_u_squared : is_nonpositive_on_special_set U := by
    have := (hx.lift_card_bound_and_extension eta_bound hG hA (small_primes_finset p) (modular_pair_constructions.p_card_eq_three eta_bound).ge (modular_pair_constructions.six_not_in_special_set_modular_pair_constructions_2 eta_bound)).2 0
    rw [hu, approximation_data_height_comparison_framework.image_finset_eq_univ, base_case_implies_step]
    simpa using this
  have var_in_poly_filtration : ∀ v : Fin 3, stabilizer_of_fixed_point (shifted_pair A₁ A₂) (l • L.G (j + 1) (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ l • (L.G j).up (j + 1) A₂) :=
    fun v => cond_set_closed_add ((hx.Z_equiv.eqv.holds_operator_norm_indicator_properties (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hA _)).1).mono
      (shift_preserves_condition_weighted_triple_approximation (sieve_projection_bounds.relation_left_projection _ _) (sieve_projection_bounds.relation_right_projection _ _) _))
      ((hl.Z_equiv.eqv.holds_operator_norm_indicator_properties h_indep_bound).mono (sieve_projection_bounds.relation_right_projection _ _))
  have box := flow_shift_bound_independent_case hA hi (eval_preserves_valuation_condition (nat_injective_into_algebraic_closure hp) var_in_poly_filtration 6) (eval_preserves_valuation_condition (nat_injective_into_algebraic_closure hp) hc 6) (epsilon_bound_probabilistic_independence_bounds η l) base_u_squared evaluation_norm_bound
  dsimp only [weighted_triple_map_definition]
  rw [add, ← h_step_indicator_eq]
  refine box.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg_normed_cone_structure_2 _))
  have lt : ∀ v : Fin 3, norm_from_origin (l • L.G (j + 1) (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ≤ 2 * l * t := by
    intro v
    have a := bounded_z_le_R hG'.Z_equiv (by simpa using hG'.le) (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hA (degree_triple v))).1 hj ht hN.entropy_entropy_decomposition_determinant.1
    have b := bounded_z_le_R up.1 up.2.2.1 h_indep_bound hj ht hN.entropy_entropy_decomposition_determinant.1
    refine (norm_subadditive_sieve_projection_bounds _ _).trans ?_
    rw [gauss_valuation_smul, gauss_valuation_smul]
    nlinarith [l.2]
  have h_n_le_u : norm_from_origin U ≤ 6 * l * t := by
    refine (eval_weight_bound_by_sum p (nat_injective_into_algebraic_closure hp) _ 6).trans ?_
    refine (Finset.sum_le_sum fun v _ => lt v).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)
  have hH : √(H (shifted_pair A₁ A₂)) ≤ 3 / 2 * t := by
    rw [hA.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hj' : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    have : ((j + 1 : ℕ) : ℝ) * Real.log p ≤ t ^ 2 := (mul_le_mul_of_nonneg_right hj' lp).trans hN.entropy_entropy_decomposition_determinant.1
    refine (Real.sqrt_le_sqrt (by nlinarith : _ ≤ (3 / 2 * t) ^ 2)).trans_eq (Real.sqrt_sq (by positivity))
  have hθ : (epsilon_bound_probabilistic_independence_bounds η l : ℝ) ≤ 2 * l := by exact_mod_cast hN.le.1
  have h_mul_le_mul_10 := mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  nlinarith
