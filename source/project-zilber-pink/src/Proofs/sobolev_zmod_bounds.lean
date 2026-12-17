import Proofs.lattice_approximation_construction_2
import Proofs.lift_evaluation_compat
import Proofs.convolution_shift_compat
import Proofs.modular_pair_constructions

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace sobolev_fourier_coefficient_bounds

theorem log_sobolev_inequality {η η' l ρ μ : ℝ} (hl : 0 ≤ l) (hρ : 1 ≤ ρ) (hη : η = η' + 2 / ρ) (hμ : μ ∈ holds_for_small_eta η' l) :
    l ≤ ρ * (min_gap_nnreal η l μ : ℝ) := by
  obtain ⟨h₁, h₂⟩ := hμ
  have ρ₀ : 0 < ρ := by linarith
  have key : l / ρ ≤ min (hi_expand η l - μ) (2 * μ - 2 * lo η l) := by
    simp only [lo, hi_expand] at h₁ h₂ ⊢
    subst hη
    have e₁ : l * (1 + (η' + 2 / ρ) / 2) = l * (1 + η' / 2) + l / ρ := by ring
    have e₂ : l * (1 - (η' + 2 / ρ) / 4) = l * (1 - η' / 4) - l / ρ / 2 := by ring
    rw [e₁, e₂]
    exact le_min (by linarith) (by linarith)
  rw [min_gap_nnreal, Real.coe_toNNReal _ ((div_nonneg hl ρ₀.le).trans key)]
  calc l = ρ * (l / ρ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key ρ₀.le

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

theorem ball_bounds {m n : ℕ} {x : divisibility_structure W m} (hx : eqv_and_measurable_structure x) (hle : Le x (gamma_condition W)) {E : saturation_set → ZMod (p ^ m)} (hE : proper_analytic_action_data E)
    (hm : m ≤ n) {t : ℝ} (ht : 0 ≤ t) (hn : n * Real.log p ≤ t ^ 2) : p_adic_norm_formula (x E) ≤ t := by
  refine (le_variance_entropy_bound hx hle hE).trans ?_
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
  have hx₀ : O.Lift (l : ℝ).toNNReal ((holds_for_small_eta η' l).indicator fun _ => (l : ℝ).toNNReal)
      fun E => (l : ℝ).toNNReal • L.G (j + 1) E := by
    have := hG'.smul eta_bound hG (l : ℝ).toNNReal
    convert this using 1
    · simp
    · funext μ
      by_cases hμ : μ ∈ holds_for_small_eta η' l <;> simp [interval_indicator_probabilistic_independence_bounds_3, hμ]
  obtain ⟨q, hq, h_k_g_snd⟩ := lift_compatibility_with_evaluation (S := holds_for_small_eta η' l) O eta_bound hG hη (by exact measurableSet_Ioo) hx₀
  have hx : O.Lift l ((holds_for_small_eta η' l).indicator fun _ => l) fun E => l • L.G (j + 1) E := by
    simpa only [Real.toNNReal_coe] using hx₀
  simp only [Real.toNNReal_coe] at h_k_g_snd
  have h_one_le_rho_2 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : 0 ≤ t := by linarith [hN.matrix_eq_entrywise.2.1]
  have mono : Le (fun E => l • L.G (j + 1) E) fun E => ρ • q E := by
    refine hx.mono eta_bound hG (hq.smul eta_bound hG ρ) ?_ fun μ _ => ?_
    · have e0 := hη.eta_pos
      have hi₀ : 0 ≤ hi_expand η l := by rw [hi_expand]; nlinarith [l.2]
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, eigendecomposition_data, Real.coe_toNNReal _ hi₀]
      have a : (l : ℝ) ≤ hi_expand η l := by rw [hi_expand]; nlinarith [l.2]
      nlinarith
    · by_cases hμ : μ ∈ holds_for_small_eta η' l
      · simp only [Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul]
        rw [← NNReal.coe_le_coe, NNReal.coe_mul]
        exact log_sobolev_inequality l.2 h_one_le_rho_2 he hμ
      · simp [Set.indicator_of_notMem hμ]
  have up := hG.G_up_properties eta_bound j.le_succ
  have hl := O.lift_zero_scalar eta_bound hG l
  have hy := O.lift_zero_scalar eta_bound hG (epsilon_bound_v2 η l)
  refine ⟨q, ⟨⟨hG'.Z_is_equivalence, hG.Z_is_equivalence, hq.Z_is_equivalence⟩, ⟨by simpa using hG'.le, hG.eval_le_constant_bound eta_bound, hq.le⟩, ?_⟩, mono⟩
  intro Δ A₁ A₂ Z c hA hi hc
  obtain ⟨-, h_indep_bound_6, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hA
  have shift : canonical_submodule_pair.convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hx.shift eta_bound hG le_rfl hL
  have convolution_shift_compat : canonical_submodule_pair.convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds q (fun E => epsilon_bound_v2 η l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hq.shift eta_bound hG le_rfl hL
  have label : ∀ v, scaled_ker_projection (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) A₁ A₂
      (canonical_submodule_pair.negated_fin_embedding p (degree_triple v)) = l • L.G (j + 1) (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ l • (L.G j).up (j + 1) A₂ :=
    fun v => shift.filtration_step_shift_convolution_identity hA _
  have scaled_matrix_entry_expansion : canonical_submodule_pair.negated_fin_embedding p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [canonical_submodule_pair.negated_fin_embedding]
  have hu := canonical_submodule_pair.one_point_weighted_sum_evaluation_identity label 6
  have ext := (canonical_submodule_pair.onepoint_image_injective (canonical_submodule_pair.nat_to_zmod_injective_p_ge_7 hp)).extend_apply c fun _ => 0
  have add : one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ))
      (fun v => (l • L.G (j + 1) (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ⊞₂ c v) 6 =
      one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) (fun v => l • L.G (j + 1) (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6 ⊞₂
        one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) c 6 := by
    rw [canonical_submodule_pair.one_point_weighted_sum_evaluation_identity (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label v) (ext v), canonical_submodule_pair.one_point_weighted_sum_evaluation_identity ext]
    refine (hx.lift_independent_sum_split eta_bound hG hA _ hi _ (fun v boolean_component_weight => ?_) _).trans (congrArg (· ⊞₂ _) hu.symm)
    obtain ⟨i, rfl⟩ : ∃ i, canonical_submodule_pair.negated_fin_embedding p (degree_triple i) = v := by simpa [canonical_submodule_pair.onepoint_image_finset_probabilistic_independence_bounds] using boolean_component_weight
    exact (ext i).symm ▸ hc i
  set U := one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ))
    (fun v => l • L.G (j + 1) (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6
  have h_step_indicator_eq : predicate_monotone_in_radius_v2 W (epsilon_bound_probabilistic_independence_bounds η l) U = q (height_inv_real_le_two A₁ A₂ 6) ⊞₂ epsilon_bound_v2 η l • (L.G j).up (j + 1) A₂ := by
    have reduction_coordinate_height_dichotomy : predicate_monotone_in_radius_v2 W (epsilon_bound_probabilistic_independence_bounds η l) (fibonacci_map_zmod_p p (small_primes_finset p) (scaled_ker_projection (fun E => l • L.G (j + 1) E)
        (fun E => l • (L.G j).up (j + 1) E) A₁ A₂) ((6 : ZMod p) : OnePoint (ZMod p))) =
        scaled_ker_projection q (fun E => epsilon_bound_v2 η l • (L.G j).up (j + 1) E) A₁ A₂ ((6 : ZMod p) : OnePoint (ZMod p)) := h_k_g_snd A₁ A₂ hA
    rw [← scaled_matrix_entry_expansion, ← canonical_submodule_pair.coefficient_map_equals_small_primes_finset, ← hu, convolution_shift_compat.filtration_step_shift_convolution_identity hA] at reduction_coordinate_height_dichotomy
    exact reduction_coordinate_height_dichotomy
  obtain ⟨h_basis_ext_2, -, iL⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hA 6)
  have evaluation_norm_bound : is_nonpositive_on_special_set (predicate_monotone_in_radius_v2 W (epsilon_bound_probabilistic_independence_bounds η l) U) := h_step_indicator_eq ▸
    (indep_box_projection_eq iL (hq.Z_is_equivalence.valid_implies_well_formed _ h_basis_ext_2) (hq.Z_is_equivalence.eqv.span_implies h_basis_ext_2) (hy.Z_is_equivalence.eqv.span_implies h_indep_bound_6)).2 (hy.Z_is_equivalence.valid_implies_well_formed _ h_indep_bound_6)
  have base_u_squared : is_nonpositive_on_special_set U := by
    have := (hx.lift_cardinality_bound eta_bound hG hA (small_primes_finset p) (modular_pair_constructions.special_set_card_three_modular_pair_constructions_3 eta_bound).ge (modular_pair_constructions.six_not_in_special_set_modular_pair_constructions_3 eta_bound)).2 0
    rw [hu, canonical_submodule_pair.coefficient_map_equals_small_primes_finset, scaled_matrix_entry_expansion]
    simpa using this
  have var_in_poly_filtration : ∀ v : Fin 3, stabilizer_of_coloring (pair_height_add A₁ A₂) (l • L.G (j + 1) (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ l • (L.G j).up (j + 1) A₂) :=
    fun v => predicate_closed_under_addition_sieve_projection_bounds ((hx.Z_is_equivalence.eqv.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hA _)).1).mono
      (scaled_difference_preserves_property (sieve_projection_bounds.array_satisfies_property_with_shift _ _) (sieve_projection_bounds.Z_satisfies_property_with_shift _ _) _))
      ((hl.Z_is_equivalence.eqv.span_implies h_indep_bound_6).mono (sieve_projection_bounds.Z_satisfies_property_with_shift _ _))
  have box := flow_near_additivity_bound hA hi (weighted_sum_preserves_independence (coefficients_injective_mod_p hp) var_in_poly_filtration 6) (weighted_sum_preserves_independence (coefficients_injective_mod_p hp) hc 6) (epsilon_bound_probabilistic_independence_bounds η l) base_u_squared evaluation_norm_bound
  dsimp only [weighted_triple_map_definition]
  rw [add, ← h_step_indicator_eq]
  refine box.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg_normed_cone_structure_3 _))
  have lt : ∀ v : Fin 3, p_adic_norm_formula (l • L.G (j + 1) (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ≤ 2 * l * t := by
    intro v
    have a := ball_bounds hG'.Z_is_equivalence (by simpa using hG'.le) (indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hA (degree_triple v))).1 hj ht hN.matrix_eq_entrywise.1
    have b := ball_bounds up.1 up.2.2.1 h_indep_bound_6 hj ht hN.matrix_eq_entrywise.1
    refine (add_subadditive_norm _ _).trans ?_
    rw [norm_smul_nnreal, norm_smul_nnreal]
    nlinarith [l.2]
  have h_n_le_u : p_adic_norm_formula U ≤ 6 * l * t := by
    refine (bound_probabilistic_independence_bounds p (coefficients_injective_mod_p hp) _ 6).trans ?_
    refine (Finset.sum_le_sum fun v _ => lt v).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)
  have hH : √(H (pair_height_add A₁ A₂)) ≤ 3 / 2 * t := by
    rw [hA.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hj' : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    have : ((j + 1 : ℕ) : ℝ) * Real.log p ≤ t ^ 2 := (mul_le_mul_of_nonneg_right hj' lp).trans hN.matrix_eq_entrywise.1
    refine (Real.sqrt_le_sqrt (by nlinarith : _ ≤ (3 / 2 * t) ^ 2)).trans_eq (Real.sqrt_sq (by positivity))
  have hθ : (epsilon_bound_probabilistic_independence_bounds η l : ℝ) ≤ 2 * l := by exact_mod_cast hN.le.1
  have h_mul_le_mul_7 := mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  nlinarith
