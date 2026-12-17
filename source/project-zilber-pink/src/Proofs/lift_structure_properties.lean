import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple)

namespace lift_axioms

variable {A : masking_structure} {n : ℕ}

theorem lift_epsilon_nonneg (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n) : 0 ≤ L.ε := by
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.ε
  positivity

theorem lift_h_nonneg {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.lifting_hypotheses) : 0 ≤ L.h := by
  have left_kernel_of_one_minus_eps : 0 ≤ L.J := by
    have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg L.U).trans hL.size.2.2.2
    have hH : (0 : ℝ) ≤ L.H := zero_le_one.trans hL.size.2.2.1
    exact (mul_nonneg (by positivity) (add_nonneg hH hx)).trans hL.size.1
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.h
  positivity

theorem mu_one_nonneg_parameter_bounds_inequalities {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.lifting_hypotheses) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.sieve_constant.2.2.1

theorem monotone_energy_energy (S : algebraic_cocycle_data A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → integer_valued_function} {w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.multiplicative_homomorphism_structure Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.multiplicative_homomorphism_structure Z w a y e' p' m' := by
  unfold algebraic_cocycle_data.multiplicative_homomorphism_structure algebraic_cocycle_data.weight_exception_sum_bound algebraic_cocycle_data.ratfunc_eval_and_deriv_pair at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.dim_ge_one)),
    fun P hP theta_in_nonunits => ⟨(hq P hP theta_in_nonunits).1, fun E hE => ((hq P hP theta_in_nonunits).2 E ?_).trans he⟩⟩
  unfold good_polynomial_condition_approximation_framework at *
  exact ⟨hE.1, hE.2.trans hp⟩

theorem mono {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.lifting_hypotheses) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2} {a : σ × Fin n → ℝ≥0} {D D' : ℝ} {c c' : ℕ}
    (h : L.Lift z w a D c) (hD : D + c * L.h ≤ D' + c' * L.h) (hc : c ≤ c') :
    L.Lift z w a D' c' := by
  intro Z one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨y, ⟨successor_x, alg_independent_y, vanishing_on_invertible_R_matrices⟩, hr⟩ := h Z one_point_weighted_sum_probabilistic_independence_bounds
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨y, ⟨successor_x, alg_independent_y, vanishing_on_invertible_R_matrices.trans hD⟩, monotone_energy_energy _ hr (mul_le_mul_of_nonneg_right hc' (lift_epsilon_nonneg L))
    le_rfl (mul_le_mul_of_nonneg_right hc' (mu_one_nonneg_parameter_bounds_inequalities hL))⟩

theorem integrable_zero_2 (hp : embedding_exists) (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (hw : ∀ P, cone_relation P w) :
    L.Lift z w 0 0 0 := by
  classical
  intro Z _
  refine ⟨0, ⟨masking_structure.finite_step_range_condition.integrable_zero_2, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.mono probabilistic_independence_bounds.lattice_element_bounds_and_evaluations.zero_element_property (Nat.zero_le _),
    by simp [A.D_zero]⟩, ?_⟩
  unfold algebraic_cocycle_data.multiplicative_homomorphism_structure algebraic_cocycle_data.weight_exception_sum_bound algebraic_cocycle_data.ratfunc_eval_and_deriv_pair
  refine ⟨∅, by simp, fun P hP _ => ⟨hw P, fun E hE => ?_⟩⟩
  have existence_special_eigenvector := ((hp L.S P w E hP (hw P) hE.1).metric 0 0).2.1
  have h0 : h_mu_property L.S (0 : σ × Fin n → ℝ≥0) 0 = 0 := by simp [h_mu_property, atom_collection]
  rw [h0, norm_eq_zero_iff_normed_cone_structure] at existence_special_eigenvector
  have h_main_bound_2 : A.field_map P 0 = 0 := norm_eq_zero_iff_normed_cone_structure.1 (by rw [masking_structure.map_preserves_lattice_configuration_box_element_4]; exact norm_eq_zero_iff_normed_cone_structure.2 rfl)
  rw [existence_special_eigenvector, h_main_bound_2, dist_self]
  simp

theorem row_at_label (hp : embedding_exists) {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {τ : Type} [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ha : ∀ q, q.1 ∉ Set.range f → a q = 0) :
    L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c := by
  classical
  intro Z one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨y, hy, hr⟩ := h Z one_point_weighted_sum_probabilistic_independence_bounds
  refine ⟨y, hy, ?_⟩
  unfold algebraic_cocycle_data.multiplicative_homomorphism_structure algebraic_cocycle_data.weight_exception_sum_bound algebraic_cocycle_data.ratfunc_eval_and_deriv_pair at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP theta_in_nonunits => ⟨(hq P hP theta_in_nonunits).1.comp f hf, fun E hE => ?_⟩⟩
  rw [← ((hp L.S P w E hP (hq P hP theta_in_nonunits).1 hE.1).sub f a _ hf (fun _ _ => rfl) ha).2]
  exact (hq P hP theta_in_nonunits).2 E hE

theorem lift_ambient_reindex (hm : approximation_data_implies_structure_sieve_bilinear_intersection_axioms_3) {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜')
    (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (hf : Function.Injective f) (hz : z' ∘ f = z)
    (hw : ∀ α v, four_point_cayley_matrix w' α v = four_point_cayley_matrix w α (v ∘ f)) : L.Lift z' w' a D c := by
  classical
  intro Z' hZ'
  have one_point_weighted_sum_probabilistic_independence_bounds : realizes_L (Z' ∘ f) z 0 := by
    have := bounded_height_framework.E.all_axioms_conjunction_holds.1 Z' z' 0 hZ' ⟨f, hf⟩
    rwa [show ((⟨f, hf⟩ : 𝒜 ↪ 𝒜') : 𝒜 → 𝒜') = f from rfl, hz] at this
  obtain ⟨y, hy, hr⟩ := h _ one_point_weighted_sum_probabilistic_independence_bounds
  refine ⟨y, hy, ?_⟩
  unfold algebraic_cocycle_data.multiplicative_homomorphism_structure algebraic_cocycle_data.weight_exception_sum_bound at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP theta_in_nonunits => ?_⟩
  have off : bounded_prime_predicate (transformed_process 1 (Z' ∘ f)) (primrec_fst_of_tuple (fun v => v ∘ f) Z') 0 := by
    change probabilistic_independence_bounds.probability_x (fun ω => ∃ α, Z' (f α) ω ≠ Z' (f α) ω) ≤ 0
    simp [probabilistic_independence_bounds.probability_x]
  have shift_matrix_factorization : compatible_weight_transfer (fun v : 𝒜' → ℤ => v ∘ f) w w' :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf.extend_apply u 0 α⟩⟩, hw⟩
  simpa using (hm L.S P _ w a y _ _ hP (hq P hP theta_in_nonunits)).carry Z' _ w' 1 0 (fun α => one_point_weighted_sum_probabilistic_independence_bounds.1 α) off shift_matrix_factorization

theorem lift_base_single (hf : auxiliary_bounds_derived_inequalities) (hb : carry_property) {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.lifting_hypotheses) (z : ℝ)
    (hz : L.x ≤ z) (hB : L.Base z) (j : Fin n) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) 0 1 := by
  intro Z one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨y, R, ⟨successor_x, -, hy⟩, hr⟩ := hB j Z one_point_weighted_sum_probabilistic_independence_bounds
  have hπ : 0 < L.π := hL.normalized_squared_norm.1
  have weighted_monomial_function : L.S.compatible_family_truncated_gauge_approximation Z L.π := by
    have h2 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by
      have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_at_least_100.1
      have h3 : (1 : ℝ) ≤ L.N := by exact_mod_cast hL.normalized_squared_norm.2.2.2.2.1
      have h4 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    have hle : 2 * (Fintype.card Unit : ℝ) * Real.exp (n * L.S.linear_poly_t - L.x) ≤ L.π := by
      rw [Fintype.card_unit, Nat.cast_one, mul_one]
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.normalized_squared_norm.2.2.1
    intro P hP
    obtain ⟨E, hE⟩ := (hb Z (fun _ => z) L.x one_point_weighted_sum_probabilistic_independence_bounds).1 L.S (fun _ => hz) P hP
    unfold good_polynomial_condition_approximation_framework at *
    exact ⟨E, hE.1, hE.2.trans hle⟩
  have hrep : L.S.multiplicative_homomorphism_structure Z (fun _ _ : Unit => 1) ((1 : ℝ≥0) • Pi.single ((), j) 1) y
      ((1 : ℝ≥0) * (L.ε / 2)) (90 * L.π) (L.μ₁ / 2) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact monotone_energy_energy _ hr le_rfl (by linarith) le_rfl
  have hD : A.D y ≤ (1 : ℝ≥0) * (0 + ((1 : ℕ) : ℝ) * L.h) := by
    simp only [NNReal.coe_one, Nat.cast_one, one_mul, zero_add]
    linarith [lift_h_nonneg hL]
  have off : bounded_prime_predicate (transformed_process 1 (primrec_fst_of_tuple id Z)) Z L.π := by
    change probabilistic_independence_bounds.probability_x (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ L.π
    simpa [probabilistic_independence_bounds.probability_x] using hπ.le
  have hsum : ∑ q, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q : ℝ) ≤ L.U := by
    have h1 : ∑ q, (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q = 1 := by simp
    rw [← NNReal.coe_sum, h1, NNReal.coe_one]
    exact_mod_cast (by have := hL.U_at_least_100.1; omega : 1 ≤ L.U)
  obtain ⟨y', hy', hr'⟩ := hf L hL Z Z id _ _ _ y 1 1 _ _ _ one_pos successor_x hD hrep weighted_monomial_function
    (fun α => one_point_weighted_sum_probabilistic_independence_bounds.1 α) off ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    (by simpa using hL.normalized_squared_norm.2.2.2.2.1) hsum
  refine ⟨y', hy', monotone_energy_energy _ hr' ?_ le_rfl ?_⟩
  · simp only [Nat.cast_one, one_mul]
    linarith
  · simp only [Nat.cast_one, one_mul]
    linarith [mu_one_nonneg_parameter_bounds_inequalities hL]

end lift_axioms

theorem lift_main_result_proved : implication_chain_to_sieve_bilinear_intersection_axioms_6 := by
  intro _ hp hm hb hf A n L hL
  exact ⟨fun z hz hB j => lift_axioms.lift_base_single hf hb hL z hz hB j, fun z w =>
    ⟨lift_axioms.integrable_zero_2 hp L z w, fun _ _ _ h =>
      ⟨fun _ _ hD hc => lift_axioms.mono hL h hD hc, fun f hf ha => lift_axioms.row_at_label hp h f hf ha,
        fun f z' w' hf hz hw => lift_axioms.lift_ambient_reindex hm h f z' w' hf hz hw⟩⟩⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
