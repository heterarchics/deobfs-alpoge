import Proofs.sieve_bilinear_implication_chain
import Proofs.axiom_conjunction_holds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple)

variable {A : masking_structure} {n : ℕ}

private theorem lower_bound_on_J_main_estimates_and_descent {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.lifting_hypotheses) : 101 ≤ L.J := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_at_least_100.1
  have hx : (100 : ℝ) ≤ L.x := hU.trans hL.size.2.2.2
  have hH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have house_pow_le_pow_house : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have := mul_le_mul house_pow_le_pow_house (le_refl (L.H + L.x)) (by linarith) (by linarith)
  linarith [hL.size.1]

private theorem lift_h_nonneg {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.lifting_hypotheses) : 0 ≤ L.h := by
  have := lower_bound_on_J_main_estimates_and_descent hL
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.h
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

private theorem volume_formula_main_estimates_and_descent {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.lifting_hypotheses) : L.lift_scale_factor = (L.U : ℝ) ^ 2 * L.h := by
  have hU : (0 : ℝ) < L.U := by exact_mod_cast (by have := hL.U_at_least_100.1; omega : 0 < L.U)
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor auxiliary_structure_sieve_bilinear_intersection_axioms.h
  field_simp

private theorem nonneg_main_estimates_and_descent_3 {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.lifting_hypotheses) : 0 ≤ L.lift_scale_factor := by
  rw [volume_formula_main_estimates_and_descent hL]
  exact mul_nonneg (by positivity) (lift_h_nonneg hL)

private theorem lift_epsilon_nonneg (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n) : 0 ≤ L.ε := by
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.ε
  positivity

private theorem mu_one_nonneg_parameter_bounds_inequalities {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.lifting_hypotheses) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.sieve_constant.2.2.1

private theorem mu_one_lower_bound {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.lifting_hypotheses) : 2 * L.J ≤ L.μ₁ := by
  have left_kernel_of_one_minus_eps := lower_bound_on_J_main_estimates_and_descent hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_at_least_100.1
  have house_pow_le_pow_house : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have h1 : 2 * L.J ≤ L.J ^ 2 := by nlinarith
  have h2 : L.J ^ 2 ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := le_mul_of_one_le_left (by positivity) house_pow_le_pow_house
  linarith [hL.sieve_constant.2.2.1]

private theorem monotone_energy_energy (S : algebraic_cocycle_data A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → integer_valued_function} {w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.multiplicative_homomorphism_structure Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.multiplicative_homomorphism_structure Z w a y e' p' m' := by
  unfold algebraic_cocycle_data.multiplicative_homomorphism_structure algebraic_cocycle_data.weight_exception_sum_bound algebraic_cocycle_data.ratfunc_eval_and_deriv_pair at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.dim_ge_one)),
    fun P hP theta_in_nonunits => ⟨(hq P hP theta_in_nonunits).1, fun E hE => ((hq P hP theta_in_nonunits).2 E ?_).trans he⟩⟩
  unfold good_polynomial_condition_approximation_framework at *
  exact ⟨hE.1, hE.2.trans hp⟩

private theorem entropy_bound_from_covering (hb : carry_property) {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.lifting_hypotheses) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → integer_valued_function} {z : 𝒜 → ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : realizes_L Z z 0)
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) : L.S.compatible_family_truncated_gauge_approximation Z L.π := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_at_least_100.1
  have house_pow_le_pow_house : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 := by
    have : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hcard : (Fintype.card 𝒜 : ℝ) ≤ L.N := by exact_mod_cast hN
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
  have h2 : 2 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have hle : 2 * (Fintype.card 𝒜 : ℝ) * Real.exp (n * L.S.linear_poly_t - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.normalized_squared_norm.2.2.1
  intro P hP
  obtain ⟨E, hE⟩ := (hb Z z L.x one_point_weighted_sum_probabilistic_independence_bounds).1 L.S hz P hP
  unfold good_polynomial_condition_approximation_framework at *
  exact ⟨E, hE.1, hE.2.trans hle⟩

private theorem order_type_sum_decomposition {σ σ' : Type} (o : σ → ℕ) (o' : σ' → ℕ) :
    sum_elim_coeff (index_indicator (n := n) o) (index_indicator o') = index_indicator (Sum.elim o o') := by
  funext q
  rcases q with ⟨α | α, j⟩ <;> rfl

variable {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2} {o : σ → ℕ} {D : ℝ} {c : ℕ}

private theorem trivial_solution_exists_main_estimates_and_descent (hlb : lift_axioms) (hL : L.lifting_hypotheses) (hw : ∀ P, cone_relation P w) :
    L.adelic_transcendence_setup z w 0 0 0 := by
  classical
  have h0 : index_indicator (n := n) (0 : σ → ℕ) = 0 := by
    funext q
    simp [index_indicator]
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup
  rw [h0]
  simpa using ((hlb L hL).2 z w).1 hw

private theorem solution_monotone_in_D_c (hlb : lift_axioms) (hL : L.lifting_hypotheses) (h : L.adelic_transcendence_setup z w o D c) {D' : ℝ}
    {c' : ℕ} (hD : D ≤ D') (hc : c ≤ c') : L.adelic_transcendence_setup z w o D' c' := by
  classical
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ hc
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_left hD L.S.kappa_nonneg
  have h2 := mul_le_mul_of_nonneg_right hc' (nonneg_main_estimates_and_descent_3 hL)
  have h3 := mul_le_mul_of_nonneg_right hc' (lift_h_nonneg hL)
  linarith

private theorem solution_step_reduction (hlb : lift_axioms) (hL : L.lifting_hypotheses) (h : L.adelic_transcendence_setup z w o D c) :
    L.adelic_transcendence_setup z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) := by
  classical
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ (Nat.le_succ c)
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_at_least_100.1
  have hx : (0 : ℝ) ≤ L.x := by linarith [hL.size.2.2.2]
  have hH : (0 : ℝ) ≤ L.H := by linarith [hL.size.2.2.1]
  have house_pow_le_pow_house : (L.U : ℝ) ^ 31 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJx : (L.U : ℝ) ^ 30 * L.x * L.U ≤ L.J := by
    have e : (L.U : ℝ) ^ 30 * L.x * L.U = (L.U : ℝ) ^ 31 * L.x := by ring
    have h1 := mul_le_mul_of_nonneg_right house_pow_le_pow_house hx
    have h2 : (L.U : ℝ) ^ 36 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hL.size.1]
  have hκ : L.S.κ ≤ (L.S.lam : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by positivity
    linarith [hL.lam.2.2]
  have u_pos_at_places : (0 : ℝ) < L.U := by linarith
  have key : L.S.κ * ((L.U : ℝ) ^ 30 * L.x) ≤ L.lift_scale_factor := by
    unfold auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor
    rw [le_div_iff₀ u_pos_at_places]
    have := mul_le_mul hκ hJx (by positivity) (by positivity)
    linarith
  have e : L.S.κ * (D - (L.U : ℝ) ^ 30 * L.x) = L.S.κ * D - L.S.κ * ((L.U : ℝ) ^ 30 * L.x) := by
    ring
  push_cast
  rw [e]
  linarith [lift_h_nonneg hL]

private theorem solution_restriction_to_injective_map (hlb : lift_axioms) (hL : L.lifting_hypotheses) (h : L.adelic_transcendence_setup z w o D c) {τ : Type}
    [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ho : ∀ α, α ∉ Set.range f → o α = 0) : L.adelic_transcendence_setup z (w ∘ f) (o ∘ f) D c := by
  classical
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).2.1 f hf fun q hq => ?_
  simp [index_indicator, ho q.1 hq]

private theorem relation_step_with_nonsingular_matrix [DecidableEq σ] (main_conjunction_third_group_holds : is_sieve) (hb : carry_property) (block_sign_matrix : matrix_transform_preserves_sieve_sum)
    (hL : L.lifting_hypotheses) (h : L.adelic_transcendence_setup z w o D c) (g : Matrix σ σ A.main_hypotheses_bundle_automorphic_transfer_framework_2) (ho : ∀ α, o α ≤ n)
    (differentiability_of_matrix_determinant : g.det ≠ 0) (nonvanishing_log_representation : local_height_weight g.det ≤ L.J) (hg : ∀ α β, g α β ≠ 0 → o α ≤ o β) (hz : ∀ α, L.x ≤ z α)
    (hN : Fintype.card 𝒜 ≤ L.N) : L.adelic_transcendence_setup z (g * Matrix.of w) o D (c + 1) := by
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup auxiliary_structure_sieve_bilinear_intersection_axioms.Lift algebraic_cocycle_data.multiplicative_homomorphism_structure algebraic_cocycle_data.ratfunc_eval_and_deriv_pair at *
  intro Z one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨y, ⟨successor_x, alg_independent_y, vanishing_on_invertible_R_matrices⟩, hr⟩ := h Z one_point_weighted_sum_probabilistic_independence_bounds
  have weighted_monomial_function := entropy_bound_from_covering hb hL one_point_weighted_sum_probabilistic_independence_bounds hz hN
  refine ⟨y, ⟨successor_x, alg_independent_y, ?_⟩, ?_⟩
  · push_cast
    linarith [nonneg_main_estimates_and_descent_3 hL, lift_h_nonneg hL]
  · have hunit := (main_conjunction_third_group_holds L.S).unit g.det L.J differentiability_of_matrix_determinant nonvanishing_log_representation
    refine (main_conjunction_third_group_holds L.S).mono ((main_conjunction_third_group_holds L.S).and hr hunit) ?_ ?_
    · push_cast
      linarith [mu_one_lower_bound hL]
    · intro P hP hq
      obtain ⟨⟨hfr, hrep⟩, hu⟩ := hq
      obtain ⟨E₀, h_disjoint_surj_3⟩ := weighted_monomial_function P hP
      refine ⟨(block_sign_matrix L.S P w E₀ o g hP hfr h_disjoint_surj_3.1 ho hu hg).1, fun E hE => ?_⟩
      rw [(block_sign_matrix L.S P w E o g hP hfr hE.1 ho hu hg).2]
      refine (hrep E hE).trans ?_
      push_cast
      linarith [lift_epsilon_nonneg L]

private theorem relation_step_via_injective_reindexing (hb : carry_property) (hf : auxiliary_bounds_derived_inequalities) (upper_half_apply : monomial_ordering_and_counting) (hL : L.lifting_hypotheses)
    (h : L.adelic_transcendence_setup z w o D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜)
    (w' : σ → 𝒜' → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (hf' : Function.Injective f) (hw : ∀ α v, four_point_cayley_matrix w α v = four_point_cayley_matrix w' α (v ∘ f))
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) (ho : ∀ α, o α ≤ n)
    (hs : ∑ α, o α ≤ L.U) : L.adelic_transcendence_setup (z ∘ f) w' o D (c + 1) := by
  classical
  obtain ⟨restated_encoding_approximation_entropy_2, -, -, -, -, -, -, opaque_property_e_holds, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, composition_of_relations_via_group_element_holds⟩ := bounded_height_framework.E.all_axioms_conjunction_holds
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup auxiliary_structure_sieve_bilinear_intersection_axioms.Lift at *
  intro Z' hZ'
  obtain ⟨V, I, -, hV⟩ := opaque_property_e_holds ∅ z
  have hV0 : realizes_L V z 0 := ⟨fun b => ⟨I, hV.1 b⟩, le_of_eq (by rw [hV.2, divergence_self_zero])⟩
  have trans_basis_struct : realizes_L (V ∘ f) (z ∘ f) 0 := restated_encoding_approximation_entropy_2 V z 0 hV0 ⟨f, hf'⟩
  obtain ⟨g, hg⟩ := composition_of_relations_via_group_element_holds (V ∘ f) Z' (z ∘ f) 0 0 trans_basis_struct hZ'
  obtain ⟨y, ⟨successor_x, -, vanishing_on_invertible_R_matrices⟩, hr⟩ := h V hV0
  have hD : A.D y ≤ ((1 : ℝ≥0) : ℝ) *
      (L.S.κ * D + ((c + 1 : ℕ) : ℝ) * L.lift_scale_factor + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [nonneg_main_estimates_and_descent_3 hL, lift_h_nonneg hL]
  have hrep : L.S.multiplicative_homomorphism_structure V w ((1 : ℝ≥0) • index_indicator o) y (((1 : ℝ≥0) : ℝ) * (c * L.ε)) (90 * L.π)
      (c * L.μ₁) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact monotone_energy_energy _ hr le_rfl (by linarith [hL.normalized_squared_norm.1]) le_rfl
  have hoff : bounded_prime_predicate (transformed_process g (primrec_fst_of_tuple (fun v : 𝒜 → ℤ => v ∘ f) V)) Z' L.π := by
    unfold bounded_prime_predicate at hg ⊢
    exact hg.trans (by linarith [hL.normalized_squared_norm.1])
  have h_weight_transfer : compatible_weight_transfer (fun v : 𝒜 → ℤ => v ∘ f) w' w :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf'.extend_apply u 0 α⟩⟩,
      hw⟩
  have hcard : Fintype.card 𝒜' ≤ L.N := (Fintype.card_le_of_injective f hf').trans hN
  have hsum : ∑ q, (index_indicator o q : ℝ) ≤ L.U := (upper_half_apply L.S o ho).2.1.trans (by exact_mod_cast hs)
  obtain ⟨y', hy', hr'⟩ := hf L hL V Z' (fun v => v ∘ f) w w' (index_indicator o) y g 1 _ _ _ one_pos successor_x hD
    hrep (entropy_bound_from_covering hb hL hV0 hz hN) (fun α => hV0.1 α) hoff h_weight_transfer hcard hsum
  refine ⟨y', hy', monotone_energy_energy _ hr' ?_ le_rfl ?_⟩
  · push_cast
    linarith [lift_epsilon_nonneg L]
  · push_cast
    linarith [mu_one_nonneg_parameter_bounds_inequalities hL]

private theorem relation_step_via_sum_combination (hlb : lift_axioms) (hls : growth_sequence_moments) (hL : L.lifting_hypotheses) (h : L.adelic_transcendence_setup z w o D c)
    {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] {z' : 𝒜' → ℝ}
    {w' : σ' → 𝒜' → A.main_hypotheses_bundle_automorphic_transfer_framework_2} {o' : σ' → ℕ} {D' : ℝ} {c' : ℕ} (h' : L.adelic_transcendence_setup z' w' o' D' c')
    (h_theta_param : L.base_change_data (Sum.elim z z') (index_indicator (Sum.elim o o'))
      (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.lift_scale_factor) (c + c')) :
    L.adelic_transcendence_setup (Sum.elim z z') (sum_elim_weight w w') (Sum.elim o o') (D + D') (c + c' + 2) := by
  classical
  obtain ⟨restated_encoding_approximation_entropy_2, -⟩ := bounded_height_framework.E.all_axioms_conjunction_holds
  have hU : (2 : ℝ) ≤ L.U := by exact_mod_cast (by have := hL.U_at_least_100.1; omega : 2 ≤ L.U)
  have h0 := lift_h_nonneg hL
  have unit_factor_two : ∀ k : ℕ, k ≤ L.U → (k : ℝ) * L.h ≤ L.lift_scale_factor / 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ L.U := by exact_mod_cast hk
    rw [volume_formula_main_estimates_and_descent hL]
    have h1 := mul_le_mul_of_nonneg_right hk' h0
    have h3 : 0 ≤ (L.U : ℝ) * ((L.U : ℝ) - 2) * L.h :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h0
    have h2 : (L.U : ℝ) * L.h ≤ (L.U : ℝ) ^ 2 * L.h / 2 := by nlinarith
    linarith
  have hc : c ≤ L.U := le_trans (Nat.le_add_right c c') h_theta_param.finsupp_of_tuple
  have hc' : c' ≤ L.U := le_trans (Nat.le_add_left c' c) h_theta_param.finsupp_of_tuple
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup at *
  intro Z one_point_weighted_sum_probabilistic_independence_bounds
  have z_l_product_formula : realizes_L (Z ∘ Sum.inl) z 0 := restated_encoding_approximation_entropy_2 Z (Sum.elim z z') 0 one_point_weighted_sum_probabilistic_independence_bounds Function.Embedding.inl
  have hz_property : realizes_L (Z ∘ Sum.inr) z' 0 := restated_encoding_approximation_entropy_2 Z (Sum.elim z z') 0 one_point_weighted_sum_probabilistic_independence_bounds Function.Embedding.inr
  obtain ⟨y₁, ⟨h_y_one, -, y_one_witness⟩, -⟩ := h _ z_l_product_formula
  obtain ⟨y₂, ⟨h_y2_bound, -, y2_witness⟩, -⟩ := h' _ hz_property
  have n₁ := A.D_nonneg_witness_weighted_valuation h_y_one
  have n₂ := A.D_nonneg_witness_weighted_valuation h_y2_bound
  have hl₁ : L.Lift z w (index_indicator o) (L.S.κ * D + c * L.lift_scale_factor + L.lift_scale_factor / 2) c :=
    (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ (by linarith [nonneg_main_estimates_and_descent_3 hL]) le_rfl
  have hl₂ : L.Lift z' w' (index_indicator o') (L.S.κ * D' + c' * L.lift_scale_factor + L.lift_scale_factor / 2) c' :=
    (((hlb L hL).2 z' w').2 _ _ _ h').1 _ _ (by linarith [nonneg_main_estimates_and_descent_3 hL]) le_rfl
  have e : L.S.κ * D + c * L.lift_scale_factor + L.lift_scale_factor / 2 + (L.S.κ * D' + c' * L.lift_scale_factor + L.lift_scale_factor / 2) =
      L.S.κ * (D + D') + ((c + c' + 1 : ℕ) : ℝ) * L.lift_scale_factor := by
    push_cast
    ring
  have h_theta_bounds := h_theta_param
  rw [← e, ← order_type_sum_decomposition o o'] at h_theta_bounds
  have hsum := hls L hL z z' w w' _ _ _ _ c c' (by linarith [unit_factor_two c hc])
    (by linarith [unit_factor_two c' hc']) h_theta_bounds hl₁ hl₂
  rw [e, order_type_sum_decomposition o o'] at hsum
  refine (((hlb L hL).2 _ _).2 _ _ _ hsum).1 _ _ ?_ (by omega) Z one_point_weighted_sum_probabilistic_independence_bounds
  push_cast
  linarith [nonneg_main_estimates_and_descent_3 hL]

theorem main_result_condition_b : condition_b_main_estimates_and_descent := by
  intro main_conjunction_third_group_holds _ hb hf hlb hls upper_half_apply block_sign_matrix A n L hL 𝒜 σ _ _ _ _ z w o D c
  exact ⟨trivial_solution_exists_main_estimates_and_descent hlb hL, fun h => ⟨fun _ _ hD hc => solution_monotone_in_D_c hlb hL h hD hc,
    solution_step_reduction hlb hL h,
    fun g ho differentiability_of_matrix_determinant nonvanishing_log_representation hg hz hN => relation_step_with_nonsingular_matrix main_conjunction_third_group_holds hb block_sign_matrix hL h g ho differentiability_of_matrix_determinant nonvanishing_log_representation hg hz hN,
    fun f hf' ho => solution_restriction_to_injective_map hlb hL h f hf' ho,
    fun f w' hf' hw hz hN ho hs => relation_step_via_injective_reindexing hb hf upper_half_apply hL h f w' hf' hw hz hN ho hs,
    fun _ _ _ _ _ h_theta_param h' => relation_step_via_sum_combination hlb hls hL h h' h_theta_param⟩⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
