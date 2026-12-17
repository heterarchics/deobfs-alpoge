module

public import Proofs.empty_module
public import Proofs.error_correction_sieve_bounds
public import Proofs.cyclic_shift_injection
public import Proofs.sieve_cone_convolution_2
public import Proofs.conjugate_generator_bound
public import Proofs.galois_conjugate
public import Proofs.transfer_bound_refined_family
public import Proofs.approximation_exit_criterion
public import Proofs.large_sieve_condition
public import Proofs.sieve_main_conclusion
public import Proofs.sieve_approximation_bound
public import Proofs.galois_sieve_estimate
public import Proofs.cone_sum_sieve_bound
public import Proofs.covering_contraction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def eval_S (n : ℕ) : ℕ := 50 * n

def prime_scaled_bound (N n M : ℕ) : ℝ≥0 := Real.toNNReal (((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))

def q_times_ceil_pow (q g : ℕ) (S : ℝ) : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * g)

def q_ceil_m_squared (q g : ℕ) (S m : ℝ) : ℕ := q_times_ceil_pow q g S * ⌈m⌉₊ * ⌈m⌉₊

def d_times_triangular_expression (d n : ℕ) : ℕ := d * (eval_S n * (eval_S n + 1) / 2 + (eval_S n + 1) * n)

def complex_error_bound (d n : ℕ) (c₀ galois_descent_criterion_number_theoretic_transfer S h ν integral_valuation_lift : ℝ) (eL : ℝ) : ℝ :=
  d_times_triangular_expression d n * (c₀ * galois_descent_criterion_number_theoretic_transfer) + S ^ 30 + S ^ 31 +
    integral_valuation_lift * (h / c₀ * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40

def linear_fraction_bound (d n : ℕ) (h_analytic_expr S : ℝ) : ℝ := d_times_triangular_expression d n * (h_analytic_expr + 1 / S) + 1 / S + 1 / S + 1 / S + 1 / S

def exponential_over_theta (g : ℕ) (Θ c₀ schanuel_style_algebraicity S : ℝ) : ℝ := (2 : ℝ) ^ g / Θ * (schanuel_style_algebraicity + g * S ^ 46) / c₀

def three_times_exponential_bound (g : ℕ) (Θ c₀ eL S ρ : ℝ) : ℝ := 3 * ((2 : ℝ) ^ g / Θ * (eL + 3 * g / S) + 1 / S) / c₀ + ρ + 1

open Classical in
def choose_special_element_sieve_cone_convolution_main_constructions (w₀ : main_construction_data_additive_combinatorics_sieve L) (ϖ : 𝓞 L) : ℝ :=
  if hϖ : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤ ∧ (∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) ∧
      ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L) then
    Classical.choose (to_multilinear_map w₀ hϖ.1 hϖ.2.1 hϖ.2.2)
  else 0

open Classical in
def choose_generator_element (w₀ : main_construction_data_additive_combinatorics_sieve L) (ϖ : 𝓞 L) : ℝ :=
  if hϖ : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤ ∧ ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ then
    Classical.choose (base_main_existence w₀ hϖ.1 hϖ.2)
  else 0

abbrev good_index_type (n g : ℕ) : Type := {x : Fin (eval_S n + 1) × Fin (2 ^ g) // x ∈ valid_slice_index_set n (eval_S n) (2 ^ g) (64 * n)}

abbrev bad_index_type (n g : ℕ) : Type := {x : Fin (eval_S n + 1) × Fin (2 ^ g) // x ∉ valid_slice_index_set n (eval_S n) (2 ^ g) (64 * n)}

def good_cardinality (N n M g : ℕ) : ℕ := Fintype.card ((Fin N × Fin n × Fin M) × good_index_type n g)

def bad_cardinality (N n M g : ℕ) : ℕ := Fintype.card ((Fin N × Fin n × Fin M) × bad_index_type n g)

def good_shifted_function {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) : Fin (good_cardinality N n M g) → ℤ → ℕ := fun t k =>
  f ((Fintype.equivFin _).symm t).1.1 k - ((Fintype.equivFin _).symm t).1.2.1

def bad_slice_function {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (η x : ℝ) : Fin (bad_cardinality N n M g) → Bool → ℤ → ℕ :=
  fun t b =>
    count_active_slices (slice (2 ^ g) (64 * n) (combined_weight_element_with_hbar (n := n) f 1 η (eval_S n) 1 ((Fintype.equivFin _).symm t).1
        (if b then ((Fintype.equivFin _).symm t).2.1.1 else Fin.rev ((Fintype.equivFin _).symm t).2.1.1))
      ((Fintype.equivFin _).symm t).2.1.2) 1 η ⌈x⌉₊

structure valuation_compatibility_state_machine_expansion (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (h : ℝ) (n N M : ℕ) (f : Fin N → ℤ → ℕ) (β₀ η : ℝ) (q g : ℕ)
    (S G : ℝ) (w₀ : main_construction_data_additive_combinatorics_sieve L) (ϖ : 𝓞 L) (m : ℝ) : Prop where
  host : w.tomasking_structure = w₀.tomasking_structure
  reg : w.ultrafilter_growth_data sc.ω S G
  ST : S ≤ sc.T
  one_point_determinant_nonzero : sc.e ≤ S⁻¹ ^ 14
  tau_le_galois : sc.τ ≤ delta_i S
  supported_by_k_4 : w.supported_by_K_only ≤ sc.T
  shift_join : parameter_conditions sc.ω sc.n n f β₀ h η
  hS : S ^ 12 ≤ h
  hG : h / (prime_scaled_bound N n M : ℝ) ≤ G
  card : ((N * n * M * (eval_S n + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ (g + 1) ≤ S
  shift_preserves_span_pair : (2 : ℝ) ^ g ≤ S ^ ((1 : ℝ) / 4)
  g_ge_ten : 10 ≤ g
  eta_bound_9 : η ≤ 1 / (2 : ℝ) ^ g
  lambda_at_least_100 : valuation_and_integral_element_tools sc.ω S sc.n q
  card_log_bound_4 : ∀ P ∈ sc.ω.S, (Fintype.card w.D : ℝ) * Real.log (q_ceil_m_squared q g S m) ≤ S
  h_val_compat_2 : ∀ P ∈ sc.ω.S, max (choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ) (choose_generator_element w₀ ϖ) ≤ (P : ℝ) ∧ eval_S n < (P : ℕ)
  h_generator_bound : choose_generator_element w₀ ϖ ^ eval_S n * S ^ 30 ≤ m ∧ (4 : ℝ) ^ eval_S n * S ^ 30 ≤ m
  gen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤
  conj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ
  node : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)

def index_split_equiv (N n M g : ℕ) :
    ((Fin N × Fin n × Fin M) × Fin (eval_S n + 1)) × Fin (2 ^ g) ≃ Fin (good_cardinality N n M g) ⊕ Fin (bad_cardinality N n M g) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _)
    (Equiv.sumCompl (· ∈ valid_slice_index_set n (eval_S n) (2 ^ g) (64 * n))).symm).trans
    ((Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr (Fintype.equivFin ((Fin N × Fin n × Fin M) × good_index_type n g))
      (Fintype.equivFin ((Fin N × Fin n × Fin M) × bad_index_type n g)))))

theorem index_split_good_case {N n M g : ℕ} (y : ((Fin N × Fin n × Fin M) × Fin (eval_S n + 1)) × Fin (2 ^ g))
    (hy : (y.1.2, y.2) ∈ valid_slice_index_set n (eval_S n) (2 ^ g) (64 * n)) :
    index_split_equiv N n M g y =
      Sum.inl (Fintype.equivFin ((Fin N × Fin n × Fin M) × good_index_type n g) (y.1.1, ⟨(y.1.2, y.2), hy⟩)) := by
  simp only [index_split_equiv, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ valid_slice_index_set n (eval_S n) (2 ^ g) (64 * n))) hy,
    Equiv.prodSumDistrib_apply_left, Equiv.sumCongr_apply, Sum.map_inl]
  rfl

theorem index_split_bad_case {N n M g : ℕ} (y : ((Fin N × Fin n × Fin M) × Fin (eval_S n + 1)) × Fin (2 ^ g))
    (hy : (y.1.2, y.2) ∉ valid_slice_index_set n (eval_S n) (2 ^ g) (64 * n)) :
    index_split_equiv N n M g y =
      Sum.inr (Fintype.equivFin ((Fin N × Fin n × Fin M) × bad_index_type n g) (y.1.1, ⟨(y.1.2, y.2), hy⟩)) := by
  simp only [index_split_equiv, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.sumCompl_symm_apply_of_neg (p := (· ∈ valid_slice_index_set n (eval_S n) (2 ^ g) (64 * n))) hy,
    Equiv.prodSumDistrib_apply_right, Equiv.sumCongr_apply, Sum.map_inr]
  rfl

set_option maxHeartbeats 800000 in
open Classical in
theorem feasible_set_def (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (h : ℝ) {n N M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η : ℝ} (q g : ℕ)
    [NeZero q] {S G : ℝ} (w₀ : main_construction_data_additive_combinatorics_sieve L) (ϖ : 𝓞 L) {m : ℝ}
    [NeZero (q_ceil_m_squared q g S m)] (hr : valuation_compatibility_state_machine_expansion w sc h n N M f β₀ η q g S G w₀ ϖ m) (τ : L ≃ₐ[ℚ] L)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 1 ≤ n)
    {rational_submodule_extension_property galois_descent_criterion_number_theoretic_transfer h_analytic_expr ν : ℝ} (rational_submodule_ext : rational_submodule_extension_property ≤ S ^ 7) (eps_times_one_minus_eps_zero : 0 ≤ h_analytic_expr) (h_nu_le_one : h_analytic_expr ≤ 1) (h_diff_on_aeval : 0 ≤ galois_descent_criterion_number_theoretic_transfer) (h_transfer_bound_2 : galois_descent_criterion_number_theoretic_transfer ≤ G)
    (hν : 0 ≤ ν)
    (he : (2 : ℝ) ^ g * (linear_fraction_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_analytic_expr S + 3 * g / S) ≤ 1)
    (h_bound_ge : complex_error_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (prime_scaled_bound N n M) galois_descent_criterion_number_theoretic_transfer S h ν (choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ)
        (linear_fraction_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_analytic_expr S) + g * S ^ 46 ≤ G)
    (b_le_g : (2 : ℝ) ^ g / (64 * n) * (complex_error_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (prime_scaled_bound N n M) galois_descent_criterion_number_theoretic_transfer S h ν (choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ)
        (linear_fraction_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_analytic_expr S) + g * S ^ 46) ≤ G)
    (term_evmoge : ∀ P ∈ sc.ω.S, ∀ (s : ZMod ((P : ℕ) ^ sc.n))
      (E : ((Fin N × Fin n × Fin M) × Fin (eval_S n + 1)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sc.n)),
      uniform_random_variable (fun o i => E i o) →
        norm_from_origin (construct_modular_element w P sc.n (fun β i => prime_scaled_bound N n M • quaternion_lie_algebra_lift (n := n) f h η (eval_S n) β i) (fun _ => s) E) ≤ ν)
    (sc' : sieve_parameter_context) (h_omega_ge_half : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hT' : S ≤ sc'.T) (coroot_commutes_with_other_e : sc'.e ≤ S⁻¹ ^ 14)
    (hτ' : sc'.τ ≤ delta_i S)
    (h_final_bound_6 : ∀ J : ∀ α : Fin N × Fin n × Fin M, w.omega_is_good.field_sieve_data sc' (q_ceil_m_squared q g S m)
        (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k => f α.1 k - α.2.1) h η),
      w.omega_is_good.multi_sieve_quality J rational_submodule_extension_property galois_descent_criterion_number_theoretic_transfer h_analytic_expr)
    (kernel_nonzero_2 : Nonempty (∀ α : Fin N × Fin n × Fin M, w.omega_is_good.field_sieve_data sc' (q_ceil_m_squared q g S m)
        (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k => f α.1 k - α.2.1) h η)))
    (x : ℝ) (hnx : sc.n = ⌈x⌉₊)
    (J : ∀ ν : Fin (good_cardinality N n M g) ⊕ Fin (bad_cardinality N n M g),
      w.valuation_lifting sc q fun τ' => grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (spectral_character_approximation.galois_indexed_function L (good_shifted_function f g) (bad_slice_function f g η x) τ ν τ')) h η) :
    large_sieve_condition w J (S ^ 3 / prime_scaled_bound N n M)
      (exponential_over_theta g (64 * n) (prime_scaled_bound N n M)
        (complex_error_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (prime_scaled_bound N n M) galois_descent_criterion_number_theoretic_transfer S h ν (choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ) (linear_fraction_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_analytic_expr S))
        S)
      (three_times_exponential_bound g (64 * n) (prime_scaled_bound N n M) (linear_fraction_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_analytic_expr S) S
          (Real.sqrt (N * n * M * (eval_S n + 1) * Fintype.card (L ≃ₐ[ℚ] L) * 4 * n)) /
        Real.sqrt (good_cardinality N n M g + bad_cardinality N n M g)) := by
  classical
  obtain ⟨height_bound_with_discriminant_height_and_lattice_definitions, h_cc_nonzero, shift_join_component, h_shift_join_2, h_shift_join, hβ₀, norm_le_one_2, h_last_component_49⟩ := hr.shift_join
  have h_height_bound_6 : (100 : ℝ) ≤ S := hr.reg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have h_one_mem_2 : (0 : ℝ) ≤ 1 / S := div_nonneg zero_le_one hS0.le
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
  have h_norm_bound_18 : Fintype.card w.D = Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [← Nat.card_eq_fintype_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank,
      Module.finrank_eq_card_basis w.b]
  have moller_column_decomposition : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_witness_62 : choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ = Classical.choose (to_multilinear_map w₀ hr.gen hr.conj hr.node) := by
    rw [choose_special_element_sieve_cone_convolution_main_constructions, dif_pos ⟨hr.gen, hr.conj, hr.node⟩]
  have supported_by_k_3 : choose_generator_element w₀ ϖ = Classical.choose (base_main_existence w₀ hr.gen hr.conj) := by
    rw [choose_generator_element, dif_pos ⟨hr.gen, hr.conj⟩]
  have h_lift_nonneg : 0 ≤ choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ := by rw [h_witness_62]; exact (Classical.choose_spec (to_multilinear_map w₀ hr.gen hr.conj hr.node)).1.le
  have h3 : q_ceil_m_squared q g S m ≠ 0 := NeZero.ne _
  have h1 : q_times_ceil_pow q g S ≠ 0 := fun h0 => h3 (by simp [q_ceil_m_squared, h0])
  have hm0 : ⌈m⌉₊ ≠ 0 := fun h0 => h3 (by simp [q_ceil_m_squared, h0])
  haveI : NeZero (q_times_ceil_pow q g S) := ⟨h1⟩
  haveI : NeZero ⌈m⌉₊ := ⟨hm0⟩
  haveI : NeZero (q * ⌈S ^ 20⌉₊ ^ (2 * g)) := ⟨h1⟩
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hc1 : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) ^ (2 * g) :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h0 => h1 (by simp [q_times_ceil_pow, h0, zero_pow (show 2 * g ≠ 0 by have := hr.g_ge_ten; omega)])))
  have hm1 : (1 : ℝ) ≤ (⌈m⌉₊ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
  have h_poly_growth : ((q_times_ceil_pow q g S : ℕ) : ℝ) = q * (⌈S ^ 20⌉₊ : ℝ) ^ (2 * g) := by simp [q_times_ceil_pow]
  have q_ceil_sq_eq : ((q_ceil_m_squared q g S m : ℕ) : ℝ) = (q_times_ceil_pow q g S : ℝ) * ⌈m⌉₊ * ⌈m⌉₊ := by simp [q_ceil_m_squared]
  have q_le_q_times_ceil : (q : ℝ) ≤ q_times_ceil_pow q g S := by rw [h_poly_growth]; nlinarith
  have h_basic_open_le : (q_times_ceil_pow q g S : ℝ) ≤ q_ceil_m_squared q g S m := by
    rw [q_ceil_sq_eq]; have : (0 : ℝ) ≤ q_times_ceil_pow q g S := Nat.cast_nonneg _; nlinarith [mul_le_mul hm1 hm1 zero_le_one (by linarith)]
  have h_size_constraints_2 := hr.card_log_bound_4 P₀ hP₀
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by rw [h_norm_bound_18]; exact_mod_cast moller_column_decomposition
  have h_log_bound_18 : Real.log (q_ceil_m_squared q g S m) ≤ S := by
    have : 0 ≤ Real.log (q_ceil_m_squared q g S m) := Real.log_nonneg (by linarith)
    nlinarith
  have last_component_12 : (Fintype.card w.D : ℝ) * Real.log (q_times_ceil_pow q g S) ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h_basic_open_le) (by linarith)) h_size_constraints_2
  have h_pow_bound_34 : 4 * S ^ 20 ≤ S ^ 80 := by
    have : (4 : ℝ) ≤ S ^ 60 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_height_bound_6 60)
    have h_pow_le_pow_48 : 0 ≤ S ^ 20 := by positivity
    calc 4 * S ^ 20 ≤ S ^ 60 * S ^ 20 := mul_le_mul_of_nonneg_right this h_pow_le_pow_48
      _ = S ^ 80 := by ring
  have h_growth_conditions_2 : valuation_and_integral_element_tools sc.ω S sc.n (q_times_ceil_pow q g S) := fun P hP => le_trans (hr.lambda_at_least_100 P hP) q_le_q_times_ceil
  have h_kronecker_bound : ∀ P ∈ sc.ω.S, 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 ≤ q_ceil_m_squared q g S m := by
    intro P hP
    have h_find_spec : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have := hr.lambda_at_least_100 P hP
    calc 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 = ((P : ℕ) : ℝ) ^ sc.n * (4 * S ^ 20) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * S ^ 80 := mul_le_mul_of_nonneg_left h_pow_bound_34 h_find_spec
      _ ≤ q := this
      _ ≤ q_times_ceil_pow q g S := q_le_q_times_ceil
      _ ≤ q_ceil_m_squared q g S m := h_basic_open_le
  have h_one_le_product_2 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.mul_pos (Nat.mul_pos hN hn) hM)
  have h_scaled_var_eq : ((prime_scaled_bound N n M : ℝ≥0) : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have scaled_var_nonneg : 0 < prime_scaled_bound N n M := by
    have : (0 : ℝ) < (prime_scaled_bound N n M : ℝ) := by rw [h_scaled_var_eq]; exact Real.rpow_pos_of_pos (by linarith) _
    exact_mod_cast this
  have h_scaled_var_le_one : prime_scaled_bound N n M ≤ 1 := by
    have : (prime_scaled_bound N n M : ℝ) ≤ 1 := by
      rw [h_scaled_var_eq]; exact Real.rpow_le_one_of_one_le_of_nonpos h_one_le_product_2 (by norm_num)
    exact_mod_cast this
  have h_inv_variance_bound : (prime_scaled_bound N n M : ℝ)⁻¹ ≤ ((N * n * M : ℕ) : ℝ) := by
    rw [h_scaled_var_eq, ← Real.rpow_neg (by linarith), neg_neg]
    calc ((N * n * M : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h_one_le_product_2 (by norm_num)
      _ = _ := Real.rpow_one _
  have hX : ((N * n * M * (eval_S n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * (2 ^ g * 2 ^ (g + 1)) ≤ S := by
    have e : ((N * n * M * (eval_S n + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) =
        ((N * n * M * (eval_S n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ g := by push_cast; ring
    have := hr.card
    rw [e] at this
    calc _ = ((N * n * M * (eval_S n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ g * 2 ^ (g + 1) := by ring
      _ ≤ S := this
  have hgg : (26 : ℝ) ≤ 2 ^ g * 2 ^ (g + 1) := by
    have a : (2 : ℝ) ^ 10 ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hr.g_ge_ten
    have b : (1 : ℝ) ≤ 2 ^ (g + 1) := one_le_pow₀ (by norm_num)
    calc (26 : ℝ) ≤ 2 ^ 10 * 1 := by norm_num
      _ ≤ 2 ^ g * 2 ^ (g + 1) := mul_le_mul a b (by norm_num) (by positivity)
  have h_log_height_nonneg_4 : (0 : ℝ) ≤ ((N * n * M * (eval_S n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := Nat.cast_nonneg _
  have x_le_g_pow : ((N * n * M * (eval_S n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 26 ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left hgg h_log_height_nonneg_4) hX
  have h_step_cond : ((N * n * M * (eval_S n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) ≤ S :=
    le_trans (le_mul_of_one_le_right h_log_height_nonneg_4 (by norm_num)) x_le_g_pow
  have h_card_bound : ((N * n * M : ℕ) : ℝ) ≤ ((N * n * M * (eval_S n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (by positivity) |>.trans' (Nat.le_mul_of_pos_right _ (by omega))
  have scalar_point_eq_zero : ((Fintype.card w.D * (eval_S n * (eval_S n + 1) / 2 + (eval_S n + 1) * n) : ℕ) : ℝ) =
      (d_times_triangular_expression (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) := by rw [h_norm_bound_18]; rfl
  have h_norm_ne_zero_2 : (0 : ℝ) ≤ d_times_triangular_expression (Fintype.card (L ≃ₐ[ℚ] L)) n := Nat.cast_nonneg _
  have h_scaled_var_pos_2 : (0 : ℝ) < (prime_scaled_bound N n M : ℝ) := scaled_var_nonneg
  have h2g : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
  have h_three_g_nonneg : (0 : ℝ) ≤ 3 * g / S := by positivity
  have h_structural_bound := mul_nonneg h_norm_ne_zero_2 (add_nonneg eps_times_one_minus_eps_zero h_one_mem_2)
  have el_nonneg : 0 ≤ linear_fraction_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_analytic_expr S := by unfold linear_fraction_bound; linarith
  have h_el_le_one : linear_fraction_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_analytic_expr S ≤ 1 := by
    linarith [mul_nonneg (sub_nonneg.2 h2g) (add_nonneg el_nonneg h_three_g_nonneg)]
  have log_le_log_height : 0 ≤ Real.log (2 * h * S ^ 5 / (prime_scaled_bound N n M : ℝ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_scaled_var_pos_2]
    have ring_hom_row_transfer_2 : (1 : ℝ) ≤ S ^ 5 := one_le_pow₀ (by linarith)
    have := mul_le_mul norm_le_one_2 ring_hom_row_transfer_2 zero_le_one (by linarith)
    have variance_le_one : (prime_scaled_bound N n M : ℝ) ≤ 1 := by exact_mod_cast h_scaled_var_le_one
    linarith
  have hsq : (ν + 3 * ((d_times_triangular_expression (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (h_analytic_expr + 1 / S) + 1 / S + 1 / S) + 2) ^ 2 ≤
      (ν + 3 * linear_fraction_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_analytic_expr S + 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by unfold linear_fraction_bound; linarith) 2
  have mul_le_mul_step := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsq
    (div_nonneg height_bound_with_discriminant_height_and_lattice_definitions.le h_scaled_var_pos_2.le)) (le_refl (S ^ 5 * Real.log (2 * h * S ^ 5 / (prime_scaled_bound N n M : ℝ))))) h_lift_nonneg
  have h_log_nonneg_53 : 0 ≤ choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ * (h / (prime_scaled_bound N n M : ℝ) * (ν + 3 * linear_fraction_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_analytic_expr S + 2) ^ 2 +
      S ^ 5 * Real.log (2 * h * S ^ 5 / (prime_scaled_bound N n M : ℝ))) :=
    mul_nonneg h_lift_nonneg (add_nonneg (mul_nonneg (div_nonneg height_bound_with_discriminant_height_and_lattice_definitions.le h_scaled_var_pos_2.le) (sq_nonneg _))
      (mul_nonneg (by positivity) log_le_log_height))
  have s_pow_nonneg : 0 ≤ S ^ 31 := by positivity
  have h_s_pow_le_lam : 0 ≤ S ^ 40 := by positivity
  have g_s_pow_nonneg : 0 ≤ (g : ℝ) * S ^ 46 := by positivity
  have h_copy_2 := h_bound_ge
  unfold complex_error_bound at h_copy_2
  have hfe : (d_times_triangular_expression (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (h_analytic_expr + 1 / S) + 1 / S + 3 / S ≤ 1 := by
    have := h_el_le_one; unfold linear_fraction_bound at this
    have h3 : (3 : ℝ) / S = 1 / S + 1 / S + 1 / S := by ring
    linarith
  haveI : Nonempty w.D := Fintype.card_pos_iff.1 (by rw [h_norm_bound_18]; exact moller_column_decomposition)
  have hQ := main_sieve_estimates.main_sieve_conclusion_main_sieve_estimates (w := w.omega_is_good) (k := n) (r := eval_S n) (D := w.D) (q := q_ceil_m_squared q g S m)
    hr.reg.1 hr.ST hr.one_point_determinant_nonzero hr.tau_le_galois hN hM hn rfl f hr.shift_join (by rw [h_norm_bound_18]; exact x_le_g_pow) h_log_bound_18 h_kronecker_bound h_scaled_var_eq
    sc' h_omega_ge_half hn' hT' coroot_commutes_with_other_e hτ' rational_submodule_ext eps_times_one_minus_eps_zero h_nu_le_one h_diff_on_aeval h_transfer_bound_2 (by rw [scalar_point_eq_zero]; linarith)
    (by rw [scalar_point_eq_zero]; unfold linear_fraction_bound at h_el_le_one; linarith) h_final_bound_6 kernel_nonzero_2
  have hF := main_sieve_estimates.param_matrix w₀ hr.gen hr.conj hr.node w hr.host hr.reg (k := n) (r := eval_S n) f h η scaled_var_nonneg h_scaled_var_le_one
    (fun P hP => by rw [← h_witness_62, ← supported_by_k_3]; exact hr.h_val_compat_2 P hP)
    (by have := h_step_cond; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast at this ⊢; linarith)
    hr.shift_join hr.hS hr.hG (q₁ := q_times_ceil_pow q g S) (m := ⌈m⌉₊)
    (by rw [← supported_by_k_3]; exact hr.h_generator_bound.1.trans (Nat.le_ceil m)) (hr.h_generator_bound.2.trans (Nat.le_ceil m)) h_growth_conditions_2
    (by have := h_size_constraints_2; rw [q_ceil_sq_eq] at this; exact_mod_cast this)
    (by rw [scalar_point_eq_zero]; linarith [mul_nonneg h_norm_ne_zero_2 (mul_nonneg h_scaled_var_pos_2.le h_diff_on_aeval), pow_nonneg hS0.le 30]) (by rw [scalar_point_eq_zero]; linarith) hν
    (by rw [scalar_point_eq_zero]; exact hfe) (by rw [scalar_point_eq_zero, ← h_witness_62]; exact le_trans (add_le_add (add_le_add le_rfl mul_le_mul_step) le_rfl) (le_trans (le_add_of_nonneg_right g_s_pow_nonneg) h_copy_2)) term_evmoge hQ τ
  rw [scalar_point_eq_zero, ← h_witness_62, show (d_times_triangular_expression (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (h_analytic_expr + 1 / S) + 1 / S + 3 / S =
      linear_fraction_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_analytic_expr S by unfold linear_fraction_bound; ring] at hF
  have hcard0 : (0 : ℝ) < (good_cardinality N n M g : ℝ) + bad_cardinality N n M g := by
    have h0 : 0 < good_cardinality N n M g + bad_cardinality N n M g := by
      have := Fintype.card_pos_iff.2 ⟨(index_split_equiv N n M g) ((⟨⟨0, hN⟩, ⟨0, hn⟩, ⟨0, hM⟩⟩, 0), ⟨0, by positivity⟩)⟩
      simpa [Fintype.card_sum] using this
    exact_mod_cast h0
  unfold large_sieve_condition
  intro X hX
  have hfin : ((Fintype.card (Fin (good_cardinality N n M g) ⊕ Fin (bad_cardinality N n M g)) : ℕ) : ℝ) =
      good_cardinality N n M g + bad_cardinality N n M g := by simp [Fintype.card_sum]
  rw [hfin, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 hcard0)]
  refine additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono (h := main_sieve_estimates.combine_cases_map (k := n) (r := eval_S n) hr.reg hr.supported_by_k_4 hr.ST hr.one_point_determinant_nonzero hr.tau_le_galois hN hM hn rfl hr.shift_preserves_span_pair hr.card f hr.shift_join
    scaled_var_nonneg h_scaled_var_le_one (h_inv_variance_bound.trans (h_card_bound.trans h_step_cond)) hr.lambda_at_least_100
    (by have := last_component_12; rw [h_poly_growth] at this; exact_mod_cast this) el_nonneg he (by linarith)
    (le_trans (mul_le_mul_of_nonneg_left (by unfold complex_error_bound; linarith) (by positivity)) b_le_g) τ hF (index_split_equiv N n M g) J
    (Real.sqrt_nonneg _) (fun P hP => ?_) X hX) (hR := le_rfl) (hB := ?_) (he := le_rfl)
  · rw [Real.sq_sqrt (by positivity), ← Equiv.sum_comp ((index_split_equiv N n M g).prodCongr (Equiv.refl (L ≃ₐ[ℚ] L)))]
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, Equiv.symm_apply_apply]
    exact main_sieve_estimates.cone_sum_bound_main_sieve_estimates (k := n) (r := eval_S n) f h_shift_join hβ₀ height_bound_with_discriminant_height_and_lattice_definitions h_cc_nonzero rfl hn (by positivity)
      (by exact_mod_cast hr.eta_bound_9) (P : ℕ) sc.n h_shift_join_2 τ
      (fun y τ' => grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (spectral_character_approximation.galois_indexed_function L (good_shifted_function f g) (bad_slice_function f g η x) τ ((index_split_equiv N n M g) y) τ')) h η)
      (fun y hy => by simp only [index_split_good_case y hy, spectral_character_approximation.galois_indexed_function, ↓reduceIte]; unfold good_shifted_function weight_function_for_triple; simp)
      (fun y τ' hy kernel_nonzero_2 => by simp [index_split_good_case y hy, spectral_character_approximation.galois_indexed_function, kernel_nonzero_2])
      (fun y τ' hy => by rw [slice_independent_of_step_size (η := η) f height_bound_with_discriminant_height_and_lattice_definitions, hnx]; simp [index_split_bad_case y hy, spectral_character_approximation.galois_indexed_function, bad_slice_function])
  · unfold exponential_over_theta
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by unfold complex_error_bound; linarith) (by positivity))
      h_scaled_var_pos_2.le

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
