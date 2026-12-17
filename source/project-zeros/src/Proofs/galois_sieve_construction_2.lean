module

public import Proofs.automorphism_energy
public import Proofs.galois_field_decomposition
public import Proofs.scaling_y_invariance
public import Proofs.bounded_by_powers
public import Proofs.field_independence_counting

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.galois_sieve_construction_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def galois_sieve_existence_property (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₁ cH : ℕ) : Prop :=
  ∀ (w : main_construction_data_additive_combinatorics_sieve L) (β : L ≃ₐ[ℚ] L) (sc : sieve_parameter_context) (g : Parameters), w.scaled_approximation_condition_field_sieve_construction cH sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], decreasing_truncated_sequence_prop sc.n a → g.consistent_weighting a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.approximation_structure_field_sieve_construction sc.ω β q sc.n a (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

structure mirror_pair_structure (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (c cH c'' c' : ℕ) (B : ℝ) : Prop where
  hc : 1 ≤ c
  sc_T_lower_bound : 100 ≤ sc.T
  bound_le_S : w.supported_by_K_only ^ 10 ≤ sc.T
  thin : w.field_approximation_condition_field_sieve_construction sc.ω ⌊sc.lo⌋₊ (sc.T ^ cH)⁻¹
  lo_is_nat_floor : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  Y_sandwich_bound : sc.Y ≤ 2 * sc.lo
  b_ge_one : 1 ≤ B
  h_power_bound_16 : B ^ c' ≤ sc.lo
  h_sieve_bound_14 : (B * sc.T) ^ c' ≤ sc.ω.Λ
  minimal_poly_degree_equals_height : sc.e = (sc.T ^ c)⁻¹
  τ_eq : sc.τ = (sc.T ^ c'')⁻¹
  G_expand_sum : sc.G = B * sc.T ^ c''
  h_constant_bound_2 : 2 * cH + 5 * c + 50 ≤ c''
  hc' : 21 * (c'' + c) ≤ c'

section
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c cH c'' c' : ℕ} {B : ℝ}

theorem mirror_pair_structure.card_D_le_S (S : mirror_pair_structure w sc c cH c'' c' B) :
    (1 : ℝ) ≤ Fintype.card w.D ∧ (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only ∧ w.supported_by_K_only ≤ sc.T := by
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have hc1 : 1 ≤ w.supported_by_K_only := moller_column_decomposition.trans hdc
  refine ⟨moller_column_decomposition, hdc, le_trans ?_ S.bound_le_S⟩
  calc w.supported_by_K_only = w.supported_by_K_only ^ 1 := (pow_one _).symm
    _ ≤ w.supported_by_K_only ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)

theorem galois_group_card_eq_D_card_galois_sieve_construction (w : main_construction_data_additive_combinatorics_sieve L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.card_D_eq_finrank, ← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem sieve_element_existence (S : mirror_pair_structure w sc c cH c'' c' B) {m : ℕ} {a : bounded_measurable_function L} (ht : chain_and_tails_property w sc c B m a) :
    ∃ g : Parameters, w.scaled_approximation_condition_field_sieve_construction cH (sieve_parameter_context.depth sc m) g (sieve_parameter_context.depth sc m).T ∧ g.β ≤ B ∧ g.β * sc.T ≤ B ∧
      bounded_measurable_function.is_pull_family g m a := by
  obtain ⟨-, -, g, ⟨⟨⟨-, term_dkpmwk⟩, hW⟩, -⟩, h_card_le_iterate, h_main_implication_2⟩ := ht
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [S.sc_T_lower_bound]
  have beta_ne_zero := g.beta_pos_x
  have c_h_le_c_double_prime : cH ≤ c'' := by have := S.h_constant_bound_2; omega
  have h_c_le_c_prime : cH ≤ c' := by have := S.hc'; have := S.h_constant_bound_2; omega
  have mod_range_le : g.β ≤ B := le_trans (le_mul_of_one_le_right beta_ne_zero.le analytic_approx) h_card_le_iterate
  have h_product_pos : 0 ≤ g.β * sc.T := by positivity
  have house_pow_le_pow_house : (g.β * sc.T) ^ cH ≤ B ^ c' :=
    (pow_le_pow_left₀ h_product_pos h_card_le_iterate cH).trans (pow_le_pow_right₀ S.b_ge_one h_c_le_c_prime)
  have h_bound_122 : sc.T ^ c'' ≤ g.β := by
    rw [S.τ_eq] at term_dkpmwk
    have := (inv_le_inv₀ beta_ne_zero (by positivity)).1 term_dkpmwk
    simpa using this
  refine ⟨g, ⟨⟨hW.1, hW.2.1, (pow_le_pow_right₀ analytic_approx c_h_le_c_double_prime).trans h_bound_122, house_pow_le_pow_house.trans S.h_power_bound_16,
    house_pow_le_pow_house.trans ((pow_le_pow_left₀ (by linarith [S.b_ge_one]) (le_mul_of_one_le_right (by linarith [S.b_ge_one]) analytic_approx) c').trans
      S.h_sieve_bound_14), S.lo_is_nat_floor, S.thin.existence_of_cover_bound, S.Y_sandwich_bound⟩, S.thin, S.bound_le_S⟩, mod_range_le, h_card_le_iterate, h_main_implication_2⟩

end

section
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c cH c'' c' : ℕ} {B : ℝ}

theorem sieve_nonempty_construction {c₁ : ℕ} (h_card_mul_le : galois_sieve_existence_property L c₁ cH) (S : mirror_pair_structure w sc c cH c'' c' B) {m q : ℕ} [NeZero q]
    {a : bounded_measurable_function L} (ht : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q) (β : L ≃ₐ[ℚ] L) :
    Nonempty (w.approximation_structure_field_sieve_construction sc.ω β q (sieve_parameter_context.depth sc m).n (a β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ c₁)⁻¹
      (sc.T ^ (4 * c₁ + 4))⁻¹ (sc.T ^ c₁)⁻¹) := by
  obtain ⟨g, hW, h_card_le_iterate, sieve_element_witness, h_main_implication_2⟩ := sieve_element_existence S ht
  have hn : (sieve_parameter_context.depth sc m).n = m := sieve_parameter_context.depth_n_equals_m ht.1 ht.2.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [S.sc_T_lower_bound]
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlo : (g.β * sc.T) ^ cH ≤ sc.lo := by
    have h_c_le_c_prime : cH ≤ c' := by have := S.hc'; have := S.h_constant_bound_2; omega
    exact (pow_le_pow_left₀ (by positivity [g.beta_pos_x]) sieve_element_witness cH).trans
      ((pow_le_pow_right₀ S.b_ge_one h_c_le_c_prime).trans S.h_power_bound_16)
  have depth_bound_hypothesis : sc.Y ^ (sieve_parameter_context.depth sc m).n * (g.β * (sieve_parameter_context.depth sc m).T) ^ cH ≤ q := by
    rw [hn]
    show sc.Y ^ m * (g.β * sc.T) ^ cH ≤ q
    rcases le_or_gt (sc.Y ^ m) 0 with hY | hY
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY (by positivity [g.beta_pos_x])) zero_character_bounded_denominator.le
    · exact le_trans (mul_le_mul_of_nonneg_left hlo hY.le) hq.1
  have exp_nilpotent_intertiner : (q : ℝ) ≤ Real.exp (sieve_parameter_context.depth sc m).T := by
    show (q : ℝ) ≤ Real.exp sc.T
    have h_log_nonneg_59 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
    have moller_column_decomposition := (mirror_pair_structure.card_D_le_S S).1
    have nonvanishing_log_representation : Real.log q ≤ sc.T := le_trans (le_mul_of_one_le_left h_log_nonneg_59 moller_column_decomposition) hq.2
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log zero_character_bounded_denominator).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 nonvanishing_log_representation
  have hst : decreasing_truncated_sequence_prop (sieve_parameter_context.depth sc m).n (a β) := by rw [hn]; exact (h_main_implication_2 β).1
  obtain ⟨J⟩ := h_card_mul_le w β (sieve_parameter_context.depth sc m) g hW (a β) q hst (h_main_implication_2 β).2.1 (h_main_implication_2 β).2.2 depth_bound_hypothesis exp_nilpotent_intertiner
  obtain ⟨J', -⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w (R' := sc.T ^ cH) (B' := B * sc.T ^ cH)
    (e' := (sc.T ^ c₁)⁻¹) (τ' := (sc.T ^ (4 * c₁ + 4))⁻¹) (ε' := (sc.T ^ c₁)⁻¹) J le_rfl
    (mul_le_mul_of_nonneg_right h_card_le_iterate (by positivity)) le_rfl le_rfl le_rfl
  exact ⟨J'⟩

def good_function_structure_probabilistic_independence_bounds (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (c : ℕ) (B : ℝ) (a : bounded_measurable_function L) (q : ℕ) : Prop :=
  ∃ m, chain_and_tails_property w sc c B m a ∧ is_admissible_packing w sc m q

open Classical in
def truncation_submodule {c₁ : ℕ} (h_card_mul_le : galois_sieve_existence_property L c₁ cH) (S : mirror_pair_structure w sc c cH c'' c' B) {a : bounded_measurable_function L} {q : ℕ} [NeZero q]
    (h : good_function_structure_probabilistic_independence_bounds w sc c B a q) (β : L ≃ₐ[ℚ] L) :
    w.approximation_structure_field_sieve_construction sc.ω β q (sieve_parameter_context.depth sc (Nat.find h)).n (a β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ c₁)⁻¹
      (sc.T ^ (4 * c₁ + 4))⁻¹ (sc.T ^ c₁)⁻¹ :=
  Classical.choice (sieve_nonempty_construction h_card_mul_le S (Nat.find_spec h).1 (Nat.find_spec h).2 β)

open Classical in
def sieve_map_definition {c₁ : ℕ} (h_card_mul_le : galois_sieve_existence_property L c₁ cH) (S : mirror_pair_structure w sc c cH c'' c' B) (a : bounded_measurable_function L) (q : ℕ) [NeZero q]
    (X : product_finite_type → vec_mod_q w.D q) : w.W.M.F :=
  if h : good_function_structure_probabilistic_independence_bounds w sc c B a q then span_of_finset_pairwise Finset.univ fun β => if a β = 0 then 0 else (truncation_submodule h_card_mul_le S h β).Y X else 0

open Classical in
theorem sieve_find_depth_minimal {a : bounded_measurable_function L} {q m : ℕ} (h : good_function_structure_probabilistic_independence_bounds w sc c B a q) (ht : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q) :
    (sieve_parameter_context.depth sc (Nat.find h)).n ≤ (sieve_parameter_context.depth sc m).n := by
  classical
  have h0 := Nat.find_spec h
  rw [sieve_parameter_context.depth_n_equals_m h0.1.1 h0.1.2.1, sieve_parameter_context.depth_n_equals_m ht.1 ht.2.1]
  exact Nat.find_min' h ⟨ht, hq⟩

open Classical in
theorem sieve_find_coefficient_bound {a : bounded_measurable_function L} {q : ℕ} (h : good_function_structure_probabilistic_independence_bounds w sc c B a q) (β : L ≃ₐ[ℚ] L) :
    decreasing_truncated_sequence_prop (sieve_parameter_context.depth sc (Nat.find h)).n (a β) := by
  classical
  have h0 := Nat.find_spec h
  rw [sieve_parameter_context.depth_n_equals_m h0.1.1 h0.1.2.1]
  obtain ⟨-, -, g, -, -, h_main_implication_2⟩ := h0.1
  exact (h_main_implication_2 β).1

end

section
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c cH c'' c' : ℕ} {B : ℝ} (h_card_mul_le : galois_sieve_existence_property L (c + 10) cH)
  (S : mirror_pair_structure w sc c cH c'' c' B)

theorem sieve_witness_from_conditions {m q : ℕ} {a : bounded_measurable_function L} (ht : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q) : good_function_structure_probabilistic_independence_bounds w sc c B a q :=
  ⟨m, ht, hq⟩

open Classical in
theorem sieve_map_unfold {a : bounded_measurable_function L} {q : ℕ} [NeZero q] (h : good_function_structure_probabilistic_independence_bounds w sc c B a q) (X : product_finite_type → vec_mod_q w.D q) :
    sieve_map_definition h_card_mul_le S a q X = span_of_finset_pairwise Finset.univ fun β => if a β = 0 then 0 else (truncation_submodule h_card_mul_le S h β).Y X := by
  simp only [sieve_map_definition, dif_pos h]

theorem sieve_map_is_equivalence {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (ht : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q) :
    Eqv (sieve_map_definition h_card_mul_le S a q) := by
  classical
  have h := sieve_witness_from_conditions ht hq
  intro g E hE
  rw [sieve_map_unfold h_card_mul_le S h, sieve_map_unfold h_card_mul_le S h, entropy_decomposition_determinant.probabilistic_independence_bounds.smul_finite_sum]
  congr 1
  funext β
  split_ifs
  · exact entropy_decomposition_determinant.probabilistic_independence_bounds.smul_zero_eq_zero_indexed_family_kernel_3 g
  · exact (truncation_submodule h_card_mul_le S h β).eqv g E hE

theorem constructed_object_satisfies_property_galois_sieve_construction {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (X : product_finite_type → vec_mod_q w.D q) (ht : chain_and_tails_property w sc c B m a)
    (hq : is_admissible_packing w sc m q) (hX : uniform_random_variable X) : is_nonpositive_on_special_set (sieve_map_definition h_card_mul_le S a q X) := by
  classical
  have h := sieve_witness_from_conditions ht hq
  rw [sieve_map_unfold h_card_mul_le S h]
  refine additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting.independent_sum_preserves_condition w _ fun β _ => ?_
  split_ifs
  · haveI := w.is_dense_field_ext
    exact entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence.zero_is_in_cone
  · exact (truncation_submodule h_card_mul_le S h β).apply_satisfies X hX

theorem constructed_object_is_valid {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (X : product_finite_type → vec_mod_q w.D q) (ht : chain_and_tails_property w sc c B m a)
    (hq : is_admissible_packing w sc m q) (hX : uniform_random_variable X) : stabilizer_of_coloring X (sieve_map_definition h_card_mul_le S a q X) := by
  classical
  have h := sieve_witness_from_conditions ht hq
  rw [sieve_map_unfold h_card_mul_le S h]
  refine additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting.measurable_product_map w _ fun β _ => ?_
  split_ifs
  · exact fun g _ => entropy_decomposition_determinant.probabilistic_independence_bounds.smul_zero_eq_zero_indexed_family_kernel_3 g
  · exact (truncation_submodule h_card_mul_le S h β).fix X hX

theorem constructed_object_variance_bound {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (X : product_finite_type → vec_mod_q w.D q) (ht : chain_and_tails_property w sc c B m a)
    (hq : is_admissible_packing w sc m q) (hX : uniform_random_variable X) : w.approximation_sequence (sieve_map_definition h_card_mul_le S a q X) sc.G sc.G (sc.e / sc.T ^ 2) := by
  classical
  have h := sieve_witness_from_conditions ht hq
  rw [sieve_map_unfold h_card_mul_le S h]
  obtain ⟨moller_column_decomposition, hdc, h_case⟩ := S.card_D_le_S
  have hT := S.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  let x : (L ≃ₐ[ℚ] L) → w.W.M.F := fun β => if a β = 0 then 0 else (truncation_submodule h_card_mul_le S h β).Y X
  have hx0 : ∀ β ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x β).step_mean = 0 := fun β _ => by
    simp only [x]
    split_ifs
    · exact step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
    · exact additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.step_mean w _ hX
  have hx : ∀ β ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      w.approximation_sequence (x β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ (c + 10))⁻¹ := fun β _ => by
    simp only [x]
    split_ifs
    · exact rational_approximation_extension.approx_of_default_is_zero w (by positivity) (by have := S.b_ge_one; positivity) (by positivity)
    · exact (truncation_submodule h_card_mul_le S h β).approx X hX
  obtain ⟨hΛ, hR, hH, he⟩ := power_log_error_term_bounds.multi_bound_with_natural_cast (eval_composed_with_w_nonzero := Fintype.card w.D) hT S.b_ge_one rfl moller_column_decomposition hdc h_case
    S.h_constant_bound_2 S.hc' S.h_sieve_bound_14
  obtain ⟨h1, -⟩ := w.approximate_linear_combination_bound (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (N := Fintype.card w.D)
    (by rw [Finset.card_univ, galois_group_card_eq_D_card_galois_sieve_construction]) w.card_D_at_least_one x (fun _ => 1) sc.ω S.thin.omega_is_valid (e₁ := 1) hx0 hx
    (fun _ _ => le_rfl) (one_le_pow₀ analytic_approx) (by have := S.b_ge_one; positivity) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)) one_pos rfl hΛ
  simp only [one_smul] at h1
  rw [S.G_expand_sum, S.minimal_poly_degree_equals_height]
  exact additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w h1 hR hH he

theorem constructed_object_zero_input_gives_zero (q : ℕ) [NeZero q] (X : product_finite_type → vec_mod_q w.D q) : sieve_map_definition h_card_mul_le S (0 : bounded_measurable_function L) q X = 0 := by
  classical
  unfold sieve_map_definition
  split_ifs with h
  · exact entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions.sum_zero_is_zero_group_action_rational_approximation fun β _ => if_pos rfl
  · rfl

end

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.galois_sieve_construction_2
