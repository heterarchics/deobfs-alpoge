module
public import Proofs.galois_counting_condition
public import Proofs.sieve_error_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace filtration_data_field_galois_approximation
open additive_combinatorics_sieve.filtration_data_field_galois_approximation (integral_weighted_by_length integral_weighted_nonneg integral_weighted_bound_sieve_error_approximation error_function_conditions)

def step_c_property (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c : ℕ) : Prop :=
  ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (S G AuxiliaryDataStructure l B err : ℝ) (k b q q₀ : ℕ) [NeZero q] [NeZero q₀]
    (e : ℝ → ℝ≥0),
    w.ultrafilter_growth_data ω S G → w.supported_by_K_only ≤ AuxiliaryDataStructure → 2 ≤ AuxiliaryDataStructure → AuxiliaryDataStructure ^ c ≤ S → Real.log S ≤ AuxiliaryDataStructure → (∀ P ∈ ω.S, Real.log P ≤ AuxiliaryDataStructure) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → error_function_conditions l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ AuxiliaryDataStructure ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * AuxiliaryDataStructure → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    galois_counting_condition w ω S l e β q₀ B err →
    galois_counting_condition w ω S l (upper_bound_function_additive_combinatorics_sieve k e) β q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (upper_bound_function_additive_combinatorics_sieve k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * AuxiliaryDataStructure ^ c)
      (err + 10 / S)

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def shrink_property_field_galois_counting (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (S G l : ℝ) : Prop :=
  ∀ (β : L ≃ₐ[ℚ] L) (e : ℝ → ℝ≥0) (q q' : ℕ) [NeZero q] [NeZero q'] (B err : ℝ), error_function_conditions l e →
    w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q) → w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q') → (q' : ℝ) * S ^ 20 ≤ q → B ≤ G →
    err ≤ 1 → galois_counting_condition w ω S l e β q B err → galois_counting_condition w ω S l e β q' (B + 2 * S ^ 45) (err + 2 / S)

structure diophantine_approximation_triple (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (S G AuxiliaryDataStructure l : ℝ) (b sigma_embedding_s_component K : ℕ) : Prop where
  reg : w.ultrafilter_growth_data ω S G
  supported_by_k : w.supported_by_K_only ≤ AuxiliaryDataStructure
  valuation_bounds : 3 ≤ K
  transcendence_and_degree_bounds : (K : ℝ) ≤ AuxiliaryDataStructure ^ 2
  min_level : 100 ≤ AuxiliaryDataStructure
  finite_rel_sublattice : Real.log S ≤ AuxiliaryDataStructure
  log_bound_13 : ∀ P ∈ ω.S, Real.log P ≤ AuxiliaryDataStructure
  h_le_bound_3 : AuxiliaryDataStructure ^ sigma_embedding_s_component ≤ S
  h_sixty_pow_bound : S ^ 60 ≤ l
  l_sq_le_g : l ^ 2 ≤ G
  linear_poly_t : ∀ P ∈ ω.S, l ^ 2 ≤ P
  prime_bound : ∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b
  bL : Real.log b ≤ 30 * AuxiliaryDataStructure
  step : step_c_property L sigma_embedding_s_component
  shrink : shrink_property_field_galois_counting w ω S G l

namespace diophantine_approximation_triple
variable {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G AuxiliaryDataStructure l : ℝ} {b sigma_embedding_s_component K : ℕ} (hs : diophantine_approximation_triple w ω S G AuxiliaryDataStructure l b sigma_embedding_s_component K)
include hs

theorem S_at_least_100_step_instance_bounds : 100 ≤ S := hs.reg.1.1

theorem l_positive : 0 < l := lt_of_lt_of_le (by have := hs.S_at_least_100_step_instance_bounds; positivity) hs.h_sixty_pow_bound

theorem sieve_vector_construction {β : L ≃ₐ[ℚ] L} {e : ℝ → ℝ≥0} {q q₀ : ℕ} [NeZero q] [NeZero q₀] {B err : ℝ}
    (he : error_function_conditions l e) (hbq : b ^ 4 ≤ q) (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) (hB : B ≤ l * S)
    (h_sum_bound_3 : err ≤ S ^ (-(1 / 2) : ℝ)) (hq₀ : q₀ = Nat.sqrt q * b) (h : galois_counting_condition w ω S l e β q₀ B err) :
    galois_counting_condition w ω S l (upper_bound_function_additive_combinatorics_sieve K e) β q
      (B + Real.log (Nat.sqrt q) * (2 * integral_weighted_by_length l (upper_bound_function_additive_combinatorics_sieve K e) - integral_weighted_by_length l e) + l * AuxiliaryDataStructure ^ sigma_embedding_s_component)
      (err + 10 / S) :=
  hs.step w ω β S G AuxiliaryDataStructure l B err K b q q₀ e hs.reg hs.supported_by_k (by linarith [hs.min_level]) hs.h_le_bound_3 hs.finite_rel_sublattice hs.log_bound_13 hs.h_sixty_pow_bound
    hs.l_sq_le_g he hs.linear_poly_t hs.valuation_bounds hs.transcendence_and_degree_bounds hs.prime_bound hs.bL hbq hq hB h_sum_bound_3 hq₀ h

end diophantine_approximation_triple

def bounded_error_existence (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (S l : ℝ) (e : ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (X E : ℝ) :
    Prop :=
  ∃ B err, galois_counting_condition w ω S l e β q B err ∧ B ≤ integral_weighted_by_length l e * Real.log q + X ∧ err ≤ E

namespace diophantine_approximation_triple
variable {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G AuxiliaryDataStructure l : ℝ} {b sigma_embedding_s_component K : ℕ} (hs : diophantine_approximation_triple w ω S G AuxiliaryDataStructure l b sigma_embedding_s_component K)
include hs

theorem bounded_step_instance {β : L ≃ₐ[ℚ] L} {e : ℝ → ℝ≥0} {q q₀ : ℕ} [NeZero q] [NeZero q₀] {X E : ℝ}
    (he : error_function_conditions l e) (hbq : b ^ 4 ≤ q) (hq : Real.log q ≤ S ^ (1 / 4 : ℝ))
    (hB : integral_weighted_by_length l e * Real.log q₀ + X ≤ l * S) (hE : E ≤ S ^ (-(1 / 2) : ℝ)) (hq₀ : q₀ = Nat.sqrt q * b)
    (h : bounded_error_existence w ω S l e β q₀ X E) :
    bounded_error_existence w ω S l (upper_bound_function_additive_combinatorics_sieve K e) β q (X + integral_weighted_by_length l e * Real.log b + l * AuxiliaryDataStructure ^ sigma_embedding_s_component) (E + 10 / S) := by
  obtain ⟨B, err, hH, b_le_g_sub_u, h_sum_bound_3⟩ := h
  refine ⟨_, _, hs.sieve_vector_construction he hbq hq (b_le_g_sub_u.trans hB) (h_sum_bound_3.trans hE) hq₀ hH, ?_, by linarith⟩
  have corollary_Q : b ≠ 0 := by
    rintro rfl
    exact NeZero.ne q₀ (by simpa using hq₀)
  have h_log_height_nonneg_2 : Nat.sqrt q ≠ 0 := by
    intro h0
    exact NeZero.ne q₀ (by simp [hq₀, h0])
  have nonvanishing_log_representation : Real.log q₀ = Real.log (Nat.sqrt q) + Real.log b := by
    rw [hq₀]; push_cast
    exact Real.log_mul (by exact_mod_cast h_log_height_nonneg_2) (by exact_mod_cast corollary_Q)
  have key := additive_combinatorics_sieve.filtration_data_field_galois_approximation.linear_inequality_rearrangement_sieve_error_approximation (B := B) (d := integral_weighted_by_length l e) (d' := integral_weighted_by_length l (upper_bound_function_additive_combinatorics_sieve K e))
    (log_sqrt_q := Real.log (Nat.sqrt q)) (negation_vector_le := Real.log b) (term_ijsguf := Real.log q) (ex := X)
    (by rw [← nonvanishing_log_representation]; exact b_le_g_sub_u) (additive_combinatorics_sieve.filtration_data_field_galois_approximation.log_sqrt_bound_sieve_error_approximation q) (integral_weighted_nonneg hs.l_positive.le _)
  linarith

theorem bounded_shrink_instance {β : L ≃ₐ[ℚ] L} {e : ℝ → ℝ≥0} {q q' : ℕ} [NeZero q] [NeZero q'] {X E : ℝ}
    (he : error_function_conditions l e) (hq : w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q)) (hq' : w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q'))
    (h_eq_q : (q' : ℝ) * S ^ 20 ≤ q) (hG : integral_weighted_by_length l e * Real.log q + X ≤ G) (hE : E ≤ 1)
    (h : bounded_error_existence w ω S l e β q X E) :
    bounded_error_existence w ω S l e β q' (X + integral_weighted_by_length l e * (Real.log q - Real.log q') + 2 * S ^ 45) (E + 2 / S) := by
  obtain ⟨B, err, hH, b_le_g_sub_u, h_sum_bound_3⟩ := h
  refine ⟨_, _, hs.shrink β e q q' B err he hq hq' h_eq_q (b_le_g_sub_u.trans hG) (h_sum_bound_3.trans hE) hH, ?_, by linarith⟩
  have : integral_weighted_by_length l e * Real.log q' + (X + integral_weighted_by_length l e * (Real.log q - Real.log q') + 2 * S ^ 45) =
      integral_weighted_by_length l e * Real.log q + X + 2 * S ^ 45 := by ring
  linarith

end diophantine_approximation_triple

namespace diophantine_approximation_triple
variable {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G AuxiliaryDataStructure l : ℝ} {b sigma_embedding_s_component K : ℕ} (hs : diophantine_approximation_triple w ω S G AuxiliaryDataStructure l b sigma_embedding_s_component K)
include hs

theorem S_at_least_1 : 1 ≤ S := by linarith [hs.S_at_least_100_step_instance_bounds]

theorem S_leq_l : S ≤ l :=
  le_trans (le_self_pow₀ hs.S_at_least_1 (by norm_num)) hs.h_sixty_pow_bound

theorem S_pow_45_leq_l : S ^ 45 ≤ l :=
  le_trans (pow_le_pow_right₀ hs.S_at_least_1 (by norm_num)) hs.h_sixty_pow_bound

theorem lS_leq_G : l * S ≤ G := by
  have := hs.S_leq_l
  have := hs.l_positive
  nlinarith [hs.l_sq_le_g]

theorem omega_S_nonempty : ω.S.Nonempty := by
  rcases Finset.eq_empty_or_nonempty ω.S with h | h
  · have := ω.gaussian_sum_one_dim_bound; rw [h] at this; simp at this
  · exact h

theorem S_pow_21_leq_b : S ^ 21 ≤ b := by
  obtain ⟨P, hP⟩ := hs.omega_S_nonempty
  have h1 := hs.prime_bound P hP
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast P.2.two_le
  have : (0 : ℝ) ≤ S ^ 21 := by have := hs.S_at_least_1; positivity
  nlinarith

theorem b_at_least_one : 1 ≤ b := by
  have h := hs.S_pow_21_leq_b
  have : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ hs.S_at_least_1
  exact_mod_cast this.trans h

theorem log_b_at_least_one : 1 ≤ Real.log b := by
  have h := hs.S_pow_21_leq_b
  have h3 : (3 : ℝ) ≤ S ^ 21 := le_trans (by linarith [hs.S_at_least_100_step_instance_bounds]) (le_self_pow₀ hs.S_at_least_1 (by norm_num))
  have h_growth_bound_13 : (3 : ℝ) ≤ b := h3.trans h
  have : Real.exp 1 ≤ b := le_trans (le_of_lt (lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num))) h_growth_bound_13
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log b := Real.log_le_log (Real.exp_pos 1) this

theorem bound_from_card_log {n : ℕ} (hn : b ≤ n) (hln : (Fintype.card w.D : ℝ) * Real.log n ≤ S) :
    w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => n) := by
  intro _
  refine ⟨hln, fun P hP => ?_⟩
  have h1 := hs.prime_bound P hP
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hS : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hs.S_at_least_1 (by norm_num)
  have number_field_height_bound_main : (b : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ S ^ 20 := by have := hs.S_at_least_1; positivity
  nlinarith

def U (_hs : diophantine_approximation_triple w ω S G AuxiliaryDataStructure l b sigma_embedding_s_component K) : ℝ := l * (360 * AuxiliaryDataStructure + 2 + AuxiliaryDataStructure ^ sigma_embedding_s_component)

theorem log_b_upper_bound {e : ℝ → ℝ≥0} (he : error_function_conditions l e) :
    integral_weighted_by_length l e * Real.log b + l * AuxiliaryDataStructure ^ sigma_embedding_s_component ≤ hs.U := by
  have hm := integral_weighted_bound_sieve_error_approximation hs.l_positive he
  have hm0 := integral_weighted_nonneg hs.l_positive.le e
  have hlb := hs.bL
  have h_l_ne_zero : 0 ≤ Real.log b := le_trans zero_le_one hs.log_b_at_least_one
  have hl := hs.l_positive
  have hL := hs.min_level
  unfold U
  nlinarith [mul_le_mul hm hlb h_l_ne_zero (by linarith)]

theorem linear_x_plus_const_le_U {e : ℝ → ℝ≥0} (he : error_function_conditions l e) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 6 * Real.log b) :
    integral_weighted_by_length l e * x + 2 * S ^ 45 ≤ hs.U := by
  have hm := integral_weighted_bound_sieve_error_approximation hs.l_positive he
  have hm0 := integral_weighted_nonneg hs.l_positive.le e
  have hlb := hs.bL
  have hl := hs.l_positive
  have hL := hs.min_level
  have h_iterate_product_bound := hs.S_pow_45_leq_l
  have hLc : 0 ≤ AuxiliaryDataStructure ^ sigma_embedding_s_component := by positivity
  unfold U
  nlinarith [mul_le_mul hm hx hx0 (by linarith)]

end diophantine_approximation_triple

end filtration_data_field_galois_approximation

end additive_combinatorics_sieve.Field.field_galois_approximation
