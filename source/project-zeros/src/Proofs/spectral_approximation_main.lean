module

public import Proofs.automorphism_energy
public import Proofs.height_function_structure
public import Proofs.basis_repr_zmod_quotient

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def pair_set_spectral_character_approximation {w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ} (ℛ : sieve_data_structure_spectral_character_approximation w sc c B) (g : Parameters) :
    Set (w.W.M.F × w.W.M.F) :=
  {y | ∃ (m q : ℕ) (_ : NeZero q) (a a' : bounded_measurable_function L) (X : product_finite_type → vec_mod_q w.D q), 1 ≤ m ∧ m ≤ sc.n ∧
    bounded_measurable_function.is_pull_family g m a ∧ bounded_measurable_function.is_pull_family g m a' ∧ is_admissible_packing w sc m q ∧ uniform_random_variable X ∧ y = (ℛ.sieve_map_definition a q X, ℛ.sieve_map_definition a' q X)}

structure main_structure_spectral_character_approximation (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] where
  w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L
  sc : sieve_parameter_context
  B : ℝ
  nat_matrix_to_real : ℕ
  ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B
  Z : ℝ
  lower_bound_z : 100 ≤ Z
  bound_le_S : w.supported_by_K_only ^ 10 ≤ Z
  z_le_sc_n : Z ≤ sc.n
  log_bound_sqrt : Real.log sc.lo ≤ Real.sqrt Z
  h_log_bound_2 : Real.log sc.Y ≤ Real.sqrt Z
  p : place_type_measure_minkowski_constructions L
  lower_bound_on_M : 5 ≤ (p.1.P : ℕ)
  pow_le : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ Z
  dual_pair_condition_orthogonal_partial_sums_bilinear_forms : L ≃ₐ[ℚ] L
  frob : ∀ a : 𝓞 L, p.1.ι (dual_pair_condition_orthogonal_partial_sums_bilinear_forms • a) = p.1.ι a ^ (p.1.P : ℕ)
  g : Parameters
  beta_T_bounds : w.full_approximation_property_field_sieve_construction nat_matrix_to_real sc g
  beta_times_t_le_b_2 : g.β * sc.T ≤ B
  lower_monotone_in_level : (g.K : ℝ) ≤ Z
  exp_neg_keta_le_three_pow : Real.exp (g.K * g.η) ≤ Z
  N₁ : ℕ
  m₁ : ℕ
  alg_closure_zmod_p_unitary_approximation_setup : ℕ
  h_n1_lower_bound : 2 ≤ N₁
  m_one_ge_one : 1 ≤ m₁
  m1_le_closure : m₁ ≤ alg_closure_zmod_p_unitary_approximation_setup
  eta_lower_bound : (N₁ : ℝ) * g.η ≤ 1 / 50
  eta_decay_rate : (N₁ : ℝ) * m₁ * g.η = Real.log (p.1.P : ℕ)
  frame_K_transformation : g.K = N₁ * alg_closure_zmod_p_unitary_approximation_setup
  υ : ℕ
  sc_lo_sq_bound : sc.lo ^ 2 ≤ ((p.1.P : ℕ) : ℝ) ^ υ
  h_pow_le_mul_lo_sq : ((p.1.P : ℕ) : ℝ) ^ υ ≤ (p.1.P : ℕ) * sc.lo ^ 2
  cp : ext_group_action_structure w.toExt
  S : dense_embedding_data w.tomasking_structure cp p
  γ : ℝ
  gamma_pos_x : 0 < γ
  indep : Indep S (pair_set_spectral_character_approximation ℛ g) (g.β * Z).toNNReal sc.T γ

namespace main_structure_spectral_character_approximation
variable (E : main_structure_spectral_character_approximation L)

abbrev P : ℕ := (E.p.1.P : ℕ)

def valid_encoding_structure_conditional_midpoint_protocol (c : ℕ) : Prop := c ≤ E.nat_matrix_to_real ∧ E.Z ^ c ≤ E.sc.T ∧ E.γ ≤ (E.sc.T ^ c)⁻¹

theorem valid_encoding_structure_conditional_midpoint_protocol.mono {E : main_structure_spectral_character_approximation L} {c c' : ℕ} (hc : c' ≤ c) (h : E.valid_encoding_structure_conditional_midpoint_protocol c) : E.valid_encoding_structure_conditional_midpoint_protocol c' := by
  obtain ⟨h1, h2, h3⟩ := h
  have one_point_weighted_sum_probabilistic_independence_bounds : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  refine ⟨le_trans hc h1, le_trans (pow_le_pow_right₀ one_point_weighted_sum_probabilistic_independence_bounds hc) h2, le_trans h3 ?_⟩
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hT) _) (pow_le_pow_right₀ hT hc)

def A : ℝ≥0 := (E.g.β * E.Z).toNNReal

def Υ : ℕ := E.P ^ E.υ

instance upsilon_ne_zero : NeZero E.Υ := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def top : ℕ := E.P ^ ⌈E.Z ^ 5⌉₊

instance top_ne_zero_x : NeZero E.top := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def good_norm_condition (m r q : ℕ) : Prop :=
  E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ q ∧ E.P ^ r * E.Υ ^ 2 ≤ q ∧ (q * E.Υ ≤ E.top ∨ q = E.top)

def lift_to_power (r : ℕ) {q : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) : product_finite_type → vec_mod_q E.w.D (E.P ^ r) :=
  fun o => basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ r) (E.w.twisted_module_map 1 X o)

abbrev eval_S (a : bounded_measurable_function L) (q : ℕ) [NeZero q] (X : product_finite_type → vec_mod_q E.w.D q) : E.S.R.F := E.S.residual_map (E.ℛ.sieve_map_definition a q X)

def closeness_condition (m r : ℕ) (δ : ℝ) (a : bounded_measurable_function L) : Prop :=
  ∀ (q q' : ℕ) [NeZero q] [NeZero q'] (X : product_finite_type → vec_mod_q E.w.D q) (X' : product_finite_type → vec_mod_q E.w.D q'),
    E.good_norm_condition m r q → E.good_norm_condition m r q' → uniform_random_variable X → uniform_random_variable X' →
    probability_x (fun o => E.lift_to_power r X o ≠ E.lift_to_power r X' o) ≤ E.sc.τ / 8 → dist (E.eval_S a q X) (E.eval_S a q' X') ≤ δ

def complement_power (r : ℕ) : ℕ := E.P ^ (⌈E.Z ^ 5⌉₊ - r)

instance complement_power_ne_zero (r : ℕ) : NeZero (E.complement_power r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def lift_top_mod_p_pow_r (r : ℕ) (X : product_finite_type → vec_mod_q E.w.D E.top) (H : product_finite_type → vec_mod_q E.w.D (E.complement_power r)) : product_finite_type → vec_mod_q E.w.D E.top :=
  fun o j => (((E.lift_to_power r X o j).val + E.P ^ r * (H o j).val : ℕ) : ZMod E.top)

def add_mod_q {q q' : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (Y : product_finite_type → vec_mod_q E.w.D q') : product_finite_type → vec_mod_q E.w.D q :=
  fun ω j => X ω j + (((Y ω j).val : ℕ) : ZMod q)

def lift_mod_n (r : ℕ) {q q'' : ℕ} (Y : product_finite_type → vec_mod_q E.w.D q) (H : product_finite_type → vec_mod_q E.w.D q'') (N : ℕ) : product_finite_type → vec_mod_q E.w.D N :=
  fun ω j => (((E.lift_to_power r Y ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod N)

def approximation_property_diophantine_approximation_main_10 (m r : ℕ) (δ : ℝ) (a : bounded_measurable_function L) : Prop :=
  E.good_norm_condition m r E.top → ∀ (X : product_finite_type → vec_mod_q E.w.D E.top) (H : product_finite_type → vec_mod_q E.w.D (E.complement_power r)),
    uniform_random_variable (fun o => (X o, H o)) → dist (E.eval_S a E.top X) (E.eval_S a E.top (E.lift_top_mod_p_pow_r r X H)) ≤ δ

def index_block (j : ℕ) : Finset ℕ := Finset.Ico (j * E.N₁) ((j + 1) * E.N₁ - 1)

def union_of_sets_for_block (j : ℕ) : Set ℝ := ⋃ t ∈ E.index_block j, E.g.pairing_map t

def exponential_threshold_diophantine_approximation_main_10 (j : ℕ) : ℝ := E.g.β * Real.exp (j * E.N₁ * E.g.η)

def eta_times_n1_minus_one : ℝ := ((E.N₁ : ℝ) - 1) * E.g.η

def galois_action_shift (x : (L ≃ₐ[ℚ] L) × ℕ) : (L ≃ₐ[ℚ] L) × ℕ :=
  (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms⁻¹ ^ ((E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) / E.m₁) * x.1, x.2 + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) / E.m₁ * E.m₁)

abbrev quotient_valid_sections (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℕ

def mk_word (f : quotient_valid_sections L) : bounded_measurable_function L := fun τ k μ =>
  ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, if k < f τ j then (E.union_of_sets_for_block j).indicator 1 μ else 0

abbrev weight_function_type (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℕ → ℝ≥0

def weighted_step_function (v : weight_function_type L) : bounded_measurable_function L := fun τ k μ =>
  ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, v τ j k * (E.union_of_sets_for_block j).indicator 1 μ

open Classical in
def bounded_increment_path (m r : ℕ) (F : ℕ → quotient_valid_sections L) : Prop :=
  F 0 = 0 ∧ (∀ i < r, ∃ τ j, j < E.alg_closure_zmod_p_unitary_approximation_setup ∧
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j (F i τ j + 1))) ∧
    ∀ i ≤ r, ∀ τ j, F i τ j ≤ m

def filtration_data_field_galois_approximation (m r : ℕ) (f : quotient_valid_sections L) : Prop := ∃ F : ℕ → quotient_valid_sections L, E.bounded_increment_path m r F ∧ F r = f

def total_index_sum (f : quotient_valid_sections L) : ℕ := ∑ τ, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, f τ j

def distinct_indexed_pairs (f f' : quotient_valid_sections L) : Prop :=
  ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.alg_closure_zmod_p_unitary_approximation_setup → y.2 < E.alg_closure_zmod_p_unitary_approximation_setup → f x.1 x.2 ≠ 0 → f' y.1 y.2 ≠ 0 → E.galois_action_shift x ≠ E.galois_action_shift y

open Classical in
def product_of_G : Finset ((L ≃ₐ[ℚ] L) × ℕ) := (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).image E.galois_action_shift

open Classical in
def fiber_sum (f : quotient_valid_sections L) (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ :=
  ∑ x ∈ (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun x => E.galois_action_shift x = V), f x.1 x.2

open Classical in
def fiber_restriction (v : weight_function_type L) (V : (L ≃ₐ[ℚ] L) × ℕ) : weight_function_type L :=
  fun τ j k => if E.galois_action_shift (τ, j) = V then v τ j k else 0

def option_matrix (μ : Type) [DecidableEq μ] : Matrix (Option μ) (Option μ) ℤ :=
  fun i j => if i = j ∨ (i ≠ none ∧ j = none) then 1 else 0

def matrix_transformed_family {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q : ι → ℕ} (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) :
    ι → product_finite_type → vec_mod_q E.w.D (E.P ^ r) :=
  fun i ω => ∑ j, G i j • E.lift_to_power r (X j) ω

def parameter_size_constraints_complexity_degree_bounds (m : ℕ) (a : bounded_measurable_function L) (q : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ E.sc.n ∧ (m : ℝ) ≤ E.Z ∧ bounded_measurable_function.is_pull_family E.g m a ∧ is_admissible_packing E.w E.sc m q

def stewart_theorem_identity (z : E.w.W.M.F) : Prop := choice_admissibility E.w.toExt E.sc.T z ∧ approximable_within_error E.w.toExt E.sc.T (E.sc.T ^ 2)⁻¹ z

def family_independence {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ} [∀ i, NeZero (q i)]
    (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) : Prop :=
  uniform_random_variable (fun o i => X i o)

def product_construction_diophantine_approximation_main_10 {ν : Type} [Fintype ν] (a : ν → bounded_measurable_function L) (q : ν → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) : E.w.W.M.F :=
  span_of_finset_pairwise Finset.univ fun i => E.ℛ.sieve_map_definition (a i) (q i) (X i)

def pairwise_inner_product {ι : Type} [Fintype ι] (F F' : ℕ → quotient_valid_sections L) (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) : ℝ :=
  inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q X))

end main_structure_spectral_character_approximation

end spectral_character_approximation
