module
public import Proofs.field_galois_weight_data
public import Proofs.scaled_section_valuation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


structure matrix_step_function_data_structure (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] (N : ℕ) [NeZero N]
    (algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (C : Type) [Fintype C] [DecidableEq C] (p : transcendental_witness L) where
  signed_divisors : structured_data w sc g c σ₀ Unit witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C
  jacobian_u_bound_exp : w.full_approximation_property_field_sieve_construction c sc g
  c_ge_1000 : 1000 ≤ c
  F : Finset (𝓞 L)
  cur : main_construction_data_field_galois_approximation signed_divisors F
  lo : ℝ
  hi : ℝ
  lower_endpoint_bound : g.β ≤ lo
  lo_le : lo ≤ hi
  upper_bound_epsilon_bound_formulas_2 : hi ≤ g.β * sc.T ^ 2
  holds_for_small_eta : signed_divisors.parameter_conditions lo hi
  ratio : hi / lo ≤ Fintype.card C * (1 - 1 / sc.T)
  c₀ : C
  ul : C → 𝓞 L
  ul_c0_eq_zero : ul c₀ = 0
  card_eq : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C
  card_le : (Fintype.card C : ℝ) ≤ sc.T
  inj : Function.Injective fun v => p.1.ι (signed_divisors.τ • ul v)
  off : ∀ v v', signed_divisors.τ • ul v ≠ (cur.cN v' : 𝓞 L)
  abs_le_mul_height_one : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62
  ord : ∀ v q, (w.res p).integrated cur.D.prime_power_vanishing ((p.1.ι (signed_divisors.τ • ul v) : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) q ≤
    g.β ^ 2 * sc.T ^ 40

namespace matrix_step_function_data_structure

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {C : Type} [Fintype C] [DecidableEq C] {p : transcendental_witness L}
  (D : matrix_step_function_data_structure w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p)

abbrev Y : saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C (.inr ())) := D.signed_divisors.U (.inr ())

def def_height_bounds_and_constructions_2 : martingale_type_via_monotone_linear_growth (prime_field_construction p.1.P) (w.A.res p.1.P).M := (w.res p).enumerate_inl_index D.cur.D.prime_power_vanishing D.cur.k D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal

def scaled_y0 (v : C) : OnePoint (algebraic_closure_zmod p.1.P) := ((p.1.ι (D.signed_divisors.τ • D.ul v) : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P))

def def_height_bounds_and_constructions_4 (v : C) : saturation_set → uniform_ball w.D N := w.elementary_row_map 1 D.signed_divisors.X fun o => D.ul v * w.twisted_module_map 1 D.Y o

def def_height_bounds_and_constructions_5 : ℝ := ∑ τ', single_weight_integral_sum sc.n (D.signed_divisors.a (some (.inr ()), τ'))

def base_sum_none : ℝ := ∑ τ', single_weight_integral_sum sc.n (D.signed_divisors.a (none, τ'))

def extended_sum_with_sigma : ℝ := D.base_sum_none + ∑ γ : σ₀, ∑ τ', single_weight_integral_sum sc.n (D.signed_divisors.a (some (.inl γ), τ'))

def o (h_data : matrix_step_function_data_structure w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p) : ℝ := 20 * g.β * sc.T ^ (-20 : ℤ)

def tolerance_epsilon (h_data : matrix_step_function_data_structure w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p) : ℝ := 4 * sc.T ^ (-9 : ℤ)

variable {D}

abbrev is_eisenstein_conjugate {Γ : Type} (D : matrix_step_function_data_structure w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p) (Z : saturation_set → Γ) : (w.A.res p.1.P).M.F :=
  gamma_condition (w.A.res p.1.P) Z

end matrix_step_function_data_structure

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds
