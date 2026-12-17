module
public import Proofs.field_galois_weight_data
public import Proofs.scaled_section_valuation
public import Proofs.field_volume_ratio_bound
public import Proofs.field_sieve_approximation
public import Proofs.geodesic_distance_bound
public import Proofs.quadratic_bound_divisor
public import Proofs.dot_product_bound
public import Proofs.height_sq_proximity_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


structure field_construction_data_main_existence_theorem_3 (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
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

namespace field_construction_data_main_existence_theorem_3

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {C : Type} [Fintype C] [DecidableEq C] {p : transcendental_witness L}
  (D : field_construction_data_main_existence_theorem_3 w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p)

abbrev Y : saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C (.inr ())) := D.signed_divisors.U (.inr ())

def def_height_bounds_and_constructions_2 : martingale_type_via_monotone_linear_growth (prime_field_construction p.1.P) (w.A.res p.1.P).M := (w.res p).enumerate_inl_index D.cur.D.prime_power_vanishing D.cur.k D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal

def scaled_y0 (v : C) : OnePoint (algebraic_closure_zmod p.1.P) := ((p.1.ι (D.signed_divisors.τ • D.ul v) : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P))

def def_height_bounds_and_constructions_4 (v : C) : saturation_set → uniform_ball w.D N := w.elementary_row_map 1 D.signed_divisors.X fun o => D.ul v * w.twisted_module_map 1 D.Y o

def def_height_bounds_and_constructions_5 : ℝ := ∑ τ', single_weight_integral_sum sc.n (D.signed_divisors.a (some (.inr ()), τ'))

def base_sum_none : ℝ := ∑ τ', single_weight_integral_sum sc.n (D.signed_divisors.a (none, τ'))

def extended_sum_with_sigma : ℝ := D.base_sum_none + ∑ γ : σ₀, ∑ τ', single_weight_integral_sum sc.n (D.signed_divisors.a (some (.inl γ), τ'))

def o (h_data : field_construction_data_main_existence_theorem_3 w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p) : ℝ := 20 * g.β * sc.T ^ (-20 : ℤ)

def tolerance_epsilon (h_data : field_construction_data_main_existence_theorem_3 w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p) : ℝ := 4 * sc.T ^ (-9 : ℤ)

def data_copy : field_sieve_quadratic_bounds.matrix_step_function_data_structure w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p := { D with }

variable {D}

abbrev is_eisenstein_conjugate {Γ : Type} (D : field_construction_data_main_existence_theorem_3 w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p) (Z : saturation_set → Γ) : (w.A.res p.1.P).M.F :=
  gamma_condition (w.A.res p.1.P) Z

variable (D)

theorem property_2 : D.def_height_bounds_and_constructions_2.martingale_integrable :=
  (w.res p).scaled_section_has_property D.cur.D.prime_power_vanishing D.cur.k D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal

theorem lower_bound_scaled_distance (t : ℝ≥0) (main_hypothesis_bundle_instance : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.def_height_bounds_and_constructions_5 - D.o ≤ martingale_type_via_monotone_linear_growth.derivation_image OnePoint.infty (t • D.is_eisenstein_conjugate D.Y) D.def_height_bounds_and_constructions_2 - D.def_height_bounds_and_constructions_2.digit_weighted_with_piecewise_gamma :=
  D.data_copy.lower_bound_scaled_distance t main_hypothesis_bundle_instance ht ht'

theorem height_lower_bound_finite_v (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.extended_sum_with_sigma - D.o ≤ martingale_type_via_monotone_linear_growth.derivation_image (D.scaled_y0 v) (t • D.is_eisenstein_conjugate fun o => (D.def_height_bounds_and_constructions_4 v o, D.signed_divisors.T₀ o)) D.def_height_bounds_and_constructions_2 :=
  D.data_copy.height_lower_bound_finite_v v t ht

theorem ergodic_avg_zero (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.base_sum_none - D.o ≤ martingale_type_via_monotone_linear_growth.derivation_image ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (t • D.is_eisenstein_conjugate D.signed_divisors.X) D.def_height_bounds_and_constructions_2 :=
  D.data_copy.ergodic_avg_zero t ht

theorem height_upper_bound_zero (t : ℝ≥0) (main_hypothesis_bundle_instance : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    -D.o ≤ martingale_type_via_monotone_linear_growth.derivation_image ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (t • D.is_eisenstein_conjugate D.signed_divisors.X) D.def_height_bounds_and_constructions_2 - D.def_height_bounds_and_constructions_2.digit_weighted_with_piecewise_gamma :=
  D.data_copy.height_upper_bound_zero t main_hypothesis_bundle_instance ht ht'

theorem distance_bound_under_locality_conditions (u : 𝓞 L) (hu : ∀ v', D.signed_divisors.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.signed_divisors.τ • u) = p.1.ι (D.signed_divisors.τ • D.ul v)) (V₀ : saturation_set → 𝓞 L) (v_bound : Loc V₀)
    (hpr : probability_x (fun o => V₀ o ≠ D.signed_divisors.V none o + u * D.signed_divisors.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.good_reduction_element sc D.signed_divisors.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.signed_divisors.U γ)) x) :
    dist (D.def_height_bounds_and_constructions_2.box_sum_over_finite_set (D.scaled_y0 v)) (w.field_map p x) ≤ D.tolerance_epsilon :=
  D.data_copy.distance_bound_under_locality_conditions u hu hh v huv V₀ v_bound hpr x hx

theorem height_inequality_scaled (u : 𝓞 L) (hu : ∀ v', D.signed_divisors.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.signed_divisors.τ • u) = p.1.ι (D.signed_divisors.τ • D.ul v)) (V₀ : saturation_set → 𝓞 L) (v_bound : Loc V₀)
    (hpr : probability_x (fun o => V₀ o ≠ D.signed_divisors.V none o + u * D.signed_divisors.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.good_reduction_element sc D.signed_divisors.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.signed_divisors.U γ)) x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) :
    t * p_adic_norm_formula (w.field_map p x) ^ 2 - t * (p_adic_norm_formula (w.field_map p x) + 1) * sc.T ^ (-8 : ℤ) ≤ martingale_type_via_monotone_linear_growth.derivation_image (D.scaled_y0 v) (t • w.field_map p x) D.def_height_bounds_and_constructions_2 :=
  D.data_copy.height_inequality_scaled u hu hh v huv V₀ v_bound hpr x hx t ht

theorem height_lower_bound_via_basis (B : partition_block) (hB : B.Is fun o => (D.signed_divisors.X o, D.signed_divisors.T₀ o, D.Y o)) :
    -(D.extended_sum_with_sigma + D.def_height_bounds_and_constructions_5) - D.o / (g.β * sc.T ^ 2) ≤
      fin_sum_inclusion D.def_height_bounds_and_constructions_2 (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (prime_field_construction p.1.P) (w.field_map p (B.neg_2 w.W))) :=
  D.data_copy.height_lower_bound_via_basis B hB

theorem minpoly_degree_le_dim : D.def_height_bounds_and_constructions_2.digit_weighted_with_piecewise_gamma ≤ (D.cur.k * D.signed_divisors.D₁ + D.cur.err) / (D.cur.k * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) := by
  have hA : 0 ≤ D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := le_trans g.beta_pos_x.le D.signed_divisors.beta_le_complexity
  have h1 := (w.res p).volume_ratio_bound D.cur.D.prime_power_vanishing D.cur.k D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal
  rw [Real.coe_toNNReal _ hA] at h1
  exact h1.trans (div_le_div_of_nonneg_right D.cur.minpoly_degree_le_dim (by positivity))

theorem height_squared_inequality (u : 𝓞 L) (hu : ∀ v', D.signed_divisors.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : saturation_set → 𝓞 L) (v_bound : Loc V₀)
    (hpr : probability_x (fun o => V₀ o ≠ D.signed_divisors.V none o + u * D.signed_divisors.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.good_reduction_element sc D.signed_divisors.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.signed_divisors.U γ)) x) :
    p_adic_norm_formula D.def_height_bounds_and_constructions_2 ^ 2 ≤ p_adic_norm_formula (w.field_map p x) ^ 2 + (p_adic_norm_formula (w.field_map p x) + 1) * sc.T ^ (-8 : ℤ) :=
  D.data_copy.height_squared_inequality u hu hh V₀ v_bound hpr x hx

theorem height_bound_under_swap (x : w.W.M.F)
    (hx : w.good_reduction_element sc (D.signed_divisors.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.signed_divisors.τ) (some (.inr ()), D.signed_divisors.τ)) D.signed_divisors.V x) :
    p_adic_norm_formula D.def_height_bounds_and_constructions_2 ^ 2 ≤ p_adic_norm_formula (w.field_map p x) ^ 2 + (p_adic_norm_formula (w.field_map p x) + 1) * sc.T ^ (-8 : ℤ) :=
  D.data_copy.height_bound_under_swap x hx

end field_construction_data_main_existence_theorem_3

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
