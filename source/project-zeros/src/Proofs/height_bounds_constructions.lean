module
public import Proofs.main_construction_data
public import Proofs.scaled_section_valuation
public import Proofs.field_volume_ratio_bound
public import Proofs.diophantine_sieve_bounds
public import Proofs.geodesic_distance_log_bound
public import Proofs.quadratic_bound_field_sieve
public import Proofs.dot_product_eval_bound
public import Proofs.height_sq_proximity_bounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


structure lattice_search_data (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] (N : ℕ) [NeZero N]
    (reindexed_Q : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (reindexed_Q γ)] (C : Type) [Fintype C] [DecidableEq C] (p : place_type_measure_minkowski_constructions L) where
  theta_automorphic_forms : structured_data w sc g c σ₀ Unit witt_vector_root_data hp_decomp N reindexed_Q
  beta_T_bounds : w.full_approximation_property_field_sieve_construction c sc g
  c_ge_1000 : 1000 ≤ c
  F : Finset (𝓞 L)
  cur : main_construction_data_field_galois_approximation theta_automorphic_forms F
  lo : ℝ
  hi : ℝ
  lower_endpoint_bound : g.β ≤ lo
  lo_le : lo ≤ hi
  times_exp_le_beta_T_sq : hi ≤ g.β * sc.T ^ 2
  shift_join : theta_automorphic_forms.parameter_conditions lo hi
  ratio : hi / lo ≤ Fintype.card C * (1 - 1 / sc.T)
  c₀ : C
  ul : C → 𝓞 L
  ul_c0_eq_zero : ul c₀ = 0
  card_eq : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C
  card_le : (Fintype.card C : ℝ) ≤ sc.T
  inj : Function.Injective fun v => p.1.ι (theta_automorphic_forms.τ • ul v)
  off : ∀ v v', theta_automorphic_forms.τ • ul v ≠ (cur.cN v' : 𝓞 L)
  house_bound_by_infinite_places_place_valuation_product_bounds : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62
  ord : ∀ v q, (w.res p).integrated cur.D.mk_step_function_data ((p.1.ι (theta_automorphic_forms.τ • ul v) : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) q ≤
    g.β ^ 2 * sc.T ^ 40

namespace lattice_search_data

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {p : place_type_measure_minkowski_constructions L}
  (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C p)

abbrev Y : product_finite_type → vec_mod_q w.D (reindexed_Q (.inr ())) := D.theta_automorphic_forms.U (.inr ())

def def_height_bounds_and_constructions_2 : martingale_type_via_monotone_linear_growth (prime_field_construction p.1.P) (w.A.res p.1.P).M := (w.res p).scaled_section_scaled_section_coefficient_bounds D.cur.D.mk_step_function_data D.cur.k D.theta_automorphic_forms.scaled_power_matrix.toNNReal

def def_height_bounds_and_constructions_3 (v : C) : OnePoint (algebraic_closure_zmod p.1.P) := ((p.1.ι (D.theta_automorphic_forms.τ • D.ul v) : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P))

def def_height_bounds_and_constructions_4 (v : C) : product_finite_type → vec_mod_q w.D N := w.elementary_row_map 1 D.theta_automorphic_forms.X fun o => D.ul v * w.twisted_module_map 1 D.Y o

def def_height_bounds_and_constructions_5 : ℝ := ∑ τ', single_weight_integral_sum sc.n (D.theta_automorphic_forms.a (some (.inr ()), τ'))

def base_sum_none : ℝ := ∑ τ', single_weight_integral_sum sc.n (D.theta_automorphic_forms.a (none, τ'))

def extended_sum_with_sigma : ℝ := D.base_sum_none + ∑ γ : σ₀, ∑ τ', single_weight_integral_sum sc.n (D.theta_automorphic_forms.a (some (.inl γ), τ'))

def o (h_data : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C p) : ℝ := 20 * g.β * sc.T ^ (-20 : ℤ)

def tolerance_epsilon (h_data : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C p) : ℝ := 4 * sc.T ^ (-9 : ℤ)

def data_copy : field_sieve_quadratic_bounds.matrix_step_function_data_structure w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C p := { D with }

variable {D}

abbrev field_access {Γ : Type} (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C p) (Z : product_finite_type → Γ) : (w.A.res p.1.P).M.F :=
  kernel_quotient_path_construction (w.A.res p.1.P) Z

variable (D)

theorem property_2 : D.def_height_bounds_and_constructions_2.martingale_integrable :=
  (w.res p).scaled_section_has_property D.cur.D.mk_step_function_data D.cur.k D.theta_automorphic_forms.scaled_power_matrix.toNNReal

theorem t_minus_o_le_height_diff (t : ℝ≥0) (height_eq_one_when_in_ring : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.def_height_bounds_and_constructions_5 - D.o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (t • D.field_access D.Y) D.def_height_bounds_and_constructions_2 - D.def_height_bounds_and_constructions_2.sup_value :=
  D.data_copy.t_minus_o_le_height_diff t height_eq_one_when_in_ring ht ht'

theorem scaled_bound_for_vertex_map (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.extended_sum_with_sigma - D.o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (D.def_height_bounds_and_constructions_3 v) (t • D.field_access fun o => (D.def_height_bounds_and_constructions_4 v o, D.theta_automorphic_forms.T₀ o)) D.def_height_bounds_and_constructions_2 :=
  D.data_copy.scaled_bound_for_vertex_map v t ht

theorem ergodic_avg_zero (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.base_sum_none - D.o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (t • D.field_access D.theta_automorphic_forms.X) D.def_height_bounds_and_constructions_2 :=
  D.data_copy.ergodic_avg_zero t ht

theorem height_upper_bound_zero (t : ℝ≥0) (height_eq_one_when_in_ring : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    -D.o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (t • D.field_access D.theta_automorphic_forms.X) D.def_height_bounds_and_constructions_2 - D.def_height_bounds_and_constructions_2.sup_value :=
  D.data_copy.height_upper_bound_zero t height_eq_one_when_in_ring ht ht'

theorem distance_bound_via_v (u : 𝓞 L) (hu : ∀ v', D.theta_automorphic_forms.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.theta_automorphic_forms.τ • u) = p.1.ι (D.theta_automorphic_forms.τ • D.ul v)) (V₀ : product_finite_type → 𝓞 L) (v_bound_2 : Loc V₀)
    (hpr : probability_x (fun o => V₀ o ≠ D.theta_automorphic_forms.V none o + u * D.theta_automorphic_forms.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.good_reduction_element sc D.theta_automorphic_forms.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.theta_automorphic_forms.U γ)) x) :
    dist (D.def_height_bounds_and_constructions_2.support_pair (D.def_height_bounds_and_constructions_3 v)) (w.field_map p x) ≤ D.tolerance_epsilon :=
  D.data_copy.distance_bound_via_v u hu hh v huv V₀ v_bound_2 hpr x hx

theorem height_inequality_scaled (u : 𝓞 L) (hu : ∀ v', D.theta_automorphic_forms.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.theta_automorphic_forms.τ • u) = p.1.ι (D.theta_automorphic_forms.τ • D.ul v)) (V₀ : product_finite_type → 𝓞 L) (v_bound_2 : Loc V₀)
    (hpr : probability_x (fun o => V₀ o ≠ D.theta_automorphic_forms.V none o + u * D.theta_automorphic_forms.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.good_reduction_element sc D.theta_automorphic_forms.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.theta_automorphic_forms.U γ)) x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.theta_automorphic_forms.scaled_power_matrix) :
    t * norm_from_origin (w.field_map p x) ^ 2 - t * (norm_from_origin (w.field_map p x) + 1) * sc.T ^ (-8 : ℤ) ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (D.def_height_bounds_and_constructions_3 v) (t • w.field_map p x) D.def_height_bounds_and_constructions_2 :=
  D.data_copy.height_inequality_scaled u hu hh v huv V₀ v_bound_2 hpr x hx t ht

theorem root_lower_bound (B : partition_block) (hB : B.Is fun o => (D.theta_automorphic_forms.X o, D.theta_automorphic_forms.T₀ o, D.Y o)) :
    -(D.extended_sum_with_sigma + D.def_height_bounds_and_constructions_5) - D.o / (g.β * sc.T ^ 2) ≤
      inner_product_form D.def_height_bounds_and_constructions_2 (martingale_type_via_monotone_linear_growth.c_of_sub_eval (prime_field_construction p.1.P) (w.field_map p (B.tag_negate w.W))) :=
  D.data_copy.root_lower_bound B hB

theorem error_bound_ratio : D.def_height_bounds_and_constructions_2.sup_value ≤ (D.cur.k * D.theta_automorphic_forms.D₁ + D.cur.err) / (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix) := by
  have hA : 0 ≤ D.theta_automorphic_forms.scaled_power_matrix := le_trans g.beta_pos_x.le D.theta_automorphic_forms.beta_le_complexity
  have h1 := (w.res p).volume_ratio_bound D.cur.D.mk_step_function_data D.cur.k D.theta_automorphic_forms.scaled_power_matrix.toNNReal
  rw [Real.coe_toNNReal _ hA] at h1
  exact h1.trans (div_le_div_of_nonneg_right D.cur.error_bound_ratio (by positivity))

theorem height_squared_inequality (u : 𝓞 L) (hu : ∀ v', D.theta_automorphic_forms.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : product_finite_type → 𝓞 L) (v_bound_2 : Loc V₀)
    (hpr : probability_x (fun o => V₀ o ≠ D.theta_automorphic_forms.V none o + u * D.theta_automorphic_forms.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.good_reduction_element sc D.theta_automorphic_forms.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.theta_automorphic_forms.U γ)) x) :
    norm_from_origin D.def_height_bounds_and_constructions_2 ^ 2 ≤ norm_from_origin (w.field_map p x) ^ 2 + (norm_from_origin (w.field_map p x) + 1) * sc.T ^ (-8 : ℤ) :=
  D.data_copy.height_squared_inequality u hu hh V₀ v_bound_2 hpr x hx

theorem height_bound_with_swap (x : w.W.M.F)
    (hx : w.good_reduction_element sc (D.theta_automorphic_forms.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.theta_automorphic_forms.τ) (some (.inr ()), D.theta_automorphic_forms.τ)) D.theta_automorphic_forms.V x) :
    norm_from_origin D.def_height_bounds_and_constructions_2 ^ 2 ≤ norm_from_origin (w.field_map p x) ^ 2 + (norm_from_origin (w.field_map p x) + 1) * sc.T ^ (-8 : ℤ) :=
  D.data_copy.height_bound_with_swap x hx

end lattice_search_data

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
