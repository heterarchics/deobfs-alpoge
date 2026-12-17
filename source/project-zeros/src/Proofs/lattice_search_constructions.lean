module
public import Proofs.height_function_structure
public import Proofs.main_construction_data
public import Proofs.scaled_section_valuation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure lattice_search_data (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] (N : ℕ) [NeZero N]
    (reindexed_Q : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (reindexed_Q γ)] (C : Type) [Fintype C] [DecidableEq C] {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L}
    (S : dense_embedding_data w.tomasking_structure cp p) where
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
  ord : ∀ v q, S.res.integrated cur.D.mk_step_function_data ((p.1.ι (theta_automorphic_forms.τ • ul v) : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) q ≤
    g.β ^ 2 * sc.T ^ 40

namespace lattice_search_data

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L}
  {S : dense_embedding_data w.tomasking_structure cp p} (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S)

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L}
  {S : dense_embedding_data w.tomasking_structure cp p} (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S)

abbrev Y : product_finite_type → vec_mod_q w.D (reindexed_Q (.inr ())) := D.theta_automorphic_forms.U (.inr ())

def def_height_bounds_and_constructions_2 : martingale_type_via_monotone_linear_growth (prime_field_construction p.1.P) S.R := S.res.scaled_section_scaled_section_coefficient_bounds D.cur.D.mk_step_function_data D.cur.k D.theta_automorphic_forms.scaled_power_matrix.toNNReal

def def_height_bounds_and_constructions_3 (v : C) : OnePoint (algebraic_closure_zmod p.1.P) := ((p.1.ι (D.theta_automorphic_forms.τ • D.ul v) : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P))

def def_height_bounds_and_constructions_4 (v : C) : product_finite_type → vec_mod_q w.D N := w.elementary_row_map 1 D.theta_automorphic_forms.X fun o => D.ul v * w.twisted_module_map 1 D.Y o

def def_height_bounds_and_constructions_5 : ℝ := ∑ τ', single_weight_integral_sum sc.n (D.theta_automorphic_forms.a (some (.inr ()), τ'))

def base_sum_none : ℝ := ∑ τ', single_weight_integral_sum sc.n (D.theta_automorphic_forms.a (none, τ'))

def extended_sum_with_sigma : ℝ := D.base_sum_none + ∑ γ : σ₀, ∑ τ', single_weight_integral_sum sc.n (D.theta_automorphic_forms.a (some (.inl γ), τ'))

def o (h_data : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S) : ℝ := 20 * g.β * sc.T ^ (-20 : ℤ)

def tolerance_epsilon (h_data : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S) : ℝ := 4 * sc.T ^ (-9 : ℤ)

variable {D}

abbrev field_access {Γ : Type} (h_data : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S) (Z : product_finite_type → Γ) : S.R.F := S.field_access Z

variable (D)

theorem property_2 : D.def_height_bounds_and_constructions_2.martingale_integrable :=
  S.res.scaled_section_has_property D.cur.D.mk_step_function_data D.cur.k D.theta_automorphic_forms.scaled_power_matrix.toNNReal

end lattice_search_data

end spectral_character_approximation.lattice_approximation_and_height_bounds
