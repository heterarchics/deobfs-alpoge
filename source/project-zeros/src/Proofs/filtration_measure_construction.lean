module

public import Proofs.weighted_sum_truncation
public import Proofs.norm_recurrence_modular_split
public import Proofs.galois_field_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical

variable (E : main_structure_spectral_character_approximation L)

def single_automorphism_measure (τ : L ≃ₐ[ℚ] L) (i : ℕ) (s : ℕ → ℝ) : bounded_measurable_function L :=
  fun τ' k μ => if τ' = τ then (s k).toNNReal * (E.union_of_sets_for_block i).indicator 1 μ else 0

structure filtration_data_diophantine_approximation_main_10 where
  m : ℕ
  m' : ℕ
  r : ℕ
  σ : ℕ → ℝ
  α : ℕ → ℝ
  τ : L ≃ₐ[ℚ] L
  i : ℕ
  v : weight_function_type L
  S : modular_action_structure.modular_frame_parameters.parameter_structure_modular_frame_parameters
  X : modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters S E.w.D
  m_ge_one : 1 ≤ m
  m_leq_D_n : m ≤ m'
  r_le : r ≤ m'
  m_le_z_2 : (m' : ℝ) ≤ E.Z
  m_le_sc_n : m' ≤ E.sc.n
  relfinrank_bounded_by_prime : i < E.alg_closure_zmod_p_unitary_approximation_setup
  sigma_antitone : Antitone σ
  filtration_bound : ∀ j, σ j ≤ E.g.β * E.Z
  flow_inv_invariant : ∀ j, r ≤ j → σ j = 0
  alpha_vanishes : ∀ j, r ≤ j → α j = 0
  kappa_alpha_le_one : ∀ j, α j ≤ σ j
  alpha_gap_condition : ∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.exponential_threshold_diophantine_approximation_main_10 i)
  theta_projection_eigenvalue : S.P = E.P
  eq_4_x : S.υ = E.υ
  r_eq : S.r = r
  existence_of_threshold_c_top : E.parameter_size_constraints_complexity_degree_bounds m (E.weighted_step_function v) (S.N 0)
  h_param_constraint : E.parameter_size_constraints_complexity_degree_bounds m (E.weighted_step_function v) S.Ω
  adm : ∀ j ≤ r, is_admissible_packing E.w E.sc m' (S.N j)
  good_sequence_properties : is_admissible_packing E.w E.sc m' S.frame_determinant_bounded
  side : ∀ j ≤ r, E.good_norm_condition m r (S.N j)
  aux_height_data_2 : E.good_norm_condition m r S.Ω
  upper_monotone_in_level : E.Υ * S.frame_determinant_bounded ≤ S.N r
  U_at_least_100 : E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ S.frame_determinant_bounded
  frame_det_bounded : E.Υ * S.Ω ≤ S.frame_determinant_bounded
  top_le : S.N 0 * E.Υ ≤ E.top
  omega_bound_5 : (S.Ω : ℝ) * E.Υ ≤ 2 * Real.exp (E.Z ^ 2)

namespace filtration_data_diophantine_approximation_main_10

variable {E} (F : E.filtration_data_diophantine_approximation_main_10)

def B : E.w.W.M.F := E.ℛ.sieve_map_definition (E.weighted_step_function F.v) (F.S.N 0) (F.X.X 0)

def top_element_construction_elements_and_measures : E.w.W.M.F := E.ℛ.sieve_map_definition (E.weighted_step_function F.v) F.S.Ω F.X.select_vector

def e (j : ℕ) : bounded_measurable_function L := E.single_automorphism_measure F.τ F.i fun k => F.α (k + j) / (E.A : ℝ)

def γ : ℝ := E.eta_times_n1_minus_one * ∑ j ∈ Finset.range F.r, F.α j * (F.v F.τ F.i j : ℝ)

def u : E.w.W.M.F := E.A • E.product_construction_diophantine_approximation_main_10 (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j)

def sigma_weighted_sum : E.w.W.M.F := span_of_finset_pairwise Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • kernel_quotient_path_construction E.w.W (F.X.X' j)

def sigma_plus_vertex : E.w.W.M.F := E.weighted_sum_motive F.σ F.r F.X.select_vector ⊞₂ (F.σ 0).toNNReal • kernel_quotient_path_construction E.w.W F.X.V

end filtration_data_diophantine_approximation_main_10

end spectral_character_approximation.main_structure_spectral_character_approximation

end
