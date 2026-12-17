module
public import Proofs.lattice_search_constructions
public import Proofs.lattice_pairing_reduction
public import Proofs.cell_integral_decomp
public import Proofs.coordinate_house_bound
public import Proofs.log_geodesic_distance_bound
public import Proofs.field_element_orthogonality
public import Proofs.event_probability_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace lattice_search_data

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L}
  {S : dense_embedding_data w.tomasking_structure cp p} (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S)

variable {D}

theorem scaled_bound_for_vertex_map (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.extended_sum_with_sigma - D.o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (D.def_height_bounds_and_constructions_3 v) (t • D.field_access fun o => (D.def_height_bounds_and_constructions_4 v o, D.theta_automorphic_forms.T₀ o)) D.def_height_bounds_and_constructions_2 := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.c_ge_1000
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have one_le_exp_beta : 1 ≤ g.β := by
    obtain ⟨-, -, h_bound_122, -⟩ := D.beta_T_bounds.1.2
    exact le_trans (one_le_pow₀ (by linarith)) h_bound_122
  have h_lo_le_one : 1 ≤ D.lo := one_le_exp_beta.trans D.lower_endpoint_bound
  have h_beta_sq_le_lo : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.times_exp_le_beta_T_sq
  have h_obtained_3 : measurable_wrt (w.twisted_module_map 1 (D.theta_automorphic_forms.U (.inr D.theta_automorphic_forms.j))) D.theta_automorphic_forms.T₁ := fun o o' h => by
    simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map]; rw [D.theta_automorphic_forms.measurable_on_inr D.theta_automorphic_forms.j o o' h]
  obtain ⟨field_element_orthogonality, _, _, effective_transfer_property_holds⟩ := orthogonality_scaled_bound.field_element_orthogonality_existence w p D.theta_automorphic_forms.X D.theta_automorphic_forms.T₀ D.theta_automorphic_forms.T₁ D.theta_automorphic_forms.unit_interval_measure D.theta_automorphic_forms.h_galois_bound_4.2
    D.theta_automorphic_forms.card_le_exp_t_2 D.theta_automorphic_forms.card_le_exp_t (w.twisted_module_map 1 (D.theta_automorphic_forms.U (.inr D.theta_automorphic_forms.j))) h_obtained_3
  have h_mem_z : uniform_random_variable (fun o => (D.def_height_bounds_and_constructions_4 v o, D.theta_automorphic_forms.T₀ o)) := (effective_transfer_property_holds (D.ul v)).1
  have hcard : (Fintype.card (vec_mod_q w.D N × witt_vector_root_data) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_det_nonzero : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos valuation_bound_submodule_2 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.theta_automorphic_forms.h_galois_bound_4.2
    rw [show 2 * sc.T = sc.T + sc.T by ring, Real.exp_add]
    exact mul_le_mul h_det_nonzero D.theta_automorphic_forms.card_le_exp_t_2 (by positivity) (Real.exp_pos _).le
  have nonvanishing_log_representation := log_and_geodesic_bounds.log_bound_polynomial hT (NumberField.house_nonneg _) (D.house_bound_by_infinite_places_place_valuation_product_bounds v)
  have hκ : probability_x (fun o => (fun z : vec_mod_q w.D N × witt_vector_root_data => lift_vec_to_O (w.basis_poly_term 1) z.1) (D.def_height_bounds_and_constructions_4 v o, D.theta_automorphic_forms.T₀ o) ≠
      D.theta_automorphic_forms.V none o + D.ul v * D.theta_automorphic_forms.V (some (.inr D.theta_automorphic_forms.j)) o) ≤ (sc.T ^ 901)⁻¹ := locality_coordinate_bounds.mod_p_real D v
  have hfA : ∀ γ ∈ Finset.univ.map (Function.Embedding.inl : σ₀ ↪ σ₀ ⊕ Unit),
      measurable_wrt (D.theta_automorphic_forms.U γ) fun o => (D.def_height_bounds_and_constructions_4 v o, D.theta_automorphic_forms.T₀ o) := by
    intro γ hγ
    simp only [Finset.mem_map, Function.Embedding.inl_apply] at hγ
    obtain ⟨a', -, rfl⟩ := hγ
    intro o o' h
    exact D.theta_automorphic_forms.measurable_inl_x a' o o' (congrArg Prod.snd h)
  obtain ⟨y, hyI, h_directed, hyc⟩ := D.cur.house_log_bound (D.ul v) (D.off v) nonvanishing_log_representation D.lo h_lo_le_one h_beta_sq_le_lo (vec_mod_q w.D N × witt_vector_root_data) hcard
    _ h_mem_z (fun z => lift_vec_to_O (w.basis_poly_term 1) z.1) hκ (Finset.univ.map Function.Embedding.inl) (by simp) hfA
  rw [integral_cell_decomposition.sum_over_inl_univ D] at hyc
  have hg₀ : (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • D.ul v)).det = 1 := by simp [upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two_of]
  have hgx : (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • D.ul v)).map p.1.ι = matrix_from_fin3 (D.def_height_bounds_and_constructions_3 v) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upper_unipotent_matrix_field_valuation_galois, matrix_from_fin3, lattice_search_data.def_height_bounds_and_constructions_3]
  exact log_and_geodesic_bounds.geodesic_distance_lower_bound_log_and_geodesic_bounds D (D.def_height_bounds_and_constructions_3 v) _ hg₀ hgx _ h_mem_z.1 D.extended_sum_with_sigma y hyI h_directed hyc (D.ord v _) t ht

theorem ergodic_avg_zero (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.base_sum_none - D.o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (t • D.field_access D.theta_automorphic_forms.X) D.def_height_bounds_and_constructions_2 := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.c_ge_1000
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have one_le_exp_beta : 1 ≤ g.β := by
    obtain ⟨-, -, h_bound_122, -⟩ := D.beta_T_bounds.1.2
    exact le_trans (one_le_pow₀ (by linarith)) h_bound_122
  have h_lo_le_one : 1 ≤ D.lo := one_le_exp_beta.trans D.lower_endpoint_bound
  have h_beta_sq_le_lo : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.times_exp_le_beta_T_sq
  obtain ⟨hX, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 D.theta_automorphic_forms.unit_interval_measure
  have hcard : (Fintype.card (vec_mod_q w.D N) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_det_nonzero : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos valuation_bound_submodule_2 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.theta_automorphic_forms.h_galois_bound_4.2
    exact h_det_nonzero.trans (Real.exp_le_exp.2 (by linarith))
  have nonvanishing_log_representation := log_and_geodesic_bounds.log_bound_polynomial hT (NumberField.house_nonneg _) (D.house_bound_by_infinite_places_place_valuation_product_bounds D.c₀)
  have hκ : probability_x (fun o => (fun z : vec_mod_q w.D N => lift_vec_to_O (w.basis_poly_term 1) z) (D.theta_automorphic_forms.X o) ≠
      D.theta_automorphic_forms.V none o + D.ul D.c₀ * D.theta_automorphic_forms.V (some (.inr D.theta_automorphic_forms.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [modular_update_probability.prob_of_false (fun o h => h (by simp [D.ul_c0_eq_zero, structured_data.V, main_construction_data_additive_combinatorics_sieve.twisted_module_map]))]
    positivity
  obtain ⟨y, hyI, h_directed, hyc⟩ := D.cur.house_log_bound (D.ul D.c₀) (D.off D.c₀) nonvanishing_log_representation D.lo h_lo_le_one h_beta_sq_le_lo (vec_mod_q w.D N) hcard
    D.theta_automorphic_forms.X hX (fun z => lift_vec_to_O (w.basis_poly_term 1) z) hκ ∅ (by simp) (by simp)
  rw [integral_cell_decomposition.measure_empty_set D] at hyc
  have existence_special_eigenvector : D.def_height_bounds_and_constructions_3 D.c₀ = ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) := by simp [lattice_search_data.def_height_bounds_and_constructions_3, D.ul_c0_eq_zero]
  have hg₀ : (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • D.ul D.c₀)).det = 1 := by simp [upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two_of]
  have hgx : (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • D.ul D.c₀)).map p.1.ι = matrix_from_fin3 ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) := by
    rw [← existence_special_eigenvector]; ext i j; fin_cases i <;> fin_cases j <;> simp [upper_unipotent_matrix_field_valuation_galois, matrix_from_fin3, lattice_search_data.def_height_bounds_and_constructions_3]
  have hOr : S.res.integrated D.cur.D.mk_step_function_data (D.def_height_bounds_and_constructions_3 D.c₀) (2 * field_degree_bound_field_galois_approximation sc g) ≤ g.β ^ 2 * sc.T ^ 40 := D.ord D.c₀ _
  rw [existence_special_eigenvector] at hOr
  exact log_and_geodesic_bounds.geodesic_distance_lower_bound_log_and_geodesic_bounds D _ _ hg₀ hgx D.theta_automorphic_forms.X hX.1 D.base_sum_none y hyI h_directed hyc hOr t ht

end lattice_search_data

end spectral_character_approximation.lattice_approximation_and_height_bounds
