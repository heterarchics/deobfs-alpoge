module
public import Proofs.good_section_reindex_nonzero
public import Proofs.jacobian_transfer_bounds
public import Proofs.galois_sum_bounds
public import Proofs.quotient_seminorm_projection
public import Proofs.probabilistic_independence_bounds_4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {bounding_function_computation_height_and_lattice_definitions : κ → ℕ} [∀ α, NeZero (bounding_function_computation_height_and_lattice_definitions α)] {rho_image_in_ball_2 : ℕ} [NeZero rho_image_in_ball_2]

namespace stabilizer_and_nonnegativity_preservation

theorem holds_for_zero_good_regime_eventual_bounds (w : main_construction_data_additive_combinatorics_sieve L) {Γ : Type} (Z : product_finite_type → Γ) : stabilizer_of_coloring Z (0 : w.W.M.F) := fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g

theorem zero_is_in_cone (w : main_construction_data_additive_combinatorics_sieve L) : is_nonpositive_on_special_set (0 : w.W.M.F) := by
  have h0 : is_nonpositive_on_special_set (kernel_quotient_path_construction w.W (fun _ : product_finite_type => ())) := loc_implies_of_construction ⟨∅, fun _ _ _ => rfl⟩
  have := (w.toExt.norm_add_nonneg_smul).2.2 0 _ h0
  rwa [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] at this

theorem independent_sum_preserves_condition (w : main_construction_data_additive_combinatorics_sieve L) {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) (hu : ∀ i, is_nonpositive_on_special_set (u i)) :
    is_nonpositive_on_special_set (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => exact zero_is_in_cone w
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (w.toExt.norm_add_nonneg_smul).2.1 _ _ (hu a) ih

theorem zmod_val_reduction_mod_divisor {m0 bounding_function_computation_height_and_lattice_definitions q : ℕ} [NeZero bounding_function_computation_height_and_lattice_definitions] (hd : m0 ∣ bounding_function_computation_height_and_lattice_definitions) (x : ZMod q) :
    ((x.val : ℕ) : ZMod m0) = ((((x.val : ZMod bounding_function_computation_height_and_lattice_definitions)).val : ℕ) : ZMod m0) := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_mod]
  rw [Nat.mod_mod_of_dvd _ hd, ZMod.natCast_mod]

theorem from_factorization {D : Type} [Fintype D] {m0 M v₁ bounding_function_computation_height_and_lattice_definitions q : ℕ} [NeZero bounding_function_computation_height_and_lattice_definitions] (hA : bounding_function_computation_height_and_lattice_definitions = m0 * M * v₁)
    (Y : product_finite_type → vec_mod_q D q) :
    measurable_wrt (fun o => split_with_pre_reduce m0 M v₁ bounding_function_computation_height_and_lattice_definitions (Y o)) (fun o => reduce_mod_n bounding_function_computation_height_and_lattice_definitions (Y o)) := by
  intro o o' h
  have h' : reduce_mod_n bounding_function_computation_height_and_lattice_definitions (Y o) = reduce_mod_n bounding_function_computation_height_and_lattice_definitions (Y o') := h
  have hd : m0 ∣ bounding_function_computation_height_and_lattice_definitions := ⟨M * v₁, by rw [hA]; ring⟩
  simp only [split_with_pre_reduce]
  refine Prod.ext (funext fun j => by simp only [h']) (funext fun j => ?_)
  show (((Y o j).val : ℕ) : ZMod m0) = (((Y o' j).val : ℕ) : ZMod m0)
  rw [zmod_val_reduction_mod_divisor (bounding_function_computation_height_and_lattice_definitions := bounding_function_computation_height_and_lattice_definitions) hd (Y o j), zmod_val_reduction_mod_divisor (bounding_function_computation_height_and_lattice_definitions := bounding_function_computation_height_and_lattice_definitions) hd (Y o' j)]
  exact congrArg (fun t : ZMod bounding_function_computation_height_and_lattice_definitions => ((t.val : ℕ) : ZMod m0)) (congrFun h' j)

end stabilizer_and_nonnegativity_preservation

namespace field_section_construction

theorem main_distance_bound_field_section_construction (D : large_construction_data w c c₁ k κ bounding_function_computation_height_and_lattice_definitions rho_image_in_ball_2) {a : ℕ} (ha : 20 ≤ a) {s s₁ sU : sieve_parameter_context}
    (hs : is_good_section_field_section_construction D a s) (h₁ : is_trivial_section s s₁) (hU : is_enlarged_section w s sU)
    (approx_condition : ∀ α, w.field_sieve_data s₁ 1 (bounding_function_computation_height_and_lattice_definitions α) (D.g.interval_indicator_sum (D.iA α) (D.exponential_map_definition α)))
    (JB : ∀ α, w.field_sieve_data s D.σ rho_image_in_ball_2 ((D.amf_construction α).truncated_indicator_sum (D.iA α)))
    (h_approx_cond_4 : ∀ α, w.field_sieve_data s D.σ (bounding_function_computation_height_and_lattice_definitions α) ((D.amf_construction α).truncated_indicator_sum (D.iA α)))
    (J : ∀ α, w.valuation_lifting s (D.M α) (fun τ' => (combine_valuations D.σ (D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)) ((D.amf_construction α).truncated_function_extension (D.iA α)) τ').iterative_join))
    (α : κ) (Y : product_finite_type → vec_mod_q w.D rho_image_in_ball_2) (hY : uniform_random_variable Y) :
    dist ((((approx_condition α).Y (fun o => reduce_mod_n (bounding_function_computation_height_and_lattice_definitions α) (Y o))) ⊞₂ ((JB α).Y Y ⊞₂
        kernel_quotient_path_construction w.W (fun o => quotient_mod_v (bounding_function_computation_height_and_lattice_definitions α) (D.v' α) (Y o)))) ⊞₂ kernel_quotient_path_construction w.W (fun o => split_with_pre_reduce w.m0 (D.M α) D.v₁ (bounding_function_computation_height_and_lattice_definitions α) (Y o)))
      (w.product_over_galois_family (J α) (fun o => middle_component_mod_M w.m0 (D.M α) (Y o)) ⊞₂
        kernel_quotient_path_construction w.W (fun o => split_high_low w.m0 (D.M α) (D.v₁ * D.v' α) (Y o))) ≤ 50 * s.e + 50 * sU.e := by
  classical
  have := w.toExt.is_dense_field_ext
  have : NeZero w.m0 := m0_ne_zero D
  obtain ⟨-, -, -, -, -, -, -, -, sieve_card_bound⟩ := hs
  obtain ⟨one_mem_n, one_minus_omega_ne, h_one_in_sup, h_aeval_invariance, fderiv_bound, h_one_minus_nonzero, h_sieve_component, x0_lower_bound⟩ := h₁
  obtain ⟨h_decomp_component_3, h_u_nonempty, h_uv_bound, hUY, hUT, open_subset_2, -, h_u_le_range_g, decomp_witness, h_last_component, h_choose_2⟩ := hU
  obtain ⟨⟨-, hW⟩, -, -, h_support_bound_8⟩ := sieve_card_bound
  obtain ⟨-, -, h_bound_122, term_rcuemq, -⟩ := hW
  have h_sc_lower_bound : (100 : ℝ) ≤ s.T := s.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ s.T := by linarith
  have h_case : w.supported_by_K_only ≤ s.T := by
    by_cases h : w.supported_by_K_only ≤ 1
    · linarith
    · exact (le_self_pow₀ (by linarith) (by norm_num)).trans h_support_bound_8
  have one_le_exp_beta : (1 : ℝ) ≤ D.g.β := (one_le_pow₀ analytic_approx).trans h_bound_122
  have beta_in_t : s.T ≤ D.g.β * s.T := le_mul_of_one_le_left (by linarith) one_le_exp_beta
  have iterated_tower_bounds_2 : s.T ^ 2 ≤ (D.g.β * s.T) ^ a :=
    (pow_le_pow_right₀ analytic_approx (by omega : 2 ≤ a)).trans (pow_le_pow_left₀ (by linarith) beta_in_t a)
  have card_lower_bound_4 : s.T < s.lo := by nlinarith
  have hlo : 1 < s.lo := by linarith
  have hclo : w.supported_by_K_only < s.lo := lt_of_le_of_lt h_case card_lower_bound_4
  have hm0 : (w.m0 : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.supported_by_k_only
  have hA : bounding_function_computation_height_and_lattice_definitions α = w.m0 * D.M α * D.v₁ := by
    rw [D.bounding_formula α]; simp only [large_construction_data.M, large_construction_data.N₀]; ring
  have hq : rho_image_in_ball_2 = bounding_function_computation_height_and_lattice_definitions α * D.v' α := D.rho_image_in_ball α
  obtain ⟨h_proper_analytic_44, h_indep_bound_10, hlt⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (preserves_property_under_reduce_split hA hq hY)
  obtain ⟨h_indep_pair_7, prob_indep_bound_6, independence_bounds_2⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := fun o => middle_component_mod_M w.m0 (D.M α) (Y o))
    (E' := shifted_pair (fun o => split_with_pre_reduce w.m0 (D.M α) D.v₁ (bounding_function_computation_height_and_lattice_definitions α) (Y o)) (fun o => quotient_mod_v (bounding_function_computation_height_and_lattice_definitions α) (D.v' α) (Y o)))).1
    (triple_decomposition_preserves_measurable_set hA hq hY)
  obtain ⟨h_indep_pair_23, -, hct⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 prob_indep_bound_6
  have hAN := (approx_condition α).toapproximation_structure_field_sieve_construction.apply_satisfies _ h_proper_analytic_44
  have hAF := (approx_condition α).toapproximation_structure_field_sieve_construction.fix _ h_proper_analytic_44
  have hBN := (h_approx_cond_4 α).toapproximation_structure_field_sieve_construction.apply_satisfies _ h_proper_analytic_44
  have effective_transfer_property_holds := (h_approx_cond_4 α).toapproximation_structure_field_sieve_construction.fix _ h_proper_analytic_44
  have preserved_under_combination_2 := (w.toExt.norm_add_nonneg_smul).2.1 _ _ hAN hBN
  have h_op_norm_indicator := (Eqv.box (approx_condition α).eqv (h_approx_cond_4 α).eqv).span_implies h_proper_analytic_44
  have h_prob_indep_bounds_3 := W_Z_satisfies_predicate (W := w.W) h_indep_bound_10.1
  have prob_independence_bounds := W_Z_satisfies_predicate (W := w.W) h_indep_pair_23.1
  have h_loc_implies_map := loc_implies_of_construction (W := w.W) h_indep_pair_23.1
  have mono_from_factorization := prob_independence_bounds.mono (stabilizer_and_nonnegativity_preservation.from_factorization hA Y)
  have preserved_under_combination := (w.toExt.norm_add_nonneg_smul).2.1 _ _ preserved_under_combination_2 h_loc_implies_map
  have idempotent_commutes_with_a := (pythagorean_indep_families hlt hAN hBN preserved_under_combination_2 hAF effective_transfer_property_holds (stabilizer_and_nonnegativity_preservation.holds_for_zero_good_regime_eventual_bounds w _) h_prob_indep_bounds_3).2.2
  simp only [op_zero_right, midpoint_zero_left] at idempotent_commutes_with_a
  have matrix_dim := (pythagorean_indep_families hlt preserved_under_combination_2 h_loc_implies_map preserved_under_combination h_op_norm_indicator mono_from_factorization h_prob_indep_bounds_3 (stabilizer_and_nonnegativity_preservation.holds_for_zero_good_regime_eventual_bounds w _)).2.2
  simp only [op_zero_right] at matrix_dim
  have approx_eigen_valuation := (galois_sum_bounds.equiv_galois_sum_bounds w (J α)).span_implies h_indep_pair_7
  have hMN : is_nonpositive_on_special_set (w.product_over_galois_family (J α) fun o => middle_component_mod_M w.m0 (D.M α) (Y o)) :=
    stabilizer_and_nonnegativity_preservation.independent_sum_preserves_condition w _ _ fun τ' => (J α τ').toapproximation_structure_field_sieve_construction.apply_satisfies _ h_indep_pair_7
  have mono_fst := prob_independence_bounds.mono (fun o o' h => congrArg Prod.fst h :
    measurable_wrt (fun o => split_with_pre_reduce w.m0 (D.M α) D.v₁ (bounding_function_computation_height_and_lattice_definitions α) (Y o))
      (shifted_pair (fun o => split_with_pre_reduce w.m0 (D.M α) D.v₁ (bounding_function_computation_height_and_lattice_definitions α) (Y o)) (fun o => quotient_mod_v (bounding_function_computation_height_and_lattice_definitions α) (D.v' α) (Y o))))
  have h_mono_3 := h_prob_indep_bounds_3.mono (fun o o' h => congrArg Prod.snd h :
    measurable_wrt (fun o => quotient_mod_v (bounding_function_computation_height_and_lattice_definitions α) (D.v' α) (Y o))
      (shifted_pair (fun o => split_with_pre_reduce w.m0 (D.M α) D.v₁ (bounding_function_computation_height_and_lattice_definitions α) (Y o)) (fun o => quotient_mod_v (bounding_function_computation_height_and_lattice_definitions α) (D.v' α) (Y o))))
  have e_map_i_idempotent := (pythagorean_indep_families independence_bounds_2 hMN (stabilizer_and_nonnegativity_preservation.zero_is_in_cone w) (by rwa [op_zero_right]) approx_eigen_valuation
    (stabilizer_and_nonnegativity_preservation.holds_for_zero_good_regime_eventual_bounds w _) mono_fst h_mono_3).2.2
  simp only [op_zero_right, midpoint_zero_left] at e_map_i_idempotent
  have hk := kernel_equality_of_splits (D := w.D) (m0 := w.m0) (M := D.M α) (v₁ := D.v₁) (v' := D.v' α) (q := rho_image_in_ball_2) hA hq
  have key : ∀ x y : vec_mod_q w.D rho_image_in_ball_2, split_high_low w.m0 (D.M α) (D.v₁ * D.v' α) x = split_high_low w.m0 (D.M α) (D.v₁ * D.v' α) y ↔
      (split_with_pre_reduce w.m0 (D.M α) D.v₁ (bounding_function_computation_height_and_lattice_definitions α) x, quotient_mod_v (bounding_function_computation_height_and_lattice_definitions α) (D.v' α) x) =
        (split_with_pre_reduce w.m0 (D.M α) D.v₁ (bounding_function_computation_height_and_lattice_definitions α) y, quotient_mod_v (bounding_function_computation_height_and_lattice_definitions α) (D.v' α) y) := fun x y =>
    Setoid.ext_iff.mp hk x y
  have hPR : measurable_wrt (shifted_pair (fun o => split_with_pre_reduce w.m0 (D.M α) D.v₁ (bounding_function_computation_height_and_lattice_definitions α) (Y o)) (fun o => quotient_mod_v (bounding_function_computation_height_and_lattice_definitions α) (D.v' α) (Y o)))
      (fun o => split_high_low w.m0 (D.M α) (D.v₁ * D.v' α) (Y o)) := fun o o' h => (key _ _).1 h
  have algebra_map_injective_2 : measurable_wrt (fun o => split_high_low w.m0 (D.M α) (D.v₁ * D.v' α) (Y o))
      (shifted_pair (fun o => split_with_pre_reduce w.m0 (D.M α) D.v₁ (bounding_function_computation_height_and_lattice_definitions α) (Y o)) (fun o => quotient_mod_v (bounding_function_computation_height_and_lattice_definitions α) (D.v' α) (Y o))) :=
    fun o o' h => (key _ _).2 h
  rw [← (indep_pair_map_add_and_orthogonal (W := w.W) hct).1, W_eq_of_mutual_equiv hPR algebra_map_injective_2] at e_map_i_idempotent
  have h1 := w.dist_bound_decomposition s h_case hlo (D.rho_image_in_ball α) (JB α) (h_approx_cond_4 α) Y hY
  have h2 := w.dist_bound_triple_decomposition s s₁ sU D.g one_mem_n one_minus_omega_ne h_one_in_sup h_aeval_invariance fderiv_bound h_one_minus_nonzero h_sieve_component x0_lower_bound h_case hUT.ge h_decomp_component_3 h_u_nonempty h_uv_bound hUY
    open_subset_2.le decomp_witness h_last_component (by rw [h_u_le_range_g, hUT]) h_choose_2 D.σ (D.amf_construction α) (D.iA α) (D.exponential_map_definition α) (D.tiles α).2.1 (D.tiles α).2.2
    hA hq hm0 hclo (by rw [open_subset_2]; exact (J α 1).hat) (approx_condition α) (h_approx_cond_4 α) (J α) Y hY
  refine (dist_triangle _ ((((approx_condition α).Y fun o => reduce_mod_n (bounding_function_computation_height_and_lattice_definitions α) (Y o)) ⊞₂ ((h_approx_cond_4 α).Y (fun o => reduce_mod_n (bounding_function_computation_height_and_lattice_definitions α) (Y o)) ⊞₂
    kernel_quotient_path_construction w.W (fun o => quotient_mod_v (bounding_function_computation_height_and_lattice_definitions α) (D.v' α) (Y o)))) ⊞₂ kernel_quotient_path_construction w.W (fun o => split_with_pre_reduce w.m0 (D.M α) D.v₁ (bounding_function_computation_height_and_lattice_definitions α) (Y o))) _).trans
    (add_le_add ?_ ?_)
  · refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact h1
  · rw [idempotent_commutes_with_a, matrix_dim, ← e_map_i_idempotent]
    refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2

end field_section_construction
end additive_combinatorics_sieve.Field.field_galois_approximation
