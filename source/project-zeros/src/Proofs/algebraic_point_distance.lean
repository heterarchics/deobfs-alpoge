module

public import Proofs.approximation_map_existence_3
public import Proofs.modular_lift_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds.algebraic_point_distance_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.sieve_data_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}
  (R : sieve_data_structure_spectral_character_approximation w sc c B)

theorem distance_bound_under_section {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a)
    (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) {Δ : Type} [Fintype Δ] {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) :
    sc.ω.weight_exception_sum_bound (1 / 10) fun P => dist (w.residual_map P (R.sieve_map_definition a q X)) (w.residual_map P (kernel_quotient_path_construction w.W Z)) ≤
      sc.e + √((norm_from_origin (R.sieve_map_definition a q X) + sc.e) ^ 2 + H Z) := by
  obtain ⟨-, hIn, hn⟩ := approximation_map_existence.std_consequences ha
  have hst : ∀ τ, decreasing_truncated_sequence_prop m (a τ) := by
    obtain ⟨-, -, g, -, -, h_main_implication_2⟩ := ha
    exact fun τ => (h_main_implication_2 τ).1
  obtain ⟨-, -, hM⟩ := approximation_map_existence.main_approximation_existence_approximation_map_existence_2 R ha hq hX
  rw [hn] at hM
  refine prime_weight_structure.weight_exception_sum_bound.mono _ hM le_rfl ?_
  intro P hP hQ
  have hSp : P ∈ w.multiplicative_submultiplicative := hIn hP
  obtain ⟨E, hE⟩ := approximation_map_existence.exists_error_correction hc ha hq hX P hP
  have h_k_exists_2 : w.evasion_condition_field_sieve_construction_2 P m sc.τ E (fun _ => w.twisted_module_map 1 X) :=
    ⟨hE.1, fun α τ' => (hE.2 α τ').trans (by linarith [sc.tau_positive_2])⟩
  set x := R.sieve_map_definition a q X with hx
  set c : (w.A.res P).M.F := span_of_finset_pairwise Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P m (a i.2) (E i)
    with h_c_def_4
  have h1 : dist (w.residual_map P x) c ≤ sc.e := hQ E h_k_exists_2
  have hpos : 0 ≤ inner_product_form c (kernel_quotient_path_construction (w.A.res P) Z) := by
    classical
    haveI : NeZero ((P : ℕ) ^ m) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    rw [inner_symm_normed_cone_structure]
    refine le_trans ?_ (entropy_decomposition_determinant.probabilistic_independence_bounds.pairing_finset_sum _ _ _)
    refine Finset.sum_nonneg fun i _ => ?_
    exact (w.nonneg_modular P (hst i.2) (additive_combinatorics_sieve.independent_projection_additive_combinatorics_sieve (q := fun _ => (P : ℕ) ^ m) (by convert hE.1) i) one_point_weighted_sum_probabilistic_independence_bounds).trans_eq (inner_symm_normed_cone_structure _ _)
  rw [w.projection_commutes_with_limit hSp one_point_weighted_sum_probabilistic_independence_bounds]
  have log_lead_exists : norm_from_origin (kernel_quotient_path_construction (w.A.res P) Z) ^ 2 = H Z := norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds
  have hr : norm_from_origin (w.residual_map P x) = norm_from_origin x := (w.projection_preserves_norm_and_component hSp x).2
  have hnc : norm_from_origin c ≤ norm_from_origin x + sc.e := by
    have distance_triangle_ineq := dist_triangle c (w.residual_map P x) 0
    have h_coeff_eq_5 : dist c (w.residual_map P x) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : norm_from_origin c = dist c 0 := rfl
    have hr0 : norm_from_origin (w.residual_map P x) = dist (w.residual_map P x) 0 := rfl
    linarith
  have hdc : dist c (kernel_quotient_path_construction (w.A.res P) Z) ≤ √((norm_from_origin x + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_expansion_normed_cone_structure]
    have h0 := norm_nonneg_normed_cone_structure_3 c
    nlinarith
  calc dist (w.residual_map P x) (kernel_quotient_path_construction (w.A.res P) Z)
      ≤ dist (w.residual_map P x) c + dist c (kernel_quotient_path_construction (w.A.res P) Z) := dist_triangle _ _ _
    _ ≤ sc.e + √((norm_from_origin x + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds.algebraic_point_distance_bound
