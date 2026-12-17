module
public import Proofs.local_map_group_equivariance
public import Proofs.group_equivariance_modular
public import Proofs.field_sieve_approximation_2
public import Proofs.lipschitz_approximation_predicate
public import Proofs.field_sieve_reduction_map
public import Proofs.covering_contraction_bounds
public import Proofs.rational_approx_existence
public import Proofs.field_ext_decoding_bound
public import Proofs.quotient_seminorm_projection
public import Proofs.small_image_fiber_bound
public import Proofs.vojta_integral_functional
public import Proofs.bounded_coefficient_cond
public import Proofs.entropy_distance_bounds
public import Proofs.cone_module_rational_approx
public import Proofs.cone_module_approximation
import Proofs.independent_family_properties
import Proofs.coordinate_dependence_reindex
import Proofs.independent_family_props
import Proofs.uniform_random_variable_equiv
import Proofs.kernel_equivariance_local
import Proofs.projection_norm_lipschitz
import Proofs.rat_approximation_projection
import Proofs.step_function_norm_bounds
import Proofs.normed_cone_structure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation.local_map_group_equivariance

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem compatibility_condition_extension_data_boundedness.exit {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {β : L ≃ₐ[ℚ] L} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun (_ : Nat.Primes) (_ : Unit) => a) {q : ℕ} [NeZero q]
    (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n fun _ : Unit => q) {B e : ℝ} (hB : B ≤ G) (he₀ : 0 ≤ e) (he : e ≤ 1)
    (h : w.compatibility_condition_extension_data_boundedness ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) β (fun _ : Unit => q) B e) :
    Nonempty (w.approximation_structure_field_sieve_construction ω β q n a (S ^ 3 + 1) (B + S ^ 30) (3 * (Real.sqrt (e + 1 / S) + 1 / S)) (delta_i S)
      (3 * (Real.sqrt (e + 1 / S) + 1 / S))) := by
  classical
  have hS : 100 ≤ S := hreg.1.1
  have h_s_upper_bound : S ^ 50 ≤ G := hreg.1.2.1
  have hω : w.monotone_predicate_le ω := hreg.2.1
  by_cases h_x_nonneg : ∃ X₀ : saturation_set → uniform_ball w.D q, proper_analytic_action_data X₀
  swap
  · have h_shift_eq_x_div_k : ∀ X₀ : saturation_set → uniform_ball w.D q, ¬ proper_analytic_action_data X₀ := fun X₀ hX => h_x_nonneg ⟨X₀, hX⟩
    exact ⟨⟨fun _ => 0, fun _ E hE => absurd hE (h_shift_eq_x_div_k E), fun X hX => absurd hX (h_shift_eq_x_div_k X),
      fun X hX => absurd hX (h_shift_eq_x_div_k X), fun X hX => absurd hX (h_shift_eq_x_div_k X), fun X hX => absurd hX (h_shift_eq_x_div_k X)⟩⟩
  obtain ⟨X₀, h_x_nonneg⟩ := h_x_nonneg
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : 0 < 1 / S := one_div_pos.2 hS0
  have h_min_spec : 0 ≤ G := le_trans (by positivity) h_s_upper_bound
  have hU₀ : proper_analytic_action_data fun o (_ : Unit) => X₀ o := unit_domain_lift h_x_nonneg
  have hat := h (fun _ => X₀) hU₀
  have ht := field_ext_transfer_bound w (β := β) (by linarith) hω ha hq (X := fun _ => X₀) hU₀
  obtain ⟨y, f, hy, hyz, rational_in_zmultiples_implies_zero, bilinear_form_sub_left, hfd⟩ := hat.single_component_sieve_yields_rational_approximant hreg ht (by linarith) (by linarith)
  set Z₀ : saturation_set → Unit → 𝓞 L := fun o _ => w.twisted_module_map β X₀ o with zero_set_exists
  set z := preserves_truncation Z₀ y with hz
  have h_fixes_z : stabilizer_of_coloring Z₀ z := matrix_reduction_relation.holds_for_shifted Z₀ y
  have h_sum_elim_eq : measurable_wrt Z₀ X₀ := fun o o' ho => by
    funext u
    simp only [zero_set_exists, main_construction_data_additive_combinatorics_sieve.twisted_module_map, ho]
  have hfix : stabilizer_of_coloring X₀ z := h_fixes_z.mono h_sum_elim_eq
  have det_nonzero : dist y z ≤ 1 / S := hyz
  have hrc := w.orthogonal_decomposition_properties_field_ext_galois_submodule z
  have numerator_block_neg : stabilizer_of_coloring X₀ (w.real_cast_bound_at_level z) := (w.projection_preserves_membership z ∅ X₀).2 hfix
  have hP₀ : ∃ P ∈ ω.S, f P ≤ e + 1 / S := by
    by_contra kernel_nonzero
    push_neg at kernel_nonzero
    have hpos : ∃ P ∈ ω.S, 0 < ω.w P := by
      by_contra h0
      push_neg at h0
      have h1 : ∑ P ∈ ω.S, ω.w P ≤ 0 := Finset.sum_nonpos h0
      rw [ω.gaussian_sum_one_dim_bound] at h1
      norm_num at h1
    have hlt : ∑ P ∈ ω.S, ω.w P * (e + 1 / S) < ∑ P ∈ ω.S, ω.w P * f P := by
      apply Finset.sum_lt_sum
      · exact fun P hP => mul_le_mul_of_nonneg_left (kernel_nonzero P hP).le (ω.nonneg P)
      · obtain ⟨P, hP, hw⟩ := hpos
        exact ⟨P, hP, mul_lt_mul_of_pos_left (kernel_nonzero P hP) hw⟩
    rw [← Finset.sum_mul, ω.gaussian_sum_one_dim_bound, one_mul] at hlt
    linarith
  obtain ⟨P₀, h_prime_weight_2, h_strict_lt⟩ := hP₀
  have h_mem_mult_submult : P₀ ∈ w.multiplicative_submultiplicative := hω (Finset.mem_coe.2 h_prime_weight_2)
  obtain ⟨E₀, h_disjoint_surj_3⟩ := (ht.2.2 P₀ h_prime_weight_2).2.2.2
  have hd₀ := hfd P₀ h_prime_weight_2 E₀ h_disjoint_surj_3
  rw [unit_const_family_single_eval] at hd₀
  have h_nonpos_special := local_map_group_equivariance.construction_satisfies_property_local_map_group_equivariance w.omega_is_good P₀ ((ha.1 P₀ h_prime_weight_2).1 ()) (proper_analytic_action_data.one_2 h_disjoint_surj_3.1 ())
  have hpr : p_adic_norm_formula (proj_onto_set z) ≤ e + 1 / S + 1 / S := by
    have h1 := w.small (w.prime_index_pair P₀ h_mem_mult_submult) z _ h_nonpos_special
    have h2 : dist (w.field_map (w.prime_index_pair P₀ h_mem_mult_submult) z) (w.field_map (w.prime_index_pair P₀ h_mem_mult_submult) y) ≤ dist z y :=
      masking_structure.map_is_lipschitz_one_lattice_configuration_box_element _ _ z y
    have h3 : dist (w.field_map (w.prime_index_pair P₀ h_mem_mult_submult) y) (w.omega_is_good.span_membership_set P₀ n a (E₀ ())) ≤ f P₀ := by
      rw [← local_map_factorization w h_mem_mult_submult]
      exact hd₀
    have h4 := dist_triangle (w.field_map (w.prime_index_pair P₀ h_mem_mult_submult) z) (w.field_map (w.prime_index_pair P₀ h_mem_mult_submult) y)
      (w.omega_is_good.span_membership_set P₀ n a (E₀ ()))
    have h5 : dist z y ≤ 1 / S := by rw [dist_comm]; exact det_nonzero
    linarith
  have h_mul_cancel_2 : dist y (w.real_cast_bound_at_level z) ≤ e + 1 / S + 1 / S + 1 / S := by
    have h1 : dist (w.real_cast_bound_at_level z) z = p_adic_norm_formula (proj_onto_set z) := hrc.2.2
    have h2 := dist_triangle y z (w.real_cast_bound_at_level z)
    rw [dist_comm z (w.real_cast_bound_at_level z)] at h2
    linarith
  set s := Real.sqrt (e + 1 / S) with hs
  have transcendence_linear_dependence_from_unique_derivation : 0 < e + 1 / S := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.2 transcendence_linear_dependence_from_unique_derivation
  have hss : s * s = e + 1 / S := Real.mul_self_sqrt transcendence_linear_dependence_from_unique_derivation.le
  have e_le_s : e ≤ s := by nlinarith [mul_nonneg he₀ (sub_nonneg.2 he)]
  have main_conjunction_third_group_holds : ω.weight_exception_sum_bound s fun P => f P ≤ s := by
    unfold prime_weight_structure.weight_exception_sum_bound
    have h1 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * s ≤
        ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P :=
      Finset.sum_le_sum fun P hP => by
        have hP' := (Finset.mem_filter.1 hP).2
        exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 hP')) (ω.nonneg P)
    have h2 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P ≤ ∑ P ∈ ω.S, ω.w P * f P :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
        mul_nonneg (ω.nonneg P) (rational_in_zmultiples_implies_zero P)
    rw [← Finset.sum_mul] at h1
    have h3 : (∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P) * s ≤ s * s := by linarith
    exact le_of_mul_le_mul_right h3 hs0
  have h_matrix_eq_2 : w.permutation_encoding_structure ω n a β X₀ (w.real_cast_bound_at_level z) (3 * (s + 1 / S)) (delta_i S) (3 * (s + 1 / S)) := by
    refine prime_weight_structure.weight_exception_sum_bound.mono ω main_conjunction_third_group_holds (by linarith) fun P hP hfP E hE => ?_
    have hd := hfd P hP (fun _ => E) (unit_indexed_condition_implies_trivial_extension hE)
    rw [unit_const_family_single_eval] at hd
    calc dist (w.truncated_composition_in_kernel P (w.real_cast_bound_at_level z)) (w.omega_is_good.span_membership_set P n a E)
        ≤ dist (w.truncated_composition_in_kernel P (w.real_cast_bound_at_level z)) (w.truncated_composition_in_kernel P y) + dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.span_membership_set P n a E) := dist_triangle _ _ _
      _ ≤ dist (w.real_cast_bound_at_level z) y + f P := add_le_add (w.dist_bound_via_local_conditions P (w.real_cast_bound_at_level z) y) hd
      _ ≤ 3 * (s + 1 / S) := by rw [dist_comm]; linarith
  have homogeneous_form_eval_diophantine_approximation_main_2 := section_action_is_equiv_and_identity h_x_nonneg numerator_block_neg
  refine ⟨⟨transport_y_along_coloring X₀ (w.real_cast_bound_at_level z), homogeneous_form_eval_diophantine_approximation_main_2.1, fun X hX => ?_, fun X hX => homogeneous_form_eval_diophantine_approximation_main_2.1.span_implies hX, fun X hX => ?_, fun X hX => ?_⟩⟩
  · obtain ⟨g, rfl⟩ := proper_analytic_action_data.conj h_x_nonneg hX
    rw [section_action_gives_group_action numerator_block_neg g]
    have hN := (w.orthogonal_decomposition_properties_field_ext_galois_submodule (g • z)).1
    rwa [w.projection_equivariant g z] at hN
  · obtain ⟨g, rfl⟩ := proper_analytic_action_data.conj h_x_nonneg hX
    rw [section_action_gives_group_action numerator_block_neg g]
    refine ⟨g • y, hy.map_submodule_by_linear g, ?_⟩
    rw [_root_.dist_smul]
    linarith
  · obtain ⟨g, rfl⟩ := proper_analytic_action_data.conj h_x_nonneg hX
    rw [section_action_gives_group_action numerator_block_neg g]
    exact approximation_group_equivariance w hω (fun P hP => (ha.1 P hP).1 ()) h_x_nonneg h_matrix_eq_2 g

theorem approximation_structure_field_sieve_construction.error_increment_step {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) {ϱ : ℝ≥0} (h_kernel_cond : ∀ i μ, a i μ ≤ ϱ) {S R B e τ τ' ε : ℝ}
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) (hτ : τ ≤ τ') (hτ' : τ' ≤ 1 / 4)
    (apply_extension : ∀ X : saturation_set → uniform_ball w.D q, proper_analytic_action_data X → ∀ P ∈ ω.S, ∃ E : saturation_set → ZMod ((P : ℕ) ^ n),
      w.good_reduction_condition_field_sieve_construction P n τ E (w.twisted_module_map β X))
    (h : Nonempty (w.approximation_structure_field_sieve_construction ω β q n a R B e τ ε)) :
    Nonempty (w.approximation_structure_field_sieve_construction ω β q n a R B (e + 4 * ϱ * sqrt_three_tau_power_plus_tau_h (2 * τ') S) τ' ε) := by
  obtain ⟨ζ⟩ := h
  have h_nonneg_expression : 0 ≤ 4 * (ϱ : ℝ) * sqrt_three_tau_power_plus_tau_h (2 * τ') S := by
    unfold sqrt_three_tau_power_plus_tau_h
    positivity
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.valid_implies_well_formed, ζ.fix,
    fun X hX => main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w (ζ.approx X hX) le_rfl le_rfl (by linarith), fun X hX => ?_⟩⟩
  have hN := ζ.names X hX
  unfold main_construction_data_additive_combinatorics_sieve.permutation_encoding_structure at hN ⊢
  refine prime_weight_structure.weight_exception_sum_bound.mono ω hN le_rfl ?_
  intro P hP hQ E' h_k_exists_3
  obtain ⟨E, hE⟩ := apply_extension X hX P hP
  have d1 := hQ E hE
  have hpr := good_reduction_condition_field_sieve_construction.relation_orthogonality hE h_k_exists_3
  have hp0 : 0 ≤ τ := (independent_family_measure.density_nonneg_equidistribution_zeta_properties_3 _).trans hE.2
  have nonvanishing_log_representation : 0 ≤ (n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (P.2.one_lt.le)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have d2 := additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.distance_bound_via_agreement w.omega_is_good P (a := fun _ : Unit => a) (fun _ => ha) (ϱ := (ϱ : ℝ))
    (fun _ m μ => by exact_mod_cast h_kernel_cond m μ) (unit_domain_lift hE.1) (unit_domain_lift h_k_exists_3.1)
    (τ' := τ + τ') (by linarith) (by linarith) (fun _ => hpr)
  rw [unit_const_family_full_eval, unit_const_family_full_eval] at d2
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at d2
  have hk : sqrt_three_tau_power_plus_tau_h (τ + τ') (n * Real.log P) ≤ sqrt_three_tau_power_plus_tau_h (2 * τ') S := by
    unfold sqrt_three_tau_power_plus_tau_h
    apply Real.sqrt_le_sqrt
    have h1 : (τ + τ') ^ ((3 : ℝ) / 4) ≤ (2 * τ') ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h2 : (τ + τ') * (n * Real.log P) ≤ 2 * τ' * S :=
      mul_le_mul (by linarith) (hn P hP) nonvanishing_log_representation (by linarith)
    linarith
  have rho_pos_3 : (0 : ℝ) ≤ ϱ := ϱ.2
  calc dist (w.truncated_composition_in_kernel P (ζ.Y X)) (w.omega_is_good.span_membership_set P n a E')
      ≤ dist (w.truncated_composition_in_kernel P (ζ.Y X)) (w.omega_is_good.span_membership_set P n a E) + dist (w.omega_is_good.span_membership_set P n a E) (w.omega_is_good.span_membership_set P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * (ϱ : ℝ) * sqrt_three_tau_power_plus_tau_h (2 * τ') S := by
        have : 4 * (ϱ : ℝ) * sqrt_three_tau_power_plus_tau_h (τ + τ') (n * Real.log P) ≤ 4 * (ϱ : ℝ) * sqrt_three_tau_power_plus_tau_h (2 * τ') S :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        linarith

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
