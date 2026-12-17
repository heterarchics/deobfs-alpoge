module
public import Proofs.galois_valuation_combining
public import Proofs.field_sieve_construction
public import Proofs.bijective_modular_split
public import Proofs.interval_indicator_sum
public import Proofs.shifted_covering_distance
public import Proofs.galois_approximation
public import Proofs.field_sieve_approximation_4
public import Proofs.lipschitz_reduction_sieve
public import Proofs.pairwise_independence_sum
public import Proofs.weighted_prime_exception_bound
public import Proofs.projection_contraction_props
public import Proofs.independence_decomposition
public import Proofs.basis_coord_decompose
public import Proofs.cone_decomposition_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace additive_combinatorics_sieve.Field.field_galois_approximation.cone_decomposition_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem base_case_base_case_and_polynomial_bound (n : ℕ) : decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem condition_monotone_in_epsilon {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε ε' : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)} {V : ν → product_finite_type → 𝓞 L} (h : w.evasion_condition_field_sieve_construction_2 P n ε E V)
    (hε : ε ≤ ε') : w.evasion_condition_field_sieve_construction_2 P n ε' E V :=
  ⟨h.1, fun α τ' => (h.2 α τ').trans hε⟩

theorem bound_d_powP_over_q {sc : sieve_parameter_context} {P : Nat.Primes} (hP : P ∈ sc.ω.S) {q : ℕ} [NeZero q] {d : ℕ} (hd : 1 ≤ d)
    (h : 10 * (d : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) :
    (d : ℝ) * ((P : ℕ) ^ sc.n : ℕ) / q ≤ sc.τ / 4 ∧ (P : ℕ) ^ sc.n ≤ q := by
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have house_pow_le_pow_house : ((P : ℝ)) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_diag _
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hτ := sc.tau_positive_2
  have hτ1 : sc.τ ≤ 1 := by
    have h1 := sc.tau_le_bound_2
    have he := sc.linear_log_cubic_bound
    have hT := sc.sc_T_lower_bound
    have he0 := sc.chain_edge_lengths_positive
    have h_ramification_tower : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (div_nonneg he0.le (by linarith)) h_ramification_tower
    linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have log_height_nonneg : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := pow_nonneg hP0 _
  push_cast
  constructor
  · rw [div_le_iff₀ hq]
    nlinarith
  · have : ((P : ℝ)) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this

theorem jacobian_single_galois {sc : sieve_parameter_context} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc β q a) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) :
    w.good_reduction_element sc (restrict_to_automorphism β fun _ : Unit => a) (fun _ => w.twisted_module_map 1 X) (J.Y X) := by
  classical
  have he : sc.e ≤ 1 / 10 := by
    have h1 := sc.linear_log_cubic_bound
    have hT := sc.sc_T_lower_bound
    have : 1 / sc.T ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  refine ⟨main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.step_mean w J.toapproximation_structure_field_sieve_construction hX, J.approx X hX, ?_⟩
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (J.names X hX) he fun P _ hP E hE => ?_
  have hu : uniform_random_variable (E ((), β)) :=
    @fiberwise_independent _ _ (@instDecidableEqProd _ _ (fun a b => Classical.propDecidable (a = b))
      (fun a b => Classical.propDecidable (a = b))) _ _ _ hE.1 ((), β)
  have fourier_parity : w.good_reduction_condition_field_sieve_construction P sc.n sc.τ (E ((), β)) (fun o => lift_vec_to_O (w.basis_poly_term β) (X o)) := by
    refine ⟨hu, ?_⟩
    have h2 := hE.2 () β
    have e : ∀ o, β • w.twisted_module_map 1 X o = lift_vec_to_O (w.basis_poly_term β) (X o) := fun o => (w.galois_action_equivariance β X o).symm
    simpa only [e] using h2
  have g_lt_encard := w.counting_function_galois_decomposition β P sc.n (b := fun _ : Unit => a) (fun _ => J.iterative_join) E hE.1
  change dist _ (w.omega_is_good.cone_module_from_family P sc.n _ E) ≤ _
  rw [g_lt_encard]
  rw [Finset.univ_unique]
  simp only [span_of_finset_pairwise, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, op_zero_right]
  exact hP _ fourier_parity


theorem jacobian_transfer_extended_params (sc sc' : sieve_parameter_context) (h_omega_ge_half : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hτ' : sc'.τ ≤ sc.τ)
    (h_indep_family_2 : sc.T ≤ sc'.T) (hc : w.supported_by_K_only ≤ sc.T) (coroot_commutes_with_other_e : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (h_e_prime : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.supported_by_K_only * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G)
    (nonvanishing_log_representation : Real.log (sc.G / sc.e) ≤ sc'.T) {M : ℕ} [NeZero M] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.valuation_lifting sc M a) {Y : product_finite_type → vec_mod_q w.D M} (hY : uniform_random_variable Y) :
    w.good_reduction_element sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) (fun _ => w.twisted_module_map 1 Y) (w.product_over_galois_family J Y) := by
  classical
  have moller_column_decomposition : 1 ≤ Fintype.card w.D := by rw [w.card_D_eq_finrank]; exact Module.finrank_pos
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.norm_le_total_norm
  have hcard : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card ≤ Fintype.card w.D := by
    rw [Finset.card_univ, w.card_D_eq_finrank, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have h_sc_lower_bound := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have he0 := sc.chain_edge_lengths_positive
  have zeta_nonneg : ∀ τ₀ : L ≃ₐ[ℚ] L, ∃ ζ : w.approximation_structure_field_sieve_construction sc'.ω τ₀ M sc'.n (a τ₀) sc.G sc.G sc.e sc'.τ sc.e,
      ζ.Y = (J τ₀).Y := fun τ₀ => by
    rw [h_omega_ge_half, hn']
    exact main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w (J τ₀).toapproximation_structure_field_sieve_construction le_rfl le_rfl le_rfl hτ' le_rfl
  choose ζ hζ using zeta_nonneg
  have existence_special_eigenvector : w.product_over_galois_family J Y = span_of_finset_pairwise Finset.univ fun τ₀ => (ζ τ₀).Y Y := by
    simp only [main_construction_data_additive_combinatorics_sieve.product_over_galois_family, hζ]
  rw [existence_special_eigenvector]
  have hN' : (Fintype.card w.D : ℝ) ≤ Real.exp sc'.T := by
    have := Real.add_one_le_exp sc'.T
    linarith
  have hG : 50 * w.supported_by_K_only * ((Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc'.T * sc.G ≤ sc'.G := by
    have hN2 : ((Fintype.card w.D : ℕ) : ℝ) ^ 2 ≤ ((Fintype.card w.D : ℝ) + 2) ^ 2 := by
      have : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      nlinarith
    have h_poly_coeff_nonneg : 0 ≤ 50 * w.supported_by_K_only := by linarith
    have sum_bound_delta_pow : 0 ≤ sc'.T * sc.G := mul_nonneg (by linarith) (by linarith)
    calc 50 * w.supported_by_K_only * ((Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc'.T * sc.G
        = (50 * w.supported_by_K_only * ((Fintype.card w.D : ℕ) : ℝ) ^ 2) * (sc'.T * sc.G) := by ring
      _ ≤ (50 * w.supported_by_K_only * ((Fintype.card w.D : ℝ) + 2) ^ 2) * (sc'.T * sc.G) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2 h_poly_coeff_nonneg) sum_bound_delta_pow
      _ = 50 * w.supported_by_K_only * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G := by ring
      _ ≤ sc'.G := hG'
  have opaque_X_property_from_group_data : w.tendsto_to_zero_transverse_tendsto sc'.ω := by rw [h_omega_ge_half]; exact (J 1).omega_is_valid
  have hst : ∀ α : Unit × (L ≃ₐ[ℚ] L), decreasing_truncated_sequence_prop sc'.n (a α.2) := fun α => by
    rw [hn']; exact (J α.2).iterative_join
  have ha0 : ∀ α : Unit × (L ≃ₐ[ℚ] L), (∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ((), i) ≠ α) →
      a α.2 = 0 := fun α h => absurd rfl (h α.2 (Finset.mem_univ _))
  exact main_construction_data_additive_combinatorics_sieve.main_approximation_theorem_field_galois_approximation_3 w (sc := sc') (ν := Unit) (ι := L ≃ₐ[ℚ] L) Finset.univ
    (N := Fintype.card w.D) hcard moller_column_decomposition (fun τ₀ => ((), τ₀)) (fun i _ j _ h => congrArg Prod.snd h)
    (fun i => a i.2) ha0 hst (q := fun _ => M) (G₀ := sc.G) (e₀ := sc.e) (ε₀ := sc.e) ζ opaque_X_property_from_group_data he0.le
    (fun _ => Y) (fun _ _ => hY) (fun _ => w.twisted_module_map 1 Y) (fun _ _ => rfl) he0 h_e_prime coroot_commutes_with_other_e (by linarith) nonvanishing_log_representation hN' hG

end additive_combinatorics_sieve.Field.field_galois_approximation.cone_decomposition_bounds

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem main_construction_data_additive_combinatorics_sieve.dist_bound_decomposition (sc : sieve_parameter_context) (hc : w.supported_by_K_only ≤ sc.T) (hlo : 1 < sc.lo)
    {β : L ≃ₐ[ℚ] L} {b : ℕ → ℝ → ℝ≥0} {bounding_function_computation_height_and_lattice_definitions v' q : ℕ} [NeZero bounding_function_computation_height_and_lattice_definitions] [NeZero v'] [NeZero q] (hq : q = bounding_function_computation_height_and_lattice_definitions * v')
    (JB : w.field_sieve_data sc β q b) (h_approx_cond_4 : w.field_sieve_data sc β bounding_function_computation_height_and_lattice_definitions b) (X : product_finite_type → vec_mod_q w.D q) (hX : uniform_random_variable X) :
    dist (JB.Y X ⊞₂ kernel_quotient_path_construction w.W (fun o => quotient_mod_v bounding_function_computation_height_and_lattice_definitions v' (X o)))
      (h_approx_cond_4.Y (fun o => reduce_mod_n bounding_function_computation_height_and_lattice_definitions (X o)) ⊞₂ kernel_quotient_path_construction w.W (fun o => quotient_mod_v bounding_function_computation_height_and_lattice_definitions v' (X o))) ≤ 50 * sc.e := by
  classical
  have integral_valued_implies_bounded_denominator : bounding_function_computation_height_and_lattice_definitions = 1 * bounding_function_computation_height_and_lattice_definitions * 1 := by ring
  obtain ⟨ideal_restriction_norm_bound, htop, hind⟩ :=
    indep_pair_iff_probabilistic_independence_bounds_3.1 (preserves_property_under_reduce_split (m0 := 1) (M := bounding_function_computation_height_and_lattice_definitions) (v₁ := 1) integral_valued_implies_bounded_denominator hq hX)
  have hd : 1 ≤ Fintype.card w.D := by rw [w.card_D_eq_finrank]; exact Module.finrank_pos
  have hx := cone_decomposition_bounds.jacobian_single_galois w h_approx_cond_4 ideal_restriction_norm_bound
  have hx' := cone_decomposition_bounds.jacobian_single_galois w JB hX
  refine w.shifted_covering_distance_bound JB.omega_is_valid hc (ν := Unit) (a := restrict_to_automorphism β fun _ => b) ?_ ?_ hx hx' htop.1 htop ?_
    (fun _ c => (bounding_function_computation_height_and_lattice_definitions : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) c) (m := 1) one_pos (by exact_mod_cast hlo) ?_ ?_
  · intro i
    unfold restrict_to_automorphism
    split_ifs
    · exact JB.iterative_join
    · exact cone_decomposition_bounds.base_case_base_case_and_polynomial_bound _
  · intro i k μ
    unfold restrict_to_automorphism
    split_ifs
    · exact JB.le_one k μ
    · simp
  · rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h_coeff_bounded : (1 : ℝ) ≤ bounding_function_computation_height_and_lattice_definitions := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne bounding_function_computation_height_and_lattice_definitions)
    have cons_le_sum_pairs : (0 : ℝ) < v' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne v')
    have boolean_component_weight : (v' : ℝ) ≤ q := by
      rw [hq]; push_cast; nlinarith
    have hl := Real.log_le_log cons_le_sum_pairs boolean_component_weight
    have hlq := JB.log_q_le_t
    have h_ideal_gen_prop := sc.t_upper_bound
    have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hl hD
    push_cast at this ⊢
    linarith
  · intro _
    have h0 : ∀ t, ¬ (w.twisted_module_map 1 X t ≠ ((1 : ℕ) : 𝓞 L) * w.twisted_module_map 1 (fun o => reduce_mod_n bounding_function_computation_height_and_lattice_definitions (X o)) t +
        (bounding_function_computation_height_and_lattice_definitions : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (quotient_mod_v bounding_function_computation_height_and_lattice_definitions v' (X t))) := fun t => by
      simp only [ne_eq, not_not, Nat.cast_one, one_mul]
      exact cone_decomposition_bounds.basis_coordinate_decomposition hq (w.basis_poly_term 1) (X t)
    have hτ := sc.tau_positive_2
    have hp : probability_x (fun t => w.twisted_module_map 1 X t ≠ ((1 : ℕ) : 𝓞 L) * w.twisted_module_map 1 (fun o => reduce_mod_n bounding_function_computation_height_and_lattice_definitions (X o)) t +
        (bounding_function_computation_height_and_lattice_definitions : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (quotient_mod_v bounding_function_computation_height_and_lattice_definitions v' (X t))) = 0 := by
      simp only [probability_x, h0, Set.setOf_false, measureReal_empty]
    rw [hp]
    linarith
  · intro P hP
    obtain ⟨hr, h_pow_bound_8⟩ := cone_decomposition_bounds.bound_d_powP_over_q hP (q := bounding_function_computation_height_and_lattice_definitions) hd h_approx_cond_4.hat
    obtain ⟨E, hE, hI⟩ := cone_decomposition_bounds.existence_of_decomposing_map w (JB.omega_is_valid hP) sc.n h_pow_bound_8 ideal_restriction_norm_bound htop.1 hind
    exact ⟨E, cone_decomposition_bounds.condition_monotone_in_epsilon w hE hr, hI⟩

theorem main_construction_data_additive_combinatorics_sieve.jacobian_sum_transfer (sc sc₁ sc' : sieve_parameter_context) (g : Parameters) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T)
    (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y)
    (hc : w.supported_by_K_only ≤ sc.T) (h_indep_family_2 : sc.T ≤ sc'.T) (h_omega_ge_half : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (h_log_ratio : sc'.lo = sc.lo) (hY' : sc'.Y = sc.Y)
    (hτ' : sc'.τ ≤ sc.τ) (coroot_commutes_with_other_e : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (h_e_prime : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.supported_by_K_only * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (nonvanishing_log_representation : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (amf_construction : flat_sequence g Lp) (iA exponential_map_definition : ℕ) (h_compat : iA ≤ exponential_map_definition) (htA : exponential_map_definition ≤ g.K) {bounding_function_computation_height_and_lattice_definitions : ℕ} [NeZero bounding_function_computation_height_and_lattice_definitions]
    (height_product_bound_height_invariance_and_dependence : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * bounding_function_computation_height_and_lattice_definitions)
    (approx_condition : w.field_sieve_data sc₁ 1 bounding_function_computation_height_and_lattice_definitions (g.interval_indicator_sum iA exponential_map_definition)) (h_approx_cond_4 : w.field_sieve_data sc σ bounding_function_computation_height_and_lattice_definitions (amf_construction.truncated_indicator_sum iA))
    (Y : product_finite_type → vec_mod_q w.D bounding_function_computation_height_and_lattice_definitions) (h_det_is_unit_2 : uniform_random_variable Y) :
    w.good_reduction_element sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => (combine_valuations σ (g.interval_indicator_function iA exponential_map_definition) (amf_construction.truncated_function_extension iA) i.2).iterative_join)
      (fun _ => w.twisted_module_map 1 Y) (approx_condition.Y Y ⊞₂ h_approx_cond_4.Y Y) := by
  exact cone_decomposition_bounds.iterated_cone_decomposition_bound w sc sc₁ sc' g h1 hω hT he hτ hG hlo hY hc h_indep_family_2 h_omega_ge_half hn' h_log_ratio hY' hτ' coroot_commutes_with_other_e h_e_prime
    hG' nonvanishing_log_representation σ amf_construction iA exponential_map_definition h_compat htA height_product_bound_height_invariance_and_dependence approx_condition h_approx_cond_4 Y h_det_is_unit_2

theorem main_construction_data_additive_combinatorics_sieve.dist_bound_triple_decomposition (sc sc₁ sc' : sieve_parameter_context) (g : Parameters) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω)
    (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo)
    (hY : sc₁.Y = sc.Y) (hc : w.supported_by_K_only ≤ sc.T) (h_indep_family_2 : sc.T ≤ sc'.T) (h_omega_ge_half : sc'.ω = sc.ω) (hn' : sc'.n = sc.n)
    (h_log_ratio : sc'.lo = sc.lo)
    (hY' : sc'.Y = sc.Y) (hτ' : sc'.τ ≤ sc.τ) (coroot_commutes_with_other_e : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (h_e_prime : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.supported_by_K_only * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (nonvanishing_log_representation : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (amf_construction : flat_sequence g Lp) (iA exponential_map_definition : ℕ) (h_compat : iA ≤ exponential_map_definition) (htA : exponential_map_definition ≤ g.K)
    {m0 M v₁ v' bounding_function_computation_height_and_lattice_definitions q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] [NeZero bounding_function_computation_height_and_lattice_definitions] [NeZero q]
    (hA : bounding_function_computation_height_and_lattice_definitions = m0 * M * v₁) (hq : q = bounding_function_computation_height_and_lattice_definitions * v') (hm0 : (m0 : ℝ) ≤ w.supported_by_K_only) (hclo : w.supported_by_K_only < sc.lo)
    (height_product_bound_height_invariance_and_dependence : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * M)
    (approx_condition : w.field_sieve_data sc₁ 1 bounding_function_computation_height_and_lattice_definitions (g.interval_indicator_sum iA exponential_map_definition)) (h_approx_cond_4 : w.field_sieve_data sc σ bounding_function_computation_height_and_lattice_definitions (amf_construction.truncated_indicator_sum iA))
    (J : w.valuation_lifting sc M (fun τ' => (combine_valuations σ (g.interval_indicator_function iA exponential_map_definition) (amf_construction.truncated_function_extension iA) τ').iterative_join))
    (X : product_finite_type → vec_mod_q w.D q) (hX : uniform_random_variable X) :
    dist ((approx_condition.Y (fun o => reduce_mod_n bounding_function_computation_height_and_lattice_definitions (X o)) ⊞₂ h_approx_cond_4.Y (fun o => reduce_mod_n bounding_function_computation_height_and_lattice_definitions (X o))) ⊞₂
        kernel_quotient_path_construction w.W (fun o => split_with_pre_reduce m0 M v₁ bounding_function_computation_height_and_lattice_definitions (X o)))
      (w.product_over_galois_family J (fun o => middle_component_mod_M m0 M (X o)) ⊞₂ kernel_quotient_path_construction w.W (fun o => split_with_pre_reduce m0 M v₁ bounding_function_computation_height_and_lattice_definitions (X o))) ≤ 50 * sc'.e := by
  classical
  obtain ⟨hmid, h_k_g_snd, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (decomposition_preserves_measurable_set hA hq hX)
  obtain ⟨ideal_restriction_norm_bound, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (preserves_property_under_reduce_split hA hq hX)
  have hd : 1 ≤ Fintype.card w.D := by rw [w.card_D_eq_finrank]; exact Module.finrank_pos
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have h_max_eq_sup : (1 : ℝ) ≤ m0 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m0)
  have h_mul_nonneg_7 : (1 : ℝ) ≤ v₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne v₁)
  have tau_nonneg_3 := sc'.tau_positive_2
  have hMq : (M : ℝ) ≤ bounding_function_computation_height_and_lattice_definitions := by
    have h1 : (1 : ℝ) ≤ m0 * v₁ := one_le_mul_of_one_le_of_one_le h_max_eq_sup h_mul_nonneg_7
    rw [hA]; push_cast; nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ M)]
  have h_height_lower_bound : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * bounding_function_computation_height_and_lattice_definitions :=
    height_product_bound_height_invariance_and_dependence.trans (mul_le_mul_of_nonneg_left hMq tau_nonneg_3.le)
  have hx := cone_decomposition_bounds.jacobian_transfer_extended_params w sc sc' h_omega_ge_half hn' hτ' h_indep_family_2 hc coroot_commutes_with_other_e h_e_prime hG' nonvanishing_log_representation J hmid
  have hx' := w.jacobian_sum_transfer sc sc₁ sc' g h1 hω hT he hτ hG hlo hY hc h_indep_family_2 h_omega_ge_half hn' h_log_ratio hY' hτ' coroot_commutes_with_other_e h_e_prime hG' nonvanishing_log_representation
    σ amf_construction iA exponential_map_definition h_compat htA h_height_lower_bound approx_condition h_approx_cond_4 (fun o => reduce_mod_n bounding_function_computation_height_and_lattice_definitions (X o)) ideal_restriction_norm_bound
  have omega_valid : w.tendsto_to_zero_transverse_tendsto sc'.ω := by rw [h_omega_ge_half, ← hω]; exact approx_condition.omega_is_valid
  have h_case : w.supported_by_K_only ≤ sc'.T := hc.trans h_indep_family_2
  refine w.shifted_covering_distance_bound omega_valid h_case (ν := Unit)
    (a := fun i => (combine_valuations σ (g.interval_indicator_function iA exponential_map_definition) (amf_construction.truncated_function_extension iA) i.2).iterative_join) ?_
    (fun i k μ => (J i.2).le_one k μ) hx hx' h_k_g_snd.1 h_k_g_snd ?_ (fun _ c => reconstruct_from_split (w.basis_poly_term 1) m0 M c) (m := m0)
    (Nat.pos_of_ne_zero (NeZero.ne m0)) (by rw [h_log_ratio]; linarith) ?_ ?_
  · intro i
    rw [hn']
    exact (J i.2).iterative_join
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hvm : (v₁ : ℝ) * m0 ≤ bounding_function_computation_height_and_lattice_definitions := by
      rw [hA]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left hM1 (by positivity : (0 : ℝ) ≤ v₁ * m0)]
    have hl : Real.log v₁ + Real.log m0 ≤ Real.log bounding_function_computation_height_and_lattice_definitions := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) hvm
    have hlq := approx_condition.log_q_le_t
    rw [hT] at hlq
    have h_ideal_gen_prop := sc'.t_upper_bound
    have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hl hD
    nlinarith
  · intro _
    have h0 : ∀ t, ¬ (w.twisted_module_map 1 (fun o => reduce_mod_n bounding_function_computation_height_and_lattice_definitions (X o)) t ≠ (m0 : 𝓞 L) * w.twisted_module_map 1 (fun o => middle_component_mod_M m0 M (X o)) t +
        reconstruct_from_split (w.basis_poly_term 1) m0 M (split_with_pre_reduce m0 M v₁ bounding_function_computation_height_and_lattice_definitions (X t))) := fun t => by
      simp only [ne_eq, not_not]
      exact coordinate_of_scaled_element_formula_alt hA hq (w.basis_poly_term 1) (X t)
    have hp : probability_x (fun t => w.twisted_module_map 1 (fun o => reduce_mod_n bounding_function_computation_height_and_lattice_definitions (X o)) t ≠ (m0 : 𝓞 L) *
        w.twisted_module_map 1 (fun o => middle_component_mod_M m0 M (X o)) t + reconstruct_from_split (w.basis_poly_term 1) m0 M (split_with_pre_reduce m0 M v₁ bounding_function_computation_height_and_lattice_definitions (X t))) = 0 := by
      simp only [probability_x, h0, Set.setOf_false, measureReal_empty]
    rw [hp]
    linarith
  · intro P hP
    have valuation_bound_5 : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * M := by rw [hY', hn']; exact height_product_bound_height_invariance_and_dependence
    obtain ⟨hr, h_pow_bound_8⟩ := cone_decomposition_bounds.bound_d_powP_over_q hP (q := M) hd valuation_bound_5
    obtain ⟨E, hE, hI⟩ := cone_decomposition_bounds.existence_of_decomposing_map w (omega_valid hP) sc'.n h_pow_bound_8 hmid h_k_g_snd.1 hind
    exact ⟨E, cone_decomposition_bounds.condition_monotone_in_epsilon w hE hr, hI⟩

end additive_combinatorics_sieve.Field.field_galois_approximation
