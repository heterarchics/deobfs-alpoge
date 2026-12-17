import Proofs.mv_poly_height_bound
import Proofs.diophantine_approx_bound_3
import Proofs.dependency_construction
import Proofs.prime_approximation_bounds
import Proofs.diophantine_approximation_step
import Proofs.triangular_modular_transform
import Proofs.scaled_exponent_constraints
import Proofs.real_power_inequalities
import Proofs.weighted_sum_diophantine_bound
import Proofs.sqrt_exponential_decay_bounds
import Proofs.diophantine_parameter_bounds
import Proofs.height_data_and_rules
import Proofs.extended_graph_local_field
import Proofs.sieve_data_conversion
import Proofs.zmod_lattice_rank
import Proofs.expression_tree_distance_bounds
import Proofs.frobenius_lift_filtration

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E
open bounded_height_framework.G (partition_block is_norm_on_R2)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count node_count_map_invariant)

def prime_avoidance_condition_power_of_two_bounds_3 (T : problem_data) (s : module_map_teichmuller.scale_params) (m Q : ℕ) (J : ℝ) (𝒲 : List (boolean_formula (local_field_graph_evaluation.good_point_structure_auxiliary_data_good_points T))) : Prop :=
  ∀ M : ℤ, M ≠ 0 → bounded_height_framework.negation_vector M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, bounded_height_framework.E.admissible_data_approximation_framework_3 T Q J q y e →
    ∃ L : local_field_graph_evaluation.local_field_structure T s m (fun v l => bounded_height_framework.negation_vector (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : measure_minkowski_constructions.greedy_basis_inductive W T.n) (σ : ℝ)
          (E : G.is_norm_on_R2 T.dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ module_map_teichmuller.global_zeta_properties ζ (σ ^ 2) ∧
          probabilistic_independence_bounds.uniform_random_variable (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, bounded_height_framework.E.congruence_modulus_condition q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.approximation_condition_local_field_graph_evaluation T 𝒲 ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {A : adelic_structure} {d : entropy_structure A} {T : problem_data} {s : module_map_teichmuller.scale_params} {m Q' : ℕ} {𝒲 : List (boolean_formula (local_field_graph_evaluation.good_point_structure_auxiliary_data_good_points T))}

theorem prime_avoidance_from_K (K : multivariate_polynomial_homogeneous.scale_params.parameter_data_structure d T.n) (hK : K.all_hypotheses_bundle_decaying_lambda_parameters) (hT : local_field_graph_evaluation.wellformedness_conditions T s m) (hQ : K.Q = 100 * m ^ 3)
    (hQ' : K.Q ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.holds_free_lattice_evaluation (local_field_graph_evaluation.good_point_structure_auxiliary_data_good_points.valid_encoding_structure_conditional_midpoint_protocol T m)) (hsum : (𝒲.map expression_node_count).sum ≤ 35 * m ^ 3) :
    prime_avoidance_condition_power_of_two_bounds_3 T s m Q' K.J 𝒲 := by
  have hN : K.parameter_constraints_decaying_lambda_parameters := hK.from_parameter_inequality_bounds_2
  obtain ⟨h_approx_cond, hlen, -⟩ := multivariate_polynomial_homogeneous.scale_params.key_construction_properties (K := K) (condition_a_implies_condition_b_power_of_two_bounds hT) hQ
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h0 => by
    have := hT.nilpotent_part_in_domain
    norm_num [h0] at this
  have h_m_ne_zero_2 : m ≤ K.Q :=
    hQ ▸ (Nat.le_self_pow three_ne_zero m).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  intro M hM ring_equiv_mul_div_identity
  have norm_sum_eq_m : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) := (multivariate_polynomial_homogeneous.abs_le_exp_of_log_le_multivariate_polynomial_homogeneous ring_equiv_mul_div_identity).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_m_ne_zero_2) hN.j_positive.le))
  obtain ⟨a, haM, intro_2⟩ := hK.existence_nondivisible_element h_approx_cond (T.rules.map (·.ω)) M
    (by rwa [List.length_map]) hM norm_sum_eq_m
  refine ⟨a.q, a.q.2, haM, (hN.min_formula a.q a.mem).2, fun y e hy => ?_⟩
  obtain ⟨hle, hadm, -, -⟩ := multivariate_polynomial_homogeneous.scale_params.scaled_map_satisfies_constraints T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := a.nonempty_solution_set_step_approximation_galois hK h_approx_cond
  obtain ⟨L, hL⟩ := V.exists_evaluation_matching T s m Q' y e hK (condition_a_implies_condition_b_power_of_two_bounds hT) hQ hQ' hy fun r hr =>
    intro_2 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  refine ⟨extracted_data_to_lattice L, ?_⟩
  let g : local_field_graph_evaluation.good_point_structure_auxiliary_data_good_points T → G.step_data_module_map_teichmuller T.dep (T.ι → ℤ) :=
    G.step_data_module_map_teichmuller.map fun v : local_field_graph_evaluation.witt_vector_family T => multivariate_polynomial_homogeneous.scale_params.scaled_exponent_map a.q a.index_to_nat y e v.1
  have h_theta_param : ∀ x ∈ 𝒲.map (·.map g), x.holds_free_lattice_evaluation a.valid_pair_condition_step_approximation_galois := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact boolean_formula.holds_free_lattice_evaluation.bind_2 (q := fun i => a.valid_pair_condition_step_approximation_galois (g i)) (fun i hi => (boolean_formula.holds_atom _ _).2 hi)
      ((hw x₀ hx₀).mono fun i hi => ⟨hadm i.y.1, hi.1, hi.2.1⟩)
  have log_height_upper_bound_height_bounds_and_monotonicity : ((𝒲.map (·.map g)).map expression_node_count).sum ≤ K.Q := by
    simp only [List.map_map, Function.comp_def, node_count_map_invariant, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, h_meromorphic_entries, h_pow_bound_3, eq_inv_right, E, hE, h_main_bound_2⟩ :=
    V.existence_good_prime_approximation hN h_approx_cond (𝒲.map (·.map g)) M h_theta_param log_height_upper_bound_height_bounds_and_monotonicity hM norm_sum_eq_m
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun hq => h_pow_bound_3 (Subtype.ext hq.symm)
  have hσ := hN.bounded_by_constant_q_pow_bounds
  refine ⟨P, inferInstance, inferInstance, A.res P, K.level.greedy_basis_prop P, K.sqrt_kappa_prime,
    multivariate_polynomial_homogeneous.scale_params.modular_transform a.q a.index_to_nat 0 E, ?_, ?_,
    multivariate_polynomial_homogeneous.scale_params.preserves_independence_diophantine_approximation_construction a.index_to_nat 0 E hunit hE, ?_, ?_, ?_⟩
  · intro hdvd
    rcases (Nat.prime_iff_prime_int.1 P.2).dvd_or_dvd hdvd with hd | hd
    · exact h_pow_bound_3 <| Subtype.ext <|
        (Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 hd)
    · exact eq_inv_right hd
  · rw [hN.sqrt_kappa_prime_squared_equals_kappa_prime]
    exact K.level.isExact P h_meromorphic_entries
  · have h2 : 100 * (K.Q : ℝ) ≤ K.lam_constant := by
      simpa using (hN.Q_pow_gap_exceeds_100 (i := 1) (j := 60) (by norm_num)).trans hN.lambda_bound_2
    have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast h_m_ne_zero_2
    linarith [hσ.1, hN.Q_pos]
  · calc K.sqrt_kappa_prime ^ 3 ≤ K.lam_constant ^ 3 :=
          pow_le_pow_left₀ hN.sqrt_kappa_prime_positive.le (by linarith [hσ.2, hN.lam_constant_positive]) 3
      _ ≤ _ := (hN.min_formula P h_meromorphic_entries).1
  · intro y' hy' x hx
    have house_pow_le_pow_house : ∀ {N k e : ℕ} {z z' : ℤ}, e ≤ k → (a.q : ℤ) ^ e * z' ≡ z [ZMOD (N : ℤ)] →
        ((a.q : ℕ) : ZMod N) ^ k * ((z' : ℤ) : ZMod N) =
          ((z * ((a.q : ℕ) : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
      intro N k e z z' he h
      have h₂ := (ZMod.intCast_eq_intCast_iff _ _ N).2 h
      push_cast at h₂ ⊢
      rw [← Nat.sub_add_cancel he, pow_add, mul_assoc, h₂, Nat.add_sub_cancel, mul_comm]
    have hfr : ∀ v, G.step_update T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n)))
        (multivariate_polynomial_homogeneous.scale_params.modular_transform a.q a.index_to_nat 0 E) =
          multivariate_polynomial_homogeneous.scale_params.modular_transform a.q a.index_to_nat (multivariate_polynomial_homogeneous.scale_params.scaled_exponent_map a.q a.index_to_nat y e v) E :=
      fun v => multivariate_polynomial_homogeneous.scale_params.unit_scaling_eval_eq a.index_to_nat _ E hunit _ fun l =>
        house_pow_le_pow_house (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have h_one_le_gr : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have h_one_le_pow_7 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.Q_pow_positive 4) (by positivity), h_one_le_gr]
      nlinarith [mul_le_mul_of_nonneg_left h_one_le_pow_7 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    have hb := (h_main_bound_2 _ (List.mem_map.2 ⟨x, hx, rfl⟩)).trans
      (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    have h2 : (x.map g).eval (fun i => a.build_step_family i.y i.s i.t (i.β * K.sqrt_kappa_prime) P E) =
        (x.map (G.step_data_module_map_teichmuller.map fun v : local_field_graph_evaluation.witt_vector_family T =>
            fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.eval_step_bound (K.level.greedy_basis_prop P) (multivariate_polynomial_homogeneous.scale_params.modular_transform a.q a.index_to_nat 0 E) K.sqrt_kappa_prime) := by
      rw [boolean_formula.eval_map_determinant, boolean_formula.eval_map_determinant]
      congr 1
      funext i
      exact congrArg
          (fun F => (K.level.greedy_basis_prop P F (G.wt T.dep i.s i.t)).step (i.β * K.sqrt_kappa_prime))
        (hfr i.y.1).symm
    rw [node_count_map_invariant] at hb
    have hL' : valued_lattice.val (x.eval (extracted_data_to_lattice L).val) =
        valued_lattice.val ((x.map g).eval V.sub_from) := hL x
    rwa [hL', ← h2]

theorem prime_avoidance_from_pre {S : multivariate_polynomial_homogeneous.siegel_lemma_data_multivariate_polynomial_homogeneous d T.n} {b C : ℕ} {J t : ℝ} (pre : multivariate_polynomial_homogeneous.scale_params.construction_hypothesis S b C J t (100 * m ^ 3))
    (hT : local_field_graph_evaluation.wellformedness_conditions T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.holds_free_lattice_evaluation (local_field_graph_evaluation.good_point_structure_auxiliary_data_good_points.valid_encoding_structure_conditional_midpoint_protocol T m))
    (hsum : (𝒲.map expression_node_count).sum ≤ 35 * m ^ 3) : prime_avoidance_condition_power_of_two_bounds_3 T s m Q' J 𝒲 :=
  prime_avoidance_from_K (multivariate_polynomial_homogeneous.scale_params.default_construction S b J t (100 * m ^ 3))
    ⟨pre.from_parameter_inequality_bounds_2, pre.predicate_implies_property, pre.extract_from_structure, pre.property_parameter_inequality_bounds_2⟩
    hT rfl tol hw hsum

end bounded_height_framework.power_of_two_bounds_2
