module

public import Proofs.independent_bilinear_bounds
public import Proofs.additive_combination_sieve
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.convex_foldr_approximation
public import Proofs.finset_sum_pair_ops
public import Proofs.conditional_bessel_inequality

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

variable (w : main_construction_data_additive_combinatorics_sieve)

theorem approximation_with_prime_constraints (hI : isometry_on_units w.A) {Γ type_2 : Type} [Fintype Γ] [Fintype type_2] (Θ : Nat.Primes → Type)
    [∀ P, Fintype (Θ P)] [∀ P, Nonempty (Θ P)] (Ps : Finset Nat.Primes)
    (param_index_for_constant : (product_finite_type → Γ) → w.A.M.F) (h_diag_eq_pow : Eqv param_index_for_constant) (h_ring_int_ne_zero : ∀ X, uniform_random_variable X → (param_index_for_constant X).step_mean = 0)
    {R D ε' ζ : ℝ}
    (hy₀ : ∀ X, uniform_random_variable X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (param_index_for_constant X) ≤ ε') (hζ : ∀ X, uniform_random_variable X → norm_from_origin (param_index_for_constant X) ≤ ζ)
    (t : Nat.Primes → (product_finite_type → Γ × type_2) → w.A.M.F) (ht : ∀ P, eqv_and_measurable_structure (t P))
    (htp : ∀ P E, uniform_random_variable E → field_surj_onto w.A (t P E))
    (r : (P : Nat.Primes) → (product_finite_type → Θ P) → w.A.M.F) (hr : ∀ P, Eqv (r P))
    (hr0 : ∀ P G, uniform_random_variable G → (r P G).step_mean = 0) (γ ϱ : Nat.Primes → ℝ)
    (hγ : ∀ P ∈ Ps, ∀ (X : product_finite_type → Γ) (Rx : product_finite_type → type_2) (G : product_finite_type → Θ P), uniform_random_variable (shifted_pair (shifted_pair X Rx) G) →
      γ P ≤ (w.A.pl P).b (param_index_for_constant X) ((w.A.pl P).base_point (t P (shifted_pair X Rx) ⊞₂ r P G)))
    (h_kernel_cond : ∀ P ∈ Ps, ∀ (X : product_finite_type → Γ) (Rx : product_finite_type → type_2) (G : product_finite_type → Θ P), uniform_random_variable (shifted_pair (shifted_pair X Rx) G) →
      norm_from_origin (t P (shifted_pair X Rx) ⊞₂ r P G) ≤ ϱ P ∧ norm_from_origin (r P G) ≤ ϱ P)
    {N : ℕ} (hN : 1 ≤ N) (is_bounded_element_bounded_integer_matrix_constructions : Fin N → product_finite_type → Γ) (h_matrix_map : Fin N → product_finite_type → type_2)
    (hU : uniform_random_variable fun ω i => (is_bounded_element_bounded_integer_matrix_constructions i ω, h_matrix_map i ω))
    (I : Fin N → Finset pair_index_type_entropy_decomposition_determinant) (hIn : ∀ i, DependsOn (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) (I i : Set pair_index_type_entropy_decomposition_determinant))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data w.A)
    (h_pos_pow : ∀ P ∈ Ps, ν.n P = (w.A.pl P).base_point (span_of_finset_pairwise Finset.univ fun i => t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)))) :
    ∃ (y : Fin N → w.A.M.F) (x : Nat.Primes → w.A.M.F), (∀ P ∈ Ps, 0 ≤ ϱ P) ∧
      (∀ i, IsRat w.d (y i) R D) ∧
      dist (span_of_finset_pairwise Finset.univ y) (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ≤ √N * ε' ∧
      norm_from_origin (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ≤ √N * ζ ∧ (∀ P, (x P).step_mean = 0) ∧
      (∀ P ∈ Ps, ∀ i, γ P - ε' * ϱ P ≤ (w.A.pl P).b (y i) ((w.A.pl P).base_point (x P))) ∧
      (∀ P ∈ Ps, norm_from_origin (x P) ≤ 3 * N * ϱ P) ∧
      (∀ P ∈ Ps, dist ((w.A.pl P).base_point (x P)) (ν.n P) ≤ ϱ P) := by
  obtain ⟨h_indep_subset, h_finite_int_field⟩ := (indep_pi_iff (E := fun i => shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))).mp hU
  obtain ⟨y, hyR, h_directed, hyb, hyo⟩ := approximation_with_independence_field_galois_approximation w param_index_for_constant h_diag_eq_pow h_ring_int_ne_zero hy₀ hN is_bounded_element_bounded_integer_matrix_constructions h_matrix_map hU I hIn hId
  classical
  choose G J matrix_j_def h_unipotent_radical_subgroup h_symplectic using fun P => exists_power_r_divisors (Θ P) (Finset.univ.biUnion I)
  have h_in_vanishing_ideal : ∀ P, DependsOn (G P) (J P : Set pair_index_type_entropy_decomposition_determinant) := fun P => independent_family_measure.is_implies_depends_on_independent_family_measure_3 (h_symplectic P)
  have h_mem_t_3 : DependsOn (fun ω i => (is_bounded_element_bounded_integer_matrix_constructions i ω, h_matrix_map i ω)) ((Finset.univ.biUnion I : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    fun ω ω' h => funext fun i => hIn i fun n hn =>
      h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_coe.mp hn⟩))
  have coeff_zero_ne : ∀ P, Indep (G P) fun ω i => (is_bounded_element_bounded_integer_matrix_constructions i ω, h_matrix_map i ω) := fun P =>
    indep_of_disjoint_index_sets (h_in_vanishing_ideal P) h_mem_t_3 (matrix_j_def P).symm
  have field_descent_to_valuation : ∀ P i, uniform_random_variable (shifted_pair (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) (G P)) := fun P i =>
    indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h_indep_subset i, h_unipotent_radical_subgroup P, ((coeff_zero_ne P).symm.mono (fun ω ω' h => by
      have := congrFun h i; exact this) (fun ω ω' h => h))⟩
  have rho_pos_3 : ∀ P ∈ Ps, 0 ≤ ϱ P := by
    intro P hP
    have i0 : Fin N := ⟨0, hN⟩
    exact le_trans (norm_nonneg_normed_cone_structure_3 _) (h_kernel_cond P hP (is_bounded_element_bounded_integer_matrix_constructions i0) (h_matrix_map i0) (G P) (field_descent_to_valuation P i0)).2
  have hZT : ∀ α, measurable_wrt (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions α) (h_matrix_map α)) (fun ω i => (is_bounded_element_bounded_integer_matrix_constructions i ω, h_matrix_map i ω)) := fun α ω ω' h => congrFun h α
  have h_ideal_gen_prop : ∀ P, Indep (fun ω α => shifted_pair (is_bounded_element_bounded_integer_matrix_constructions α) (h_matrix_map α) ω) (G P) := fun P => (coeff_zero_ne P).symm
  let K : Fin N → Set w.A.M.F := fun α => {u | stabilizer_of_coloring (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions α) (h_matrix_map α)) u ∧ u.step_mean = 0}
  have hK : ∀ α, convex_cone_with_addition (K α) := fun α =>
    ⟨⟨(fixed_set_of_cocycle_nonempty_closed _).1.zero, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero⟩, fun c u hu => ⟨(fixed_set_of_cocycle_nonempty_closed _).1.smul c u hu.1, by
      rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hu.2, mul_zero]⟩, fun u hu v boolean_component_weight => ⟨(fixed_set_of_cocycle_nonempty_closed _).1.box u hu.1 v boolean_component_weight.1, by
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hu.2, boolean_component_weight.2, add_zero]⟩⟩
  have hKN : ∀ α, ∀ u ∈ K α, is_nonpositive_on_special_set u ∧ stabilizer_of_coloring (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions α) (h_matrix_map α)) u := fun α u hu => ⟨zero_norm_implies_special_property hu.2, hu.1⟩
  have h0K : ∀ α, (0 : w.A.M.F) ∈ K α := fun α => (hK α).zero
  have weighted_sum_bound_sieve_approximation_implications : ∀ P α, t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions α) (h_matrix_map α)) ∈ K α := fun P α =>
    ⟨(ht P).eqv.span_implies (h_indep_subset α), ((ht P).apply_satisfies _ (h_indep_subset α)).step_mean⟩
  have h_derivative_bound_2 : ∀ α, param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions α) ∈ K α := fun α =>
    ⟨(h_diag_eq_pow.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.mp (h_indep_subset α)).1).mono (fun ω ω' h => congrArg Prod.fst h), h_ring_int_ne_zero _ (indep_pair_iff_probabilistic_independence_bounds_3.mp (h_indep_subset α)).1⟩
  have h_tensor_in_box : span_of_finset_pairwise (Finset.univ : Finset (Fin N)) (fun _ => (0 : w.A.M.F)) = 0 := modular_pair_constructions.sum_zero_is_zero_group_action_rational_approximation fun _ _ => rfl
  have h_condition_7 : ∀ P, stabilizer_of_coloring (G P) (r P (G P)) := fun P => (hr P).span_implies (h_unipotent_radical_subgroup P)
  have h_r_lt_poly_f : ∀ P, (r P (G P)).step_mean = 0 := fun P => hr0 P (G P) (h_unipotent_radical_subgroup P)
  have h_frobenius_zero : ∀ P, stabilizer_of_coloring (G P) (0 : w.A.M.F) := fun P => (fixed_set_of_cocycle_nonempty_closed _).1.zero
  have i0 : Fin N := ⟨0, hN⟩
  have zeta_nonneg : 0 ≤ ζ := le_trans (norm_nonneg_normed_cone_structure_3 _) (hζ _ (indep_pair_iff_probabilistic_independence_bounds_3.mp (h_indep_subset i0)).1)
  have hb : norm_from_origin (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ≤ √N * ζ := by
    have lie_adjoint_and_bilinear_forms : Nat.Primes := ⟨2, Nat.prime_two⟩
    have h := (full_fold_box_metric_identities h_finite_int_field (h_ideal_gen_prop lie_adjoint_and_bilinear_forms) hK hKN (x := fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) (x' := fun _ => 0) h_derivative_bound_2 h0K (h_frobenius_zero lie_adjoint_and_bilinear_forms)
      (h_frobenius_zero lie_adjoint_and_bilinear_forms)).2.1
    simp only [h_tensor_in_box, op_zero_right, dist_self] at h
    have hs : ∑ i, dist (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) 0 ^ 2 ≤ N * ζ ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ =>
        pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (hζ _ (indep_pair_iff_probabilistic_independence_bounds_3.mp (h_indep_subset i)).1) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hsq : norm_from_origin (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ^ 2 ≤ (√N * ζ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      show dist _ 0 ^ 2 ≤ _
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2
  refine ⟨y, fun P => (span_of_finset_pairwise Finset.univ fun i => t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) ⊞₂ r P (G P), rho_pos_3, hyR, hyb, hb,
    ?_, ?_, ?_, ?_⟩
  · intro P
    have := (full_fold_box_metric_identities h_finite_int_field (h_ideal_gen_prop P) hK hKN (x := fun i => t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) (x' := fun _ => 0)
      (weighted_sum_bound_sieve_approximation_implications P) h0K (h_condition_7 P) (h_frobenius_zero P)).1
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, this.step_mean, h_r_lt_poly_f, add_zero]
  · intro P hP i
    have dist_lt_half_r : (y i).step_mean = 0 := (hyR i).mean
    have h_step_mean_zero_5 : (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)).step_mean = 0 := h_ring_int_ne_zero _ (indep_pair_iff_probabilistic_independence_bounds_3.mp (h_indep_subset i)).1
    have step_mean_zero_16 : (t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) ⊞₂ r P (G P)).step_mean = 0 := by
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (weighted_sum_bound_sieve_approximation_implications P i).2, h_r_lt_poly_f, add_zero]
    have hlip := b_lipschitz_in_y_additive_combinatorics_sieve (w.A.pl P) dist_lt_half_r h_step_mean_zero_5 (((w.A.pl P).g_lipschitz_and_bilinear_bound
      (t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) ⊞₂ r P (G P)) 0).2.1)
    rw [(w.A.pl P).dist_projection_to_origin_eq_norm, zero_component_implies_identity_additive_combinatorics_sieve step_mean_zero_16] at hlip
    have hn := (h_kernel_cond P hP (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i) (G P) (field_descent_to_valuation P i)).1
    have hε : 0 ≤ ε' := le_trans dist_nonneg (h_directed i)
    have hm : dist (y i) (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) * norm_from_origin (t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) ⊞₂ r P (G P)) ≤ ε' * ϱ P :=
      mul_le_mul (h_directed i) hn (norm_nonneg_normed_cone_structure_3 _) hε
    have hg := hγ P hP (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i) (G P) (field_descent_to_valuation P i)
    have h1 : γ P - ε' * ϱ P ≤ (w.A.pl P).b (y i) ((w.A.pl P).base_point (t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) ⊞₂ r P (G P))) := by
      have := (abs_le.mp hlip).1
      linarith
    refine h1.trans ?_
    have huf : ∀ j, stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (I j)) (t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions j) (h_matrix_map j))) := fun j =>
      (weighted_sum_bound_sieve_approximation_implications P j).1.mono (kernel_distance_bounds.box_x_y_mutual_relation (hIn j))
    have hρ : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (J P)) (r P (G P)) := (h_condition_7 P).mono (kernel_distance_bounds.box_x_y_mutual_relation (h_in_vanishing_ideal P))
    have hJI : ∀ j, Disjoint (J P) (I j) := fun j =>
      ((matrix_j_def P).symm).mono_right (Finset.subset_biUnion_of_mem I (Finset.mem_univ j))
    exact single_index_bessel_inequality hI P dist_lt_half_r (fun j => t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions j) (h_matrix_map j))) I (fun j => htp P _ (h_indep_subset j)) huf
      (fun j => (weighted_sum_bound_sieve_approximation_implications P j).2) i (fun j hj => hyo i j (Ne.symm hj) _ (weighted_sum_bound_sieve_approximation_implications P j).1) (J P) (r P (G P)) hρ (h_r_lt_poly_f P)
      Finset.univ.toList (Finset.mem_toList.mpr (Finset.mem_univ i)) (Finset.nodup_toList _)
      (fun j _ => hJI j) ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => hId hab)
  · intro P hP
    have hsum := (full_fold_box_metric_identities h_finite_int_field (h_ideal_gen_prop P) hK hKN (x := fun i => t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) (x' := fun _ => 0)
      (weighted_sum_bound_sieve_approximation_implications P) h0K (h_condition_7 P) (h_frobenius_zero P)).2.1
    simp only [h_tensor_in_box, op_zero_right] at hsum
    have house_one_le_one_house_function_and_theta_polynomials : ∀ i, dist (t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) 0 ^ 2 ≤ ϱ P ^ 2 := by
      intro i
      have hi : Indep (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) (G P) := (coeff_zero_ne P).symm.mono (hZT i) (fun ω ω' h => h)
      have h_radius_ineq : is_nonpositive_on_special_set (0 : w.A.M.F) := zero_norm_implies_special_property step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
      have h2 := (pythagorean_indep_families (x := t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) (x' := 0)
        (y := r P (G P)) (y' := 0) hi (hKN i _ (weighted_sum_bound_sieve_approximation_implications P i)).1 h_radius_ineq (by rw [op_zero_right]; exact (hKN i _ (weighted_sum_bound_sieve_approximation_implications P i)).1)
        (weighted_sum_bound_sieve_approximation_implications P i).1 (fixed_set_of_cocycle_nonempty_closed _).1.zero (h_condition_7 P) (h_frobenius_zero P)).1
      simp only [op_zero_right] at h2
      have hn := (h_kernel_cond P hP (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i) (G P) (field_descent_to_valuation P i)).1
      have hn2 : dist (t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) ⊞₂ r P (G P)) 0 ^ 2 ≤ ϱ P ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) hn 2
      nlinarith [sq_nonneg (dist (r P (G P)) 0)]
    have norm_inv_two_real_le_one : dist (r P (G P)) 0 ^ 2 ≤ ϱ P ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (h_kernel_cond P hP (is_bounded_element_bounded_integer_matrix_constructions i0) (h_matrix_map i0) (G P) (field_descent_to_valuation P i0)).2 2
    have hs : ∑ i, dist (t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) 0 ^ 2 ≤ N * ϱ P ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => house_one_le_one_house_function_and_theta_polynomials i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsq : norm_from_origin ((span_of_finset_pairwise Finset.univ fun i => t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) ⊞₂ r P (G P)) ^ 2 ≤ (3 * N * ϱ P) ^ 2 := by
      show dist _ 0 ^ 2 ≤ _
      have e : dist ((span_of_finset_pairwise Finset.univ fun i => t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) ⊞₂ r P (G P)) 0 ^ 2 =
          ∑ i, dist (t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) 0 ^ 2 + dist (r P (G P)) 0 ^ 2 := hsum
      have hq : 0 ≤ ϱ P ^ 2 := sq_nonneg _
      have hN2 : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have a1 : (N : ℝ) * ϱ P ^ 2 ≤ N ^ 2 * ϱ P ^ 2 := mul_le_mul_of_nonneg_right hN2 hq
      have a2 : ϱ P ^ 2 ≤ N ^ 2 * ϱ P ^ 2 := by nlinarith
      have a3 : (3 * N * ϱ P) ^ 2 = 9 * (N ^ 2 * ϱ P ^ 2) := by ring
      rw [e, a3]
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by have := rho_pos_3 P hP; positivity) |>.2
  · intro P hP
    have h_degree_le_n := (full_fold_box_metric_identities h_finite_int_field (h_ideal_gen_prop P) hK hKN (x := fun i => t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) (x' := fun _ => 0)
      (weighted_sum_bound_sieve_approximation_implications P) h0K (h_condition_7 P) (h_frobenius_zero P)).1
    have h_mem_t_2 : stabilizer_of_coloring (fun ω i => (is_bounded_element_bounded_integer_matrix_constructions i ω, h_matrix_map i ω)) (span_of_finset_pairwise Finset.univ fun i => t P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) :=
      (fixed_set_of_cocycle_nonempty_closed _).1.span_of_finset_pairwise fun i _ => (weighted_sum_bound_sieve_approximation_implications P i).1.mono (hZT i)
    have hc := (dist_add_indep_eq (h_ideal_gen_prop P) h_degree_le_n h_mem_t_2 (h_condition_7 P) (h_frobenius_zero P)).1
    rw [op_zero_right] at hc
    rw [h_pos_pow P hP]
    refine le_trans ((w.A.pl P).g_lipschitz_and_bilinear_bound _ _).1 ?_
    rw [zero_component_implies_identity_additive_combinatorics_sieve (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, h_degree_le_n.step_mean, h_r_lt_poly_f, add_zero]), zero_component_implies_identity_additive_combinatorics_sieve h_degree_le_n.step_mean, hc]
    exact (h_kernel_cond P hP (is_bounded_element_bounded_integer_matrix_constructions i0) (h_matrix_map i0) (G P) (field_descent_to_valuation P i0)).2

end additive_combinatorics_sieve
