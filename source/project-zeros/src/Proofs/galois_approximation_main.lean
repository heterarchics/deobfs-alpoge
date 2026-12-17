module
public import Proofs.indep_bilinear_inequality
public import Proofs.rational_approx_sum_2
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.module_cover_distance
public import Proofs.finset_sum_pair_ops
public import Proofs.foldr_support_bilinear_bound
import Proofs.probabilistic_independence_bounds_4
import Proofs.good_regime_eventual_bounds
import Proofs.convex_finsum_properties
import Proofs.conditional_expectation
import Proofs.event_probability_bounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem approximation_with_prime_constraints (hI : isometry_on_units w.tomasking_structure) {Γ type_2 : Type} [Fintype Γ] [Fintype type_2] (Θ : place_type_measure_minkowski_constructions L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (place_type_measure_minkowski_constructions L))
    (param_index_for_constant : (product_finite_type → Γ) → w.W.M.F) (h_diag_eq_pow : Eqv param_index_for_constant) (h_ring_int_ne_zero : ∀ X, uniform_random_variable X → is_nonpositive_on_special_set (param_index_for_constant X))
    {R D ε' ζ δ : ℝ}
    (hy₀ : ∀ X, uniform_random_variable X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (param_index_for_constant X) ≤ ε' ∧ norm_from_origin (proj_onto_set y₀) ≤ δ)
    (hζ : ∀ X, uniform_random_variable X → norm_from_origin (param_index_for_constant X) ≤ ζ)
    (t : place_type_measure_minkowski_constructions L → (product_finite_type → Γ × type_2) → w.W.M.F) (ht : ∀ p, eqv_and_measurable_structure (t p))
    (htp : ∀ p E, uniform_random_variable E → field_surj_onto w.tomasking_structure (t p E))
    (r : (p : place_type_measure_minkowski_constructions L) → (product_finite_type → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, uniform_random_variable G → is_nonpositive_on_special_set (r p G)) (γ ϱ : place_type_measure_minkowski_constructions L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : product_finite_type → Γ) (Rx : product_finite_type → type_2) (G : product_finite_type → Θ p), uniform_random_variable (shifted_pair (shifted_pair X Rx) G) →
      γ p ≤ (w.pair_equiv_fin_mul p).b (param_index_for_constant X) ((w.pair_equiv_fin_mul p).base_point (t p (shifted_pair X Rx) ⊞₂ r p G)))
    (h_kernel_cond : ∀ p ∈ Ps, ∀ (X : product_finite_type → Γ) (Rx : product_finite_type → type_2) (G : product_finite_type → Θ p), uniform_random_variable (shifted_pair (shifted_pair X Rx) G) →
      norm_from_origin (t p (shifted_pair X Rx) ⊞₂ r p G) ≤ ϱ p ∧ norm_from_origin (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (is_bounded_element_bounded_integer_matrix_constructions : Fin N → product_finite_type → Γ) (h_matrix_map : Fin N → product_finite_type → type_2)
    (hU : uniform_random_variable fun ω i => (is_bounded_element_bounded_integer_matrix_constructions i ω, h_matrix_map i ω))
    (I : Fin N → Finset pair_index_type_entropy_decomposition_determinant) (hIn : ∀ i, DependsOn (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) (I i : Set pair_index_type_entropy_decomposition_determinant))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : w.geometric_data)
    (h_pos_pow : ∀ p ∈ Ps, ν.n p = (w.pair_equiv_fin_mul p).base_point (span_of_finset_pairwise Finset.univ fun i => t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)))) :
    ∃ (y : Fin N → w.W.M.F) (x : place_type_measure_minkowski_constructions L → w.W.M.F), (∀ p ∈ Ps, 0 ≤ ϱ p) ∧
      (∀ i, w.IsRat (y i) R D) ∧ (∀ i, norm_from_origin (proj_onto_set (y i)) ≤ δ) ∧
      dist (span_of_finset_pairwise Finset.univ y) (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ≤ √N * ε' + N * δ ∧
      norm_from_origin (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ≤ √N * ζ ∧ (∀ p, is_nonpositive_on_special_set (x p)) ∧
      (∀ p ∈ Ps, ∀ i, γ p - ε' * ϱ p ≤ (w.pair_equiv_fin_mul p).b (y i) ((w.pair_equiv_fin_mul p).base_point (x p))) ∧
      (∀ p ∈ Ps, norm_from_origin (x p) ≤ 3 * N * ϱ p) ∧
      (∀ p ∈ Ps, dist ((w.pair_equiv_fin_mul p).base_point (x p)) (ν.n p) ≤ ϱ p) := by
  haveI : w.W.IsDense := w.tomasking_structure.is_dense_field_ext
  obtain ⟨h_indep_subset, h_finite_int_field⟩ := (indep_pi_iff (E := fun i => shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))).mp hU
  obtain ⟨y, hyR, h_directed, hyp, hyb, hyo⟩ := approximation_with_independence_field_galois_approximation w param_index_for_constant h_diag_eq_pow h_ring_int_ne_zero hy₀ hN is_bounded_element_bounded_integer_matrix_constructions h_matrix_map hU I hIn hId
  classical
  choose G J matrix_j_def h_unipotent_radical_subgroup h_symplectic using fun p => exists_power_r_divisors (Θ p) (Finset.univ.biUnion I)
  have h_in_vanishing_ideal : ∀ p, DependsOn (G p) (J p : Set pair_index_type_entropy_decomposition_determinant) := fun p => independent_family_measure.is_implies_depends_on_independent_family_measure_3 (h_symplectic p)
  have h_mem_t_3 : DependsOn (fun ω i => (is_bounded_element_bounded_integer_matrix_constructions i ω, h_matrix_map i ω)) ((Finset.univ.biUnion I : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    fun ω ω' h => funext fun i => hIn i fun n hn =>
      h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_coe.mp hn⟩))
  have coeff_zero_ne : ∀ p, Indep (G p) fun ω i => (is_bounded_element_bounded_integer_matrix_constructions i ω, h_matrix_map i ω) := fun p =>
    indep_of_disjoint_index_sets (h_in_vanishing_ideal p) h_mem_t_3 (matrix_j_def p).symm
  have field_descent_to_valuation : ∀ p i, uniform_random_variable (shifted_pair (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) (G p)) := fun p i =>
    indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h_indep_subset i, h_unipotent_radical_subgroup p, ((coeff_zero_ne p).symm.mono (fun ω ω' h => by
      have := congrFun h i; exact this) (fun ω ω' h => h))⟩
  have rho_pos_3 : ∀ p ∈ Ps, 0 ≤ ϱ p := by
    intro p hp
    have i0 : Fin N := ⟨0, hN⟩
    exact le_trans (norm_nonneg_normed_cone_structure_3 _) (h_kernel_cond p hp (is_bounded_element_bounded_integer_matrix_constructions i0) (h_matrix_map i0) (G p) (field_descent_to_valuation p i0)).2
  have hZT : ∀ α, measurable_wrt (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions α) (h_matrix_map α)) (fun ω i => (is_bounded_element_bounded_integer_matrix_constructions i ω, h_matrix_map i ω)) := fun α ω ω' h => congrFun h α
  have h_ideal_gen_prop : ∀ p, Indep (fun ω α => shifted_pair (is_bounded_element_bounded_integer_matrix_constructions α) (h_matrix_map α) ω) (G p) := fun p => (coeff_zero_ne p).symm
  let K : Fin N → Set w.W.M.F := fun α => {u | stabilizer_of_coloring (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions α) (h_matrix_map α)) u ∧ is_nonpositive_on_special_set u}
  have hK : ∀ α, convex_cone_with_addition (K α) := fun α =>
    ⟨⟨filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _, convex_finset_sum_and_digit_independence.zero_is_in_cone⟩, fun c u hu => ⟨sieve_projection_bounds.scalar_mul_preserves_vanishing hu.1 c,
      w.tomasking_structure.norm_add_nonneg_smul.2.2 c u hu.2⟩, fun u hu v boolean_component_weight => ⟨sieve_projection_bounds.indep_add_mem hu.1 boolean_component_weight.1,
      w.tomasking_structure.norm_add_nonneg_smul.2.1 u v hu.2 boolean_component_weight.2⟩⟩
  have hKN : ∀ α, ∀ u ∈ K α, is_nonpositive_on_special_set u ∧ stabilizer_of_coloring (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions α) (h_matrix_map α)) u := fun α u hu => ⟨hu.2, hu.1⟩
  have h0K : ∀ α, (0 : w.W.M.F) ∈ K α := fun α => (hK α).zero
  have weighted_sum_bound_sieve_approximation_implications : ∀ p α, t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions α) (h_matrix_map α)) ∈ K α := fun p α =>
    ⟨(ht p).eqv.span_implies (h_indep_subset α), (ht p).apply_satisfies _ (h_indep_subset α)⟩
  have h_derivative_bound_2 : ∀ α, param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions α) ∈ K α := fun α =>
    ⟨(h_diag_eq_pow.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.mp (h_indep_subset α)).1).mono (fun ω ω' h => congrArg Prod.fst h),
      h_ring_int_ne_zero _ (indep_pair_iff_probabilistic_independence_bounds_3.mp (h_indep_subset α)).1⟩
  have h_tensor_in_box : span_of_finset_pairwise (Finset.univ : Finset (Fin N)) (fun _ => (0 : w.W.M.F)) = 0 := modular_pair_constructions.sum_zero_is_zero_group_action_rational_approximation fun _ _ => rfl
  have h_condition_7 : ∀ p, stabilizer_of_coloring (G p) (r p (G p)) := fun p => (hr p).span_implies (h_unipotent_radical_subgroup p)
  have h_r_lt_poly_f : ∀ p, is_nonpositive_on_special_set (r p (G p)) := fun p => hr0 p (G p) (h_unipotent_radical_subgroup p)
  have h_frobenius_zero : ∀ p, stabilizer_of_coloring (G p) (0 : w.W.M.F) := fun p => (fixed_set_of_cocycle_nonempty_closed _).1.zero
  have i0 : Fin N := ⟨0, hN⟩
  have zeta_nonneg : 0 ≤ ζ := le_trans (norm_nonneg_normed_cone_structure_3 _) (hζ _ (indep_pair_iff_probabilistic_independence_bounds_3.mp (h_indep_subset i0)).1)
  have hb : norm_from_origin (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ≤ √N * ζ := by
    have h := (full_fold_box_metric_identities h_finite_int_field (modular_update_probability.indep_trivial (Loc.iInf_mem_x h_finite_int_field.1)) hK hKN (x := fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i))
      (x' := fun _ => 0) h_derivative_bound_2 h0K (y := 0) (y' := 0) (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _) (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _)).2.1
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
  refine ⟨y, fun p => (span_of_finset_pairwise Finset.univ fun i => t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) ⊞₂ r p (G p), rho_pos_3, hyR, hyp, hyb,
    hb, ?_, ?_, ?_, ?_⟩
  · intro p
    exact w.tomasking_structure.norm_add_nonneg_smul.2.1 _ _ (full_fold_box_metric_identities h_finite_int_field (h_ideal_gen_prop p) hK hKN (x := fun i => t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)))
      (x' := fun _ => 0) (weighted_sum_bound_sieve_approximation_implications p) h0K (h_condition_7 p) (h_frobenius_zero p)).1 (h_r_lt_poly_f p)
  · intro p hp i
    have dist_lt_half_r : (y i).step_mean = 0 := (hyR i).mean
    have h_step_mean_zero_5 : (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)).step_mean = 0 := (h_ring_int_ne_zero _ (indep_pair_iff_probabilistic_independence_bounds_3.mp (h_indep_subset i)).1).step_mean
    have step_mean_zero_16 : (t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) ⊞₂ r p (G p)).step_mean = 0 :=
      (w.tomasking_structure.norm_add_nonneg_smul.2.1 _ _ (weighted_sum_bound_sieve_approximation_implications p i).2 (h_r_lt_poly_f p)).step_mean
    have hlip := b_lipschitz_in_y_additive_combinatorics_sieve (w.pair_equiv_fin_mul p) dist_lt_half_r h_step_mean_zero_5 (((w.pair_equiv_fin_mul p).g_lipschitz_and_bilinear_bound
      (t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) ⊞₂ r p (G p)) 0).2.1)
    rw [(w.pair_equiv_fin_mul p).dist_projection_to_origin_eq_norm, zero_component_implies_identity_additive_combinatorics_sieve step_mean_zero_16] at hlip
    have hn := (h_kernel_cond p hp (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i) (G p) (field_descent_to_valuation p i)).1
    have hε : 0 ≤ ε' := le_trans dist_nonneg (h_directed i)
    have hm : dist (y i) (param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) * norm_from_origin (t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) ⊞₂ r p (G p)) ≤ ε' * ϱ p :=
      mul_le_mul (h_directed i) hn (norm_nonneg_normed_cone_structure_3 _) hε
    have hg := hγ p hp (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i) (G p) (field_descent_to_valuation p i)
    have h1 : γ p - ε' * ϱ p ≤ (w.pair_equiv_fin_mul p).b (y i) ((w.pair_equiv_fin_mul p).base_point (t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) ⊞₂ r p (G p))) := by
      have := (abs_le.mp hlip).1
      linarith
    refine h1.trans ?_
    have huf : ∀ j, stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (I j)) (t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions j) (h_matrix_map j))) := fun j =>
      (weighted_sum_bound_sieve_approximation_implications p j).1.mono (kernel_distance_bounds.box_x_y_mutual_relation (hIn j))
    have hρ : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (J p)) (r p (G p)) := (h_condition_7 p).mono (kernel_distance_bounds.box_x_y_mutual_relation (h_in_vanishing_ideal p))
    have hJI : ∀ j, Disjoint (J p) (I j) := fun j =>
      ((matrix_j_def p).symm).mono_right (Finset.subset_biUnion_of_mem I (Finset.mem_univ j))
    exact single_index_bessel_inequality hI p dist_lt_half_r (fun j => t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions j) (h_matrix_map j))) I (fun j => htp p _ (h_indep_subset j)) huf
      (fun j => (weighted_sum_bound_sieve_approximation_implications p j).2) i (fun j hj => hyo i j (Ne.symm hj) _ (weighted_sum_bound_sieve_approximation_implications p j).2 (weighted_sum_bound_sieve_approximation_implications p j).1) (J p) (r p (G p))
      hρ (h_r_lt_poly_f p) Finset.univ.toList (Finset.mem_toList.mpr (Finset.mem_univ i)) (Finset.nodup_toList _)
      (fun j _ => hJI j) ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => hId hab)
  · intro p hp
    have hsum := (full_fold_box_metric_identities h_finite_int_field (h_ideal_gen_prop p) hK hKN (x := fun i => t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) (x' := fun _ => 0)
      (weighted_sum_bound_sieve_approximation_implications p) h0K (h_condition_7 p) (h_frobenius_zero p)).2.1
    simp only [h_tensor_in_box, op_zero_right] at hsum
    have house_one_le_one_house_function_and_theta_polynomials : ∀ i, dist (t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) 0 ^ 2 ≤ ϱ p ^ 2 := by
      intro i
      have hi : Indep (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) (G p) := (coeff_zero_ne p).symm.mono (hZT i) (fun ω ω' h => h)
      have h_radius_ineq : is_nonpositive_on_special_set (0 : w.W.M.F) := convex_finset_sum_and_digit_independence.zero_is_in_cone
      have h2 := (pythagorean_indep_families (x := t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) (x' := 0)
        (y := r p (G p)) (y' := 0) hi (hKN i _ (weighted_sum_bound_sieve_approximation_implications p i)).1 h_radius_ineq (by rw [op_zero_right]; exact (hKN i _ (weighted_sum_bound_sieve_approximation_implications p i)).1)
        (weighted_sum_bound_sieve_approximation_implications p i).1 (fixed_set_of_cocycle_nonempty_closed _).1.zero (h_condition_7 p) (h_frobenius_zero p)).1
      simp only [op_zero_right] at h2
      have hn := (h_kernel_cond p hp (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i) (G p) (field_descent_to_valuation p i)).1
      have hn2 : dist (t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) ⊞₂ r p (G p)) 0 ^ 2 ≤ ϱ p ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) hn 2
      nlinarith [sq_nonneg (dist (r p (G p)) 0)]
    have norm_inv_two_real_le_one : dist (r p (G p)) 0 ^ 2 ≤ ϱ p ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (h_kernel_cond p hp (is_bounded_element_bounded_integer_matrix_constructions i0) (h_matrix_map i0) (G p) (field_descent_to_valuation p i0)).2 2
    have hs : ∑ i, dist (t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) 0 ^ 2 ≤ N * ϱ p ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => house_one_le_one_house_function_and_theta_polynomials i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsq : norm_from_origin ((span_of_finset_pairwise Finset.univ fun i => t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) ⊞₂ r p (G p)) ^ 2 ≤
        (3 * N * ϱ p) ^ 2 := by
      show dist _ 0 ^ 2 ≤ _
      have e : dist ((span_of_finset_pairwise Finset.univ fun i => t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) ⊞₂ r p (G p)) 0 ^ 2 =
          ∑ i, dist (t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) 0 ^ 2 + dist (r p (G p)) 0 ^ 2 := hsum
      have hq : 0 ≤ ϱ p ^ 2 := sq_nonneg _
      have hN2 : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have a1 : (N : ℝ) * ϱ p ^ 2 ≤ N ^ 2 * ϱ p ^ 2 := mul_le_mul_of_nonneg_right hN2 hq
      have a2 : ϱ p ^ 2 ≤ N ^ 2 * ϱ p ^ 2 := by nlinarith
      have a3 : (3 * N * ϱ p) ^ 2 = 9 * (N ^ 2 * ϱ p ^ 2) := by ring
      rw [e, a3]
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by have := rho_pos_3 p hp; positivity) |>.2
  · intro p hp
    have h_degree_le_n := (full_fold_box_metric_identities h_finite_int_field (h_ideal_gen_prop p) hK hKN (x := fun i => t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) (x' := fun _ => 0)
      (weighted_sum_bound_sieve_approximation_implications p) h0K (h_condition_7 p) (h_frobenius_zero p)).1
    have h_mem_t_2 : stabilizer_of_coloring (fun ω i => (is_bounded_element_bounded_integer_matrix_constructions i ω, h_matrix_map i ω)) (span_of_finset_pairwise Finset.univ fun i => t p (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) :=
      (fixed_set_of_cocycle_nonempty_closed _).1.span_of_finset_pairwise fun i _ => (weighted_sum_bound_sieve_approximation_implications p i).1.mono (hZT i)
    have hc := (dist_add_indep_eq (h_ideal_gen_prop p) h_degree_le_n h_mem_t_2 (h_condition_7 p) (h_frobenius_zero p)).1
    rw [op_zero_right] at hc
    rw [h_pos_pow p hp]
    refine le_trans ((w.pair_equiv_fin_mul p).g_lipschitz_and_bilinear_bound _ _).1 ?_
    rw [zero_component_implies_identity_additive_combinatorics_sieve (w.tomasking_structure.norm_add_nonneg_smul.2.1 _ _ h_degree_le_n (h_r_lt_poly_f p)).step_mean, zero_component_implies_identity_additive_combinatorics_sieve h_degree_le_n.step_mean, hc]
    exact (h_kernel_cond p hp (is_bounded_element_bounded_integer_matrix_constructions i0) (h_matrix_map i0) (G p) (field_descent_to_valuation p i0)).2

end additive_combinatorics_sieve.Field.field_galois_approximation
