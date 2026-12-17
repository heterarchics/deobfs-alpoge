import Proofs.filtration_approximation_properties
import Proofs.reduction_map_determinant_transfer

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.height_quotient_p_adic_specialization
open IntermediateField GT reduction_valuation_roth Submodule Set Filter
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent (dual_basis_structure_galois_valuation_descent p_basis_structure approximation_transfer_3 lattice_structure real_span_lie CompatibleResidueMapClass d_minus)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring unit_congruence_pair GoodValuationFamily full_closure_structure_instance reduction_preserves_trace_and_discriminant_foundations_2)
open transcendence_bounded_freeness.char_zero_reduction_valuation.residue_ring_homomorphism (indicator_of_zero_is_zero norm_one_residue_norm_map indicator_multiplicative_on_set reduction_map_pow residue_map_finset_prod residue_map_algebra_map_commutes)
open derivation_approximation_framework.reduction_mod_ideal_transfer (m_theorem adjugate_matrix_from_b submodule_monotonicity_in_condition reduction_map_det lower_half_digit colon_mono_residue_map_module_structure subgroup_map nz box_scalar_multiple index_three box_power)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
section
variable {K : Type} [Field K] {W : ValuationSubring K}
theorem height_of_inverse {a : K} (m : a ∈ W) (m' : a⁻¹ ∈ W) : real_span_lie W a⁻¹ = (real_span_lie W a)⁻¹ := by
  by_cases z : a = 0
  · rw [z, inv_zero, indicator_of_zero_is_zero, inv_zero]
  · exact eq_inv_of_mul_eq_one_right (by rw [← indicator_multiplicative_on_set m m', mul_inv_cancel₀ z, norm_one_residue_norm_map])
theorem height_of_quotient {a b : K} (upper_half_digit : a ∈ W) (m : b ∈ W) (m' : b⁻¹ ∈ W) : real_span_lie W (a / b) = real_span_lie W a / real_span_lie W b := by
  rw [div_eq_mul_inv, indicator_multiplicative_on_set upper_half_digit m', height_of_inverse m m', div_eq_mul_inv]
theorem quotient_closure_in_W {a b : K} (upper_half_digit : a ∈ W) (m' : b⁻¹ ∈ W) : a / b ∈ W := by
  rw [div_eq_mul_inv]; exact mul_mem upper_half_digit m'
theorem derivation_det_reduction_map_commutes {κ : Type} [Fintype κ] [DecidableEq κ] {D : κ → K → K} {D' : κ → lattice_structure W → lattice_structure W}
    (hD : ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (real_span_lie W a) = real_span_lie W (D i a)) {l : ℕ} {e : Fin l → K} {h : κ → K} (membership_predicate_from_set_family : ∀ j, e j ∈ W)
    (mul_height_exp_bound_algebraic_dependence_transfer_3 : ∀ c, h c ∈ W) (sigma_fst_is_nat_fn : (∏ c, h c)⁻¹ ∈ W) (ex_mem_degree_sum : (Matrix.of fun a c => D a (h c)).det ∈ W) (m : ℕ) :
    real_span_lie W ((∏ j, e j) * ((Matrix.of fun a c => D a (h c)).det / ∏ c, h c) ^ m) =
      (∏ j, real_span_lie W (e j)) * ((Matrix.of fun a c => D' a (real_span_lie W (h c))).det / ∏ c, real_span_lie W (h c)) ^ m := by
  have q := quotient_closure_in_W ex_mem_degree_sum sigma_fst_is_nat_fn
  have e1 : (Matrix.of fun a c => D a (h c)).map (real_span_lie W) = Matrix.of fun a c => D' a (real_span_lie W (h c)) :=
    Matrix.ext fun a c => (hD a _ (mul_height_exp_bound_algebraic_dependence_transfer_3 c)).2.symm
  rw [indicator_multiplicative_on_set (prod_mem fun j _ => membership_predicate_from_set_family j) (pow_mem q m), reduction_map_pow q, height_of_quotient ex_mem_degree_sum (prod_mem fun c _ => mul_height_exp_bound_algebraic_dependence_transfer_3 c) sigma_fst_is_nat_fn, residue_map_finset_prod _ membership_predicate_from_set_family, residue_map_finset_prod _ mul_height_exp_bound_algebraic_dependence_transfer_3,
    reduction_map_det (Matrix.of fun a c => D a (h c)) fun a c => (hD a _ (mul_height_exp_bound_algebraic_dependence_transfer_3 c)).1, e1]
end
theorem p_adic_multivariate_polynomial_specialization {W : unit_congruence_pair dual_algebraic_closure_Q} (hW : GoodValuationFamily W) {K K' ι σ : Type} [Field K] [Algebra dual_algebraic_closure_Q K] [good_ring dual_algebraic_closure_Q K] [Field K'] [Algebra dual_algebraic_closure_Q K'] [good_ring dual_algebraic_closure_Q K']
    [Algebra K K'] [IsScalarTower dual_algebraic_closure_Q K K'] [Finite ι] [Fintype σ] (x : ι → K') (u : K') {l : ℕ} (e : Fin l → K') (h : σ → K') (d : K')
    {P : MvPolynomial σ K} {γ : σ →₀ ℕ} {A B n : ℕ} (hγ : γ ∈ P.support)
    (m : u ^ A * (∏ j, e j) ^ B * (MvPolynomial.aeval h P / (d / u ^ n * ∏ a, h a ^ γ a)) ∈ card_product_bound_T K x ^ A) :
    ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W K p) (W K' p)], ∃ Q : MvPolynomial σ (lattice_structure (W K p)), γ ∈ Q.support ∧ Q.totalDegree < p ∧
      real_span_lie (W K' p) u ^ A * (∏ j, real_span_lie (W K' p) (e j)) ^ B * (real_span_lie (W K' p) u ^ n * MvPolynomial.aeval (real_span_lie (W K' p) ∘ h) Q /
        (real_span_lie (W K' p) d * ∏ a, real_span_lie (W K' p) (h a) ^ γ a)) ∈ card_product_bound_T (lattice_structure (W K p)) (real_span_lie (W K' p) ∘ x) ^ A := by
  have eq : MvPolynomial.aeval h P / (d / u ^ n * ∏ a, h a ^ γ a) = u ^ n * MvPolynomial.aeval h P / (d * ∏ a, h a ^ γ a) := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [eq] at m
  filter_upwards [(eventually_gt_atTop P.totalDegree).filter_mono (inf_le_left : approximation_transfer_3 ≤ atTop), index_three hW K x A,
    nz hW (MvPolynomial.mem_support_iff.1 hγ), (eventually_all_finset P.support).2 fun s _ => hW.mem K (P.coeff s),
    eventually_all.2 fun i => hW.mem K' (h i), eventually_all.2 fun i => hW.mem K' (e i), hW.mem K' d, hW.mem K' u,
    hW.mem K' (MvPolynomial.aeval h P), hW.mem K' (d * ∏ a, h a ^ γ a)⁻¹] with p a b c f g membership_predicate_from_set_family ex_mem_degree_sum mu action_end sigma_fst_is_nat_fn _
  have f' : ∀ s, P.coeff s ∈ W K p := fun s => by
    by_cases h : s ∈ P.support
    · exact f s h
    · rw [MvPolynomial.notMem_support_iff.1 h]; exact zero_mem _
  obtain ⟨Q, field_extension_valuation_closure, existence_of_t_and_pi⟩ := subgroup_map (W' := W K' p) P f' (x := h) g
  have sub : Q.support ⊆ P.support := fun s hs => MvPolynomial.mem_support_iff.2 fun z =>
    MvPolynomial.mem_support_iff.1 hs (by rw [field_extension_valuation_closure, z, indicator_of_zero_is_zero])
  have dg : Q.totalDegree ≤ P.totalDegree := Finset.sup_mono (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) sub
  refine ⟨Q, MvPolynomial.mem_support_iff.2 fun z => c ((field_extension_valuation_closure γ).symm.trans z), dg.trans_lt a, ?_⟩
  have E_in_algebra : ∏ j, e j ∈ W K' p := prod_mem fun j _ => membership_predicate_from_set_family j
  have scaled_square_minus_one : ∏ a, h a ^ γ a ∈ W K' p := prod_mem fun a _ => pow_mem (g a) _
  have d_n_times_sum_squared_plus_one : real_span_lie (W K' p) (∏ a, h a ^ γ a) = ∏ a, real_span_lie (W K' p) (h a) ^ γ a := by
    rw [residue_map_finset_prod _ fun a => pow_mem (g a) (γ a)]
    exact Finset.prod_congr rfl fun a _ => reduction_map_pow (g a) _
  have := lower_half_digit (W := W K p) (W' := W K' p) m
  rw [b, indicator_multiplicative_on_set (mul_mem (pow_mem mu A) (pow_mem E_in_algebra B)) (quotient_closure_in_W (mul_mem (pow_mem mu n) action_end) sigma_fst_is_nat_fn), indicator_multiplicative_on_set (pow_mem mu A) (pow_mem E_in_algebra B),
    height_of_quotient (mul_mem (pow_mem mu n) action_end) (mul_mem ex_mem_degree_sum scaled_square_minus_one) sigma_fst_is_nat_fn, indicator_multiplicative_on_set (pow_mem mu n) action_end, indicator_multiplicative_on_set ex_mem_degree_sum scaled_square_minus_one, d_n_times_sum_squared_plus_one, ← existence_of_t_and_pi, reduction_map_pow E_in_algebra B, residue_map_finset_prod _ membership_predicate_from_set_family] at this
  simp only [reduction_map_pow mu] at this
  exact this
theorem main_result_composition_height_quotient_p_adic_specialization (implies_auxiliary_diophantine_approximation : derivation_approximation_framework.auxiliary_diophantine_approximation_property) (integral_closure_from_factorization : derivation_approximation_framework.def_integral_closure_condition) (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (rel : derivation_approximation_framework.poly_property_implication) : derivation_approximation_framework.submodule_membership_property := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ sym_implies ht hD _ _ W hW m hm n s hs hk hg
  have hR : field_extension_finitely_generated dual_algebraic_closure_Q R := field_extension_finitely_generated.trans sym_implies hD.fg
  haveI := m_theorem sym_implies
  haveI := m_theorem hR
  obtain ⟨M, b, l, N, c, x, X, e, h, θ, ⟨a1, a2, a3⟩, top, theta_nonvanishing_teichmuller_lift_congruence, c0, hθ, hl⟩ := integral_closure_from_factorization Ω R hD.fg κ y D hD m hm n s hs hk hg
  obtain ⟨a, ha⟩ : ∃ a, a = l + 2 + N := ⟨_, rfl⟩
  refine ⟨M, a, c, x, θ, a1, top, theta_nonvanishing_teichmuller_lift_congruence, by omega, c0, hθ, fun q d d0 K hK => ?_⟩
  choose zero_not_in_domain_I h_smoothness_3 st_decompose o s0 sum_x_coords group_span_via_action using a2
  choose P γ A B hγ hP using fun i => hl i (d / X i ^ (m * (c * a + 1) * q)) (div_ne_zero d0 (pow_ne_zero _ (zero_not_in_domain_I i)))
  obtain ⟨D₀, h₀⟩ := (main_result_6_2 dual_algebraic_closure_Q Ω sym_implies τ t ht).1.exists
  obtain ⟨D', h'⟩ := (main_result_6_2 dual_algebraic_closure_Q R hR (τ ⊕ κ) _ (transcendence_basis_glue ht hD.tb)).1.exists
  have scaled_product_param : ∀ i a, D' (.inr i) a = D i a := (rel dual_algebraic_closure_Q Ω R (τ ⊕ κ) κ _ D' D .inr h' hD fun i hi => by
    rcases i with i | i
    · exact ⟨t i, rfl⟩
    · exact absurd ⟨i, rfl⟩ hi).1
  have f1 : (card_product_bound_T Ω (X ^ (l + 2))).FG := finite_index_family_fg _
  have f2 : (span Ω {θ ^ a} * card_product_bound_T Ω s).FG := (fg_span_singleton _).mul (finite_index_family_fg _)
  have le : approximation_transfer_3 ≤ atTop := inf_le_left
  unfold unique_min_weight_coeff set_indicator_representation
  filter_upwards [eventually_all.2 fun i => p_adic_multivariate_polynomial_specialization hW x (X i) (e i) (h i) d (hγ i) (hP i), (full_closure_structure_instance W hW dual_algebraic_closure_Q Ω).1, (full_closure_structure_instance W hW dual_algebraic_closure_Q R).1, transcendence_bounded_freeness.char_zero_reduction_valuation.theta_nonvanishing_bound.eventually_prime_reduction_valuation_finite_generation,
    (reduction_preserves_trace_and_discriminant_foundations_2 W hW Ω R).2 τ t D₀ (adjugate_matrix_from_b h₀), (reduction_preserves_trace_and_discriminant_foundations_2 W hW R R).2 _ _ D' (adjugate_matrix_from_b h'),
    (eventually_gt_atTop (m * (c * a + 1) * (m * q) + 1)).filter_mono le,
    eventually_all.2 fun i => (eventually_gt_atTop (m * (c * a + 1) * B i + 1)).filter_mono le,
    eventually_all.2 fun i => (eventually_ge_atTop (A i + m * (c * a + 1) * q)).filter_mono le,
    eventually_all.2 fun i => hW.mem R (x i), eventually_all.2 fun i => hW.mem R (s i), eventually_all.2 fun i => hW.mem R (s i)⁻¹,
    eventually_all.2 fun i => eventually_all.2 fun j => hW.mem R (e i j), eventually_all.2 fun i => eventually_all.2 fun j => hW.mem R (h i j),
    eventually_all.2 fun i => hW.mem R (∏ c, h i c)⁻¹, eventually_all.2 fun i => hW.mem R (Matrix.of fun a c => D a (h i c)).det,
    hW.mem R θ, hW.mem R d, nz hW d0, eventually_all.2 fun i => nz hW (zero_not_in_domain_I i), eventually_all.2 fun i => nz hW (s0 i),
    index_three hW Ω x (l + 2 + N), box_power hW f1 x N, index_three hW Ω (X ^ (l + 2)) 1, index_three hW Ω s c, box_power hW f2 x a,
    box_power hW (fg_span_singleton (R := Ω) (θ ^ a)) s 1, box_scalar_multiple hW Ω (θ ^ a)]
    with p hI one_le_I1 one_le_two_pow_nat pp nat_index_eq pair_two_eq_add sigma_tendsto_at_top h_bound_46 polynomial_le_exponential_eventually max_valuation ms h_linear_bound_3 membership_predicate_from_set_family mul_height_exp_bound_algebraic_dependence_transfer_3 det_reduction_commutes ring_hom_commutes_with_det h_aeval squared_base_times_linear_param d1 torsion_bound_explicit s1 c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_104 main_classification_result _ C j J hC hp left_kernel_of_one_minus_eps
  obtain ⟨⟨_⟩, _, _⟩ := one_le_I1
  obtain ⟨⟨_⟩, -⟩ := one_le_two_pow_nat
  obtain ⟨E₀, f₀, -⟩ := nat_index_eq
  obtain ⟨E, f, hE⟩ := pair_two_eq_add
  haveI : IsScalarTower (lattice_structure (W dual_algebraic_closure_Q p)) (lattice_structure (W Ω p)) (lattice_structure (W R p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.theta_nonvanishing_bound.residue_map_surjective_residue_ring_homomorphism _ c
    rw [← residue_map_algebra_map_commutes, ← residue_map_algebra_map_commutes, ← residue_map_algebra_map_commutes, ← IsScalarTower.algebraMap_apply]
  have int_mv_polynomial_eval : real_span_lie (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (lattice_structure (W Ω p)) (lattice_structure (W R p)) ∘ real_span_lie (W Ω p) ∘ t) (real_span_lie (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    · exact residue_map_algebra_map_commutes _
    · rfl
  rw [int_mv_polynomial_eval] at f hC
  have hDE : ∀ i, ∀ g ∈ W R p, D i g ∈ W R p ∧ E (.inr i) (real_span_lie (W R p) g) = real_span_lie (W R p) (D i g) := fun i g m => by
    have := hE (.inr i) g m
    rw [scaled_product_param] at this
    exact this
  have zero_constant_coeff_in_span_vars : ∀ i, X i ∈ W R p := fun i => by
    obtain ⟨k, hk⟩ := h_smoothness_3 i
    rw [← hk]
    exact max_valuation k
  have rr : ∀ g ∈ range x, real_span_lie (W R p) g ∈ range (real_span_lie (W R p) ∘ x) := fun g ⟨k, hk⟩ => ⟨k, congrArg (real_span_lie (W R p)) hk⟩
  have teichmuller_lift_zero_teichmuller_lift_aggregation : real_span_lie (W R p) ∘ (X ^ (l + 2)) = (real_span_lie (W R p) ∘ X) ^ (l + 2) := funext fun i => reduction_map_pow (zero_constant_coeff_in_span_vars i) _
  have avg_point_eq : d_minus (W Ω p) (W R p) (card_product_bound_T Ω (X ^ (l + 2))) = card_product_bound_T (lattice_structure (W Ω p)) ((real_span_lie (W R p) ∘ X) ^ (l + 2)) := by
    rw [← teichmuller_lift_zero_teichmuller_lift_aggregation, ← pow_one (card_product_bound_T Ω (X ^ (l + 2))), matrix_divisibility_implies_subspace_preservation, pow_one]
  have uniform_avg_eq : d_minus (W Ω p) (W R p) (span Ω {θ ^ a} * card_product_bound_T Ω s) = span (lattice_structure (W Ω p)) {real_span_lie (W R p) θ ^ a} * card_product_bound_T (lattice_structure (W Ω p)) (real_span_lie (W R p) ∘ s) := by
    rw [← pow_one (card_product_bound_T Ω s), main_result_104, pow_one, main_classification_result, reduction_map_pow h_aeval]
  have rule_pair_triple : matrix_determinant_valuation_condition (k := lattice_structure (W Ω p)) (real_span_lie (W R p) ∘ y) (E <| .inr ·) (real_span_lie (W R p) ∘ x) m (real_span_lie (W R p) ∘ s) (real_span_lie (W R p) ∘ X)
      (fun i => real_span_lie (W R p) ∘ e i) (fun i => real_span_lie (W R p) ∘ h i) N := by
    refine ⟨?_, fun i => ⟨torsion_bound_explicit i, rr _ (h_smoothness_3 i), fun j => ?_, o i, s1 i, fun j => ?_, ?_⟩, ?_⟩
    · have := image_mono (f := real_span_lie (W R p)) a1
      rwa [image_insert_eq, norm_one_residue_norm_map, ← range_comp, ← range_comp] at this
    · have := rr _ (st_decompose i j)
      rw [indicator_multiplicative_on_set (zero_constant_coeff_in_span_vars i) (membership_predicate_from_set_family i j)] at this
      exact this
    · have := rr _ (sum_x_coords i j)
      rw [height_of_quotient (mul_mem (zero_constant_coeff_in_span_vars i) (ms j)) (ms _) (h_linear_bound_3 _), indicator_multiplicative_on_set (zero_constant_coeff_in_span_vars i) (ms j)] at this
      exact this
    · exact (congrArg (real_span_lie (W R p)) (group_span_via_action i)).trans (derivation_det_reduction_map_commutes (D := (D ·)) (D' := (E <| .inr ·)) hDE (membership_predicate_from_set_family i) (mul_height_exp_bound_algebraic_dependence_transfer_3 i) (det_reduction_commutes i) (ring_hom_commutes_with_det i) m)
    · have := colon_mono_residue_map_module_structure (W Ω p) (W R p) a3
      rwa [c1, c2, avg_point_eq] at this
  have h_theta_5 : ∀ i, real_span_lie (W R p) θ * (real_span_lie (W R p) ∘ x) i ∈ card_product_bound_T (lattice_structure (W Ω p)) (real_span_lie (W R p) ∘ s) ^ c := fun i => by
    have := lower_half_digit (W := W Ω p) (W' := W R p) (hθ i)
    rw [four_element_fin_vector, indicator_multiplicative_on_set h_aeval (max_valuation i)] at this
    exact this
  have hj : m * q < j := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right (sigma_tendsto_at_top.trans_eq hp))
  have hq : m * q ≤ a * j := hj.le.trans (Nat.le_mul_of_pos_left j (by omega))
  have hB : ∀ i, B i ≤ j := fun i => (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right ((h_bound_46 i).trans_eq hp))).le
  beta_reduce
  rw [shifted_cl_index, uniform_avg_eq]
  refine submodule_monotonicity_in_condition (implies_auxiliary_diophantine_approximation p (lattice_structure (W dual_algebraic_closure_Q p)) (lattice_structure (W Ω p)) (lattice_structure (W R p)) τ κ _ _ E₀ E C pp f₀ f hC M n b l N _ _ _ _ _ (real_span_lie _ θ) (real_span_lie _ d) m c a q j J
    rule_pair_triple h_theta_5 d1 hm ha hp left_kernel_of_one_minus_eps hq fun i => ?_) (mul_le_mul' le_rfl ((span_singleton_le_iff_mem _ _).2 ?_))
  · obtain ⟨Q, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := hI i
    exact ⟨Q, γ i, A i, B i, field_extension_valuation_closure, existence_of_t_and_pi, hB i, polynomial_le_exponential_eventually i, ev_negation_identity⟩
  · rw [← reduction_map_pow h_aeval, ← indicator_multiplicative_on_set (pow_mem h_aeval _) squared_base_times_linear_param]
    exact lower_half_digit hK
end derivation_approximation_framework.height_quotient_p_adic_specialization
