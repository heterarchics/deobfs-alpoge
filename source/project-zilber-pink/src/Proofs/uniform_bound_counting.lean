import Proofs.rank_bound_via_tangent
import Proofs.analytic_density_cover
import Proofs.holomorphic_local_extension

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.N
open Matrix almost_complex_lattice_automorphic augmented_filter_structure
variable {g r : ℕ} {B : augmented_filter_structure g}

theorem existence_of_uniform_bound (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (b : full_theorem_hypotheses) (P : gl_int B.E.n) {c : ℝ} (hc : 0 < c) : ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ (N : ℕ) (l : B.L r) p, 1 ≤ N →
    theta_series_lie_algebra.bounded_element_condition c p.1 → B.E.approximable_by_witness P c (B.shifted_value p) → good_sequence_properties l p → spectral_gap_data l N → ∃ v, quaternion_structure l (C * N ^ (e + 2)) v := by
  obtain ⟨e, ms⟩ := a.l.integral_basis g r c hc
  obtain ⟨C, monomial_inverse_map⟩ := b.existence_of_bounded_coefficients_bounded_approximation_properties_3 B.E P c hc
  have c1 : (1 : ℝ) ≤ 3 ^ e := one_le_pow₀ (by norm_num)
  refine ⟨3 ^ e + |C|, e, le_add_of_le_of_nonneg c1 (abs_nonneg C), fun N l p n1 h1 h2 h3 ⟨h4, N', h5, reduction_coordinate_height_dichotomy⟩ => ?_⟩
  obtain ⟨H, L, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := ms _ _ N h1 h3.1 h4
  obtain ⟨v, v1, v2⟩ := monomial_inverse_map _ _ N' h2 (transcendence_degree.membership_gives_decomposition h3.2) reduction_coordinate_height_dichotomy
  have shift_two : (1 : ℝ) ≤ N := Nat.one_le_cast.2 n1
  have y : ∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ (3 ^ e + |C|) * N ^ (e + 2) := fun z h =>
    le_trans (by exact_mod_cast h) (((pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ 3 * N by linarith) e).trans_eq
      (mul_pow _ _ _)).trans (mul_le_mul (le_add_of_nonneg_right (abs_nonneg C)) (pow_le_pow_right₀ shift_two le_self_add)
        (by positivity) (by positivity)))
  exact ⟨Sum.elim (fun x => H x.1 x.2.1 x.2.2) fun x => v x.1 x.2, Sum.rec (fun x => y _ (bound_iterated _ _ _).1) fun x => (v1 _ _).trans
    (mul_le_mul ((le_abs_self C).trans (le_add_of_nonneg_left (by positivity))) ((pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.2 h5) 2).trans (pow_le_pow_right₀ shift_two le_add_self)) (by positivity) (by positivity)),
    (congrArg (Submodule.span ℂ <| Set.range ·) (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans k_leq_R_bound.symm,
    ⟨L, fun k i j => y _ (bound_iterated k i j).2, card_le_two_pow_T⟩, N', reduction_coordinate_height_dichotomy.1, v2⟩

theorem main_counting_bound_result (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (b : full_theorem_hypotheses) (l1 : dimension_and_lattice_properties) (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) : main_counting_bound_statement_automorphic_transfer_framework := fun g r B M δ κ β _ _ θ 𝒯 P 𝔠 c ε hM h3 hθ hc hε => by
  obtain ⟨C₁, e, c1, hd⟩ := existence_of_uniform_bound (r := r) a b P hc
  obtain ⟨n, _, 𝔊, g1, g2⟩ := root_system_extension_property (g := g) (r := r) a.G.p_adic_lift_bound a.G.analytic_at_coefficient hM hc
  obtain ⟨n', _, h_matrix_set, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := finite_cover_by_property_sets b.aut b.jet_universe_contains_special_set hM b.slice b.extract_witness_from_existential_bounded_field_degree_framework b.analytic_continuation_bound_instance h3 hθ 𝔠
  obtain ⟨m, hm⟩ : ∃ m, ∀ U (T : matrix_quadratic_form_bounds.triplet_structure (g + r)), theta_series_lie_algebra.module_finite_bound U T < m ∧ theta_series_lie_algebra.bilinear_rank U T < m := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  obtain ⟨C, hC⟩ := nat_le_mul_bound.diophantine_union (fun i : (n × n') × Fin m × Fin m => finsupp_of_tuple (β := β) (δ := δ) a b (min_add_x b.aut b.jet_universe_contains_special_set (g1 i.1.1) (eta2_over_eta3_cubed i.1.2) hc)
    hc (show 0 < ε / (e + 2 : ℕ) by positivity) (i.2.1, i.2.2)) (h_matrix_set := {q | approximable_by_witness P 𝔠 c q.1}) fun q h =>
      let ⟨i, u⟩ := g2 _ h.1
      let ⟨j, w⟩ := analytic_zeta_polynomial_dependence_result _ h.2.1
      ⟨((i, j), ⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), ⟨u, w, h.1⟩, rfl⟩
  refine ⟨C * C₁ ^ (ε / (e + 2 : ℕ)), fun N F l f n1 hf hF hcard => ?_⟩
  obtain ⟨_, hp, p', hp', Y, v, q, x, d, r1, r2, minimum_exponential_sum_implies_zero_derivative, rfl, fin24_to_fin4_integer_table, etale_lifting_2, invariant_poly_extension, valuation_growth_bound⟩ := hC ⟨f, hf⟩ (C₁ * N ^ (e + 2)) F l
    (one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ (Nat.one_le_cast.2 n1))) (fun p m =>
      let ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := hF p m
      ⟨u1, u4, u1.1, double_submodule_via_product, hd N _ p n1 u1.1 u1.2.2 double_submodule_via_product triple_product_of_t_minus_one_is_zero⟩) (by
      rwa [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        mul_div_cancel₀ _ (by positivity), ← mul_assoc])
  obtain ⟨t1, t2⟩ := analytic_continuation_in_lie_subalgebra a b l1 choice_q_H_pi_bound r1 r2 minimum_exponential_sum_implies_zero_derivative fin24_to_fin4_integer_table etale_lifting_2 invariant_poly_extension fun t m => (valuation_growth_bound t m).2
  exact ⟨_, hp, p', hp', ((((l1 g r B).2 _ _).1 (hF p' hp').2.1).2 _).2 (((((l1 g r B).2 _ _).1 r2).2 _).1 t1), x, minimum_exponential_sum_implies_zero_derivative, rfl,
    fun t m => (valuation_growth_bound t m).1, t2⟩

end automorphic_transfer_framework.N
