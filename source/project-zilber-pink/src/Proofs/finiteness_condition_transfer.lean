import Proofs.derivation_property_wrapper
import Proofs.bounded_prime_finiteness

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure
open Matrix Complex almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H Filter Topology Metric
open MvPolynomial (eval)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out relation_path_of_length well_separated_set weight_ker_subgroup matrix_compatibility_under_map weight_exception_sum_bound size_bound_class int_to_complex_polynomial zero_t sub_module_closure_inductive fraction_ring_embedding cocycle_like_condition p_adic_valuation_bound_spectral_decomposition_core transfer_structure_embedding_tower_proportionality perturbed_point close_to_complement relation_base_case_iff_equality relation_path_successor_decomposition upper_half_plane_nat_add imaginary_unit_in_upper_half_plane exists_dominating_exponent prime_avoidance_product_bound)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
open fast_growing_bounds_algebraic.gl_scaling_invariance (extract_witness_from_existential_bounded_field_degree_framework)
variable {D : data_bundle_almost_complex_lattice_automorphic} {c c₀ c₁ c₂ c₃ c₄ h_witness_32 C : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer.G (monotone_in_c_predicate exp_lower_bound_group_action_estimates)
def finiteness_condition_two_params (D : data_bundle_almost_complex_lattice_automorphic) (c₁ c₂ : ℕ) := extract_witness_from_existential_bounded_field_degree_framework fun h : subvariety_rank_equivalence ∧ gl_n_over_l => fin h.1 h.2 D c₁ c₂
def finiteness_condition_multi_param (D : data_bundle_almost_complex_lattice_automorphic) (c₀ : ℕ) := extract_witness_from_existential_bounded_field_degree_framework fun h : (group_action_bounds ∧ main_statement ∧ gl_n_over_l) ∧ subvariety_rank_equivalence ∧ core_or_divisibility_statement ∧ uniqueness_claim ∧ growth_bound_def =>
  one_2 h.1.1 h.1.2.1 h.1.2.2 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 D c₀

theorem group_cobound_existence (scaled_sum_in_span : fast_growing_bounds_algebraic.H.h_apply_property_3 D c₃) (gp : fast_growing_bounds_algebraic.H.h_apply_property_4 D.n c₄) : finiteness_condition_two_params D c₁ c₂ (c₁ * c₂ + c₁ * (c₃ + 1) + (c₄ + 1) + c₄) := by
  have hc := fast_growing_bounds_algebraic.H.poly_eval_comp (K := c₁ * c₂ + c₁ * (c₃ + 1)) (a := c₁ * c₂ + c₁ * (c₃ + 1)) (by push_cast; exact le_rfl) (c₄ + 1)
  generalize c₁ * c₂ + c₁ * (c₃ + 1) + (c₄ + 1) = c at hc ⊢
  refine fun G _ σ σ' A y o Y B K m ho e gen f f' hY hB hy s s' m1 double_poly_map => ?_
  obtain rfl := funext ho
  subst e
  obtain ⟨b, -⟩ := scaled_sum_in_span G σ σ' A y _ hB hy s s'
  obtain ⟨sc_reaches_class, n1, shift_two, degree_triple⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (twisted_product_property σ σ' f f' y) (hB.trans (power_ge_self hB _))
    fun k γ hw => exp_poly_monotone (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * sc_reaches_class, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul double_poly_map shift_two (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · exact (degree_triple l hl (fun k => hd (k.mul_left _)) ((AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v').comp
      (Int.castRingHom (ZMod l)).mapMatrix.toAddMonoidHom)).elim (fun k => (hd ((h fun γ => sub_eq_zero.1 (k γ)).mul_right _)).elim)
      (monotone_in_c_predicate (fun _ k => sub_eq_zero.2 k) (by omega))
theorem weight_modification_step (height_bind_le : main_statement) (equiv_preserves_unit_coordinate : fast_growing_bounds_algebraic.H.h_apply_property_2 D c₁) (bounded_order_property_holds : fast_growing_bounds_algebraic.H.h_apply_property_5 D c₂) (fin : finiteness_condition_two_params D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂ c₃)
    (en : fast_growing_bounds_algebraic.H.h_apply_property_6 D c₄) (combined_gauge_map : fast_growing_bounds_algebraic.H.h_apply_property_8 D c₀ h_witness_32) : finiteness_condition_multi_param D c₀ (c₃ + (h_witness_32 + 1) * c₄) := by
  refine fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp hN submatrix_2 => ?_
  have G := P.h_mu_property height_bind_le
  have hY := P.two
  have ms := pt_map_in_admissible_set (R := R) P.block_to_move_alt.1 hs
  have implies_E : ¬ Core (threshold_count R Γ false) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := combined_gauge_map g R Γ _ A a Y G hb
    refine submatrix_2 (monotone_in_Y_bound ?_ (en Γ _ _ A _ G.height_bind_le G.gen (hY.trans (power_ge_self hY h_witness_32)) _ ms τ hτ U N v U' N' ha hp k h1 h2
      (h3.trans (pow_le_pow_right₀ (by linarith) h_witness_32.le_succ)) (h4 _ ms)))
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  have e0 := exp_lower_bound_group_action_estimates hY
  have l1 := power_ge_self e0 c₁
  have choice_q_H_pi_bound := l1.trans (power_ge_self (e0.trans l1) c₁)
  have m_divisible_by_three := choice_q_H_pi_bound.trans (power_ge_self (e0.trans choice_q_H_pi_bound) c₁)
  have m0 : ∀ j, R.pt j (a.β 0) ∈ D.X := (G.base.2.2.2 0 (mem_ball_self G.base.1.1)).2
  have sz := fun y m y' m' (q : Eqv D (Real.exp Y) y y') B (l : Real.exp Y ≤ B) =>
    ((((equiv_preserves_unit_coordinate y m).2 y' m').2 _ q).2 B (e0.trans l) l)
  have up : ∀ {B : ℝ}, Real.exp Y ≤ B → B ^ c₁ ≤ B ^ (c₁ + 1) := fun l => pow_le_pow_right₀ (by linarith) c₁.le_succ
  have extract_witness_from_existential_bounded_field_degree_framework := fun j (γ : D.tag_of 3) q n => ((sz _ (m0 j) _ (group_action_preserves_subset γ (m0 j)) q _ choice_q_H_pi_bound n).2 _ γ.2 rfl).imp (exp_poly_monotone · (up choice_q_H_pi_bound))
    (exp_poly_monotone · (up choice_q_H_pi_bound))
  have s0 : approx_condition_A (threshold_count R Γ false) A _ := fun γ m => extract_witness_from_existential_bounded_field_degree_framework false _ (P.eq γ m false) (hb.trans choice_q_H_pi_bound)
  obtain ⟨r1, r2⟩ := bounded_order_property_holds Γ _ _ A _ G.height_bind_le G.gen (e0.trans m_divisible_by_three) _ ms U N v (L.strong_implies_weak_condition ha.1) hp (hN.trans m_divisible_by_three) s0
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (h_witness_32 + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b graded_alg_hom_iterated q ne => ?_, fun T q ne => ?_⟩
  · have s1 : approx_condition_A (threshold_count R Γ true) A _ := fun γ m => extract_witness_from_existential_bounded_field_degree_framework true _ (P.eq γ m true) ((sz _ (graded_alg_hom_iterated.2 true) _ (m0 true) (equiv_symm_derivation_property_equivalence (q true)) _ l1
      ((sz _ (m0 false) _ (graded_alg_hom_iterated.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨m, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := (r1 s1 ⟨b, graded_alg_hom_iterated⟩ ne).resolve_left implies_E
    exact bounded_prime_predicate.mono w (fun l k v' => monotone_in_c_predicate (fun _ x => x) (Nat.le_add_right _ _) (k _ v' (unit_shift_lemma l v')))
      (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.height_bind_le.four true) (G.height_bind_le.four false) hY (e0.trans m_divisible_by_three) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans m_divisible_by_three)) s1 s0 matrix_right_inverse matrix_left_inverse)
  · have majorant_bound_xkt := (extract_witness_from_existential_bounded_field_degree_framework false _ q (hb.trans choice_q_H_pi_bound)).1
    obtain ⟨m, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := (r2 T majorant_bound_xkt ne).resolve_left implies_E
    exact bounded_prime_predicate.mono w (fun l k => monotone_in_c_predicate (fun _ x => x) (Nat.le_add_right _ _) (k _ _ (unit_shift_lemma l)))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.height_bind_le.four false) (G.height_bind_le.four false) hY (e0.trans m_divisible_by_three) majorant_bound_xkt s0 s0 matrix_right_inverse matrix_left_inverse)
theorem finiteness_transfer_to_fintype {c1 c2 : ℕ} (h1 : parameterized_application_property D c₀ c1) (h2 : finiteness_condition_multi_param D c₀ c2) (d : Type) [Fintype d] :
    fast_growing_bounds_algebraic.H.h_apply_property_9 D c₀ d ((c1 + 2) * c2 + 2) := by
  obtain ⟨_, existence_of_commuting_projection⟩ := Ab.existence_of_commuting_projection L.field_property_instance D
  refine fun g R e _ X h S Γ hX a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 => ?_
  obtain ⟨r, y, n, β, affine_transform, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7
  refine ⟨r, y, n, β, affine_transform, T, hP, fun s hs U N v K κ bound_iterated k_leq_R_bound card_le_two_pow_T => or_iff_not_imp_left.2 fun P_holds_for_algebra_map => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have implies_sum_bounds : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ implies_sum_bounds (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ implies_sum_bounds (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 2 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.map_submodule_by_linear fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (domain_equiv_map_iff α bound_iterated)
    ((existence_of_commuting_projection U _ N v (L.strong_implies_weak_condition bound_iterated.1) k_leq_R_bound).2.2 _ α.2) (card_le_two_pow_T.trans (Real.exp_le_exp.2 hXY)) fun k => P_holds_for_algebra_map (monotone_in_Y_bound (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (action_inv_right α.1 (R.pt false s.2.1) ▸ action_preserves_bound_Y α⁻¹ k))
  have prime_bound : ∀ i z, multiplicative_action_instance (α * (κ i)⁻¹).1 (multiplicative_action_instance (κ i).1 z) = multiplicative_action_instance α.1 z := fun i z => (action_composition_group_action_height_bounds_2 _ _ _).trans (congrArg _ (action_inv_right _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, bounded_prime_predicate ((X ^ c1 + K) ^ c2) fun l => (∃ b, structure_good_function D (fun u => R.pt false (β i u).1) b ∧
      structure_good_function D (fun u => R.pt true (β i u).1) (multiplicative_action_instance (κ i).1 b)) → R.pt true s.2.1 ≠ multiplicative_action_instance (κ i).1 (R.pt false s.2.1) →
      ∀ v', fraction_ring_embedding K ((c1 + 2) * c2 + 2) fun γ : Γ => lam R l (gamma_existence_2 l v) v' (κ i) (T i) γ true := fun i => by
    refine bounded_prime_predicate.compose_bounded_search_witness p0 fun ⟨b, l1, choice_q_H_pi_bound⟩ => bounded_prime_predicate.compose_bounded_search_witness p0 fun ne => bounded_prime_predicate.mono le_rfl (fun l k v' => ?_)
      ((H i).1 (multiplicative_action_instance α.1 b) ?_ ?_ fun z => ne ?_)
    · refine monotone_in_c_predicate (fun γ q => ?_) cc (k (gamma_existence_2 l (α * (κ i)⁻¹).1.1 * v' * gamma_existence_2 l (α * (κ i)⁻¹).1⁻¹.1))
      have := conjugation_reduction_identity l α (α * (κ i)⁻¹) (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) q
      rw [show α * (κ i)⁻¹ * (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) * α⁻¹ = α * (κ i)⁻¹ * R.ρ true γ * (α * (κ i)⁻¹)⁻¹ *
        (α * R.ρ false γ * α⁻¹)⁻¹ by group] at this
      exact this
    · have matrix_entry_bound_conjTranspose : ∀ γ : D.tag_of 3, Continuous (multiplicative_action_instance γ.1) := fun γ => (L.gl_int_to_matrix_R ℝ γ.1).mulVecLin.continuous_of_finiteDimensional
      refine ⟨mem_closure_of_tendsto (b := atTop) (f := fun (t : ℝ) j => multiplicative_action_instance (cond j (α * (κ i)⁻¹) α).1 (R.pt j (β i (t * I)).1))
        (tendsto_pi_nhds.2 fun j => ?_) ((eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
        ⟨_, (hP.commutator_x i).2 (t * I) (by simpa [bounded_coefficient_condition_bounded_growth_radical] using ht), rfl⟩), fun _ => group_action_preserves_subset α l1.1⟩
      cases j
      · exact ((matrix_entry_bound_conjTranspose α).tendsto _).comp l1.2
      · have := ((matrix_entry_bound_conjTranspose (α * (κ i)⁻¹)).tendsto _).comp choice_q_H_pi_bound.2
        rw [prime_bound] at this
        exact this
    · rintro (_ | _)
      · exact equiv_invariant_under_rotation α ((hE i false).2 b l1)
      · have := equiv_invariant_under_rotation (α * (κ i)⁻¹) ((hE i true).2 _ choice_q_H_pi_bound)
        rw [prime_bound] at this
        exact this
    · exact (action_inv_right (α * (κ i)⁻¹).1 _).symm.trans ((congrArg _ (Eq.trans z (prime_bound i _).symm)).trans (action_inv_right _ _))
  have A2 : ∀ i, bounded_prime_predicate ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 →
      ∀ v', fraction_ring_embedding K ((c1 + 2) * c2 + 2) fun γ : Γ => lam R l (gamma_existence_2 l v) v' (κ i) (T i) γ false := fun i => by
    refine bounded_prime_predicate.compose_bounded_search_witness p0 fun ne => bounded_prime_predicate.mono le_rfl (fun l k _ => monotone_in_c_predicate (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (conjugation_action_compatibility α _ _)).mpr (equiv_invariant_under_rotation α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := conjugation_reduction_identity l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← reduction_mul_multiplicative l α.1.1, ← reduction_mul_multiplicative l (α.1.1 * v)] at this
    exact this
  refine bounded_prime_predicate.mono ?_ (fun l k i v' => ⟨fun x z => (k i).1 x z v', fun x => (k i).2 x v'⟩) (prime_avoidance_product_bound _ _ A1 A2)
  have := hP.card
  calc (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr <;> linarith
    _ = _ := by rw [← pow_mul]; ring
theorem final_finiteness_result : fast_growing_bounds_algebraic.H.main_convergence_implication := fun fiber_nonempty_under_nonvanishing bp two ind height_bind_le g1 D R c₀ d _ z p_adic_prime_nonzero => by
  have f_preserves_bound := z.tower_one_lower_bound
  obtain ⟨⟨_, l1, eq⟩, ⟨_, choice_q_H_pi_bound, scaled_sum_in_span⟩, ⟨_, m_divisible_by_three, gp⟩, ⟨_, choice_cp_log_q_bound, bounded_order_property_holds⟩, ⟨_, le_H_plus_one_times_pi, en⟩, ⟨_, choice_H_plus_one_le_2_b, ch⟩, _, choice_b_le_T, combined_gauge_map⟩ := g1 D R c₀ z p_adic_prime_nonzero
  obtain ⟨_, not_dvd_eight, bp⟩ := fast_growing_bounds_algebraic.H.Q_holds_for_large_primes (bp R f_preserves_bound)
  obtain ⟨_, galois_gl_finite_fiber_3, two⟩ := fast_growing_bounds_algebraic.H.Q_holds_for_large_primes (two R f_preserves_bound)
  obtain ⟨_, field_descent_valuation_3, us⟩ := z.us
  refine ⟨_, ?_, finiteness_transfer_to_fintype (main_combinatorial_fiber_conclusion fiber_nonempty_under_nonvanishing ind bp (identity_property_for_linear_combination two) ch (evaluation_property_from_hypothesis us) (application_property_for_scaled_parameter us) (existence_bound_A32 _ _ _))
    (weight_modification_step height_bind_le eq bounded_order_property_holds (group_cobound_existence scaled_sum_in_span gp) en combined_gauge_map) d⟩
  clear eq scaled_sum_in_span gp bounded_order_property_holds en ch combined_gauge_map bp two us
  repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound
end almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure
