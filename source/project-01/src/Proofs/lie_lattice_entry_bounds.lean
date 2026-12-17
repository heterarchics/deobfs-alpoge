import Proofs.lie_algebra_centralizer_bound

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.matrix_bound_from_data.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem equiv_centers (h1 : inverse_sq_list) (h5 : gram_matrix_determinant) (h_sub_ne_zero : galois_gl_finite_fiber) {𝔩 𝔫 : Lie g} {τ} (h : 𝔩 ≤ 𝔫) (n : compatible_tau_lie 𝔩 τ) (n' : compatible_tau_lie 𝔫 τ)
    (hw : shifted_set 𝔩 τ = shifted_set 𝔫 τ) {A} (hA : A ∈ 𝔫) : ∃ B ∈ 𝔩, cast_to_complex τ * toR (A - B) = toR (A - B) * cast_to_complex τ := by
  obtain ⟨-, q0, ⟨N, hN, d⟩, -⟩ := h5 g 𝔩 τ n
  obtain ⟨m, A', hm, e⟩ := loc_scale A
  obtain ⟨B, box_power, box_scalar_multiple⟩ := d A'
  have s := mul_ne_zero (show (N : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hN.ne') hm
  have card_le_two_pow_threshold : ((N : ℚ) * m)⁻¹ • int_to_rat_matrix B ∈ 𝔩 := 𝔩.toSubmodule.smul_mem _ box_power
  have aeval_ring_hom_transcendence_composite_result := ((h1 g).1 τ n.1).1
  refine ⟨_, card_le_two_pow_threshold, (sub_eq_zero.1 (q0 _ (sub_mem_comm_iff.1 (((h_sub_ne_zero g 𝔫 τ n').2.2.2.1 𝔩 n).1.1 hw.ge
    ⟨commutator_in_span_toR n' (toR_mem_span_toR (sub_mem hA (h card_le_two_pow_threshold))), ?_⟩)) fun Z morphism_evaluation_at_points => ?_)).symm⟩
  · generalize toR _ = C
    change cast_to_complex τ * (cast_to_complex τ * C - C * cast_to_complex τ) + (cast_to_complex τ * C - C * cast_to_complex τ) * cast_to_complex τ = 0
    linear_combination (norm := noncomm_ring) aeval_ring_hom_transcendence_composite_result * C - C * aeval_ring_hom_transcendence_composite_result
  · rw [trace_jacobi_identity]
    refine trace_zero_in_span_toR (fun Y hY => ?_) (commutator_in_span_toR n morphism_evaluation_at_points)
    rw [← toR_preserves_matrix_mul, toR_preserves_trace, Rat.cast_eq_zero, ← smul_eq_zero_iff_right s, ← trace_smul,
      ← smul_mul_assoc, smul_sub, smul_inv_smul₀ s, mul_smul, ← e, box_scalar_multiple Y hY]

theorem centralizer_commutation_lie_lattice_entry_bounds (h4 : analytic_coordinate_subalgebra) {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) {C A} (hC : cast_to_complex τ * toR C = toR C * cast_to_complex τ)
    (hA : A ∈ minimal_sub_object τ) : A * C = C * A := by
  obtain ⟨𝔷, term_one_x, total_scale⟩ := (h4 g).2.2.2.1 {C}
  exact (term_one_x A).1 (((h4 g).2.2.2.2 τ h).2 𝔷 ((total_scale _).2 fun B hB => hB ▸ hC) hA) C rfl

theorem main_hypotheses_implication_lie_lattice_entry_bounds (h1 : inverse_sq_list) (pade_approximation_hyp : pade_approximation_main) (h4 : analytic_coordinate_subalgebra) (h5 : gram_matrix_determinant) (h_sub_ne_zero : galois_gl_finite_fiber) (eval_sum_result : field_descent_valuation) (hd_one_one : axiom_dimension_formula) : derivation_commutator_bounds :=
    fun g τ hτ => by
  obtain ⟨m1, rho_inv_mul_eq_one⟩ := (h4 g).2.2.2.2 τ hτ
  have n := ((hd_one_one g τ).2.1 _ m1).1
  have aeval_ring_hom_transcendence_composite_result := ((h1 g).1 τ hτ).1
  refine ⟨(h5 g _ τ n).2.2.1.imp fun N d => ⟨_, ⟨m1, fun A a B b => (minimal_sub_object τ).lie_mem a b⟩, d⟩,
    fun 𝔥 ⟨a1, a2⟩ => ?_, ((eval_sum_result g _ τ).1 n).imp fun 𝔩 h => ⟨h.2.1, h.1, h.2.2.1⟩,
    fun 𝔩 h A => equiv_centers h1 h5 h_sub_ne_zero h.2.1 h.1.1 n h.2.2, fun 𝔫 p hm n' => ?_⟩
  · rw [sd, ex_mem_degree_sum, ex_mem_degree_sum, show real_span_lie 𝔥 ⊓ P_monotone_decreasing τ = real_span_lie (minimal_sub_object τ) ⊓ P_monotone_decreasing τ from le_antisymm (fun Y hY => ⟨?_, hY.2⟩)
      (inf_le_inf_right _ (carrier_monotone (rho_inv_mul_eq_one 𝔥 a1.2.2)))]
    have k : cast_to_complex τ * Y - Y * cast_to_complex τ ∈ real_span_lie (minimal_sub_object τ) := real_span_le_iff (P := (real_span_lie (minimal_sub_object τ)).comap (LinearMap.mulRight ℝ Y -
      LinearMap.mulLeft ℝ Y)) (fun A hA => real_span_le_iff (P := (real_span_lie (minimal_sub_object τ)).comap (LinearMap.mulLeft ℝ (toR A) -
        LinearMap.mulRight ℝ (toR A))) (fun B hB => by
          have := toR_mem_span_toR (a2 A hA B hB)
          rwa [toR_preserves_matrix_sub, toR_preserves_matrix_mul, toR_preserves_matrix_mul] at this) hY.1) a1.2.2
    have ha : cast_to_complex τ * Y + Y * cast_to_complex τ = 0 := hY.2
    have := commutator_in_span_toR n k
    rw [show cast_to_complex τ * (cast_to_complex τ * Y - Y * cast_to_complex τ) - (cast_to_complex τ * Y - Y * cast_to_complex τ) * cast_to_complex τ = -(4 • Y) by
      linear_combination (norm := noncomm_ring) 3 • (aeval_ring_hom_transcendence_composite_result * Y) + Y * aeval_ring_hom_transcendence_composite_result - 2 • (cast_to_complex τ * ha), neg_mem_iff,
      ← Nat.cast_smul_eq_nsmul ℝ] at this
    exact ((real_span_lie _).smul_mem_iff (by simp)).1 this
  · obtain ⟨𝔩, l1, sum_type_cardinality_bound, H1_pi_plus_terms_le_exp_T, cp_log_q_times_H1_pi_le_q_times⟩ := (eval_sum_result g 𝔫 τ).1 n'
    refine le_antisymm l1 (fun A hA => (Submodule.span_le (p := 𝔩.toSubmodule)).2 ?_ (p hA)) ▸ sum_type_cardinality_bound
    rintro _ ⟨A, hA, A', hA', rfl⟩
    obtain ⟨B, box_power, box_scalar_multiple⟩ := equiv_centers h1 h5 h_sub_ne_zero l1 sum_type_cardinality_bound.1 n' H1_pi_plus_terms_le_exp_T hA'
    rw [show A * A' - A' * A = A * B - B * A by
      linear_combination (norm := noncomm_ring) centralizer_commutation_lie_lattice_entry_bounds h4 hτ box_scalar_multiple (hm hA)]
    exact (𝔩.mem_normalizer_iff A).1 (cp_log_q_times_H1_pi_le_q_times hA) B box_power

theorem secondary_hypotheses_implication (h4 : analytic_coordinate_subalgebra) (hd_one_one : axiom_dimension_formula) (d1 : standard_and_rational_evaluation) (total_scale : bilinear_form_shift_operator.flattening_exists) (auxiliary_lie_divisor_coefficient_bound : polynomial_bound_lie_element) (main_hypotheses_implication_lie_lattice_entry_bounds : derivation_commutator_bounds) : divisor_count_cubed_bound := fun g c hc => by
  obtain ⟨κ, H⟩ := auxiliary_lie_divisor_coefficient_bound g c hc
  obtain ⟨b, Z⟩ := total_scale (fin_g_coproduct g)
  obtain ⟨-, ⟨𝔰, s1, -⟩, -, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains⟩ := h4 g
  refine ⟨(((b + 1 + 2) * b + b + 2) * b + κ + 2) * κ, fun 𝔩 τ N X r h d hX sum_is_type_fn => ?_⟩
  obtain ⟨𝔢, e1, -⟩ := main_theorem_chain_2_main_implication_chains (succ_from_bound (minimal_sub_object τ))
  obtain ⟨𝔷, term_one_x, -⟩ := main_theorem_chain_2_main_implication_chains (succ_from_bound 𝔢)
  obtain ⟨m1, -⟩ := main_theorem_chain_3_main_implication_chains τ r.1
  have e2 : ∀ A, A ∈ 𝔢 ↔ cast_to_complex τ * toR A = toR A * cast_to_complex τ := fun A => (e1 A).trans
    ⟨fun h => (commutes_with_span (fun B hB => by rw [← toR_preserves_matrix_mul, h B hB, toR_preserves_matrix_mul]) m1.2.2).symm,
      fun h B hB => (centralizer_commutation_lie_lattice_entry_bounds h4 r.1 h hB).symm⟩
  have key : ∀ x ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule,
      ∀ y ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule, x * y - y * x ∈ 𝔩 := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    rw [show (a + b) * (a' + b') - (a' + b') * (a + b) = a * a' - a' * a by
      linear_combination (norm := noncomm_ring) (e1 b).1 hb.2.1 a' (h.2.1 ha') -
        (e1 b').1 hb'.2.1 a (h.2.1 ha) + (term_one_x b).1 hb.2.2 b' hb'.2.1]
    exact 𝔩.lie_mem ha ha'
  let 𝔥 : Lie g := { 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule with
    lie_mem' := fun {x y} hx hy => Submodule.mem_sup_left (key x hx y hy) }
  have ad : good_sequence_properties 𝔥 τ := ⟨r.1, fun x hx => (s1 x).1 (sup_le (a := 𝔩.toSubmodule)
    (b := (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule) (c := 𝔰.toSubmodule) (fun A hA => (s1 A).2 (h.1.1.2.1 A hA)) (fun A hA => hA.1) hx), carrier_monotone (coset_elem := 𝔥) (fun A hA => by
      obtain ⟨B, box_power, box_scalar_multiple⟩ := (main_hypotheses_implication_lie_lattice_entry_bounds g τ r.1).2.2.2.1 𝔩 h A hA
      have := sub_mem hA (h.2.1 box_power)
      exact Submodule.mem_sup.2 ⟨B, box_power, A - B, ⟨(s1 _).2 (m1.2.1 _ this), (e2 _).2 box_scalar_multiple, (term_one_x _).2
        fun C hC => ((e1 C).1 hC _ this).symm⟩, add_sub_cancel _ _⟩) m1.2.2⟩
  have zero_not_in_domain_I := N.cast_nonneg.trans hX
  have C0prime_lower_bound : 2 ≤ X + 2 := by linarith
  have x1 := one_le_two.trans C0prime_lower_bound
  have coeff_bounded_by_X_pow := fun a => pow_nonneg (zero_le_one.trans x1) a
  have equiv_fin_to_finsupp : ∀ {U : Set (real_matrix g ℚ)} {y : ℝ} {a a' : ℕ}, bilinear_form_shift_operator.choice_admissibility U y → 0 ≤ y →
      y ≤ (X + 2) ^ a → a ≤ a' → bilinear_form_shift_operator.choice_admissibility U ((X + 2) ^ a') := fun h h0 h1 h2 =>
    (Z _ h0).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  replace sum_is_type_fn : bilinear_form_shift_operator.choice_admissibility (succ_from_bound 𝔢) X := by
    convert sum_is_type_fn using 1
    refine Set.ext fun A => (e2 A).trans ?_
    change _ ↔ -cast_to_complex τ * toR A = toR A * -cast_to_complex τ
    rw [neg_mul, mul_neg, neg_inj]
  have t1 : bilinear_form_shift_operator.choice_admissibility (succ_from_bound 𝔷) ((X + 2) ^ b) := by
    convert ((Z X zero_not_in_domain_I).2.2 𝔢.toSubmodule ⊥ sum_is_type_fn fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (term_one_x A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have t2 : bilinear_form_shift_operator.choice_admissibility (succ_from_bound 𝔰) ((X + 2) ^ b) := by
    convert (Z X zero_not_in_domain_I).2.1 _ (d1 g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * int_to_rat_matrix _ + int_to_rat_matrix _ * A = 0
    rw [← zero_sub, int_to_rat_sub, intEmbed_symplectic_form, show int_to_rat_matrix (0 : real_matrix g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, subring_second_projection_condition]
  have bound_on_bind_one_pow_height_bound_parameters := equiv_fin_to_finsupp ((Z _ (coeff_bounded_by_X_pow _)).2.2 𝔢.toSubmodule 𝔷.toSubmodule (equiv_fin_to_finsupp (a := 1) sum_is_type_fn zero_not_in_domain_I (by linarith)
    (Nat.le_add_left 1 b)) (equiv_fin_to_finsupp t1 (coeff_bounded_by_X_pow _) le_rfl b.le_succ)).2.1 (by positivity) (up C0prime_lower_bound (coeff_bounded_by_X_pow _) le_rfl b)
    (Nat.le_add_right _ b)
  have symplectic_action_implies_matrix_en := equiv_fin_to_finsupp ((Z _ (coeff_bounded_by_X_pow _)).2.2 𝔰.toSubmodule (𝔢 ⊓ 𝔷).toSubmodule (equiv_fin_to_finsupp t2 (coeff_bounded_by_X_pow _) le_rfl
    (Nat.le_add_left b _)) bound_on_bind_one_pow_height_bound_parameters).2.1 (by positivity) (up C0prime_lower_bound (coeff_bounded_by_X_pow _) le_rfl b) (Nat.le_add_right _ κ)
  obtain ⟨N', box_power, box_scalar_multiple⟩ := (H 𝔥 τ ((hd_one_one g τ).2.1 𝔥 ad).1).2 _ (coeff_bounded_by_X_pow _) ((Z _ (coeff_bounded_by_X_pow _)).2.2 𝔩.toSubmodule
    (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule (equiv_fin_to_finsupp ((H 𝔩 τ h.1.1).1 N r d) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ _)) symplectic_action_implies_matrix_en).1
  exact ⟨N', ⟨𝔥, ⟨ad, fun x hx y hy => h.2.1 (key x hx y hy)⟩, box_power⟩, box_scalar_multiple.trans (up C0prime_lower_bound (coeff_bounded_by_X_pow _) le_rfl κ)⟩

theorem shift (d1 : standard_and_rational_evaluation) {M : ℕ} (hM : 0 < M) {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) (a : fin_g_coproduct g → ℤ) :
    ∃ (c : extended_index_type_sieve_bilinear_intersection_axioms g M) (ζ : ℂ), ζ ^ (8 * M ^ 2) = 1 ∧ (coefficient_true_branch τ fun i => (a i : ℚ) / M) = ζ * rational_theta_series M τ c := by
  obtain ⟨t1, t2⟩ := (d1 g).2 τ h
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have exp_half_product : (0 : ℤ) < M := Int.natCast_pos.2 hM
  obtain ⟨c, m, hc⟩ : ∃ (c : extended_index_type_sieve_bilinear_intersection_axioms g M) (m : fin_g_coproduct g → ℤ), ∀ i, ((c i : ℕ) : ℤ) = a i + M * m i :=
    ⟨fun i => ⟨(a i % M).toNat, (Int.toNat_lt (Int.emod_nonneg _ exp_half_product.ne')).2 (Int.emod_lt_of_pos _ exp_half_product)⟩,
      fun i => -(a i / M), fun i => by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ exp_half_product.ne'), Int.emod_def]; ring⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, bilinear_form_shift_operator.sigma_ratio (-J (Fin g) ℤ) (bilinear_form_shift_operator.evaluate_over_D m) (fun i => ((a i : ℚ) / M : ℚ)) = z / M :=
    ⟨m ⬝ᵥ (-J (Fin g) ℤ) *ᵥ a, by
      simp only [bilinear_form_shift_operator.sigma_ratio, bilinear_form_shift_operator.evaluate_over_D, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div,
        mul_div_assoc, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]⟩
  have e1 : bilinear_form_shift_operator.e_anticommutation (z / M / 2) ^ (8 * M ^ 2) = 1 := by
    rw [bilinear_form_shift_operator.e_anticommutation, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (4 * M * z)]
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    congr 1
    push_cast
    field_simp
    ring
  have e2 : bilinear_form_shift_operator.periodicity_data_structure (-J (Fin g) ℤ) (bilinear_form_shift_operator.evaluate_over_D m) (theta_series_sum_theta_series_lie_algebra τ) (fun i => ((a i : ℚ) / M : ℚ)) =
      bilinear_form_shift_operator.e_anticommutation (z / M / 2) * rational_theta_series M τ c := by
    rw [bilinear_form_shift_operator.periodicity_data_structure, hz, rational_theta_series, ← t2]
    congr 2
    ext i
    have : ((c i : ℕ) : ℝ) = a i + M * m i := by exact_mod_cast hc i
    simp [bilinear_form_shift_operator.evaluate_over_D, this, add_div, M0]
  rw [← t2]
  obtain p | p := t1.affine_transform m <;> rw [p] at e2
  · exact ⟨c, _, e1, e2⟩
  · exact ⟨c, -_, (Even.neg_pow ⟨4 * M ^ 2, by ring⟩ _).trans e1, by rw [neg_mul, ← e2, Pi.neg_apply, neg_neg]⟩

theorem symplectic_action_implies_matrix_en (h2 : inductive_hypothesis) (d1 : standard_and_rational_evaluation) (f1 : bilinear_form_shift_operator.weighted_summable_submodule) : diophantine_approximation_and_covering := fun g M c 𝒯 b hM => by
  classical
  have galois_pullback_actions : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M → extended_index_type_sieve_bilinear_intersection_axioms g M)) ×ˢ
    Fintype.piFinset fun _ : extended_index_type_sieve_bilinear_intersection_axioms g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := f1 k (extended_index_type_sieve_bilinear_intersection_axioms g M × extended_index_type_sieve_bilinear_intersection_axioms g M) (fun p => boltzmann_factor M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * rational_theta_series M w.2 (w.1.1 p.2) / (w.1.2 p.1 * rational_theta_series M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, kappa_witness, v⟩ := m.val
      obtain ⟨π, ζ, term_one_x, -, total_scale⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := total_scale τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff galois_pullback_actions.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 C0prime_lower_bound using fun c : extended_index_type_sieve_bilinear_intersection_axioms g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (rational_theta_series M τ c) = κ / s * (ξ c / ζ (f c) * rational_theta_series M (H_det_one γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using term_one_x (f c)
        rw [C0prime_lower_bound] at this
        rw [s2, show σ (rational_theta_series M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), H_det_one γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset galois_pullback_actions _).2 (by rw [div_pow, x1, term_one_x, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [boltzmann_factor, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero kappa_witness s0)]
  exact ⟨k₁, ⟨m.src, a1, a2 hζ, fun c₀ c => a_le_t_minus_invR_times_J_with_Q (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

end matrix_quadratic_form_bounds.matrix_bound_from_data.T
