import Proofs.galois_equivariance_bounds
import Proofs.lie_lattice_entry_bounds_2
import Proofs.gauss_sum_lattice_scaling

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain IntermediateField
variable {g : ℕ}

open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T in
theorem finite_rank_bound_integer_matrix_properties (h2 : symplectic_action_axiom) (d1 : standard_and_rational_evaluation) (f1 : bilinear_form_shift_operator.solve_linear_system) {M : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) :
    ∃ C : ℕ, ∀ (τ : triplet_structure g) (k : vector_field_and_frame_conditions) (S : Finset (triplet_structure g)), FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
      (∀ σ, stabilizer_of_coloring k σ → ∃ (τ' : triplet_structure g) (u : _) (γ : multiplicative_submultiplicative g), is_Galois_equivariant_pair σ τ τ' u ∧ multiplicative_action_instance γ.1 τ' ∈ S) →
        ∃ k₁, k ≤ k₁ ∧ monotone_predicate_le M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card) := by
  classical
  have galois_pullback_actions : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (separating_model_data g M → separating_model_data g M)) ×ˢ
    Fintype.piFinset fun _ : separating_model_data g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := f1 k (separating_model_data g M × separating_model_data g M) (fun p => growth_factor_growth_sequence_moments M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * rational_theta_series M w.2 (w.1.1 p.2) / (w.1.2 p.1 * rational_theta_series M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, kappa_witness, v⟩ := m.val
      obtain ⟨π, ζ, integer_matrix_one, -, total_scale⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := total_scale τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff galois_pullback_actions.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 c0_prime_bound using fun c : separating_model_data g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (rational_theta_series M τ c) = κ / s * (ξ c / ζ (f c) * rational_theta_series M (multiplicative_action_instance γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using integer_matrix_one (f c)
        rw [c0_prime_bound] at this
        rw [s2, show σ (rational_theta_series M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), multiplicative_action_instance γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset galois_pullback_actions _).2 (by rw [div_pow, x1, integer_matrix_one, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [growth_factor_growth_sequence_moments, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero kappa_witness s0)]
  exact ⟨k₁, a2, ⟨m.src, a1, a2 hζ, fun c₀ c => a_le_t_minus_invR_times_J_with_Q (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

open bilinear_form_shift_operator in
theorem tale_specialization_property (choice_q_H_pi_bound : symplectic_action_axiom) (base : matrix_quadratic_form_bounds.divisibility_base_property) (a1 : self_referential_minimal_divisor) (a_le_t_minus_invR_times_J_with_Q : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) (d : standard_and_rational_evaluation) (c2 : connected_component_subgroup) (g : ℕ) :
    chain_threshold_structure fun M => ∀ (τ : triplet_structure g) k σ, monotone_predicate_le M k τ → stabilizer_of_coloring k σ → ∃ u, is_Galois_equivariant_pair σ τ τ u ∧ matrix_quadratic_form_bounds.approx_mod_integer M (u M) 1 := by
  refine inf_closed_under_implication (and_of_null_sets (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨galois_division_valuation, 𝒯, B⟩, a1⟩ τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast primitive_root_exp_one_over_n (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (root_of_unity_in_k hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), ex_power_rule_gaussian_sum_period_domain] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : matrix_quadratic_form_bounds.approx_mod_integer (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, kappa_witness, h⟩ := mk.val
  replace h : ∀ c, σ (rational_theta_series M τ c) = κ * rational_theta_series M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [one_zero_id] at p
    rw [gauss_sum_nat_to_lattice_scaling d hk.1, gauss_sum_nat_to_lattice_scaling d mk.tgt, ← gauss_sum_rational_to_lattice_scaling d hk.1, h M _ (by positivity) dvd_rfl, gauss_sum_rational_to_lattice_scaling d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := bilinear_form_shift_operator.equiv_mod_iff_map_eq.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, truncated_composition_in_kernel, truncated_composition_in_kernel, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, spec_condition_a⟩ := B.Z_F_family τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 spec_condition_a c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * rational_theta_series M τ c₀ / σ (rational_theta_series M τ c₀), div_ne_zero (mul_ne_zero kappa_witness n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [growth_factor_growth_sequence_moments, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have congruent_implies_div := (B.gamma_component_divisibility γ hγ).imp (rel_dvd_of_dvd (galois_division_valuation.mul_left 2)) (rel_dvd_of_dvd (galois_division_valuation.mul_left 2))
  have D4_vec_mul_injective : M ∣ 2 * M ^ 2 := (dvd_pow_self M two_ne_zero).mul_left 2
  have u4 := (equiv_iff_mod_n_matrix_eq.1 (mk.galois_equivariant_pair_implies_approx_sequence M _ (by positivity) D4_vec_mul_injective)).trans (equiv_iff_mod_n_matrix_eq.1 (rel_dvd_of_dvd D4_vec_mul_injective u1))
  have m1 := (a_le_t_minus_invR_times_J_with_Q g).1 σ _ _ _ _ _ _ mk ((a_le_t_minus_invR_times_J_with_Q g).2 γ τ' mk.tgt congruent_implies_div)
  obtain e | e := (B.gamma_component_divisibility γ hγ).imp (rel_dvd_of_dvd (Dvd.intro_left 2 rfl)) (rel_dvd_of_dvd (Dvd.intro_left 2 rfl))
  · exact ⟨_, m1, by simpa only [equiv_iff_mod_n_matrix_eq, map_mul, u4, map_one, mul_one] using e⟩
  · have double_poly_map := (a_le_t_minus_invR_times_J_with_Q g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr (equiv_iff_mod_n_matrix_eq.2 rfl))
    rw [(choice_q_H_pi_bound g).1 (Subtype.val (⟨-1, _⟩ : multiplicative_submultiplicative g)), show omega_is_good (-1 : matrix_over g ℤ) = -1 from (rank_neg _).trans (congrArg _ rank_one_integer_matrix_properties),
      ((choice_q_H_pi_bound g).2.2.1 _).2] at double_poly_map
    exact ⟨_, (a_le_t_minus_invR_times_J_with_Q g).1 σ _ _ _ _ _ _ m1 double_poly_map, by
      simp only [equiv_iff_mod_n_matrix_eq, map_mul, u4, equiv_iff_mod_n_matrix_eq.1 e, map_one, map_neg, mul_one, neg_mul_neg]⟩

theorem galois_field_degree_bound (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (base : matrix_quadratic_form_bounds.divisibility_base_property) (a1 : self_referential_minimal_divisor) (fourier_transform_sum_b_identity : standard_and_rational_evaluation) (c2 : bilinear_form_shift_operator.connected_component_subgroup) (f1 : bilinear_form_shift_operator.solve_linear_system) (g : ℕ) :
    ∃ C : ℕ, ∀ (k : vector_field_and_frame_conditions) (τ : triplet_structure g) (S : Finset (triplet_structure g)), FiniteDimensional ℚ k →
      (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ (τ' : triplet_structure g) (u : _) (γ : multiplicative_submultiplicative g), is_Galois_equivariant_pair σ τ τ' u ∧ multiplicative_action_instance γ.1 τ' ∈ S) →
        ∃ k' : vector_field_and_frame_conditions, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ C * Module.finrank ℚ k * S.card ∧
          ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k', σ a = a) → ∃ v, is_Galois_equivariant_pair σ τ τ v ∧ matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1 := by
  obtain ⟨M₀, h0, H⟩ := and_of_null_sets (base g 1 one_pos) (tale_specialization_property choice_q_H_pi_bound base a1 (torus_fourier_theta_series.automorphism_transitivity_and_group_action_torus_fourier_theta_series l1 choice_q_H_pi_bound) fourier_transform_sum_b_identity c2 g)
  have hM : 0 < 3 * M₀ := by omega
  obtain ⟨⟨-, 𝒯, b⟩, eta2_over_eta3_cubed⟩ := H _ hM (Dvd.intro_left 3 rfl)
  have d3 : 3 ∣ 3 * M₀ := Dvd.intro _ rfl
  generalize 3 * M₀ = M at *
  obtain ⟨C, opaque_implication_3⟩ := finite_rank_bound_integer_matrix_properties choice_q_H_pi_bound fourier_transform_sum_b_identity f1 b hM
  have gamma_in_level3_implies : IsIntegral ℚ _ := ((primitive_root_exp_one_over_8M2 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional gamma_in_level3_implies
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, fun k τ S f h => ?_⟩
  obtain ⟨k₁, a, b, c⟩ := opaque_implication_3 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) S inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => h σ fun a m => s a (le_sup_right (b := k) m)
  refine ⟨k₁, le_sup_right.trans a, b.2.1, c.trans ?_, fun σ s => ?_⟩
  · exact (Nat.mul_le_mul_right _ (finrank_sup_le _ k)).trans (le_of_eq (by ring))
  · obtain ⟨v, x, y⟩ := eta2_over_eta3_cubed τ k₁ σ b s
    exact ⟨v, x, equiv_iff_mod_n_matrix_eq.2 ((equiv_iff_mod_n_matrix_eq.1 (x.galois_equivariant_pair_implies_approx_sequence 3 M hM d3)).trans (equiv_iff_mod_n_matrix_eq.1 (rel_dvd_of_dvd d3 y)))⟩

end almost_complex_lattice_automorphic.integer_matrix_properties
