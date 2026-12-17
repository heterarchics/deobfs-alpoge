module
public import Proofs.expression_eval_lattice

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.module_map_teichmuller
open measure_minkowski_constructions

private theorem exists_rational_between {x y : ℝ} (h0 : 0 ≤ x) (h : x < y) :
    ∃ t : ℝ≥0, x < t ∧ (t : ℝ) < y ∧ ∃ q : ℚ, (t : ℝ) = q := by
  obtain ⟨q, hxq, hq_mem⟩ := exists_rat_btwn h
  exact ⟨⟨q, h0.trans hxq.le⟩, hxq, hq_mem, q, rfl⟩

private theorem commutator_preserves_commuting {ι : Type} [Fintype ι] {d e g : ι → ℝ} {T Λ C δ ρ α nonneg_real_field transition_from_sum_type γ : ℝ} (hd : ∀ f, 0 ≤ d f)
    (he : ∀ f, 0 ≤ e f) (hg : ∀ f, T * ((e f - 1) * Λ - C * e f) ≤ g f) (hT : 0 < T) (hδ : 0 < δ)
    (h₁ : ∑ f, d f * e f ≤ 3 / 2) (h₂ : 1 / 2 + α + δ / 2 - 3 * ρ ≤ ∑ f, d f * (e f - 1)) (hρ : ρ ≤ δ / 20)
    (ha : nonneg_real_field < α + ρ) (hb : transition_from_sum_type < 1 / 2 + ρ) (hΛ : (1 + 3 * |C|) * 4 / δ ≤ Λ) (hγ : γ ≤ T * ((nonneg_real_field + transition_from_sum_type) * Λ + C)) :
    γ < ∑ f, d f * g f := by
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_lambda_delta : (1 + 3 * |C|) * 4 ≤ Λ * δ := by rwa [div_le_iff₀ hδ] at hΛ
  set S := ∑ f, d f * e f
  set E := ∑ f, d f * (e f - 1)
  have hS : C * S ≤ |C| * (3 / 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C)
        (Finset.sum_nonneg fun f _ => mul_nonneg (hd f) (he f))).trans
      (mul_le_mul_of_nonneg_left h₁ (abs_nonneg C))
  have hE := mul_le_mul_of_nonneg_left h₂ h_norm_nonzero.le
  have h_one_le_rho_2 := mul_le_mul_of_nonneg_left hρ h_norm_nonzero.le
  have hτ : (nonneg_real_field + transition_from_sum_type) * Λ < (α + ρ + (1 / 2 + ρ)) * Λ := mul_lt_mul_of_pos_right (by linarith) h_norm_nonzero
  have key : (nonneg_real_field + transition_from_sum_type) * Λ + C < Λ * E - C * S := by linarith [le_abs_self C, abs_nonneg C]
  have sum : T * (Λ * E - C * S) = ∑ f, d f * (T * ((e f - 1) * Λ - C * e f)) := by
    simp only [S, E, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  calc γ ≤ T * ((nonneg_real_field + transition_from_sum_type) * Λ + C) := hγ
    _ < T * (Λ * E - C * S) := mul_lt_mul_of_pos_left key hT
    _ = _ := sum
    _ ≤ ∑ f, d f * g f := Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hg f) (hd f)

theorem property_transfer_via_divisor {X : root_system_parameters} {D : pairing_on_zmod_type} (hA : main_existence_statement_module_map_teichmuller D) (hD : equidistribution_property X D) (hL : filtration_existence_property_module_map_teichmuller X) : abc_conjecture_epsilon_form := by
  by_contra kernel_nonzero
  obtain ⟨R₀, δ, a, b, c, hδ, h₀⟩ := negation_of_abc_implies_valuation_subring_solution kernel_nonzero
  obtain ⟨C, hC⟩ := hA
  obtain ⟨r₀, hr₀⟩ := exists_nat_ge (20 / δ)
  have hr_zero : (0 : ℝ) < r₀ := (by positivity : (0 : ℝ) < 20 / δ).trans_le hr₀
  have hr1 : 1 ≤ r₀ :=
    Nat.one_le_cast.1 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hr_zero.ne'))
  set ρ : ℝ := 1 / r₀
  have h_delta_bound_3 : 0 < ρ := by positivity
  have hρ : ρ ≤ δ / 20 := by
    rw [div_le_iff₀ hδ] at hr₀
    rw [div_le_div_iff₀ hr_zero (by norm_num)]
    linarith
  have hlc : ∀ {u : ℕ → ℕ}, (∀ i, u i ≤ c i) → (∀ i, 0 < u i) → _ := fun hu hu0 =>
    h₀.depth_properties_of_bounded_sequence (u := _) fun i => ⟨hu0 i, hu i⟩
  have hpos : ∀ i, 0 < a i ∧ 0 < b i ∧ 0 < c i := fun i =>
    ⟨(h₀.pos i).1, (h₀.pos i).1.trans (h₀.pos i).2, h₀.add i ▸ by have := (h₀.pos i).1; omega⟩
  have hac : ∀ i, a i ≤ c i := fun i => h₀.add i ▸ Nat.le_add_right _ _
  have hbc : ∀ i, b i ≤ c i := fun i => h₀.add i ▸ Nat.le_add_left _ _
  obtain ⟨-, hα0, hα, -⟩ := hlc hac fun i => (hpos i).1
  set α := (transcendental_witness.fin a).depth R₀
  obtain ⟨nonneg_real_field, comm_cond, h_rat_between_3, semiconj_map, hqa⟩ := exists_rational_between hα0
    (lt_min (by linarith : α < α + ρ) (by linarith : α < 3 / 5))
  obtain ⟨transition_from_sum_type, alg_indep_result_2, rational_between, countable_alg_closed, hqb⟩ := exists_rational_between (by norm_num)
    (lt_min (by linarith : (1 / 2 : ℝ) < 1 / 2 + ρ) (by norm_num : (1 / 2 : ℝ) < 3 / 5))
  have w_le_three_fifths : nonneg_real_field ≤ 3 / 5 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [min_le_right (α + ρ) (3 / 5)]
  have transition_le : transition_from_sum_type ≤ 3 / 5 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [min_le_right (1 / 2 + ρ) (3 / 5)]
  have h_transition_gt_half : 1 / 2 < transition_from_sum_type := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    exact alg_indep_result_2
  obtain ⟨k, T, Λ, N₀, P₀, hr, hka, diophantine_approximation_property_holds_integral_extension_automorphism, hn, hT, hΛ, hθ, hph, hg, h_gamma_bound_6, h_approx_bound_8, bounded_shift, h_extra_28, hF⟩ :=
    hC r₀ ((1 + 3 * |C|) * 4 / δ) nonneg_real_field transition_from_sum_type hr1 w_le_three_fifths h_transition_gt_half.le transition_le
  subst hr hka diophantine_approximation_property_holds_integral_extension_automorphism
  have hk : k.parameter_constraints_weight_vector_atoms := ⟨hθ,
    ⟨(NNReal.coe_pos.1 (hα0.trans_lt comm_cond)),
      w_le_three_fifths.trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)⟩,
    ⟨h_transition_gt_half, transition_le.trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)⟩, h_gamma_bound_6, bounded_shift, h_extra_28⟩
  let R := update_nat_field R₀ k.n
  have h : diophantine_triple_conditions R δ a b c := ⟨h₀.1, h₀.2, h₀.3, h₀.4, h₀.5⟩
  have ha : (transcendental_witness.fin a).depth R < k.nonneg_real_field := comm_cond
  obtain ⟨F, spectrum_map_composition, zmod_two_2⟩ := h.exists_factorization_depth_bound hr1
  have hτ : ∀ l, 0 < k.τ l ∧ k.τ l < 2 ∧ ∃ q : ℚ, (k.τ l : ℝ) = q := by
    have two : (3 / 5 : ℝ≥0) < 2 := by rw [← NNReal.coe_lt_coe]; push_cast; norm_num
    have hA : 0 < k.nonneg_real_field ∧ k.nonneg_real_field < 2 ∧ ∃ q : ℚ, (k.nonneg_real_field : ℝ) = q := ⟨hk.nonneg_real_field.1, w_le_three_fifths.trans_lt two, semiconj_map, hqa⟩
    have hB : 0 < k.transition_from_sum_type ∧ k.transition_from_sum_type < 2 ∧ ∃ q : ℚ, (k.transition_from_sum_type : ℝ) = q :=
      ⟨lt_trans (by norm_num) h_transition_gt_half, transition_le.trans_lt two, countable_alg_closed, hqb⟩
    have h1 : (0 : ℝ≥0) < 1 ∧ (1 : ℝ≥0) < 2 ∧ ∃ q : ℚ, ((1 : ℝ≥0) : ℝ) = q := ⟨one_pos, one_lt_two, 1, by simp⟩
    have h32 : (0 : ℝ≥0) < 3 / 2 ∧ (3 / 2 : ℝ≥0) < 2 ∧ ∃ q : ℚ, ((3 / 2 : ℝ≥0) : ℝ) = q :=
      ⟨by positivity, by rw [← NNReal.coe_lt_coe]; push_cast; norm_num, 3 / 2, by push_cast; rfl⟩
    intro l
    fin_cases l
    exacts [hA, hB, hA, hB, h1, h1, h32]
  obtain ⟨W⟩ := hL R k.τ hn hτ
  have hγ : k.γ₁ < ∑ f, (transcendental_witness.fin (F.u f)).depth R * k.g (F.e f) :=
    commutator_preserves_commuting (e := fun f => (F.e f : ℝ)) (fun f => (F.ok f).2.le) (fun f => Nat.cast_nonneg _)
      (fun f => hg _ (F.he f).1 (F.he f).2) hT hδ spectrum_map_composition (by rw [mul_one_div]; exact zmod_two_2) hρ
      (lt_min_iff.1 h_rat_between_3).1 (lt_min_iff.1 rational_between).1 hΛ h_approx_bound_8
  obtain ⟨C₁, h_c1_nonneg, hC₁⟩ := s1_k1_lipschitz_bound h hk ha F hn W hγ
  obtain ⟨C₂, c2_nonneg, hC₂⟩ := lipschitz_bound_module_map_teichmuller h hk ha F hn W h_c1_nonneg
  set η := k.real_to_complex / (2 * (1 + C₂))
  have hη : 0 < η := by positivity
  have h0 : good_sequence_properties R k.τ 0 := by
    convert integral_point_to_lattice R (fun l => (hτ l).1) 0 using 1
  obtain ⟨s, hs⟩ := W.approx hD hn h0 _ (all_pairs_degree_bounded h hk ha F) hη
  have hN : 0 < s.N := div_pos s.ε_pos s.cartan_matrix_positive_definite
  have exp_nilpotent_intertiner : ∀ {u : ℕ → ℕ}, (∀ i, u i ≤ c i) → (∀ i, 0 < u i) →
      ∀ᶠ p in R.density_zero_filter_primes, ¬ (p.2 : ℕ) ∣ u p.1 :=
    fun hu hu0 => (R.nondivisibility_prime_subtype _ (h.depth_properties_of_bounded_sequence fun i => ⟨hu0 i, hu i⟩).1
      (.of_forall fun i => by simp [ring_hom_agreement_on_vanishing_elements, (hu0 i).ne'])).mono
        fun p hp hd => hp (Int.natCast_dvd_natCast.2 hd)
  obtain ⟨p, hp, h_det_norm_lower_bound, h_j_bound_2, hb, hc⟩ := (hs.and <| ((W.tower_one_lower_bound.const_mul_atTop hN).eventually_ge_atTop
    (max N₀ (max P₀ 1))).and <| (W.small s.N).and <| (exp_nilpotent_intertiner hbc fun i => (hpos i).2.1).and
    (exp_nilpotent_intertiner (fun _ => le_rfl) fun i => (hpos i).2.2)).exists
  have : Fact (p.2 : ℕ).Prime := ⟨p.2.2⟩
  set N := s.N * W.σ p
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) ((le_max_right _ _).trans h_det_norm_lower_bound)
  have h_intro_44 : N ≤ (p.2 : ℕ) := le_trans (by nlinarith [pow_le_pow_left₀ zero_le_one hN1 2]) h_j_bound_2
  have h_diophantine_result : k.correlation_vanishing_condition D p.2 N :=
    hF p.2 N (((le_max_left _ _).trans ((le_max_right _ _).trans h_det_norm_lower_bound)).trans h_intro_44)
      ((le_max_left _ _).trans h_det_norm_lower_bound) h_j_bound_2
  obtain ⟨ℓ, hℓ, hq⟩ := hp
  have hr : 0 ≤ η * ℓ := by positivity
  have h_complex_sign : ∀ q ∈ k.rule_pair_list F, valued_lattice.rel (W.ev s q.1) (W.ev s q.2) ≤ η * ℓ := fun q hq' => by
    have := hq q (List.mem_cons_of_mem _ hq')
    rw [d_vanishes_on_full_collection h hk F h_diophantine_result p.1 q hq', mul_zero, sub_zero] at this
    exact (le_abs_self _).trans this
  have hlast := hC₂ s _ hr h_complex_sign (hC₁ s _ hr h_complex_sign)
  have independent_on_Z := d_lower_bound_for h h_diophantine_result p.1 hb hc
  have := (abs_le.1 (hq _ List.mem_cons_self)).1
  have h_eta_eq_lattice : 2 * (1 + C₂) * η = k.real_to_complex := mul_div_cancel₀ _ (by positivity)
  have eta_l_pos : 0 < η * ℓ := by positivity
  linarith [mul_le_mul_of_nonneg_left independent_on_Z hℓ.le, congrArg (· * ℓ) h_eta_eq_lattice, mul_nonneg c2_nonneg eta_l_pos.le]

end entropy_decomposition_determinant.module_map_teichmuller
