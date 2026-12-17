import Proofs.sieve_bilinear_implication_chain
import Proofs.distance_approximation_bound

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.lattice_weighted_bounds
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple)

set_option maxHeartbeats 1000000 in
theorem opaque_lattice_property_at_scaled_U {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (h : L.lifting_hypotheses) : lattice_weighted_bounds.lifting_hypotheses L (8 * L.U ^ 5) := by
  obtain ⟨⟨u, -, base_u_squared⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, pm⟩, entropy_bound_m, ⟨-, l₂, l₃, l₄⟩, ⟨-, -, pr, linear_poly_t, -, -⟩, ⟨sz, -, H1, x⟩, -, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have beta_representation_prop : (1 : ℝ) ≤ L.U := by linarith
  have nat_poly_bound_growth_bound_predicates : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ beta_representation_prop hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ beta_representation_prop
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 5 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 5 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 5 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 5 := by push_cast; ring
  have galois_analytic_div : 2 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 6 := by linarith [nat_poly_bound_growth_bound_predicates (show 5 < 6 by norm_num), one 5]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 5]
  have mU : ∀ {i : ℕ}, 6 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (galois_analytic_div.trans (pow_le_pow_right₀ beta_representation_prop hi))
  have existence_algebraic_additive_map : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have lam_fst_eq_sum_smul : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have J : (L.U : ℝ) ^ 36 ≤ L.J := le_trans (le_mul_of_one_le_right (by positivity) (by linarith)) sz
  have galois_sum_bound : 1 ≤ L.J := (one 36).trans J
  have t_is_divisible_by_p : m * L.ρ ≤ L.S.cubic_rational_function_identity := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have h_fourier_cond : (m : ℝ) * L.ρ ≤ L.S.cubic_rational_function_identity := by exact_mod_cast t_is_divisible_by_p
  have h_rho_property : (4 : ℝ) ≤ L.ρ := le_trans (by nlinarith [nat_poly_bound_growth_bound_predicates (show 0 < 9 by norm_num)]) (Nat.le_ceil _)
  have bad_reduction_condition : (1 : ℝ) ≤ L.S.cubic_rational_function_identity := by exact_mod_cast L.S.one_le
  have c0 := L.S.f_prime_additive.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.cubic_rational_function_identity : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h_fourier_cond 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.cubic_rational_function_identity → L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.cubic_rational_function_identity : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have schwarz_form_and_metric_smoothness : 0 ≤ L.S.c₀ * (L.S.cubic_rational_function_identity : ℝ) ^ 3 := by positivity
  have theta_log_map : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have sub_scaled : (1 : ℝ) ≤ m * L.ρ := by nlinarith
  have left_kernel_of_one_minus_eps : L.J ≤ L.h := by
    rw [auxiliary_structure_sieve_bilinear_intersection_axioms.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_right₀ beta_representation_prop (show 3 ≤ 30 by norm_num)]) (by linarith)
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [auxiliary_structure_sieve_bilinear_intersection_axioms.top, auxiliary_structure_sieve_bilinear_intersection_axioms.h]; field_simp
  have mu_is_nonzero : 0 ≤ L.μ₁ := le_trans (by positivity) l₃
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have h_lam_eq_3 : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, auxiliary_structure_sieve_bilinear_intersection_axioms.ε]; field_simp
  have h_u_pow_25_le_eps : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← h_lam_eq_3, ← pow_add]; exact lam) (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  refine ⟨⟨hm ▸ t_is_divisible_by_p, ?_, ?_, by exact_mod_cast h_rho_property⟩, ?_, ⟨by linarith, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, mu_is_nonzero⟩, ⟨hε ▸ ε0, ?_, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hm ▸ mU (by norm_num))) pm
  · have e := Real.pow_div_factorial_le_exp L.U (by positivity) 10
    rw [← hm]
    refine le_trans ?_ (e.trans (Real.exp_le_exp.2 x))
    norm_num [Nat.factorial]
    linarith [nat_poly_bound_growth_bound_predicates (show 6 < 7 by norm_num), nat_poly_bound_growth_bound_predicates (show 7 < 8 by norm_num), nat_poly_bound_growth_bound_predicates (show 8 < 9 by norm_num), nat_poly_bound_growth_bound_predicates (show 9 < 10 by norm_num)]
  · have p₁ : 2 * L.N * Real.exp (n * L.S.linear_poly_t - L.x) ≤ L.π := le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [nat_poly_bound_growth_bound_predicates (show 0 < 20 by norm_num)]) (Nat.cast_nonneg _)) (Real.exp_pos _).le) pr
    exact ⟨p₁, le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [mul_nonneg (Nat.cast_nonneg n) linear_poly_t]))
      (by positivity)) p₁⟩
  · rw [top]
    nlinarith [nat_poly_bound_growth_bound_predicates (show 1 < 4 by norm_num)]
  · rw [← hm, error_term_polynomial]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 12) (mul_nonneg (by linarith) (theta_log_map (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) bad_reduction_condition)
      rw [show 12 = 6 + 6 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((theta_log_map (by linarith)).2.trans (by linarith)) (theta_log_map (by linarith)).1 (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 12) (theta_log_map (by linarith)).1 ((theta_log_map (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [nat_poly_bound_growth_bound_predicates (show 0 < 12 by norm_num)]) h_fourier_cond (by positivity) (by positivity)))
    have t₃ := mul_le_mul_of_nonneg_right (nat_poly_bound_growth_bound_predicates (show 18 < 60 by norm_num)) schwarz_form_and_metric_smoothness
    calc _ ≤ (L.U : ℝ) ^ 6 * (2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.cubic_rational_function_identity : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left (show _ ≤ 2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.cubic_rational_function_identity : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 18 * (L.S.c₀ * (L.S.cubic_rational_function_identity : ℝ) ^ 3)) := by ring
      _ ≤ L.h := by linarith
  · rw [← hm, error_term_bound_sieve_bilinear_intersection_axioms, eK]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) sub_scaled
    have t := term (i := 60) (theta_log_map one').1 ((theta_log_map one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ beta_representation_prop (show 6 ≤ 60 by norm_num)]) h_fourier_cond (by positivity) (by positivity)))
    have hT : L.J ≤ L.top := left_kernel_of_one_minus_eps.trans (top ▸ le_mul_of_one_le_left (by linarith) (one 4))
    have := mul_le_mul_of_nonneg_right (show 2 + 8 * (L.U : ℝ) ^ 5 / 2 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [nat_poly_bound_growth_bound_predicates (show 5 < 14 by norm_num), one 5]) (show 0 ≤ L.top by linarith)
    linarith
  · rw [← hm]
    have spec_condition_a : 0 ≤ (L.U : ℝ) ^ 14 * L.top / L.S.η := div_nonneg (mul_nonneg (by positivity)
      (top ▸ mul_nonneg (by positivity) (by linarith))) L.S.h_eta_pos_3.le
    have a₁ := mul_le_mul_of_nonneg_right h_fourier_cond spec_condition_a
    have a₂ : 100 * (m * L.J) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul (by linarith [nat_poly_bound_growth_bound_predicates (show 6 < 15 by norm_num)]) (by nlinarith) (by linarith) (by positivity)
    rw [mul_div_assoc] at l₂ ⊢
    linarith
  · rw [← hm]
    linarith [pow_le_pow_right₀ beta_representation_prop (show 6 ≤ 36 by norm_num)]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) mu_is_nonzero) l₄
  · rw [← hm]
    exact le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) L.S.h_eta_pos_3.le)) tr
  · have s : √(2 * L.S.κ) ≤ L.S.lam := Real.sqrt_le_iff.2 ⟨existence_algebraic_additive_map.le, by nlinarith⟩
    rw [eK, ← hε]
    linarith [pow_le_pow_right₀ beta_representation_prop (show 6 ≤ 30 by norm_num)]
  · intro r e height_zero_real e0 he r₁ r₂
    rw [eK, auxiliary_structure_sieve_bilinear_intersection_axioms.κ₁, ← hε] at *
    have h_n_le_u : (n : ℝ) ≤ L.U := by exact_mod_cast (show n ≤ L.U by omega)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) height_zero_real two_ne_zero).1 (by nlinarith)
    have hi : r ≤ (L.U : ℝ) ^ 7 * ε := by
      refine (pow_le_pow_iff_left₀ height_zero_real (by positivity) two_ne_zero).1 (r₂.trans ?_)
      calc _ ≤ (L.U : ℝ) ^ 2 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul (by nlinarith) (by nlinarith) L.S.kappa_nonneg (by positivity)) (by positivity)
        _ = _ := by rw [h_lam_eq_3]; ring
    have q : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [h_lam_eq_3]; field_simp
    have q' : (L.S.lam : ℝ) ^ 2 = (L.U : ℝ) ^ 10 * ε ^ 2 := by rw [h_lam_eq_3]; ring
    have h_eps_le_l_eps : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le beta_representation_prop
    have b₁ : 8 * (L.U : ℝ) ^ 5 * e ^ 2 ≤ 8 * ((L.U : ℝ) ^ 7 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e0 he 2) (by positivity)).trans_eq (by ring)
    have b₂ : r * (4 * e + 4 * (8 * (L.U : ℝ) ^ 5 + 2) + 1) ≤ 5 * ((L.U : ℝ) ^ 8 * ε ^ 2) :=
      (mul_le_mul hi (show _ ≤ 5 * (L.U * ε) by linarith [nat_poly_bound_growth_bound_predicates (show 5 < 25 by norm_num), one 5]) (by positivity)
        (by positivity)).trans_eq (by ring)
    have b₃ : (e + ε / 2) * L.S.lam ≤ 2 * ((L.U : ℝ) ^ 6 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_right (show _ ≤ 2 * (L.U * ε) by linarith) existence_algebraic_additive_map.le).trans_eq (by rw [h_lam_eq_3]; ring)
    have w : ∀ {i j : ℕ}, i < j → 100 * ((L.U : ℝ) ^ i * ε ^ 2) ≤ (L.U : ℝ) ^ j * ε ^ 2 := fun hij =>
      (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (nat_poly_bound_growth_bound_predicates hij) (sq_nonneg ε))
    have w_inequality := w (show 6 < 9 by norm_num)
    have w_seven_lt_nine := w (show 7 < 9 by norm_num)
    have w_eight_lt_nine := w (show 8 < 9 by norm_num)
    have h_nine_lt_ten := w (show 9 < 10 by norm_num)
    have nonneg_power_product : 0 ≤ (L.U : ℝ) ^ 9 * ε ^ 2 := by positivity
    have v := mul_le_mul_of_nonneg_right (nat_poly_bound_growth_bound_predicates (show 1 < 5 by norm_num)) ε0.le
    rw [pow_one, mul_assoc] at v
    exact ⟨existence_algebraic_additive_map, lo, by linarith, by linarith, by linarith⟩

theorem implication_chain_concludes : hypothesis_chain_main := by
  intro density_zero_filter house point move box_construction_main prop_chain_c_sieve unit_factor_two finish A n L hN 𝒜 _ _ z z' w j u D c ok val_power_bound u0 hu lift Z indexed_family_indep
  have zero : (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0) : Bool → 𝒜 ⊕ 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) = lift_additivity_formula w 0 := by
    funext b l
    cases b <;> cases l <;> simp [lift_additivity_formula]
  rw [zero] at lift
  obtain ⟨y, ⟨fin, scaled_ker_projection, hD⟩, rep⟩ := lift Z indexed_family_indep
  obtain ⟨K, un⟩ : ∃ K, lattice_weighted_bounds.lifting_hypotheses L K := ⟨_, opaque_lattice_property_at_scaled_U hN⟩
  have M := density_zero_filter L.S
  have card : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast ok.card
  have param_bound : (c : ℝ) ≤ L.U := by exact_mod_cast ok.finsupp_of_tuple
  have pi_ne_zero_3 := hN.normalized_squared_norm.1
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have height_bind_le : L.S.compatible_family_truncated_gauge_approximation Z L.π := fun P hP => ((box_construction_main Z _ L.x indexed_family_indep).1 L.S ok.tower_one_lower_bound P hP).imp fun E h => ⟨h.1, h.2.trans
    ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.normalized_squared_norm.1)⟩
  obtain ⟨N, norm_times_unit⟩ : ∃ N : Fin (K + 2) → ℤ, ∀ v : Fin (K + 2), N v = -(((v : ℕ) : ℤ) + 1) := ⟨_, fun _ => rfl⟩
  have neg : ∀ v, N v < 0 := fun v => by rw [norm_times_unit]; omega
  have le : ∀ v, |N v| ≤ (K + 2 : ℕ) := fun v => by
    have := v.2
    rw [abs_of_neg (neg v), norm_times_unit]
    omega
  have sieve_swap_invariance : ∀ v, ∃ g : exists_renaming_subgroup, bounded_prime_predicate (transformed_process g Z) (primrec_fst_of_tuple (fun x => x + shift (N v) x) Z) L.π := fun v => by
    refine ((box_construction_main Z _ L.x indexed_family_indep).2 (Set.range Sum.inl) (shift (N v)) ?_ ?_ ?_).imp fun g h => le_trans h
      ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.normalized_squared_norm.2)
    · rintro (α | α) x x' h
      · exact congrArg (N v * ·) (h (.inr α) (by simp))
      · rfl
    · rintro x (α | α) h
      · simp at h
      · rfl
    · rintro x hx (α | α)
      · have h₁ : |(N v : ℝ)| ≤ Real.exp L.x := le_trans (by exact_mod_cast le v) un.range.2.2.1
        simp only [shift, Sum.elim_inl, Int.cast_mul, abs_mul]
        refine (mul_le_mul h₁ (hx (.inr α)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp, Sum.elim_inr]
        linarith [val_power_bound α]
      · simpa [shift] using (Real.exp_pos _).le
  choose g off using sieve_swap_invariance
  have finsupp_from_box : ∀ v : Fin (K + 2), ∃ y', A.equivariant_module L.ρ (weight_nnratio v * A.D y) y' ∧ dist y' (weight_nnratio v • y) ≤ 2 := fun v => by
    unfold weight_nnratio
    split_ifs
    · exact ⟨y, ⟨fin, scaled_ker_projection, by simp⟩, by simp⟩
    · obtain ⟨y', f, l, d, Z_satisfies_relation⟩ := A.approximation_with_height_control fin scaled_ker_projection.scaled_component_has 2⁻¹
      refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := L.ρ) ?_))), d⟩, Z_satisfies_relation⟩
      · have : (4 : ℝ) ≤ L.ρ := by exact_mod_cast un.range.2.2.2
        rw [Nat.cast_sub (by have := un.range.2.2.2; omega)]
        push_cast
        linarith
      · have := un.range.2.2.2
        omega
  choose p obj Z_satisfies_relation using finsupp_from_box
  obtain ⟨C⟩ := L.S.f_prime_additive.base_structure_exists.sieve_bilinear_field (K + 2) L.ρ (K + 2) N (fun v => g v • p v)
    (fun v v' h => Fin.ext (by rw [norm_times_unit, norm_times_unit] at h; omega)) le (by omega)
    fun v => ⟨(obj v).1.map_submodule_by_linear _, asymptotic_bounds_and_scaling.group_action_preserves_bounded (obj v).2.1 _⟩
  have h_sum_d_bound : ∑ v, A.D (g v • p v) ≤ (2 + K / 2) * (D + c * L.h) := by
    refine (Finset.sum_le_sum fun v _ => (A.degree_invariant_under_torsor (g v) (obj v).1).trans_le (obj v).2.2).trans ?_
    rw [← Finset.sum_mul, weight_nnratio_sum]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have ne : ∀ v, (u : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ≠ N v := fun v h => by
    have : (u : ℤ) = N v := by exact_mod_cast h
    have := neg v
    omega
  have u1 : (0 : ℝ) < u := by exact_mod_cast u0
  have log_house_le_l : height_bound_monomial_system.log_house (u : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ≤ L.J := by
    have := (house (0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) 0).2.2.2.2.2.2.1 u L.J ((Real.log_natCast_nonneg u).trans hu)
      (by simpa using (Real.log_le_iff_le_exp u1).1 hu)
    rwa [Int.cast_natCast] at this
  have ch := mul_le_mul_of_nonneg_right param_bound un.height.1
  have red := prop_chain_c_sieve L.S C u _ (2 * L.J) ne un.range.2.1 (le_trans (add_le_add (h_sum_d_bound.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ L.top by linarith [ok.ht, un.height.2.1]) (by positivity))) le_rfl) un.height.2.2.2) (by linarith [un.sieve_constant.2.1])
  have good := M.mono (M.and rep red) (m' := ((c + 1 : ℕ) : ℝ) * L.μ₁) (by rw [Nat.cast_succ c]; linarith [un.sieve_constant.1]) fun _ _ h => h
  have select_by_onepoint : ∀ P ∈ L.S.W, L.S.ratfunc_eval_and_deriv_pair P Z (lift_additivity_formula w 0) (indicator_pair_function j) y (c * L.ε) (100 * L.π) → ∀ E,
      good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (∀ v, dist (A.field_map P (g v • y)) (L.S.scaled_y0 (lift_additivity_formula w (N v)) (indicator_pair_function j) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.field_map P (g v • p v)) (weight_nnratio v • A.field_map P (g v • y)) ≤ 2 := fun P hP h E hE =>
    ⟨fun v => ((move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g v) _ indexed_family_indep.1 (off v) (shift_orthogonality_condition w (N v))).2 E
      ⟨hE.1, hE.2.trans (by linarith)⟩, fun v => by
      rw [← masking_structure.proj_smul_x, show (weight_nnratio v • g v • y : A.M.F) = g v • weight_nnratio v • y from (A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul _ _ _).symm]
      refine ((masking_structure.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, _root_.dist_smul]
      exact Z_satisfies_relation v⟩
  have frames : ∀ P ∈ L.S.W, cone_relation P (lift_additivity_formula w 0) → ∀ t, cone_relation P (lift_additivity_formula w t) := fun P hP f t => by
    obtain ⟨E, hE⟩ := height_bind_le P hP
    have := ((point L.S P _ E hP f hE.1).apply_equiv_x (fun _ : Unit => false) (fun _ => true) (fun _ => t)
      ⟨fun _ _ _ => rfl, by simp⟩).1
    rwa [show modified_weights (fun _ : Unit => false) (fun _ => true) (fun _ => t) (lift_additivity_formula w 0) = lift_additivity_formula w t by
      funext b l; cases b <;> cases l <;> simp [lift_additivity_formula, modified_weights]] at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = ∑ v : Fin (K + 2), weight_nnratio v := ⟨_, rfl⟩
  have eval_poly_mv_at : (k : ℝ) = 2 + K / 2 := by rw [hk, NNReal.coe_sum, weight_nnratio_sum]
  have valuation_subring_triple_property : ∀ P ∈ L.S.W, L.S.ratfunc_eval_and_deriv_pair P Z (lift_additivity_formula w 0) (indicator_pair_function j) y (c * L.ε) (100 * L.π) ∧
      Function.Injective (fun v => (N v : ZMod P.1)) ∧ (∀ v, IsUnit (P.2 u - (N v : witt_vector_over_Zp P.1))) ∧ dist (A.field_map P (C.box_sum_over_finite_set u))
        (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => A.field_map P (g v • p v)) (constant_term_to_one_point (P.2 u))) ≤ 1 → ∀ E, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      dist (A.field_map P (C.box_sum_over_finite_set u)) (k • L.S.scaled_y0 (lift_additivity_formula w u) (indicator_pair_function j) P E) ≤ k * (c * L.ε + L.ε / 2) :=
    fun P hP h E hE => by
      have := distance_bound_approximation_lattice_weighted_bounds (x := A.field_map P (C.box_sum_over_finite_set u)) (s := (u : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) hP hE.1 h.1.1 h.2.1 h.2.2.1
        (select_by_onepoint P hP h.1 E hE).1 (select_by_onepoint P hP h.1 E hE).2 h.2.2.2
      rw [eval_poly_mv_at, hk]
      linarith [un.valuation_subring_triple_property.2.2]
  have height : A.D (C.box_sum_over_finite_set u) ≤ k * (D + L.κ₁ * Real.log u + (c + 1 : ℕ) * L.h) := by
    obtain ⟨P, hP, h, inj, unit, hx⟩ := M.sieve_bilinear_field good
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by push_cast; linarith) un.sieve_constant.2.2.2) un.sieve_constant.2.2.1)
    obtain ⟨E, h_disjoint_surj_3⟩ := height_bind_le P hP
    have hE : good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E (90 * L.π) := ⟨h_disjoint_surj_3.1, h_disjoint_surj_3.2.trans (by linarith)⟩
    have hx := hx.trans un.valuation_subring_triple_property.2.1
    have hm : entropy_decomposition_determinant.lift_sum_formula (A.M.Sub Unit) = 1 := A.lift_sum_formula
    have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) un.valuation_subring_triple_property.1.le
    have round_gamma_bounds := kappa_bound_via_indicator j L.S
    obtain ⟨existence_algebraic_additive_map, lo, small, G₁, G₂⟩ := un.power_param (h_mu_property L.S (indicator_pair_function j) 0) _ (Real.sqrt_nonneg _) e0 (mul_le_mul_of_nonneg_right param_bound un.valuation_subring_triple_property.1.le)
      round_gamma_bounds.1 (round_gamma_bounds.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ok.sum 2)
        (mul_nonneg (Nat.cast_nonneg _) L.S.kappa_nonneg)))
    have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (indicator_pair_function j) (indicator_pair_function j)).2
    have exists_structure_with_range_property : ∀ (a : exists_renaming_subgroup) (x : A.M.F), p_adic_norm_formula (a • x) = p_adic_norm_formula x := fun a x =>
      (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 (by rw [← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm]; exact A.toadmissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_3 a x x)
    have height_zero_real := (half_pos existence_algebraic_additive_map).trans_le lo
    have low := radius_bound_inequality hP hE.1 h.1 inj unit (select_by_onepoint P hP h E hE).1 (select_by_onepoint P hP h E hE).2 hx unit_factor_two height_zero_real small
      (fun v => (masking_structure.map_preserves_lattice_configuration_box_element_4 P _).trans (exists_structure_with_range_property _ y)) fun t => ⟨(hr t).1, (hr t).2.1⟩
    have joint_condition_transfer : p_adic_norm_formula (A.field_map P (C.box_sum_over_finite_set u)).is_rat_of = p_adic_norm_formula (C.box_sum_over_finite_set u).is_rat_of := by
      rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, masking_structure.map_preserves_lattice_configuration_box_element_3, ← masking_structure.proj_translation, masking_structure.map_preserves_lattice_configuration_box_element_4, step_function_structure_entropy_decomposition_determinant.is_rat_of]
    have up : p_adic_norm_formula (C.box_sum_over_finite_set u).is_rat_of ≤ k * (h_mu_property L.S (indicator_pair_function j) 0 + (c * L.ε + L.ε / 2)) := by
      have three_way_shifted_sum : p_adic_norm_formula (A.field_map P (C.box_sum_over_finite_set u)) ≤ _ + normed_smul_metric_space.p_adic_norm_formula (k • L.S.scaled_y0 (lift_additivity_formula w u) (indicator_pair_function j) P E) :=
        dist_triangle (A.field_map P (C.box_sum_over_finite_set u)) (k • L.S.scaled_y0 (lift_additivity_formula w u) (indicator_pair_function j) P E) 0
      rw [masking_structure.map_preserves_lattice_configuration_box_element_4, norm_smul_nnreal, (hr u).1] at three_way_shifted_sum
      linarith [step_function_structure_entropy_decomposition_determinant.le_R hm (C.box_sum_over_finite_set u), valuation_subring_triple_property P hP ⟨h, inj, unit, hx⟩ E hE]
    have polynomial_norm_bound_matrix_norm_nilpotence_and_rational_coefficients : ∑ v, p_adic_norm_formula (g v • p v).is_rat_of ≤ (2 + K / 2) * p_adic_norm_formula y + 2 * (K + 2) := by
      refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (weight_nnratio v : ℝ) * p_adic_norm_formula y + 2) fun v _ => ?_).trans_eq ?_
      · have three_way_shifted_sum : p_adic_norm_formula (p v) ≤ _ + normed_smul_metric_space.p_adic_norm_formula (weight_nnratio v • y) := dist_triangle (p v) (weight_nnratio v • y) 0
        rw [norm_smul_nnreal] at three_way_shifted_sum
        linarith [step_function_structure_entropy_decomposition_determinant.le_R hm (g v • p v), exists_structure_with_range_property (g v) (p v), Z_satisfies_relation v]
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, weight_nnratio_sum]
        simp
        ring
    rw [joint_condition_transfer] at low
    have kappa_injective := L.S.kappa_nonneg
    have power_param := product_bound_via_chain (S := ∑ v, p_adic_norm_formula (g v • p v).is_rat_of) (norm_nonneg_normed_cone_structure_3 _) k.coe_nonneg (by linarith [un.valuation_subring_triple_property.1]) existence_algebraic_additive_map lo up
      (by linarith [mul_le_mul_of_nonneg_right polynomial_norm_bound_matrix_norm_nilpotence_and_rational_coefficients height_zero_real.le]) (by positivity) G₁ G₂
    have law := L.S.f_prime_additive.base_structure_exists.power_param C u u0 neg
    have := mul_le_mul_of_nonneg_left power_param (Real.log_natCast_nonneg u)
    have one := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 + K / 2 by linarith) un.height.1
    rw [eval_poly_mv_at] at this ⊢
    push_cast at law ⊢
    have err := un.height.2.2.1
    push_cast at err
    linarith
  obtain ⟨y', obj', aeval_support_subset_expansion⟩ := finish L hN Z Z id (lift_additivity_formula w u) (lift_additivity_formula w u) (indicator_pair_function j) (C.box_sum_over_finite_set u) 1 k _ (c * L.ε + L.ε / 2) _
    (by rw [← NNReal.coe_pos, eval_poly_mv_at]; positivity) (L.S.f_prime_additive.base_structure_exists.height C u ne).1 height
    (M.mono good le_rfl fun P hP h => ⟨frames P hP h.1.1 u, fun E hE => by
      rw [algebraic_cocycle_data.scaled_y0, (L.S.cont P hP).derivation_orbit_set.smul E _ k _ hE.1 (frames P hP h.1.1 u)]
      exact valuation_subring_triple_property P hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans un.valuation_subring_triple_property.2.1⟩ E hE⟩) height_bind_le indexed_family_indep.1
    (le_trans (show probability_x (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [probabilistic_independence_bounds.probability_x]) pi_ne_zero_3.le)
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y', obj', ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring] at aeval_support_subset_expansion

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
