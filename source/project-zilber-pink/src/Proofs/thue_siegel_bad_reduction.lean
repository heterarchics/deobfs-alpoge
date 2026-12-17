import Proofs.valuation_height_bounds_4
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open Matrix Complex NumberField
open matrix_quadratic_form_bounds.gaussian_sum_period_domain (vector_field_and_frame_conditions monotone_predicate_le bounded_growth_embeddings)
variable {g M : ℕ}

def bad_reduction_condition (k : vector_field_and_frame_conditions) (u : separating_model_data g M → k) (T : Finset (separating_model_data g M)) (φ : k →+* ℂ) (c₁ : separating_model_data g M) (p : ℕ) : Prop :=
  covering_set_property T ∧ (u c₁ : ℂ) ≠ φ (u c₁) ∧ p.Prime ∧ ¬ p ∣ M ∧ ∃ (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ),
    O.valuation (p : ℂ) < 1 ∧ valuation_ring_contraction O σ ∧ (∀ a : k, σ a = φ a) ∧ (∀ c ∈ T, O.valuation (u c : ℂ) = 1) ∧
    (∀ c, (u c : ℂ) ∈ O) ∧ ∀ c, O.valuation ((u c : ℂ) - φ (u c)) ≤ O.valuation ((u c₁ : ℂ) - φ (u c₁))
def galois_root_adjoin (k : vector_field_and_frame_conditions) (u : separating_model_data g M → k) (a : separating_model_data g M → ℕ) (c₁ : separating_model_data g M) (p : ℕ) : Prop :=
  u c₁ ≠ 0 ∧ 0 < a c₁ ∧ (∃ b : lie_algebra_basis_structure g, ∀ c, local_data_structure_local_embedding_approximation_2 b c → u c = 0 ∨ 0 < a c) ∧ p.Prime ∧ ¬ p ∣ M ∧
    ∃ (w : ValuationSubring k) (π : k), w.valuation (p : k) < 1 ∧ π ≠ 0 ∧ w.valuation π < 1 ∧
      (∀ y, w.valuation y < 1 → w.valuation y ≤ w.valuation π) ∧
      ∀ c, u c ≠ 0 → w.valuation (u c) = w.valuation π ^ a c

theorem number_field_embedding_pair_extension (k : vector_field_and_frame_conditions) [NumberField k] (φ : k →+* ℂ) : ∃ (k' : vector_field_and_frame_conditions) (_ : NumberField k') (ι ι' : k →+* k'),
    Module.finrank ℚ k' ≤ Module.finrank ℚ k ^ 2 ∧ (∀ a, (ι a : ℂ) = a) ∧ ∀ a, (ι' a : ℂ) = φ a := by
  let e : k ≃ₐ[ℚ] φ.toRatAlgHom.fieldRange := φ.toRatAlgHom.equivFieldRange
  have : FiniteDimensional ℚ φ.toRatAlgHom.fieldRange := e.toLinearEquiv.finiteDimensional
  refine ⟨k ⊔ φ.toRatAlgHom.fieldRange, NumberField.of_module_finite ℚ _,
    (IntermediateField.inclusion le_sup_left).toRingHom,
    φ.codRestrict _ fun a => (le_sup_right : _ ≤ k ⊔ φ.toRatAlgHom.fieldRange) ⟨a, rfl⟩, ?_, fun _ => rfl, fun _ => rfl⟩
  rw [sq]
  exact (IntermediateField.finrank_sup_le _ _).trans (by rw [← e.toLinearEquiv.finrank_eq])

theorem prime_not_dividing_M_implies_odd (lv : OpSubgroupStructure g M) {p : ℕ} (h : ¬ p ∣ M) : p ≠ 2 := by
  rintro rfl
  exact h (Dvd.dvd.trans (by norm_num) lv.1)

theorem valuation_of_M_times_prime {O : ValuationSubring ℂ} {p l : ℕ} (pp : p.Prime) (lp : l.Prime) (h : ¬ p ∣ M) (hl : l ≠ p)
    (vp : O.valuation (p : ℂ) < 1) : O.valuation (M * l : ℂ) = 1 := by
  have := valuation_nat_eq_one_when_coprime O vp pp (n := M * l) fun h' => ((Nat.Prime.dvd_mul pp).1 h').elim h
    fun h'' => hl ((Nat.prime_dvd_prime_iff_eq pp lp).1 h'').symm
  rwa [Nat.cast_mul] at this

theorem root_of_unity_log_height_zero {k : Type} [Field k] [NumberField k] {x : k} {n : ℕ} (n0 : n ≠ 0) (h : x ^ n = 1) :
    Height.logHeight₁ x = 0 := by
  have := Height.logHeight₁_pow x n
  rw [h, Height.logHeight₁_one] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 n0)

theorem log_height_quotient_subadditivity {k : Type} [Field k] [NumberField k] (x y : k) :
    Height.logHeight₁ (x / y) ≤ Height.logHeight₁ x + Height.logHeight₁ y := by
  rw [div_eq_mul_inv, ← Height.logHeight₁_inv y]
  exact Height.logHeight₁_mul_le _ _

theorem main_bad_prime_application (hC : list_extension_existence) (hH : solution_set_linear_encoding) (h1 : algebraic_independence_valuation_existence) (left_kernel_of_one_minus_eps : rational_point_approximation_bound) (valuation_subring_integral : spec_condition_a) (lv : OpSubgroupStructure g M) : ∃ c : ℕ, ∀ (τ : triplet_structure g) (k : vector_field_and_frame_conditions)
    [NumberField k] (c₀ : separating_model_data g M) (u : separating_model_data g M → k) (𝔥 : Lie g) (N P : ℕ) (v : indexed_function g ℤ) (T : Finset (separating_model_data g M))
    (φ : k →+* ℂ) (c₁ : separating_model_data g M) (𝒬 : Finset ℕ) (H : ℝ), monotone_predicate_le M k τ → rational_theta_series M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = growth_factor_growth_sequence_moments M c₀ τ c) → unimodular_closure_property 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → 𝒬.Nonempty → (∀ p ∈ 𝒬, bad_reduction_condition k u T φ c₁ p) →
    choice_admissibility τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨m, I, hI⟩ := property_R_monotone_with_params g M
  obtain ⟨c, hw⟩ := mod_p_real hC hH g M m lv
  refine ⟨c, fun τ k _ c₀ u 𝔥 N P v T φ c₁ 𝒬 H opaque_X_property_from_group_data n0 hu block_sign_matrix hpr lie_adjoint_and_bilinear_forms hk hN H0 hh ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := good_parameters_imply_positive_M lv
  obtain ⟨integer_matrix_one, four_vector_interleave⟩ := exp_one_over_8M2_pow_identity M0
  have h_cubic_analytic_bound : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨hT, kernel_nonzero, h_weight_cond, h_kernel_4, O₁, σ₁, term_krvdpb, in₁, hφ₁, un₁, -⟩ := hQ p₁ hp₁
  have h_automorphism_fix := automorphism_fixes_root_of_unity_height_bound_thue_siegel in₁ (valuation_nat_eq_one_when_coprime O₁ term_krvdpb h_weight_cond fun h => ((Nat.Prime.dvd_mul h_weight_cond).1 h).elim
    (fun h => h_kernel_4 (h.trans (Dvd.dvd.trans (by norm_num) lv.1))) fun h => h_kernel_4 (h_weight_cond.dvd_of_dvd_pow h)) integer_matrix_one
  obtain ⟨τ', -, -, -, hτ', s, s0, hs⟩ := (valuation_subring_integral g M M0 lv.2.2.1).1 σ₁ (by rw [← four_vector_interleave, map_pow, h_automorphism_fix]) τ opaque_X_property_from_group_data.1
  have hs' : ∀ c, rational_theta_series M τ' c = s * σ₁ (rational_theta_series M τ c) := fun c => congrFun hs c
  have hu' : ∀ c, φ (u c) = growth_factor_growth_sequence_moments M c₀ τ' c := fun c => by
    rw [← hφ₁, hu, growth_factor_growth_sequence_moments, growth_factor_growth_sequence_moments, hs', hs', map_div₀, mul_div_mul_left _ _ s0]
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := number_field_embedding_pair_extension k φ
  obtain ⟨y, yz, h_cubic_result, diophantine_soln, h_cubic_bound_7, h_eventual_log_bound, h_obtained_3, diophantine_bound, -, cubic_diophantine_bound_for_helper_fn⟩ := hI k' (ι (u c₁) - ι' (u c₁)) (ι ⟨_, opaque_X_property_from_group_data.2.2.1⟩)
    (∏ c ∈ T, ι (u c))⁻¹ (∏ c ∈ T, ι' (u c))⁻¹ (fun c => ι (u c)) (fun c => ι' (u c))
    (fun c => (ι (u c) - ι' (u c)) / (ι (u c₁) - ι' (u c₁))) fun _ => 0
  have u0 : ∀ c ∈ T, u c ≠ 0 := fun c hc e => by simpa [e] using un₁ c hc
  have z0 : ι (u c₁) - ι' (u c₁) ≠ 0 := sub_ne_zero.2 fun e => kernel_nonzero (by rw [← hι, ← hι', e])
  have hat : shift_le_x I c₀ τ τ' fun i => y i :=
    ⟨opaque_X_property_from_group_data.1, hτ', n0, by rw [hs']; exact mul_ne_zero s0 ((map_ne_zero σ₁).2 n0), by simp only [h_cubic_result, hι],
      fun c => ⟨by simp only [h_eventual_log_bound, hι, hu], by simp only [h_obtained_3, hι', hu']⟩⟩
  have his : Is I P y (.inl (T, c₁)) := by
    refine ⟨hT, ?_, ?_, ?_, fun c => ?_⟩
    · simp only [diophantine_soln, h_eventual_log_bound]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι).2 (u0 c hc))
    · simp only [h_cubic_bound_7, h_obtained_3]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι').2 (u0 c hc))
    · rw [yz, h_eventual_log_bound, h_obtained_3]
    · rw [yz, h_eventual_log_bound, h_obtained_3, diophantine_bound, mul_div_cancel₀ _ z0]
  have alg : ∀ x : k', IsAlgebraic ℚ (x : ℂ) := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  choose! v' hv' using fun l => h1 g M m lv I c₀ (T, c₁) τ τ' _ P 𝔥 N v l hat (is_predicate_monotone_in_X (algebraMap k' ℂ) his le_rfl)
    (fun i => alg _) block_sign_matrix hpr
  have weight_condition_commute_frobenius : (Module.finrank ℚ k' : ℝ) ≤ P ^ 2 := by exact_mod_cast hk'.trans (Nat.pow_le_pow_left hk 2)
  have hj : ∀ (j : k →+* k') c, Height.logHeight₁ (j (u c)) ≤ P ^ 2 * H := fun j c => by
    have a := (hH k k' _ ![u c, 1]).1 j
    have e : j ∘ ![u c, 1] = ![j (u c), 1] := by funext i; fin_cases i <;> simp
    rw [e, ← Height.logHeight₁_eq_logHeight, ← Height.logHeight₁_eq_logHeight] at a
    exact a.trans (mul_le_mul weight_condition_commute_frobenius (hh c) (Height.zero_le_logHeight₁ _) (by positivity))
  have hd : ∀ c, Height.logHeight₁ (ι (u c) - ι' (u c)) ≤ P ^ 2 + 2 * (P ^ 2 * H) := fun c => by
    have a := Height.logHeight₁_sub_le (ι (u c)) (ι' (u c))
    rw [totalWeight_eq_finrank] at a
    have choice_q_H_pi_bound : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')) choice_q_H_pi_bound
    linarith [hj ι c, hj ι' c]
  have hp : ∀ j : k →+* k', Height.logHeight₁ (∏ c ∈ T, j (u c))⁻¹ ≤ 4 ^ g * (P ^ 2 * H) := fun j => by
    rw [Height.logHeight₁_inv]
    have := (Height.logHeight₁_prod_le T fun c => j (u c)).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => hj j c)
    rwa [hT.1, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have q_bracket_bound : (0 : ℝ) ≤ P ^ 2 * H := by positivity
  have pm_identity : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have ev_negation_identity : (0 : ℝ) ≤ P ^ 2 := by positivity
  have h_periodic_root : ι ⟨_, opaque_X_property_from_group_data.2.2.1⟩ ^ (8 * M ^ 2) = 1 := by rw [← map_pow, ← map_one ι]; congr 1; exact Subtype.ext integer_matrix_one
  refine hw I c₀ _ τ τ' k' y 𝔥 N P v v' 𝒬 H H0 hat his (by rwa [yz]) block_sign_matrix hpr lie_adjoint_and_bilinear_forms
    (hk'.trans (Nat.pow_le_pow_left hk 2)) hN (cubic_diophantine_bound_for_helper_fn (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hd c₁]
  · rw [root_of_unity_log_height_zero h_cubic_analytic_bound h_periodic_root]; linarith
  · linarith [hp ι]
  · linarith [hp ι']
  · intro c; linarith [hj ι c]
  · intro c; linarith [hj ι' c]
  · intro c; linarith [hd c, hd c₁, log_height_quotient_subadditivity (ι (u c) - ι' (u c)) (ι (u c₁) - ι' (u c₁))]
  · intro _; rw [Height.logHeight₁_zero]; linarith
  intro p hp
  obtain ⟨-, -, pp, pM, O, σ, vp, iterated_f_final_property, hφ, un, mem, max_bound_bounded_arithmetic_instances_3_2⟩ := hQ p hp
  have lt : ∀ c, O.valuation ((u c : ℂ) - φ (u c)) < 1 := fun c => by
    rw [Valuation.map_sub_swap, ← hφ]
    exact iterated_f_final_property _ (hι _ ▸ alg (ι (u c))) (mem c)
  have good_dim : ∀ c, (u c : ℂ) - φ (u c) ∈ O := fun c => (O.valuation_le_one_iff _).1 (lt c).le
  have representation_data_extension : ∀ c ∈ T, O.valuation (φ (u c)) = 1 := fun c hc => by
    rw [← sub_sub_cancel (u c : ℂ) (φ (u c)), Valuation.map_sub_eq_of_lt_left _ (by rw [un c hc]; exact lt c), un c hc]
  have rotated_exponential : ∀ i, (y i : ℂ) ∈ O := by
    refine cubic_diophantine_bound_for_helper_fn (fun x => (x : ℂ) ∈ O) ?_ ?_ ?_ ?_ (fun c => ?_) (fun c => ?_) (fun c => ?_) fun _ => zero_mem O
    · simpa [hι, hι'] using good_dim c₁
    · rw [hι]; exact (O.valuation_le_one_iff _).1 (ring_hom_preserves_polynomial_root O h_cubic_analytic_bound integer_matrix_one).le
    · rw [← O.valuation_le_one_iff]; simp [hι, Finset.prod_eq_one un]
    · rw [← O.valuation_le_one_iff]; simp [hι', Finset.prod_eq_one representation_data_extension]
    · rw [hι]; exact mem c
    · rw [hι']; simpa using sub_mem (mem c) (good_dim c)
    · rw [← O.valuation_le_one_iff]
      simpa [hι, hι'] using div_le_one_of_le₀ (max_bound_bounded_arithmetic_instances_3_2 c) zero_le
  refine ⟨pp, prime_not_dividing_M_implies_odd lv pM, O.comap (algebraMap k' ℂ), (valuation_lt_one_comap_iff _ O _).2 (by simpa using vp), rotated_exponential,
    (valuation_lt_one_comap_iff _ O _).2 (by simpa [yz, hι, hι'] using lt c₁), fun O' e l lp Pl _ hl => ?_⟩
  obtain ⟨σ', h_sigma_mem, hσ'⟩ := left_kernel_of_one_minus_eps k' O O' σ e.symm iterated_f_final_property
  have h_valuation_lt_one_2 : O'.valuation (p : ℂ) < 1 := by
    have := (valuation_lt_one_comap_iff (algebraMap k' ℂ) O (p : k')).2 (by simpa using vp)
    rw [← e, valuation_lt_one_comap_iff] at this
    simpa using this
  refine hv' l lp (lp.odd_of_ne_two (by omega)) O' σ' (valuation_of_M_times_prime pp lp pM hl h_valuation_lt_one_2) (fun i => ?_) h_sigma_mem fun c => ?_
  · have : y i ∈ O.comap (algebraMap k' ℂ) := rotated_exponential i
    rwa [← e] at this
  · have a : σ (y (I.u c)) = y (I.u' c) := by rw [h_eventual_log_bound, h_obtained_3, hι, hι', hφ]
    exact (hσ' _ (y (I.u c)).2 (a ▸ (y (I.u' c)).2)).trans a

theorem pushforward_witness_existence (hC : list_extension_existence) (hH : solution_set_linear_encoding) (h2 : minimal_valuation_divisibility) (lv : OpSubgroupStructure g M) : ∃ c : ℕ, ∀ (τ : triplet_structure g) (k : vector_field_and_frame_conditions)
    [NumberField k] (c₀ : separating_model_data g M) (u : separating_model_data g M → k) (𝔥 : Lie g) (N P : ℕ) (v : indexed_function g ℤ) (a : separating_model_data g M → ℕ)
    (c₁ : separating_model_data g M) (𝒬 : Finset ℕ) (H : ℝ), monotone_predicate_le M k τ → rational_theta_series M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = growth_factor_growth_sequence_moments M c₀ τ c) → unimodular_closure_property 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → (∃ T, covering_set_property T ∧ ∀ c ∈ T, u c ≠ 0) → (∀ c, a c ≤ P) → 𝒬.Nonempty →
    (∀ p ∈ 𝒬, galois_root_adjoin k u a c₁ p) → choice_admissibility τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  classical
  obtain ⟨m, I, hI⟩ := property_R_monotone_with_params g M
  obtain ⟨c, hw⟩ := mod_p_real hC hH g M m lv
  refine ⟨c, fun τ k _ c₀ u 𝔥 N P v a c₁ 𝒬 H opaque_X_property_from_group_data n0 hu block_sign_matrix hpr lie_adjoint_and_bilinear_forms hk hN H0 hh ⟨T, hT, spec_condition_a⟩ ha ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := good_parameters_imply_positive_M lv
  obtain ⟨integer_matrix_one, -⟩ := exp_one_over_8M2_pow_identity M0
  have h_cubic_analytic_bound : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨z0, a0, ⟨b, hb⟩, -⟩ := hQ p₁ hp₁
  obtain ⟨y, yz, h_cubic_result, -, -, h_eventual_log_bound, h_obtained_3, diophantine_bound, h_cubic_bound_3, cubic_diophantine_bound_for_helper_fn⟩ := hI k (u c₁) ⟨_, opaque_X_property_from_group_data.2.2.1⟩ 0 0 u u
    (fun c => u c ^ a c₁ / u c₁ ^ a c) fun c => (u c ^ a c₁ / u c₁ ^ a c)⁻¹
  have hat : shift_le_x I c₀ τ τ fun i => y i :=
    ⟨opaque_X_property_from_group_data.1, opaque_X_property_from_group_data.1, n0, n0, by simp only [h_cubic_result], fun c => ⟨by simp only [h_eventual_log_bound, hu], by simp only [h_obtained_3, hu]⟩⟩
  have his : Is I P y (.inr (Finset.univ.filter fun c => u c = 0, a, c₁)) := by
    refine ⟨by simpa using z0, a0, ha, by rw [yz, h_eventual_log_bound], fun c => by rw [h_eventual_log_bound, h_obtained_3], fun c hc => by simpa [h_eventual_log_bound] using hc,
      fun c hc => ⟨?_, ?_⟩, ⟨T, hT, Finset.disjoint_left.2 fun c hc => by simpa using spec_condition_a c hc⟩, b,
      fun c hc => by simpa using hb c hc⟩
    · rw [h_eventual_log_bound, yz, diophantine_bound, mul_div_cancel₀ _ (pow_ne_zero _ z0)]
    · rw [diophantine_bound, h_cubic_bound_3]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using hc)) (pow_ne_zero _ z0))
  have poly_q : (1 : ℝ) ≤ P := Nat.one_le_cast.2 (by omega)
  have q0 : (P : ℝ) * H ≤ P ^ 2 * H := mul_le_mul_of_nonneg_right (by nlinarith) H0
  have q_bracket_bound : H ≤ P * H := le_mul_of_one_le_left H0 poly_q
  have pm_identity : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have ev_negation_identity : (0 : ℝ) ≤ P ^ 2 := by positivity
  have hp : ∀ c c', Height.logHeight₁ (u c ^ a c') ≤ P * H := fun c c' => by
    rw [Height.logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (ha c')) (hh c) (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_periodic_root : (⟨_, opaque_X_property_from_group_data.2.2.1⟩ : k) ^ (8 * M ^ 2) = 1 := Subtype.ext integer_matrix_one
  refine hw I c₀ _ τ τ k y 𝔥 N P v (fun _ => 0) 𝒬 H H0 hat his (by rwa [yz]) block_sign_matrix hpr lie_adjoint_and_bilinear_forms
    (hk.trans (Nat.le_self_pow two_ne_zero P)) hN (cubic_diophantine_bound_for_helper_fn (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hh c₁]
  · rw [root_of_unity_log_height_zero h_cubic_analytic_bound h_periodic_root]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · intro c; linarith [hh c]
  · intro c; linarith [hh c]
  · intro c; linarith [hp c c₁, hp c₁ c, log_height_quotient_subadditivity (u c ^ a c₁) (u c₁ ^ a c)]
  · intro c; rw [Height.logHeight₁_inv]; linarith [hp c c₁, hp c₁ c, log_height_quotient_subadditivity (u c ^ a c₁) (u c₁ ^ a c)]
  intro p hp
  obtain ⟨-, -, -, pp, pM, w, π, vp, pi_ne_zero_3, h_valuation_lt_one, max_bound_bounded_arithmetic_instances_3_2, ord⟩ := hQ p hp
  have mem : ∀ c, u c ∈ w := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · rw [e]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, ord c e]; exact pow_le_one' h_valuation_lt_one.le _
  have un : ∀ c, u c ^ a c₁ / u c₁ ^ a c = 0 ∨ w.valuation (u c ^ a c₁ / u c₁ ^ a c) = 1 := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · left; rw [e, zero_pow a0.ne', zero_div]
    · right
      rw [map_div₀, map_pow, map_pow, ord c e, ord c₁ z0, ← pow_mul, ← pow_mul, mul_comm]
      exact div_self (pow_ne_zero _ ((map_ne_zero _).2 pi_ne_zero_3))
  refine ⟨pp, prime_not_dividing_M_implies_odd lv pM, w, vp, cubic_diophantine_bound_for_helper_fn (· ∈ w) (mem c₁) ((w.valuation_le_one_iff _).1 (ring_hom_preserves_polynomial_root w h_cubic_analytic_bound h_periodic_root).le)
    (zero_mem w) (zero_mem w) mem mem (fun c => ?_) fun c => ?_,
    by rw [yz, ord c₁ z0]; exact pow_lt_one' h_valuation_lt_one a0.ne', fun O e l lp Pl is_linear_in_slot hl => ?_⟩
  · rcases un c with e | e
    · rw [e]; exact zero_mem w
    · exact (w.valuation_le_one_iff _).1 e.le
  · rcases un c with e | e
    · rw [e, _root_.inv_zero]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, map_inv₀, e, inv_one]
  subst e
  have e1 := ord c₁ z0
  rw [← map_pow] at e1
  refine h2 g M lv c₀ τ k 𝔥 N v l (a c₁) O _ π opaque_X_property_from_group_data n0 block_sign_matrix hpr lp is_linear_in_slot
    (valuation_of_M_times_prime pp lp pM hl (by simpa using (valuation_lt_one_comap_iff _ O _).1 vp)) π.2 (fun e => pi_ne_zero_3 (Subtype.ext e))
    ((valuation_lt_one_comap_iff _ O _).1 h_valuation_lt_one) (fun x hx h => (valuation_le_comap_iff _ O ⟨x, hx⟩ π).1 (max_bound_bounded_arithmetic_instances_3_2 _ ((valuation_lt_one_comap_iff _ O _).2 h))) ?_
    fun h => absurd (Nat.le_of_dvd a0 h) (not_le.2 (lt_of_le_of_lt (ha c₁) Pl))
  rw [yz, ← map_pow]
  exact le_antisymm ((valuation_le_comap_iff _ O _ _).1 e1.le) ((valuation_le_comap_iff _ O _ _).1 e1.ge)
end matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
