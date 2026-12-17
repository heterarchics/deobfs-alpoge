import Proofs.matrix_congruence_divisibility
import Proofs.symplectic_congruence_order

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.valuation_gauss_sum_transcendence
open Matrix matrix_quadratic_form_bounds matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans reindexed_product_function unit_factor_of_two zeta_measure_structure complex_exponential_at_rational unit_coefficient_in_valuation_ring p_adic_valuation_bound_spectral_decomposition_core)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma ring_equiv_fixes_root_of_unity {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : valuation_ring_contraction O σ) {ω : ℂ} {n : ℕ} (inv_fun_decode : O.valuation (n : ℂ) = 1)
    (e : ω ^ n = 1) : σ ω = ω := symplectic_congruence_valuation.root_of_unity_fixed_by_ring_aut h inv_fun_decode e
lemma zeta_pow_succ_eq_zeta {M : ℕ} (M0 : M ≠ 0) : height_bounds_and_theta_series_approximation.epsilon_M M ^ (8 * M ^ 2) = 1 := by
  have := (primitive_root_exp_one_over_n (n := 8 * M ^ 2) (by positivity)).pow_eq_one
  rw [← this, height_bounds_and_theta_series_approximation.epsilon_M]; push_cast; rfl
lemma tag_of {M L : ℕ} (hM : 64 ∣ M) {O : ValuationSubring ℂ} (v1 : O.valuation (M * L : ℂ) = 1) : ∃ k, k ≠ 0 ∧ M = 4 * k ∧
    O.valuation 2 = 1 ∧ O.valuation (M : ℂ) = 1 ∧ O.valuation (L : ℂ) = 1 := by
  obtain ⟨unit_divisor, matrix_to_pair_linear_map⟩ := valuation_power_ratio_eq_one O.valuation (valuation_of_natural_le_one_valuation_gauss_sum_transcendence _ M) (valuation_of_natural_le_one_valuation_gauss_sum_transcendence _ L) v1
  obtain ⟨k, hk⟩ : ∃ k, M = 4 * k := dvd_trans (by norm_num) hM
  exact ⟨k, by rintro rfl; simp [hk] at unit_divisor, hk, (valuation_power_ratio_eq_one O.valuation (by simpa using valuation_of_natural_le_one_valuation_gauss_sum_transcendence O.valuation 2)
    (valuation_of_natural_le_one_valuation_gauss_sum_transcendence _ (2 * k)) (by rw [← unit_divisor, hk]; congr 1; push_cast; ring)).1, unit_divisor, matrix_to_pair_linear_map⟩
lemma fixed_matrix_fixes_translation {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : valuation_ring_contraction O σ) {L : ℕ} (v2 : O.valuation 2 = 1)
    (matrix_to_pair_linear_map : O.valuation (L : ℂ) = 1) : σ (height_bounds_and_theta_series_approximation.epsilon_M L) = height_bounds_and_theta_series_approximation.epsilon_M L ∧ σ (complex_exponential_at_rational (2 * L) 1) = complex_exponential_at_rational (2 * L) 1 := by
  have k : ∀ L : ℕ, O.valuation (L : ℂ) = 1 → σ (height_bounds_and_theta_series_approximation.epsilon_M L) = height_bounds_and_theta_series_approximation.epsilon_M L := fun L matrix_to_pair_linear_map =>
    ring_equiv_fixes_root_of_unity h (by push_cast; rw [show (8 : ℂ) = 2 ^ 3 by norm_num, map_mul, map_pow, map_pow, v2, matrix_to_pair_linear_map]; simp)
      (zeta_pow_succ_eq_zeta (by rintro rfl; simp at matrix_to_pair_linear_map))
  refine ⟨k L matrix_to_pair_linear_map, ?_⟩
  have := k (2 * L) (by push_cast; rw [map_mul, v2, matrix_to_pair_linear_map, one_mul])
  simpa only [height_bounds_and_theta_series_approximation.epsilon_M, complex_exponential_at_rational, Int.cast_one] using this
lemma conjugation_preserves_relation_trace_identities_and_valuation_bounds {G L : ℕ} {𝔥 witness_lie : Lie G} {u u' : matrix_over G ℤ} (c : approx_mod_integer L u u') (h : finite_type_cartan_matrix L 𝔥 witness_lie u) : finite_type_cartan_matrix L 𝔥 witness_lie u' := by
  simp only [finite_type_cartan_matrix, matrix_congruence_mod_n_iff_trace_identities_and_valuation_bounds, map_mul] at *
  rwa [← c]
lemma relation_preserved_under_power {G L : ℕ} {𝔥 : Lie G} {u : matrix_over G ℤ} (h : finite_type_cartan_matrix L 𝔥 𝔥 u) (n : ℕ) : finite_type_cartan_matrix L 𝔥 𝔥 (u ^ n) := by
  induction n with
  | zero => exact fun A hA => ⟨A, hA, by simp [matrix_congruence_mod_n_iff_trace_identities_and_valuation_bounds]⟩
  | succ n ih =>
    intro A hA
    obtain ⟨B, hB, e⟩ := h A hA
    obtain ⟨C, hC, e'⟩ := ih B hB
    refine ⟨C, hC, ?_⟩
    simp only [matrix_congruence_mod_n_iff_trace_identities_and_valuation_bounds, map_mul, pow_succ] at *
    rw [mul_assoc, e, ← mul_assoc, e', mul_assoc]
lemma unit_implies_good_eigenvalue {M : ℕ} {c₀ : separating_model_data g M} {T : triplet_structure (g + r)} {O : ValuationSubring ℂ} {U : Finset (coefficient_sum_type g r M)} (hU : is_valid_cover U)
    {x : coefficient_sum_type g r M → ℂ} {χ : ℂ} (e : χ * ∏ c ∈ U, x c = 1) (hχ : χ ∈ O) (hx : ∀ c, x c ∈ O)
    (ex : ∀ c, x c = coefficient_evaluation_trace_identities_and_valuation_bounds c₀ T c) : hypothesis_structure_nonzero_weights c₀ T O := by
  classical
  refine ⟨fun c => by have := hx c; rwa [ex] at this, U, hU, fun c hc => ?_⟩
  rw [← Finset.mul_prod_erase U x hc, mul_left_comm] at e
  have := (valuation_power_ratio_eq_one O.valuation ((O.valuation_le_one_iff _).2 (hx c)) ((O.valuation_le_one_iff _).2
    (mul_mem hχ (prod_mem fun c _ => hx c))) (by rw [e, map_one])).1
  rwa [ex] at this

theorem main_result_assembly_trace_identities_and_valuation_bounds (sys : theta_function_existence_statement) (field_automorphism_transfer_instance : galois_equivariance_statement_height_bounds_and_theta_series_approximation) (act : special_element_action_statement) (eval_shift_hom : equal_rank_and_conjugation) : algebraic_specialization_statement := by
  rintro g r M m lw I c₀ ⟨U, c₁⟩ T T' S C X 𝔲 L O σ ⟨hT, hT', n0, -, derivative_bound, rat⟩ ⟨exists_g_properties, h_chi_prop_4, h_chi_prop_2, -⟩ alg witt_trunc_lift hL v1 hS iterated_f_final_property hσ
    γ st ⟨k', hk'⟩
  obtain ⟨k, kappa_injective, hk, v2, unit_divisor, matrix_to_pair_linear_map⟩ := tag_of lw.1 v1
  have h_zero_smul := hL.pos
  have G := unit_implies_good_eigenvalue exists_g_properties h_chi_prop_4 (hS _) (fun c => hS _) fun c => (rat c).1
  have G' := unit_implies_good_eigenvalue exists_g_properties h_chi_prop_2 (hS _) (fun c => hS _) fun c => (rat c).2
  obtain ⟨u, mk, e, he⟩ := field_automorphism_transfer_instance g r M lw σ c₀ T hT T' hT' n0 (fixed_matrix_fixes_translation iterated_f_final_property v2 unit_divisor).1 fun c => by
    rw [← (rat c).1, ← (rat c).2, hσ]
  have graph_subalgebra : 0 < 32 * L ^ 2 := by positivity
  obtain ⟨pm, hu⟩ := he L _ graph_subalgebra dvd_rfl
  have indicator_index : O.valuation (height_bounds_and_theta_series_approximation.epsilon_M M) = 1 := valuation_of_root_of_unity _ (by rw [hk]; positivity) (zeta_pow_succ_eq_zeta (by omega))
  have z0 : height_bounds_and_theta_series_approximation.epsilon_M M ≠ 0 := fun c => by simp [c] at indicator_index
  have := (main_theorem_23 sys g r M L c₀ lw.1 hL T' hT' (height_bounds_and_theta_series_approximation.epsilon_M M ^ e / height_bounds_and_theta_series_approximation.epsilon_M M ^ k') O γ.1 _ v1 (by simp [indicator_index]) G'
    ((act g r M lw c₀ γ st.1 fun i j => dvd_trans (by norm_num) (st.2 i j)).2.1 L) (pm (fixed_matrix_fixes_translation iterated_f_final_property v2 matrix_to_pair_linear_map).2)
    fun x hx => by
      have h1 := hk' x hx
      have h2 := iterated_f_final_property _ (algebraicity_of sys hT n0 hk kappa_injective (fun c => by have := alg (I.u c); rwa [(rat c).1] at this) h_zero_smul.ne' x)
        ((O.valuation_le_one_iff _).1 (valuation_bound_under_O sys hT hk kappa_injective v2 G h_zero_smul.ne' x).1)
      have h3 := O.valuation.map_add_lt h2 h1
      rw [hu, derivative_bound, sub_add_sub_cancel] at h3
      rwa [Valuation.map_sub_swap, show height_bounds_and_theta_series_approximation.epsilon_M M ^ e / height_bounds_and_theta_series_approximation.epsilon_M M ^ k' * units_map_matrix L c₀ T' (u (32 * L ^ 2) *ᵥ x) -
        units_map_matrix L c₀ T' (γ.1 *ᵥ x) = (height_bounds_and_theta_series_approximation.epsilon_M M ^ e * units_map_matrix L c₀ T' (u (32 * L ^ 2) *ᵥ x) -
          height_bounds_and_theta_series_approximation.epsilon_M M ^ k' * units_map_matrix L c₀ T' (γ.1 *ᵥ x)) / height_bounds_and_theta_series_approximation.epsilon_M M ^ k' by field_simp, map_div₀, map_pow, indicator_index, one_pow, div_one]).1
  exact conjugation_preserves_relation_trace_identities_and_valuation_bounds (matrix_congruence_mod_n_iff_trace_identities_and_valuation_bounds.2 ((matrix_congruence_mod_n_iff_trace_identities_and_valuation_bounds.1 (mk.galois_equivariant_pair_implies_approx_sequence L _ graph_subalgebra ⟨32 * L, by ring⟩)).trans (matrix_congruence_mod_n_iff_trace_identities_and_valuation_bounds.1 this).symm))
    ((eval_shift_hom g r σ T T' u 𝔲 mk witt_trunc_lift).2 L h_zero_smul)

lemma diophantine_approximation_bound_trace_identities_and_valuation_bounds {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : valuation_ring_contraction O σ) {l : ℕ} (lp : l.Prime)
    (smul_linear_map : O.valuation (l : ℂ) = 1) {t U ω : ℂ} {i n D f : ℕ} {q c : ℤ} (t0 : t ≠ 0) (ta : IsAlgebraic ℚ t)
    (cayley_transform_lie_construction : IsAlgebraic ℚ U) (hω : ω ^ l ^ (f + 1) = 1) (hi : (ω ^ i) ^ l ^ f ≠ 1) (ht : σ t = ω ^ i * t)
    (hU : σ^[n] U = ω ^ q * U) (zero_pos_def : 0 < D) (boolean_component_weight : O.valuation U ^ D = O.valuation t ^ c) :
    ∃ b s : ℤ, ¬ (l : ℤ) ∣ s ∧ s * (i * n * c - D * q) = D * l ^ (f + 1) * b := by
  have := Fact.mk lp
  obtain ⟨e, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd zero_pos_def.ne' l lp.ne_one
  have perm_cond_apply : 0 < l ^ e := pow_pos lp.pos e
  obtain ⟨ρ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t perm_cond_apply
  have height_zero_real : ρ ≠ 0 := by rintro rfl; exact t0 (zero_pow perm_cond_apply.ne')
  obtain ⟨μ, hμ⟩ : ∃ μ, σ ρ = μ * ρ := ⟨σ ρ / ρ, (div_mul_cancel₀ _ height_zero_real).symm⟩
  have m1 : μ ^ l ^ e = ω ^ i := mul_right_cancel₀ t0 (by rw [← ht, map_pow, hμ, mul_pow])
  have double_poly_map : μ ^ l ^ (e + f + 1) = 1 := by rw [add_assoc, pow_add, pow_mul, m1, pow_right_comm, hω, one_pow]
  have ad_J_is_idempotent_cubed : ω ^ l ^ (e + f + 1) = 1 := by rw [add_assoc, pow_add, pow_mul', hω, one_pow]
  have mu_is_nonzero : μ ≠ 0 := by rintro rfl; simp [lp.ne_zero] at double_poly_map
  have V_intersect_E_trivial : O.valuation ((l ^ (e + f + 1) : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, smul_linear_map, one_pow]
  have v1 : O.valuation (U ^ s / ρ ^ c) = 1 := by
    rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 (zpow_ne_zero _ height_zero_real)),
      ← pow_left_inj₀ zero_le' zero_le' perm_cond_apply.ne', map_pow, map_zpow₀, ← pow_mul, mul_comm, boolean_component_weight, map_pow,
      ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
  have al : IsAlgebraic ℚ (U ^ s / ρ ^ c) := mem_algebraicClosure_iff.1 (div_mem
    (mem_algebraicClosure_iff.2 (cayley_transform_lie_construction.pow s)) (zpow_mem (mem_algebraicClosure_iff.2 (ta.of_pow perm_cond_apply)) c))
  have i_two_ge_one := (symplectic_congruence_valuation.algebraic_iterate_valuation_bound h al ((O.valuation_le_one_iff _).1 v1.le) n).2
  have hm : σ^[n] (U ^ s / ρ ^ c) = σ^[n] U ^ s / σ^[n] ρ ^ c := by
    clear hU i_two_ge_one
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_div₀, map_zpow₀, map_pow]
  rw [hm, hU, symplectic_congruence_valuation.iterate_eigenvector_formula (ring_equiv_fixes_root_of_unity h V_intersect_E_trivial double_poly_map) hμ, mul_pow, mul_zpow, mul_div_mul_comm, ← sub_one_mul, map_mul, v1,
    mul_one] at i_two_ge_one
  have zp : ∀ (x : ℂ) (N : ℕ) (a : ℤ), x ^ N = 1 → (x ^ a) ^ N = 1 := fun x N a e => by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, e, _root_.one_zpow]
  have inv_gamma_mul_eq_one := root_of_unity_close_to_one_is_one O.valuation V_intersect_E_trivial (by
    rw [div_pow, pow_right_comm, zp _ _ q ad_J_is_idempotent_cubed, zp _ _ c (by rw [pow_right_comm, double_poly_map, one_pow]), one_pow, div_one]) i_two_ge_one
  rw [div_eq_one_iff_eq (zpow_ne_zero _ (pow_ne_zero _ mu_is_nonzero))] at inv_gamma_mul_eq_one
  have pr : IsPrimitiveRoot μ (l ^ (e + f + 1)) :=
    orderOf_eq_prime_pow (by rwa [pow_add, pow_mul, m1]) double_poly_map ▸ IsPrimitiveRoot.orderOf μ
  obtain ⟨b, hb⟩ := (pr.zpow_eq_one_iff_dvd (i * n * c - (l ^ e * s : ℕ) * q)).1 (by
    rw [zpow_sub₀ mu_is_nonzero, div_eq_one_iff_eq (zpow_ne_zero _ mu_is_nonzero)]
    calc _ = ((μ ^ n) ^ c) ^ i := by simp only [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
      _ = (ω ^ i) ^ (s * q) := by rw [← inv_gamma_mul_eq_one]; simp only [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
      _ = _ := by rw [← m1, ← zpow_natCast, ← _root_.zpow_mul]; congr 1; push_cast; ring)
  exact ⟨b, s, fun d => hs (Int.natCast_dvd_natCast.1 d), by rw [hb]; push_cast; ring⟩

lemma conjugation_triviality_by_power {G l m : ℕ} {h : matrix_over G ℤ} (c : approx_mod_integer l (h ^ (m * l)) 1) (n : ℕ) : approx_mod_integer (l ^ n) (h ^ (m * l ^ n)) 1 := by
  have sign_type_int_pair : ∀ (q : ℤ) (X : matrix_over G ℤ) (k : ℕ), ∃ Y : matrix_over G ℤ, (1 + q • X) ^ k = 1 + (k * q) • X + (q * q) • Y :=
    fun q X k => by
      induction k with
      | zero => exact ⟨0, by rw [pow_zero]; module⟩
      | succ k ih =>
        obtain ⟨Y, hY⟩ := ih
        refine ⟨Y + (k : ℤ) • (X * X) + q • (Y * X), ?_⟩
        simp only [pow_succ, hY, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
        module
  rcases n with _ | n
  · exact fun i j => by simp
  induction n with
  | zero => simpa using c
  | succ n ih =>
    obtain ⟨X, hX⟩ := equiv_mod_iff_map_eq.1 ih
    obtain ⟨Y, hY⟩ := sign_type_int_pair ((l ^ (n + 1) : ℕ) : ℤ) X l
    refine equiv_mod_iff_map_eq.2 ⟨X + ((l : ℤ) ^ n) • Y, ?_⟩
    rw [pow_succ l (n + 1), ← mul_assoc, pow_mul, hX, hY]
    module
lemma diophantine_approximation_pow {L : ℕ} {a : matrix_over (g + r) ℤ} (h : matrix_mv_polynomial_entries L a) (n : ℕ) : (∀ x, wt (a ^ n *ᵥ x) = wt x) ∧
    (∀ x i, (16 : ℤ) ∣ pp (a ^ n *ᵥ x - x) i) ∧
    ∀ j, ∃ z : lie_algebra_basis_structure (g + r), a ^ n *ᵥ low ℤ g j - low ℤ g j = ((32 * L ^ 2 : ℕ) : ℤ) • z := by
  induction n with
  | zero => exact ⟨by simp, by simp, fun j => ⟨0, by simp⟩⟩
  | succ n ih =>
    simp only [pow_succ' a, ← mulVec_mulVec]
    refine ⟨fun x => by rw [weight_preserved_by_unit_action h, ih.1], fun x i => ?_, fun j => ?_⟩
    · have := dvd_add (projection_decomposition_identity h (a ^ n *ᵥ x) i) (ih.2.1 x i)
      rwa [← Pi.add_apply, ← map_add, sub_add_sub_cancel] at this
    · obtain ⟨z, hz⟩ := ih.2.2 j
      obtain ⟨z', hz'⟩ := matrix_vec_mul_divisibility (divisibility_of_low_part_difference h j)
      exact ⟨a *ᵥ z + z', by rw [eq_add_of_sub_eq hz, mulVec_add, mulVec_smul, add_sub_assoc, hz', smul_add]⟩
lemma int_to_rat_smul {G : ℕ} (k : ℤ) (A : matrix_over G ℤ) : omega_is_good (k • A) = (k : ℚ) • omega_is_good A := by
  ext i j; simp only [omega_is_good, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
lemma int_to_rat_add {G : ℕ} (A B : matrix_over G ℤ) : omega_is_good (A + B) = omega_is_good A + omega_is_good B := by
  ext i j; simp only [omega_is_good, map_apply, Matrix.add_apply, Int.cast_add]
lemma identity_preservation {G L : ℕ} (h_zero_smul : L ≠ 0) {𝔥 : Lie G} {N : matrix_over G ℤ} (h : finite_type_cartan_matrix (L ^ 2) 𝔥 𝔥 (1 + (L : ℤ) • N)) (k : ℤ) :
    motivic_polynomial_invariant L 𝔥 (k • N) := fun A hA => by
  obtain ⟨B, hB, e⟩ := h A hA
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := equiv_mod_iff_map_eq.1 e
  obtain ⟨C, hC⟩ : ∃ C, C = N * A - B * N - (L : ℤ) • Z := ⟨_, rfl⟩
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm] at one_point_weighted_sum_probabilistic_independence_bounds
  have eB : B = A + (L : ℤ) • C := by rw [hC]; linear_combination (norm := module) (-1 : ℤ) • one_point_weighted_sum_probabilistic_independence_bounds
  have floor_scaled_decay : omega_is_good C ∈ 𝔥 := by
    have := 𝔥.smul_mem (L : ℚ)⁻¹ (sub_mem hB hA)
    rwa [eB, int_to_rat_add, int_to_rat_smul, add_sub_cancel_left, Int.cast_natCast, inv_smul_smul₀ (by exact_mod_cast h_zero_smul)] at this
  refine ⟨k • C, int_to_rat_smul k C ▸ 𝔥.smul_mem _ floor_scaled_decay, equiv_mod_iff_map_eq.2 ⟨k • (C * N + Z), ?_⟩⟩
  have : B * N = A * N + (L : ℤ) • (C * N) := by rw [← smul_mul_assoc, ← add_mul, ← eB]
  rw [this] at hC
  rw [smul_mul_assoc, mul_smul_comm]
  linear_combination (norm := module) (-k) • hC

theorem prime_valuation_divisibility_under_automorphism (sys : theta_function_existence_statement) (field_automorphism_transfer_instance : galois_equivariance_statement_height_bounds_and_theta_series_approximation) (eval_shift_hom : equal_rank_and_conjugation) (aut : F.structural_axioms) : prime_valuation_divisibility_statement := by
  rintro g r M lw c₀ T k _ y 𝔲 l n a₁ O z π ⟨hT, nonvanishing_persists, hy⟩ n0 witt_trunc_lift lp lt v1 h_property_2 pi_ne_zero_3 h_step_2 max_bound_bounded_arithmetic_instances_3_2 indicator_index la
  obtain ⟨κ, kappa_witness, hκ, v2, unit_divisor, smul_linear_map⟩ := tag_of lw.1 v1
  have p_adic_prime_nonzero := lp.pos
  have rk : ∀ c, coefficient_evaluation_trace_identities_and_valuation_bounds c₀ T c ∈ k := fun c => by have := (y (c, (none, c₀))).2; rwa [hy] at this
  have lo : Odd (l ^ n) := (lp.odd_of_ne_two (by omega)).pow
  have matrix_to_pair_linear_map : O.valuation ((l ^ n : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, smul_linear_map, one_pow]
  have distance_bound_for_approximants_probabilistic_independence_bounds : ∀ s : ℤ, ¬ (l : ℤ) ∣ s → IsCoprime s ((l ^ n : ℕ) : ℤ) := fun s hs => by
    rw [Nat.cast_pow]; exact ((Nat.prime_iff_prime_int.1 lp).irreducible.coprime_iff_not_dvd.2 hs).symm.pow_right
  have p1 : 0 < l ^ (n + 1) := pow_pos p_adic_prime_nonzero _
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π p1
  have t0 : t ≠ 0 := by rintro rfl; exact pi_ne_zero_3 (zero_pow p1.ne')
  have ta := (elements_of_k_are_algebraic k h_property_2).of_pow p1
  obtain ⟨q, q0, p_adic_val⟩ := valuation_lt_one_implies_natural_lt_one O (elements_of_k_are_algebraic k h_property_2) pi_ne_zero_3 h_step_2
  obtain ⟨σ, fx, iterated_f_final_property, ne⟩ := div_p_in_V k (unit_norm_lift aut) O q0 p_adic_val (ta.pow (l ^ n)) fun b hb e => by
    rw [pow_succ, pow_mul, map_pow] at h_step_2 max_bound_bounded_arithmetic_instances_3_2
    have witt_vector_iterated_verschiebung := (pow_lt_one_iff_of_nonneg zero_le' p_adic_prime_nonzero.ne').1 h_step_2
    exact (pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ t0))) witt_vector_iterated_verschiebung
      lp.one_lt).not_ge (e.symm.le.trans (max_bound_bounded_arithmetic_instances_3_2 b hb (e.trans_lt witt_vector_iterated_verschiebung)))
  have pr := primitive_root_exp_one_over_n p1.ne'
  have : NeZero (l ^ (n + 1)) := ⟨p1.ne'⟩
  obtain ⟨i, -, hi⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ t / t) (by rw [div_pow, ← map_pow, fx _ h_property_2, div_self pi_ne_zero_3])
  have hi1 : (ex (1 / (l ^ (n + 1) : ℕ)) ^ i) ^ l ^ n ≠ 1 := fun e => ne (by
    rwa [hi, div_pow, ← map_pow, div_eq_one_iff_eq (pow_ne_zero _ t0)] at e)
  have li : ¬ l ∣ i := by
    rintro ⟨j, rfl⟩
    exact hi1 (by rw [← pow_mul, mul_right_comm, ← pow_succ', pow_mul, pr.pow_eq_one, one_pow])
  have om : ex (1 / (l ^ n : ℕ)) = ex (1 / (l ^ (n + 1) : ℕ)) ^ (l : ℤ) := by
    have : (l : ℂ) ≠ 0 := by exact_mod_cast p_adic_prime_nonzero.ne'
    rw [← exp_int_one]; congr 1; push_cast; field_simp; ring
  obtain ⟨u, mk, e, he⟩ := field_automorphism_transfer_instance g r M lw σ c₀ T hT T hT n0 (fx _ nonvanishing_persists) fun c => fx _ (rk c)
  have exists_weight_one : ∀ N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∃ m, ¬ l ∣ m ∧ approx_mod_integer (l ^ n) (u N ^ (m * l ^ n)) 1 := fun N triangular_action_conditions d => by
    obtain ⟨h', inv_gamma_mul_eq_one⟩ := exists_right_inverse_mod_N (N := l) fun i j => dvd_trans ⟨32 * l, by push_cast; ring⟩
      (((he l N triangular_action_conditions d).1 (fixed_matrix_fixes_translation iterated_f_final_property v2 smul_linear_map).2).2.1 i j)
    rw [matrix_congruence_mod_n_iff_trace_identities_and_valuation_bounds, map_mul, map_one] at inv_gamma_mul_eq_one
    obtain ⟨m, lm, hm⟩ := symplectic_congruence_valuation.unit_matrix_order_mod_prime lp (by simp; omega) (IsUnit.of_mul_eq_one _ inv_gamma_mul_eq_one)
    exact ⟨m, lm, conjugation_triviality_by_power (by rw [matrix_congruence_mod_n_iff_trace_identities_and_valuation_bounds, map_pow, hm, map_one]) n⟩
  have eL : (l : ℤ) ^ (n + 1) = (l ^ n : ℕ) * l := by push_cast; ring
  have ha := fun x => algebraicity_of sys hT n0 hκ kappa_witness (fun c => elements_of_k_are_algebraic k (rk c)) lo.pos.ne' x
  have tm := fun (U : ℂ) (ν D : ℕ) (q c : ℤ) cayley_transform_lie_construction => diophantine_approximation_bound_trace_identities_and_valuation_bounds (U := U) (n := ν) (D := D) (q := q) (c := c) iterated_f_final_property lp smul_linear_map t0 ta cayley_transform_lie_construction
    pr.pow_eq_one hi1 (by rw [hi, div_mul_cancel₀ _ t0])
  rw [map_pow, ← pow_mul, ← zpow_natCast, Nat.cast_mul, Nat.cast_pow, eL] at indicator_index
  rw [eL] at tm
  generalize ex (1 / (l ^ (n + 1) : ℕ)) = ω at tm om
  generalize l ^ n = L at lo matrix_to_pair_linear_map distance_bound_for_approximants_probabilistic_independence_bounds om exists_weight_one ha tm indicator_index ⊢
  have h_zero_smul := lo.pos
  have h_l_ne_zero_3 : (L : ℤ) ≠ 0 := by omega
  have graph_subalgebra : 0 < 32 * L ^ 2 * l ^ 2 := by positivity
  obtain ⟨m, lm, hm⟩ := exists_weight_one _ graph_subalgebra ⟨L ^ 2, by ring⟩
  obtain ⟨pm, hu⟩ := he L _ graph_subalgebra (Dvd.intro _ rfl)
  replace pm := pm (fixed_matrix_fixes_translation iterated_f_final_property v2 matrix_to_pair_linear_map).2
  have cr := relation_preserved_under_power (conjugation_preserves_relation_trace_identities_and_valuation_bounds (mk.galois_equivariant_pair_implies_approx_sequence (L ^ 2) _ graph_subalgebra ⟨32 * l ^ 2, by ring⟩)
    ((eval_shift_hom g r σ T T u 𝔲 mk witt_trunc_lift).2 _ (by positivity))) (m * L)
  generalize u (32 * L ^ 2 * l ^ 2) = h at hm pm hu cr
  obtain ⟨N, hN⟩ := equiv_mod_iff_map_eq.1 hm
  obtain ⟨w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := diophantine_approximation_pow pm (m * L)
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := equiv_mod_iff_map_eq.1 (symplectic_congruence_valuation.unit_power_preservation pm.2.1 (m * L))
  have it : ∀ ν x, σ^[ν] (units_map_matrix L c₀ T x ^ (8 * M ^ 2)) = units_map_matrix L c₀ T (h ^ ν *ᵥ x) ^ (8 * M ^ 2) := fun ν x => by
    induction ν with
    | zero => simp
    | succ ν ih =>
      rw [Function.iterate_succ_apply', ih, map_pow, hu, mul_pow, pow_right_comm, zeta_pow_succ_eq_zeta (by omega), one_pow, one_mul,
        mulVec_mulVec, ← pow_succ']
  have e1 : ∀ x, h ^ (m * L) *ᵥ x = x + (L : ℤ) • N *ᵥ x := fun x => by rw [hN, add_mulVec, one_mulVec, smul_mulVec]
  simp only [e1, add_sub_cancel_left] at w_of_EE_identity w_of_WEx_identity W_cubed_zero
  rw [hN] at cr one_point_weighted_sum_probabilistic_independence_bounds
  refine ⟨(64 * κ ^ 2 : ℤ) • N, (i * m * (8 * M ^ 2) * a₁ : ℕ), distance_bound_for_approximants_probabilistic_independence_bounds _ fun c => ?_, ⟨fun a b => ?_, fun j a => ?_⟩,
    identity_preservation h_zero_smul.ne' cr _, fun a η D j ⟨zero_pos_def, boolean_component_weight⟩ => ?_⟩
  · have iterated_schwartz_lemma_alg_closed : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd (by omega) e; omega
    have not_dvd_eight : ¬ l ∣ 8 := fun e => iterated_schwartz_lemma_alg_closed (e.trans (Dvd.dvd.trans (by norm_num) lw.1))
    exact lp.not_dvd_mul (lp.not_dvd_mul   (lp.not_dvd_mul li lm)
      (lp.not_dvd_mul not_dvd_eight fun e => iterated_schwartz_lemma_alg_closed (lp.dvd_of_dvd_pow e))) la (Int.natCast_dvd_natCast.1 c)
  · simp only [transpose_add, transpose_one, transpose_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm] at one_point_weighted_sum_probabilistic_independence_bounds
    have : Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N = (L : ℤ) • ((32 : ℤ) • Z - Nᵀ * J (Fin (g + r)) ℤ * N) :=
      smul_right_injective _ h_l_ne_zero_3 (by beta_reduce; linear_combination (norm := module) one_point_weighted_sum_probabilistic_independence_bounds)
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, this, smul_comm]
    exact Dvd.intro _ rfl
  · obtain ⟨w, hw⟩ := W_cubed_zero j
    have : N *ᵥ low ℤ g j = (L : ℤ) • (32 : ℤ) • w :=
      smul_right_injective _ h_l_ne_zero_3 (by beta_reduce; linear_combination (norm := module) hw)
    rw [smul_mulVec, this, smul_comm]
    exact Dvd.intro _ rfl
  · obtain ⟨x, hx⟩ : ∃ x, x = (4 : ℤ) • a + (2 * L : ℤ) • p_is_unit η := ⟨_, rfl⟩
    rw [← hx] at boolean_component_weight
    have S := (co_nonvanishing_power sys h_zero_smul.ne' hT n0).1
    have h_level7 : IsCoprime (16 : ℤ) L := by
      obtain ⟨k, hk⟩ := lo
      simpa using (show IsCoprime (2 : ℤ) L from ⟨-k, 1, by rw [hk]; push_cast; ring⟩).pow_left (m := 4)
    obtain ⟨w, hw⟩ : ∃ w, pp (N *ᵥ x) = (16 : ℤ) • w := matrix_vec_mul_divisibility fun i => h_level7.dvd_of_dvd_mul_left (by
      have := w_of_WEx_identity x i
      rwa [map_smul] at this)
    obtain ⟨b, s, hs, e⟩ := tm (units_map_matrix L c₀ T x ^ (8 * M ^ 2)) (m * L) D (l * (4 * κ ^ 2 * closure_transfer_across_spans (N *ᵥ x) x))
      (L * l * a₁ * j * (8 * M ^ 2 : ℕ)) ((ha x).pow _) (by
        rw [it, e1, S.mem_open_map_mul x ((2 : ℤ) • w) (by rw [map_smul, hw]; module) (by simpa only [map_add, add_eq_left] using w_of_EE_identity x),
          mul_pow, _root_.zpow_mul, ← om, ← gauss_sum_exp_power_identity h_zero_smul.ne', ← zeta_mul_pow S.pure, symplectic_form_smul_left_valuation_gauss_sum_transcendence]
        congr 2; rw [hκ]; push_cast; ring) zero_pos_def (by
        rw [map_pow, pow_right_comm, boolean_component_weight, indicator_index, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_assoc _ j])
    refine ⟨b + s * (4 * κ ^ 2 * (8 * closure_transfer_across_spans (N *ᵥ a) (p_is_unit η) + 8 * closure_transfer_across_spans (N *ᵥ p_is_unit η) a + 4 * L * closure_transfer_across_spans (N *ᵥ p_is_unit η) (p_is_unit η))), s,
      distance_bound_for_approximants_probabilistic_independence_bounds s hs, mul_left_cancel₀ (by omega : (l : ℤ) ≠ 0) ?_⟩
    simp only [hx, mulVec_add, mulVec_smul, smul_mulVec, symplectic_form_add_left_valuation_gauss_sum_transcendence, symplectic_form_add_right_valuation_gauss_sum_transcendence, symplectic_form_smul_left_valuation_gauss_sum_transcendence, symplectic_form_smul_right_valuation_gauss_sum_transcendence] at e ⊢
    push_cast at e ⊢
    linear_combination e

end theta_series_lie_algebra.valuation_gauss_sum_transcendence
