import Proofs.gauss_sum_multiplicativity
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.R
open Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym main_result_3_2 transcendence_flatness_framework product_formula_admissible approximation_structure_probabilistic_independence_bounds good_set_conditions upper_half_plane_abc_analytic_foundation fiber_action_on_point extend_action upper_to_real_block)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (IC over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 cone_data_transcendence_cone_existence lattice_reindexing_linear_maps T_structure)
variable {g M m n : ℕ}

theorem extract_bool_block_is_analytic (j : Bool) (v : upper_triangle_function (g + g)) : AnalyticAt ℂ (extract_bool_block j) v := by
  refine analyticAt_pi_iff.2 fun p => ?_
  simp only [extract_bool_block, main_result_3_2, sym, submatrix_apply, of_apply]
  split_ifs <;> exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) _).analyticAt v
theorem analytic_function_bound (H : transcendence_basis_derivation_transfer) (theta_norm_determinant_power_holds_unconditionally : analytic_on_symmetric_domain_number_theoretic_transfer) (hM : 0 < M) (h4 : 4 ∣ M) {r : ℝ} {y : Fin n → ℂ} {β : ℂ → upper_triangle_function g} {c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M}
    (hβ : AnalyticOnNhd ℂ β upper_half_plane_abc_analytic_foundation) (h : ∀ u ∈ upper_half_plane_abc_analytic_foundation, sym (β u) ∈ symm_implies g ∧ rational_theta_series M (sym (β u)) c₀ ≠ 0 ∧
      ∀ c, boltzmann_factor M c₀ (sym (β u)) c ∈ integral_closure_with_rationals (upper_set r y u)) {l : ℕ} (hl : 0 < l) (a : finite_index_full_lattice g) :
    analytic_function_algebraic_dependence r y fun u => unit_is_type_fn l c₀ (sym (β u)) a := by
  refine iff_analytic_integral.2 ⟨fun u hu => ((theta_norm_determinant_power_holds_unconditionally g _ _ (h u hu).1).comp (hβ u hu)).div ((theta_norm_determinant_power_holds_unconditionally g _ _ (h u hu).1).comp (hβ u hu))
    (h u hu).2.1, fun u hu => ?_⟩
  have h1 := (gauss_sum_values_in_ideal_closure hM h4 (by omega) (gauss_sum_multiplicative_property H hl c₀ (h u hu).1) _ fun b c hc => by
    rw [generalized_gauss_sum_identity hM hl hc]; exact (h u hu).2.2 c).2 a
  have h2 := mul_mem (linear_recurrence_and_polynomial_bounds.mem_adjoin_of_ratCast (upper_set r y u) ((2 : ℚ) ^ g)⁻¹) h1
  push_cast at h2
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)] at h2
theorem existence_result (H : transcendence_basis_derivation_transfer) (theta_norm_determinant_power_holds_unconditionally : analytic_on_symmetric_domain_number_theoretic_transfer) : transcendence_basis_coefficient_relations := by
  rintro g M m n ⟨-, ⟨𝒯, ⟨hM, h4, -⟩, -⟩, -⟩ L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ r y β - hξ C B
  have h1 : ∀ u ∈ upper_half_plane_abc_analytic_foundation, ∀ i, (β u).2 i ∈ integral_closure_with_rationals (upper_set r y u) := fun u hu i => by
    obtain ⟨-, φ, a, b⟩ := C.matrix_factorization_consequence _ (B.2 u hu)
    have a' : upper_set r y u = _ := a
    rw [a', show (β u).2 i = _ from b i]
    exact linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_3.2 fun O h h' => linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 (ring_hom_preserves_algebraic_set φ (hξ i)) O (fun k => by simpa only [fin_succ_equiv_apply] using h (finSuccEquiv n k)) h'
  have h2 : ∀ j, AnalyticOnNhd ℂ (fun u => extract_bool_block j (β u).1) upper_half_plane_abc_analytic_foundation := fun j u hu =>
    (extract_bool_block_is_analytic j _).comp (analyticAt_fst.comp (B.1 u hu))
  refine ⟨fun i => iff_analytic_integral.2 ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => h1 u hu i⟩,
    fun l hl a => ⟨analytic_function_bound H theta_norm_determinant_power_holds_unconditionally hM h4 (h2 false) (fun u hu => ?_) hl a, analytic_function_bound H theta_norm_determinant_power_holds_unconditionally hM h4 (h2 true) (fun u hu => ?_) hl a⟩⟩
  · obtain ⟨a1, -, a2, -, -, a3⟩ := (C.matrix_factorization_consequence _ (B.2 u hu)).1
    exact ⟨a1, a2, fun c => (a3 c).1 ▸ h1 u hu _⟩
  · obtain ⟨-, a1, -, a2, -, a3⟩ := (C.matrix_factorization_consequence _ (B.2 u hu)).1
    exact ⟨a1, a2, fun c => (a3 c).2 ▸ h1 u hu _⟩

section
variable {σ L : Type} [Field L] [CharZero L] {T : σ → L} {l : ℕ} {ζ : ℤ → L} {U : finite_index_full_lattice g → L}
theorem ring_homomorphism_construction (H : transcendence_basis_derivation_transfer) (hM : 0 < M) (hl : 0 < l) (j : L →+* ℂ) {c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M} {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g)
    (h1 : ∀ k, j (ζ k) = complex_exponential_at_rational (2 * l) k) (h2 : ∀ a, j (U a) = unit_is_type_fn l c₀ τ a) {x : extended_index_type_sieve_bilinear_intersection_axioms g M → L}
    (h3 : ∀ c, j (x c) = boltzmann_factor M c₀ τ c) : graded_system (2 * (l : ℤ)) ζ U ∧
      ∀ (b : finite_index_full_lattice g) (c : extended_index_type_sieve_bilinear_intersection_axioms g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → U ((l : ℤ) • b) = x c :=
  ⟨valuation_gauss_sum_transcendence.structure_of_map_injective j j.injective (by simp only [h1, h2]; exact gauss_sum_multiplicative_property H hl c₀ hτ),
    fun b c hc => j.injective (by rw [h2, h3, generalized_gauss_sum_identity hM hl hc])⟩
theorem generator_bound_propagation (hM : 0 < M) (h4 : 4 ∣ M) (hl : 0 < l) (S : graded_system (2 * (l : ℤ)) ζ U) {D : ℕ} {B : ℝ}
    (h : ∀ (b : finite_index_full_lattice g) (c : extended_index_type_sieve_bilinear_intersection_axioms g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → lattice_reindexing_linear_maps T (U ((l : ℤ) • b)) D B) :
    (∀ k, lattice_reindexing_linear_maps T (ζ k) 0 1) ∧ ∀ a, lattice_reindexing_linear_maps T (2 ^ g * U a) D (2 ^ g * 2 ^ g * B) := by
  obtain ⟨a1, a2⟩ := gauss_sum_values_in_ideal_closure hM h4 (by omega) S _ fun b c hc => (h b c hc).1
  have a3 : ∀ a, U a ∈ integral_closure_with_rationals T := fun a => mem_of_int_mul (N := 2 ^ g) (by positivity) (by exact_mod_cast a2 a)
  have h0 : 2 * (l : ℤ) ≠ 0 := by omega
  have S' : ∀ φ : integral_closure_with_rationals T →+* ℂ, graded_system (2 * (l : ℤ)) (fun k => val φ (ζ k)) fun a => val φ (U a) := fun φ => by
    simp only [linear_recurrence_and_polynomial_bounds.val_apply_coe φ (a3 _), linear_recurrence_and_polynomial_bounds.val_apply_coe φ (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds (a1 _))]
    exact valuation_gauss_sum_transcendence.structure_map_ring_hom (valuation_gauss_sum_transcendence.structure_of_map_injective (integral_closure_with_rationals T).subtype Subtype.val_injective S) φ
  have z : ∀ (φ : integral_closure_with_rationals T →+* ℂ) k, ‖val φ (ζ k)‖ = 1 := fun φ k =>
    norm_eq_one_of_pow_eq_one (valuation_gauss_sum_transcendence.power_eight_h_sq_is_one (S' φ) k) (by have := Int.natAbs_pos.2 h0; positivity)
  refine ⟨fun k => ⟨a1 k, fun φ ρ _ _ => by simp [z]⟩, fun a => ⟨a2 a, fun φ ρ h1 h2 => ?_⟩⟩
  have b := valuation_gauss_sum_transcendence.galois_sum_norm_bound (S' φ) h0 (B := B * ρ ^ D) (fun x => by
    obtain ⟨c, b, k, e, hc⟩ := exists_decomposition_with_divisibility hM h4 ((2 : ℤ) • x)
    obtain ⟨j, hj⟩ := shifted_function_scales_by_root_of_unity (S' φ) b k
    rw [mul_comm 2, mul_smul, e]
    refine (congrArg norm hj).trans_le ?_
    rw [norm_mul, z, one_mul]; exact (h b c hc).2 φ ρ h1 h2) a
  have e : (2 : L) ^ g = ((2 ^ g : ℕ) : L) := by push_cast; rfl
  rw [e, linear_recurrence_and_polynomial_bounds.valuation_val_mul φ (natCast_mem _ _) (a3 a), linear_recurrence_and_polynomial_bounds.val_nat, norm_mul, mul_assoc, mul_assoc]
  simpa using b
theorem field_gen_by_zeta_and_u {K : Type} [Field K] [Algebra K L] (hl : 0 < l) (S : graded_system (2 * (l : ℤ)) ζ U) (E : IntermediateField K L)
    (h1 : ζ 1 ∈ E) (h2 : ∀ a : fin_g_coproduct g → Fin (4 * l), U (fun i => (a i : ℕ)) ∈ E) : (∀ k, ζ k ∈ E) ∧ ∀ a, U a ∈ E := by
  have a1 : ∀ k : ℕ, ζ k ∈ E := fun k => by rw [← mul_one (k : ℤ), valuation_gauss_sum_transcendence.zeta_mul_pow S]; exact pow_mem h1 k
  have a2 : ∀ k, ζ k ∈ E := fun k => by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact a1 k
    · rw [eq_inv_of_mul_eq_one_right (valuation_gauss_sum_transcendence.zeta_mul_neg_eq_one S k)]; exact inv_mem (a1 k)
  refine ⟨a2, fun a => ?_⟩
  have h0 : (0 : ℤ) < 4 * l := by omega
  have : ∀ i, ∃ (b : Fin (4 * l)) (k : ℤ), a i = (b : ℕ) + 2 * (2 * l) * k := fun i => by
    have p := Int.emod_nonneg (a i) h0.ne'
    have q := Int.emod_lt_of_pos (a i) h0
    refine ⟨⟨(a i % (4 * l)).toNat, by omega⟩, a i / (4 * l), ?_⟩
    rw [Int.toNat_of_nonneg p]; linear_combination -Int.emod_add_mul_ediv (a i) (4 * l)
  choose b k e using this
  rw [show a = (fun i => ((b i : ℕ) : ℤ)) + (2 * (2 * (l : ℤ))) • k from funext e, S.affine_transform]
  exact mul_mem (a2 _) (h2 b)
end
theorem exists_exponent_bound_gauss_sum_identities (g m : ℕ) : ∃ c : ℕ, ∀ X l : ℕ, 2 ≤ X → m + 1 + ((4 * l) ^ (g + g) + (4 * l) ^ (g + g)) ≤ (X + l) ^ c ∧
    g + g + X ≤ X ^ c := by
  refine ⟨(m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1), fun X l hX => ⟨?_, ?_⟩⟩
  · have hW : (2 : ℝ) ≤ X + l := by exact_mod_cast hX.trans (Nat.le_add_right X l)
    have a := torus_fourier_theta_series.power_le_exp_ge_two (by positivity) (torus_fourier_theta_series.submodule_power_mul hW (Nat.cast_nonneg l) (torus_fourier_theta_series.k_le_two_r_pow_k hW 4) (n := 1) (by simp)) (g + g)
    exact_mod_cast torus_fourier_theta_series.shift_le_iff hW (torus_fourier_theta_series.sum_le_exp_ge_two hW (torus_fourier_theta_series.k_le_two_r_pow_k hW (m + 1)) (torus_fourier_theta_series.sum_le_exp_ge_two hW a a)) (Nat.le_add_right _ _)
  · have hW : (2 : ℝ) ≤ X := by exact_mod_cast hX
    exact_mod_cast torus_fourier_theta_series.shift_le_iff hW (torus_fourier_theta_series.sum_le_exp_ge_two hW (torus_fourier_theta_series.k_le_two_r_pow_k hW (g + g)) (pow_one _).ge) (Nat.le_add_left _ _)
theorem transcendence_basis_implies_intermediate_field_generation (H : transcendence_basis_derivation_transfer) : intermediate_field_generation := by
  intro g M m n pow_k_eq_16 hM
  obtain ⟨c, hc⟩ := exists_exponent_bound_gauss_sum_identities g m
  refine ⟨c, fun L _ _ _ I c₀ S X Z T ξ ev N l G monomial_map_structure hX ho ok => ?_⟩
  have hl := ho.pos
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨4, rfl⟩ pow_k_eq_16
  obtain ⟨a1, a2, -, -, -, a3⟩ := ok.loc
  obtain ⟨s1, s2⟩ := ring_homomorphism_construction H hM hl G.j a1 ok.root (fun a => (ok.sys a).1) fun c => (a3 c).1
  obtain ⟨t1, t2⟩ := ring_homomorphism_construction H hM hl G.j a2 ok.root (fun a => (ok.sys a).2) fun c => (a3 c).2
  obtain ⟨z, p⟩ := generator_bound_propagation hM h4 hl (valuation_gauss_sum_transcendence.structure_scale_u s1 N) fun b c hc => by rw [s2 b c hc]; exact monomial_map_structure.hs _
  obtain ⟨-, p'⟩ := generator_bound_propagation hM h4 hl (valuation_gauss_sum_transcendence.structure_scale_u t1 N) fun b c hc => by rw [t2 b c hc]; exact monomial_map_structure.hs _
  obtain ⟨n1, real_combined_power_bound⟩ := hc X l hX
  have degree_triple : (2 : ℝ) ^ g * 2 ^ g * 2 ^ X ≤ 2 ^ X ^ c := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two real_combined_power_bound
  let x : (Fin m ⊕ Unit) ⊕ ((fin_g_coproduct g → Fin (4 * l)) ⊕ (fin_g_coproduct g → Fin (4 * l))) → L :=
    Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ 1)
      (Sum.elim (fun a => 2 ^ g * (N * G.U fun i => (a i : ℕ))) fun a => 2 ^ g * (N * G.U' fun i => (a i : ℕ)))
  refine ⟨fun k => (z k).1, fun a => ⟨mul_assoc (2 ^ g : L) N _ ▸ (p a).1, mul_assoc (2 ^ g : L) N _ ▸ (p' a).1⟩,
    _, inferInstance, x, by simpa using n1, le_antisymm ?_ ?_, ?_⟩
  · have hx : ∀ i, x i ∈ IntermediateField.adjoin (kernel_sub T) (Set.range x) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    generalize IntermediateField.adjoin (kernel_sub T) (Set.range x) = E at hx ⊢
    have d : ∀ (k : ℕ) (a : L), 0 < k → k * a ∈ E → a ∈ E := fun k a hk h => by
      have := mul_mem (inv_mem (natCast_mem E k)) h
      rwa [inv_mul_cancel_left₀ (by exact_mod_cast hk.ne')] at this
    have d2 : ∀ a : L, 2 ^ g * (N * a) ∈ E → a ∈ E := fun a h =>
      d N a monomial_map_structure.pos (d (2 ^ g) _ (by positivity) (by exact_mod_cast h))
    obtain ⟨box_power, box_scalar_multiple⟩ := field_gen_by_zeta_and_u hl s1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inl a)))
    obtain ⟨-, card_le_two_pow_threshold⟩ := field_gen_by_zeta_and_u hl t1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inr a)))
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    exacts [d N _ monomial_map_structure.pos (hx (.inl (.inl i))), box_power k, box_scalar_multiple a, card_le_two_pow_threshold a]
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨(i | i) | (a | a), rfl⟩
    · exact mul_mem (natCast_mem _ N) (G.x T ξ i).2
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨1, rfl⟩)))
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.a T ξ _).2)
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.b T ξ _).2)
  · rintro ((i | i) | (a | a))
    · exact (monomial_map_structure.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
    · exact (z 1).mono (Nat.zero_le _) (one_le_pow₀ one_le_two)
    · exact (p _).mono (by omega) degree_triple
    · exact (p' _).mono (by omega) degree_triple

end matrix_quadratic_form_bounds.number_theoretic_transfer.R
