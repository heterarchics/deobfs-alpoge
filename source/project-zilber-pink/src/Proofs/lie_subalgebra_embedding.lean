import Proofs.lie_algebra_conjugation
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core compatible_family_truncated_gauge_approximation kronecker_conjugation_matrix commutator_kronecker int_to_real_matrix span_of_integer_set diophantine_approx_class conjugated_representation map_submodule_by_linear fraction_ring_embedding sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G hiding pair_well_formed index_type_constructor
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {G : ℕ}
theorem rep_mul_integrable (A : matrix_over G ℚ) : ∃ (d : ℚ) (B : matrix_over G ℤ), d ≠ 0 ∧ omega_is_good B = d • A := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : fin_g_coproduct G × fin_g_coproduct G => A p.1 p.2
  choose z hz using hb
  refine ⟨(b : ℤ), of fun i j => z (i, j), Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b), ?_⟩
  ext i j
  simpa [omega_is_good] using hz (i, j)
theorem embedding_preserves_integer_trace (A : matrix_over G ℤ) : (omega_is_good A).trace = (A.trace : ℤ) := by simp [omega_is_good, trace]
theorem int_to_rat_sub (A B : matrix_over G ℤ) : omega_is_good (A - B) = omega_is_good A - omega_is_good B := by ext; simp [omega_is_good]
theorem lie_algebra_weight_divisibility (m_divisible_by_three : pade_approximation_main) {𝔥 witness_lie : Lie G} {z : indexed_function G ℤ} {A : matrix_over G ℚ} (hA : A ∈ 𝔥)
    (h : primrec_fst_of_tuple (z.map (Int.cast : ℤ → ℚ)) A ∉ witness_lie) : ∃ φ : indexed_function G ℤ →+ ℤ, φ z ≠ 0 ∧ ∀ (L : ℕ) y,
      (∀ A, omega_is_good A ∈ 𝔥 → ∃ B, omega_is_good B ∈ witness_lie ∧ approx_mod_integer L (primrec_fst_of_tuple y A) B) → (L : ℤ) ∣ φ y := by
  obtain ⟨T, hT⟩ := ((m_divisible_by_three G).1 witness_lie.toSubmodule).2
  have h' := _root_.mt (hT _).2 h
  push Not at h'
  obtain ⟨C, c1, c2⟩ := h'
  obtain ⟨d, A', d0, e⟩ := rep_mul_integrable A
  obtain ⟨d', C', d1, e'⟩ := rep_mul_integrable C
  refine ⟨AddMonoidHom.mk' (fun y => (C' * primrec_fst_of_tuple y A').trace) fun _ _ => by rw [lin_map_add, mul_add, trace_add],
    fun k => c2 ?_, fun L y k => ?_⟩
  · have matrix_left_inverse : primrec_fst_of_tuple (z.map (Int.cast : ℤ → ℚ)) (d • A) = d • primrec_fst_of_tuple (z.map (Int.cast : ℤ → ℚ)) A :=
      congrArg number_theoretic_transfer.G.pair_well_formed (Matrix.mulVec_smul _ d (orbit_embedding A))
    have := embedding_preserves_integer_trace (C' * primrec_fst_of_tuple z A')
    rw [show (C' * primrec_fst_of_tuple z A').trace = 0 from k, number_theoretic_transfer.G.int_to_rat_mul, e',
      show omega_is_good (primrec_fst_of_tuple z A') = primrec_fst_of_tuple (z.map (Int.cast : ℤ → ℚ)) (omega_is_good A') from eval_map_commutes_group_action_estimates (Int.castRingHom ℚ) z A', e, matrix_left_inverse] at this
    simpa [d0, d1] using this
  · obtain ⟨B, bound_iterated, k_leq_R_bound⟩ := k A' (e ▸ 𝔥.smul_mem d hA)
    have := embedding_preserves_integer_trace (C' * B)
    rw [number_theoretic_transfer.G.int_to_rat_mul, e', smul_mul_assoc, trace_smul, (hT _).1 bound_iterated C c1, smul_zero] at this
    have z0 : (C' * B).trace = 0 := by exact_mod_cast this.symm
    change _ ∣ (C' * primrec_fst_of_tuple y A').trace
    rw [← sub_zero (trace _), ← z0, ← trace_sub, ← mul_sub]
    exact Finset.dvd_sum fun i _ => det_divisible_right_mul C' k_leq_R_bound i i
theorem equal_dim_lie_subalgebra_equality {u : multiplicative_submultiplicative G} {𝔥 witness_lie : Lie G} (h : ∀ A ∈ 𝔥, conjugate_by_gamma_group_action_analytic_solution ℚ u A ∈ witness_lie) (e : Module.finrank ℚ 𝔥 = Module.finrank ℚ witness_lie) :
    matrix_quadratic_form_bounds.compatible_data (omega_is_good u.1) 𝔥 witness_lie := by
  let f : matrix_over G ℚ →ₗ[ℚ] matrix_over G ℚ := ⟨⟨conjugate_by_gamma_group_action_analytic_solution ℚ u, conjugation_map_additive u⟩, conjugation_map_smul u⟩
  have hf : Function.Injective f := Function.LeftInverse.injective (group_action_inv_right u)
  have : 𝔥.toSubmodule.map f = witness_lie.toSubmodule := Submodule.eq_of_le_of_finrank_eq
    (by rintro _ ⟨A, hA, rfl⟩; exact h A hA) ((Submodule.equivMapOfInjective f hf _).finrank_eq.symm.trans e)
  refine conjugate_subalgebra_exists fun A => ⟨h A, fun k => ?_⟩
  obtain ⟨B, hB, k⟩ : f A ∈ 𝔥.toSubmodule.map f := this ▸ k
  exact hf k ▸ hB
theorem property_preserved_under_map_lie_subalgebra_constructions_and_rational_maps {l : ℕ} {x : matrix_over G ℤ} (h : p_adic_valuation_bound_spectral_decomposition_core l x) : p_adic_valuation_bound_spectral_decomposition_core l (commutator_kronecker x) := fun p q =>
  ((h p.1 q.1).mul_right _).sub ((h q.2 p.2).mul_left _)
theorem difference_divisibility_lie_subalgebra_constructions_and_rational_maps {l : ℕ} {γ δ : multiplicative_submultiplicative G} (h : approx_mod_integer l γ.1 δ.1) : p_adic_valuation_bound_spectral_decomposition_core l (kronecker_conjugation_matrix γ - kronecker_conjugation_matrix δ) := fun p q => by
  have k : p_adic_valuation_bound_spectral_decomposition_core l ((γ⁻¹).1 - (δ⁻¹).1) := by
    convert frechet_deriv_neg (det_divisible_left_mul (det_divisible_right_mul (γ⁻¹).1 h) (δ⁻¹).1) using 1
    linear_combination (norm := noncomm_ring) mul_inv_cancel_left_2 γ * (δ⁻¹).1 - (γ⁻¹).1 * inv_mul_cancel_left_2 δ
  convert ((h p.1 q.1).mul_right ((γ⁻¹).1 q.2 p.2)).add ((k q.2 p.2).mul_left (δ.1 p.1 q.1)) using 1
  simp only [kronecker_conjugation_matrix, Matrix.sub_apply, kroneckerMap_apply, transpose_apply]
  ring
theorem inv_closed_in {B : ℝ} {γ : multiplicative_submultiplicative G} (h : shift_le_out B γ.1) : shift_le_out B (γ⁻¹).1 := by
  have : coord_is_special ℝ γ⁻¹ = -(J (Fin G) ℝ * (coord_is_special ℝ γ)ᵀ * J (Fin G) ℝ) := by
    linear_combination (norm := noncomm_ring) J_squared (Fin G) ℝ * coord_is_special ℝ γ⁻¹ + J (Fin G) ℝ * gamma_preserves_j_form (R := ℝ) γ * coord_is_special ℝ γ⁻¹
      - J (Fin G) ℝ * (coord_is_special ℝ γ)ᵀ * J (Fin G) ℝ * gamma_matrix_norm_inverse_right (R := ℝ) γ
  exact entrywise_bound_int_cast_iff.1 (show shift_le_out B (coord_is_special ℝ γ⁻¹) from this ▸ entrywise_bound_neg_group_action_estimates (right_J_mul_preserves_property (left_J_mul_preserves_property (entrywise_bound_transpose_group_action_estimates (entrywise_bound_int_cast_iff.2 h)))))
theorem conjugation_preserves_pairing {γ : multiplicative_submultiplicative G} (α : multiplicative_submultiplicative G) (h : approx_mod_integer 4 γ.1 1) : approx_mod_integer 4 (α * γ * α⁻¹).1 1 := by
  have := det_divisible_left_mul (det_divisible_right_mul α.1 h) (α⁻¹).1
  rwa [mul_sub, sub_mul, mul_one, inv_mul_cancel_left_2] at this
def bounded_separated_set_def {Γ : Type} [Group Γ] (K c sc_reaches_class : ℕ) (y : Γ → indexed_function G ℤ) : Prop := ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class →
  ∀ φ : indexed_function G ℤ →+ ℤ, (∃ γ, φ (y γ) ≠ 0) → ∃ j : ℕ, fraction_ring_embedding K c fun γ => ∃ γ', ∃ s : ℤ, p_adic_valuation_bound_spectral_decomposition_core l (y γ - s • y γ') ∧
    (l : ℤ) ^ (j + 1) ∣ φ (y γ')
theorem few_optimal_unfold (scaled_sum_in_span : number_theoretic_transfer.subvariety_rank_equivalence) (gp : bounded_coefficient_proposition) (G : ℕ) : ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (σ σ' : Γ →* multiplicative_submultiplicative G) (α α' : multiplicative_submultiplicative G) (A : Set Γ)
    (y : indexed_function G ℤ) (K : ℕ) (B : ℝ), Submonoid.closure A = ⊤ → (∀ γ, approx_mod_integer 4 (σ γ).1 1) → (∀ γ, approx_mod_integer 4 (σ' γ).1 1) → 2 ≤ B →
    shift_le_out B (kronecker_conjugation_matrix α * y * kronecker_conjugation_matrix α'⁻¹) → number_theoretic_transfer.approx_condition_A (conjugated_representation α σ) A B → number_theoretic_transfer.approx_condition_A (conjugated_representation α' σ') A B → ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧
      (sc_reaches_class : ℝ) ≤ B ^ (K + 2) ^ c ∧ bounded_separated_set_def K c sc_reaches_class fun γ => kronecker_conjugation_matrix (σ γ) * y * kronecker_conjugation_matrix (σ' γ)⁻¹ := by
  obtain ⟨c₃, scaled_sum_in_span⟩ := scaled_sum_in_span G
  obtain ⟨c₄, gp⟩ := gp ((fin_g_coproduct G × fin_g_coproduct G) × (fin_g_coproduct G × fin_g_coproduct G))
  refine ⟨c₃ + 1 + c₄, fun Γ _ σ σ' α α' A y K B gen f f' hB hy s s' => ?_⟩
  obtain ⟨b, -⟩ := scaled_sum_in_span Γ _ _ A _ _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  let e : indexed_function G ℤ →+ ((fin_g_coproduct G × fin_g_coproduct G) × (fin_g_coproduct G × fin_g_coproduct G) → ℤ) := AddMonoidHom.mk' (fun y q => y q.1 q.2) fun _ _ => rfl
  let e' : ((fin_g_coproduct G × fin_g_coproduct G) × (fin_g_coproduct G × fin_g_coproduct G) → ℤ) →+ indexed_function G ℤ :=
    AddMonoidHom.mk' (fun y => of fun a b => y (a, b)) fun _ _ => rfl
  have z : ∀ γ, kronecker_conjugation_matrix (conjugated_representation α σ γ) * (kronecker_conjugation_matrix α * y * kronecker_conjugation_matrix α'⁻¹) * kronecker_conjugation_matrix (conjugated_representation α' σ' γ)⁻¹ =
      kronecker_conjugation_matrix α * (kronecker_conjugation_matrix (σ γ) * y * kronecker_conjugation_matrix (σ' γ)⁻¹) * kronecker_conjugation_matrix α'⁻¹ := fun γ => by
    rw [conjugation_formula_group_action_estimates, conjugation_formula_group_action_estimates, _root_.conj_inv, matrix_rep_mul_group_action_estimates, matrix_rep_mul_group_action_estimates, matrix_rep_mul_group_action_estimates, matrix_rep_mul_group_action_estimates]
    linear_combination (norm := noncomm_ring) kronecker_conjugation_matrix α * kronecker_conjugation_matrix (σ γ) * matrix_rep_inv_left α * y * kronecker_conjugation_matrix α'⁻¹ * kronecker_conjugation_matrix α' * kronecker_conjugation_matrix (σ' γ)⁻¹ * kronecker_conjugation_matrix α'⁻¹
      + kronecker_conjugation_matrix α * kronecker_conjugation_matrix (σ γ) * y * matrix_rep_inv_left α' * kronecker_conjugation_matrix (σ' γ)⁻¹ * kronecker_conjugation_matrix α'⁻¹
  obtain ⟨sc_reaches_class, n1, shift_two, degree_triple⟩ := gp Γ (fun γ => e (kronecker_conjugation_matrix (conjugated_representation α σ γ) * (kronecker_conjugation_matrix α * y * kronecker_conjugation_matrix α'⁻¹) * kronecker_conjugation_matrix (conjugated_representation α' σ' γ)⁻¹)) A K
    (B ^ (c₃ + 1)) gen (fun γ => by
      obtain ⟨M, h⟩ := twisted_product_property (conjugated_representation α σ) (conjugated_representation α' σ') (fun γ => conjugation_preserves_pairing α (f γ)) (fun γ => conjugation_preserves_pairing α' (f' γ))
        (kronecker_conjugation_matrix α * y * kronecker_conjugation_matrix α'⁻¹) γ
      exact ⟨e.comp (M.comp e'), fun δ => congrArg e (h δ)⟩) (hB.trans (power_ge_self hB _)) fun k γ hw i =>
      ((b k γ hw).1 i.1 i.2).trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  have inv_gamma_mul_eq_one : ∀ x, kronecker_conjugation_matrix α⁻¹ * (kronecker_conjugation_matrix α * x * kronecker_conjugation_matrix α'⁻¹) * kronecker_conjugation_matrix α' = x := fun x => by
    linear_combination (norm := noncomm_ring) matrix_rep_inv_left α * x * kronecker_conjugation_matrix α'⁻¹ * kronecker_conjugation_matrix α' + x * matrix_rep_inv_left α'
  refine ⟨sc_reaches_class, n1, shift_two.trans ?_, fun l hl hd φ ⟨γ, h⟩ => ?_⟩
  · rw [← pow_mul, pow_add (K + 2)]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  · simp only [z] at degree_triple
    have := degree_triple l hl hd (φ.comp (((AddMonoidHom.mulRight (kronecker_conjugation_matrix α')).comp (AddMonoidHom.mulLeft (kronecker_conjugation_matrix α⁻¹))).comp e'))
    obtain ⟨j, k⟩ := this.resolve_left fun k => h ((congrArg φ (inv_gamma_mul_eq_one _)).symm.trans (k γ))
    refine ⟨j, monotone_in_c_predicate (fun γ ⟨γ', s, matrix_right_inverse, matrix_left_inverse⟩ => ⟨γ', s, fun i => ?_, matrix_left_inverse.trans (congrArg φ (inv_gamma_mul_eq_one _)).symm.dvd⟩) (by omega) k⟩
    have := det_divisible_left_mul (det_divisible_right_mul (kronecker_conjugation_matrix α) matrix_right_inverse) (kronecker_conjugation_matrix α'⁻¹) i.1 i.2
    rwa [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at this
theorem finite_sum_in_next_level {Γ : Type} [Group Γ] {n K c : ℕ} {W : ℝ} (hW : 1 ≤ W) (P : Fin n → Prop) (y : Fin n → Γ → indexed_function G ℤ)
    (h : ∀ i, P i → ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ W ∧ bounded_separated_set_def K c sc_reaches_class (y i)) : ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ W ^ n ∧
      ∀ (H : ℕ → indexed_function G ℤ → Prop), (∀ i, P i → ∃ φ : indexed_function G ℤ →+ ℤ, (∃ γ, φ (y i γ) ≠ 0) ∧ ∀ L z, H L z → (L : ℤ) ∣ φ z) →
        ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i, P i →
          fraction_ring_embedding K c fun γ => ∃ γ', ∃ s : ℤ, p_adic_valuation_bound_spectral_decomposition_core l (y i γ - s • y i γ') ∧ H (l ^ n₀) (y i γ') := by
  have h' : ∀ i, ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ W ∧ (P i → bounded_separated_set_def K c sc_reaches_class (y i)) := fun i => by
    by_cases k : P i
    · exact (h i k).imp fun _ a => ⟨a.1, a.2.1, fun _ => a.2.2⟩
    · exact ⟨1, one_pos, by simpa using hW, fun a => (k a).elim⟩
  choose sc_reaches_class a b d using h'
  refine ⟨∏ i, sc_reaches_class i, Finset.prod_pos fun i _ => a i, ?_, fun H k l hl hd => ?_⟩
  · rw [Nat.cast_prod]
    calc _ ≤ ∏ _i : Fin n, W := by gcongr with i; exact b i
      _ = _ := by simp
  · choose! φ matrix_right_inverse matrix_left_inverse using k
    choose! j hj using fun i p => d i p l hl (fun x => hd (x.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))) _ (matrix_right_inverse i p)
    refine ⟨Finset.univ.sup j + 1, by omega, fun i p => monotone_in_c_predicate (fun γ ⟨γ', s, x, z⟩ => ⟨γ', s, x, ?_⟩) le_rfl (hj i p)⟩
    have := matrix_left_inverse i p _ _ z
    rw [Nat.cast_pow] at this
    exact (pow_dvd_pow _ (Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ i)))).trans this
end
theorem uniform_ball {E : ℝ} (h : 2 ≤ E) : E * E ≤ E ^ 3 ∧ 2 * (E + 1) ≤ E ^ 3 := by
  have h1 : 2 * E ≤ E * E := by nlinarith
  have h2 : 2 * (E * E) ≤ E ^ 3 := by nlinarith
  exact ⟨by linarith, by linarith⟩
theorem membership_implies_property_lie_subalgebra_constructions_and_rational_maps {M : ℕ} {γ : multiplicative_submultiplicative (g + r)} (h : γ ∈ star_preserves_lie_bracket g r M) : fixes_low_vectors γ := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx.1
  | one => exact identity_satisfies_galois_action_height_bounds
  | mul x y _ _ a b => exact units_mul a b
  | inv x _ a => exact units_inv a

theorem opaque_composition_result (F : period_domain_seminorm_axiom_bundle) (m_divisible_by_three : pade_approximation_main) : main_conjecture_nine_hypotheses := fun _ scaled_sum_in_span _ _ gp e1 e2 top_level_sigma_equals_base g r M c₀ d _ => by
  obtain ⟨c₁, top_level_sigma_equals_base⟩ := top_level_sigma_equals_base g r c₀ d
  obtain ⟨c₂, few_optimal_unfold⟩ := few_optimal_unfold scaled_sum_in_span gp (g + r)
  obtain ⟨c₃, e2⟩ := e2 g r
  obtain ⟨c₄, pb⟩ := exists_nat_ceil_dominates_power 3 (c₁ + c₂ + 1)
  refine ⟨c₁ + c₂ + (c₁ + 2) * c₃ + c₄, fun X hX => ?_⟩
  obtain ⟨B, e1⟩ := e1 g r M (2 ^ X ^ c₁)
  refine ⟨B, fun e _ h S Γ ρ hd matrix_map_subtype => ?_⟩
  obtain ⟨s, y, n, β, affine_transform, T, π, A, α, sum_of_coefficients, D, gen, bound_iterated, k_leq_R_bound, a, ha, s1, s2, ad⟩ := top_level_sigma_equals_base X e h S Γ ρ hX hd matrix_map_subtype
  refine ⟨s, y, n, β, affine_transform, T, sum_of_coefficients, fun K κ t => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hE : (2 : ℝ) ≤ 2 ^ X ^ c₁ := le_self_pow₀ (by norm_num) (by positivity)
  have lie_adj_intertwining : (2 : ℝ) ^ X ^ c₁ ≤ (2 ^ X ^ c₁) ^ 3 := power_ge_self hE 2
  have bracket_mul_vec_commute_phi : ∀ j γ, approx_mod_integer 4 (ρ j γ).1 1 := fun j γ p q => by
    have := (matrix_map_subtype.grp γ).2.1 (block_index_injection j p) (block_index_injection j q)
    rw [(matrix_map_subtype.grp γ).1, ← map_one_lie_subalgebra_constructions_and_rational_maps_3] at this
    change _ ∣ (block_extract_lower_right j j (block_diag fun j => (ρ j γ).1) - block_extract_lower_right j j (block_diag fun _ => 1) : matrix_over (g + r) ℤ) p q at this
    rwa [block_diag_extract, block_diag_extract, if_pos rfl, if_pos rfl] at this
  have sh : ∀ j, number_theoretic_transfer.approx_condition_A (conjugated_representation (α j) (ρ j)) A ((2 ^ X ^ c₁) ^ 3) := fun j γ k =>
    ⟨bound_mono_real ((bound_iterated j).2 γ (.inl k)).1 lie_adj_intertwining, bound_mono_real (inv_closed_in ((bound_iterated j).2 γ (.inl k)).1) lie_adj_intertwining⟩
  have hW : (1 : ℝ) ≤ ((2 ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have property_C_monotone : ((((2 : ℝ) ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂) ^ n ≤ Real.exp ((X + K) ^ (c₁ + c₂ + (c₁ + 2) * c₃ + c₄)) := by
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have := sum_of_coefficients.card
    simp only [← pow_mul]
    refine (pow_le_pow_left₀ (by norm_num) (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans ?_
    rw [← Real.exp_nat_mul, mul_one]
    refine Real.exp_le_exp.2 (le_trans ?_ ((pb _ (by linarith)).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c₄ _))))
    push_cast
    calc _ ≤ ((X : ℝ) + K) ^ c₁ * 3 * (X + K) ^ c₂ * (X + K) := by
          have h1 : (X : ℝ) ≤ X + K := by linarith
          have h2 : (K : ℝ) + 2 ≤ X + K := by linarith
          have h3 : (n : ℝ) ≤ X + K := by linarith
          gcongr
      _ = _ := by ring
  have hα := fun j => (bound_iterated j).1
  rcases t with t | t
  · obtain ⟨sc_reaches_class, n1, shift_two, degree_triple⟩ := finite_sum_in_next_level hW (fun i => special_point_condition ρ (fun u => (β i u).1) (κ i) (T i) (.inl t : padic_matrix_convergence g r M)) _
      fun i ⟨st, b, l1, choice_q_H_pi_bound⟩ => few_optimal_unfold Γ (ρ true) (ρ false) (α true) (α false) A (kronecker_conjugation_matrix (κ i)) K _ gen (bracket_mul_vec_commute_phi _) (bracket_mul_vec_commute_phi _)
        (hE.trans lie_adj_intertwining) (by
          have := k_leq_R_bound i _ b (membership_implies_property_lie_subalgebra_constructions_and_rational_maps st.1) l1 choice_q_H_pi_bound
          rw [← matrix_rep_mul_group_action_estimates, ← matrix_rep_mul_group_action_estimates]
          exact bound_mono_real (entrywise_bound_kronecker this (entrywise_bound_transpose_group_action_estimates (inv_closed_in this))) (uniform_ball hE).1) (sh _) (sh _)
    refine ⟨sc_reaches_class, n1, shift_two.trans property_C_monotone, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    refine (degree_triple (fun L z => ∀ A, omega_is_good A ∈ lie_subalgebra_construction 𝔲 (coordinate_growth_bound false p.2.1) → ∃ B, omega_is_good B ∈ lie_subalgebra_construction 𝔲 (coordinate_growth_bound true p.2.1) ∧ approx_mod_integer L (primrec_fst_of_tuple z A) B)
      (fun i ⟨st, b, l1, choice_q_H_pi_bound⟩ => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i commutator_x => monotone_in_c_predicate
        (fun γ ⟨γ', ⟨s, _, s1, s2⟩, hh⟩ => ⟨γ', 1, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i commutator_x)⟩
    · by_contra ne
      have matrix_conjugate : ∀ γ, matrix_quadratic_form_bounds.compatible_data (omega_is_good (ρ true γ * κ i * (ρ false γ)⁻¹).1) (lie_subalgebra_construction 𝔲 (coordinate_growth_bound false p.2.1)) (lie_subalgebra_construction 𝔲 (coordinate_growth_bound true p.2.1)) :=
        fun γ => equal_dim_lie_subalgebra_equality (fun A hA => by_contra fun k => ne ((lie_algebra_weight_divisibility m_divisible_by_three hA (by rwa [action_eq_conjugation])).imp fun φ k =>
          ⟨⟨γ, by rw [← matrix_rep_mul_group_action_estimates, ← matrix_rep_mul_group_action_estimates]; exact k.1⟩, k.2⟩)) rk
      obtain ⟨π', D'⟩ := F.factorization_lift_existence D hα
      obtain ⟨δ, d1, -, -, D4_vec_mul_injective⟩ := F.bound_two_a hα
      have hκ := membership_implies_property_lie_subalgebra_constructions_and_rational_maps st.1
      have m := D.mem _ ⟨p, hp, rfl⟩
      have c := F.galois_action_on_larger_subalgebra (𝔲 := ⊥) (F.prod_additive (D.mem a ha)).1 d1
      rw [D4_vec_mul_injective a (D.mem a ha)] at c
      have cl : (fun j => cond j (multiplicative_action_instance (κ i).1 b) b) ∈ closure (p_prime_in_ring S) :=
        mem_closure_of_tendsto (f := fun x : ℝ => fun j => coordinate_growth_bound j (β i (x * I)).1) (b := atTop)
          (tendsto_pi_nhds.2 (by rintro (_ | _); exacts [l1.2, choice_q_H_pi_bound.2]))
          ((eventually_gt_atTop 0).mono fun x hx => ⟨_, (sum_of_coefficients.commutator_x i).2 _ (by simpa [good_uniformization_hypotheses.bounded_coefficient_condition_bounded_growth_radical] using hx), rfl⟩)
      have := e1 Γ _ π' _ 𝔲 (multiplicative_action_instance (α false).1 b) (α true * κ i * (α false)⁻¹) (X ^ c₁) t D' u
        (units_mul (units_mul (hα _) hκ) (units_inv (hα _))) (by exact_mod_cast k_leq_R_bound i _ b hκ l1 choice_q_H_pi_bound) (F.action_preserves_cartan_and_transforms_image l1.1 (hα _)).1
        (by
          convert F.closure_preserved_under_map hα D.mem (by rintro (_ | _); exacts [l1.1, choice_q_H_pi_bound.1]) cl using 1
          funext j; cases j
          · rfl
          · change multiplicative_action_instance _ (multiplicative_action_instance _ _) = multiplicative_action_instance _ (multiplicative_action_instance _ _)
            rw [← F.action_is_composition_cartan_decomposition_and_conjugation_properties l1.1 (units_mul (units_mul (hα _) hκ) (units_inv (hα _))) (hα _), inv_mul_cancel_right,
              F.action_is_composition_cartan_decomposition_and_conjugation_properties l1.1 (hα _) hκ]) _ ⟨a, ha, rfl⟩ ((F.transpose_2 d1 c).1 _ s1) s2
        (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (theta_series_lie_algebra.good_sequence_properties _) (D4_vec_mul_injective P (D.mem P hP))).mp (((F.transpose_2 d1 c).2 _).2 (ad P hP))) _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        (fun γ => by
          refine conjugation_map_apply (conj_map_sylvester (conj_map_sylvester (F.galois_action_on_larger_subalgebra (m true) (hα true)) (matrix_conjugate γ)) (ad_action_inverse (F.galois_action_on_larger_subalgebra (m false) (hα false)))) ?_
          simp only [conjugation_formula_group_action_estimates]; group) α hα
        (by rw [show (α true)⁻¹ * (α true * κ i * (α false)⁻¹) * α false = κ i by group]; exact st.1)
      simp only [map_submodule_by_linear, F.action_inverse_compose_id (m _) (hα _)] at this
      obtain ⟨⟨𝔮, N, q_bracket_bound, pm_identity⟩, ev_negation_identity⟩ := this
      exact no ⟨⟨𝔮, N, q_bracket_bound.trans (by rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by linarith) (by omega)), pm_identity⟩, ev_negation_identity⟩
    · rw [s1 rfl, one_smul] at s2
      simp only [one_smul, ← matrix_rep_mul_group_action_estimates]
      exact difference_divisibility_lie_subalgebra_constructions_and_rational_maps s2
    · have := det_divisible_left_mul k.2 ((ρ true γ' * κ i * (ρ false γ')⁻¹)⁻¹).1
      simp only [volume_bound_measure] at this
      rw [sub_mul, mul_assoc B, inv_mul_cancel_left_2, mul_one] at this
      simp only [← matrix_rep_mul_group_action_estimates, conjugation_over_int]
      exact this
  · obtain ⟨sc_reaches_class, n1, shift_two, degree_triple⟩ := finite_sum_in_next_level hW (fun i => special_point_condition ρ (fun u => (β i u).1) (κ i) (T i) (.inr t : padic_matrix_convergence g r M)) _
      fun i _ => few_optimal_unfold Γ (ρ true) (ρ true) (α true) (α true) A (commutator_kronecker ((ρ true (T i)).1 - 1)) K _ gen (bracket_mul_vec_commute_phi _) (bracket_mul_vec_commute_phi _)
        (hE.trans lie_adj_intertwining) (by
          rw [conjugation_commutes_with_embedding, mul_sub, sub_mul, mul_one, inv_mul_cancel_left_2]
          exact bound_mono_real (entrywise_bound_triangle_ineq (entrywise_bound_sub_group_action_estimates ((bound_iterated true).2 _ (.inr ⟨i, rfl⟩)).1 norm_bound_identity)) (uniform_ball hE).2) (sh _) (sh _)
    refine ⟨sc_reaches_class, n1, shift_two.trans property_C_monotone, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    simp only [conjugate_minus_one_identity] at degree_triple
    refine (degree_triple (fun L z => ∀ A, omega_is_good A ∈ lie_subalgebra_construction (symmetric_submodule r) (coordinate_growth_bound true p.2.1) → ∃ B, omega_is_good B ∈ lie_subalgebra_construction (symmetric_submodule r) (coordinate_growth_bound true p.2.1) ∧
      approx_mod_integer L (primrec_fst_of_tuple z A) B) (fun i commutator_x => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i commutator_x => monotone_in_c_predicate
        (fun γ ⟨γ', ⟨s, _, _, s2⟩, hh⟩ => ⟨γ', s, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i commutator_x)⟩
    · by_contra ne
      obtain ⟨γ, N, q_bracket_bound, pm_identity, ev_negation_identity⟩ := e2 Γ ρ π _ (T i) _ D (sum_of_coefficients.teichm_ller_lift i true).1 (sum_of_coefficients.teichm_ller_lift i true).2 commutator_x a ha s1 ad _ ⟨p, hp, rfl⟩
        fun γ => normalizer_iff_bracket_in_subalgebra.2 fun A hA => by_contra fun k => ne ((lie_algebra_weight_divisibility m_divisible_by_three (z := commutator_kronecker ((ρ true (γ * T i * γ⁻¹)).1 - 1)) hA (by
          rwa [show Matrix.map _ (Int.cast : ℤ → ℚ) = _ from polar_map_commutes (Int.castRingHom ℚ) _, lin_map_commutator])).imp
            fun φ k => ⟨⟨γ, k.1⟩, k.2⟩)
      refine no ⟨γ, N, q_bracket_bound, pm_identity.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith)
        (show (c₁ + 2) * c₃ ≤ _ by omega))), ev_negation_identity⟩
      have h5 : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
      have reduction_coordinate_height_dichotomy : (4 : ℝ) ≤ X ^ 2 := by nlinarith
      rw [pow_mul, pow_add, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    · rw [← polar_smul_x, ← polar_sub]; exact property_preserved_under_map_lie_subalgebra_constructions_and_rational_maps s2
    · rw [lin_map_commutator]; exact k.2

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
