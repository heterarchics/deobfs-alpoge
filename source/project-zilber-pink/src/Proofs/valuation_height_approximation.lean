import Proofs.gaussian_sum_frame_bounds
import Proofs.polynomial_growth_bounds
import Proofs.symplectic_intertwining_eta
import Proofs.rational_matrix_clearable
import Proofs.lie_algebra_inclusion_map

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans reindexed_product_function unit_factor_of_two complex_exponential_at_rational covering_set_property)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (smul_linear_map trace_JAJA rule_entry)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (rho_structure)
variable {g r M : ℕ}

theorem ext_implies_measure_approximation_valuation_height_approximation : derivation_eval_structure.ext_implies_measure_approximation_structure_compatibility_and_submodule_decomposition := by
  rintro ⟨-, -, -, -, -, ⟨-, -, -, good, graded_alg_hom_iterated, gc⟩, -, eta2_over_eta3_cubed, -⟩ g
  obtain ⟨M₀, p, h⟩ := good g
  refine ⟨M₀, p, fun M hM matrix_fderiv r T k σ ⟨hT, _, hz, hk⟩ hσ => ?_⟩
  obtain ⟨c, 𝒯, G⟩ := h M hM matrix_fderiv
  have B := graded_alg_hom_iterated g r M c 𝒯 G
  obtain ⟨T₁, u, m, -, -, s, s0, hs⟩ := gc g r M hM G.p_adic_main_theorem σ (by
    rw [matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.epsilon_M_exp_identity, map_pow]; exact congrArg (· ^ 4) (hσ _ hz)) T hT
  obtain ⟨c₀, n0⟩ := (B.off T hT).2 none
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, e⟩ := B.sep T₁ m.tgt T hT ⟨_, div_ne_zero n0 (mul_ne_zero s0 n1), funext fun c => by
    have := hσ _ (hk c (none, c₀))
    rw [map_div₀, div_eq_div_iff n1 n0] at this
    rw [hs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : multiplicative_submultiplicative (g + r), fixes_low_vectors ε ∧ approx_mod_integer (2 * M) (submatrix_top_left_sum_type ε.1) 1 ∧ multiplicative_action_instance γ.1 T₁ = multiplicative_action_instance ε.1 T₁ := by
    obtain a | ⟨rfl, a⟩ := (B.gamma_component_divisibility γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, compatible_complex_real_algebra_structure.neg_congruence_flip a, (compatible_complex_real_algebra_structure.action_neg_invariant _ _).symm⟩
  have double_poly_map : compatible_isomorphism_structure σ T (multiplicative_action_instance ε.1 T₁) fun N => ε.1 * u N := ((eta2_over_eta3_cubed g r).1 _ _ _ _ m).2.1 _ _ _
    ((eta2_over_eta3_cubed g r).2 ε e0 (poly_q.rel_dvd_of_dvd (G.compatible_structure_canonical_family.2.1.mul_left 2) e1) T₁ m.tgt)
  exact ⟨_, (e.trans e2).symm ▸ double_poly_map⟩

theorem evaluation_scaling_identity (bound_iterated : germ_valuation_axioms) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) {N : ℕ} (hN : 0 < N) (x : fin_g_coproduct g → ℤ) (m : Fin r → ℤ) :
    smul_linear_map T (bilinear_form_shift_operator.apply_group_element_at_index N x) m = filtration_matroid T fun i => ((p_is_unit x + up (-(N : ℤ) • m) : lie_algebra_basis_structure (g + r)) i : ℚ) / N := by
  have triangular_action_conditions : (N : ℚ) ≠ 0 := by positivity
  have := ((bound_iterated g r).1 T hT).1 (fun i => x i / N) 0 fun l => m l
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Pi.zero_apply, Rat.cast_zero] at this
  rw [show (fun _ : Fin r => (0 : ℂ)) = 0 from rfl, add_zero] at this
  refine this.symm.trans (congrArg (filtration_matroid T) (funext_sum_elim (fun i => by simp [g_inverse_lipschitz, up]) (fun i => by simp [g_inverse_lipschitz, up])
    (fun i => by simp [g_inverse_lipschitz, up]) fun i => ?_))
  simp [g_inverse_lipschitz, up]; field_simp

theorem evaluation_scalar_multiple_invariance {q : ℕ} (hq : 0 < q) (N : ℕ) (T : triplet_structure (g + r)) (a : lie_algebra_basis_structure (g + r)) :
    (filtration_matroid T fun i => (a i : ℚ) / N) = filtration_matroid T fun i => (((q : ℤ) • a : lie_algebra_basis_structure (g + r)) i : ℚ) / (q * N : ℕ) := by
  have : (q : ℚ) ≠ 0 := by positivity
  congr 1; funext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_div_mul_left _ _ this]

theorem existence_nonvanishing_coefficient (h4 : 4 ∣ M) (hM : 0 < M) (c₀ : separating_model_data g M) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r)
    (n0 : theta_series_lie_algebra.co M T (none, c₀) ≠ 0) (o : optional_ordered_pair r) (m : lie_algebra_basis_structure g) : ∃ c : separating_model_data g M, matrix_quadratic_form_bounds.number_theoretic_transfer.local_data_structure_local_embedding_approximation_2 m c ∧ theta_series_lie_algebra.co M T (o, c) ≠ 0 := by
  obtain ⟨q, hq⟩ := h4
  have S := eval_satisfies_valuation_height_approximation compatible_complex_real_algebra_structure.base_instance (Nat.mul_pos hM one_pos) c₀ hT n0
  obtain ⟨e, he⟩ := S.nz ((-(4 * (M * (1 : ℕ))) : ℤ) • up (index_map_apply o) + (M : ℤ) • p_is_unit m)
  have : ∀ i, ∃ (c : Fin 4) (k : ℤ), m i + 2 * e i = (c : ℕ) + 4 * k := fun i =>
    ⟨⟨((m i + 2 * e i) % 4).toNat, by omega⟩, (m i + 2 * e i) / 4, by simp only; omega⟩
  choose c k h using this
  have hq' : (M : ℤ) = 4 * q := by exact_mod_cast hq
  let c' : separating_model_data g M := fun i => ⟨q * c i, (Nat.mul_lt_mul_of_pos_left (Fin.is_lt _) (by omega)).trans_eq (by omega)⟩
  have hc : ∀ i, ((c' i : ℕ) : ℤ) = q * (c i : ℕ) := fun i => Nat.cast_mul _ _
  refine ⟨c', fun i => ⟨e i - 2 * k i, by rw [hc, hq']; linear_combination (-4 * q : ℤ) * h i⟩, fun z => he ?_⟩
  have := S.affine_transform ((-(4 * (M * (1 : ℕ))) : ℤ) • up (index_map_apply o) + (4 * (1 : ℕ) : ℤ) • p_is_unit fun i => ((c' i : ℕ) : ℤ)) k
  rw [co_reduction_formula hM one_pos, F.proportional_entries_from, z, zero_div, mul_zero] at this
  refine Eq.trans (congrArg _ ?_) this
  simp only [add_assoc, ← inclusion_smul, ← inclusion_additive]
  congr 2; funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc]; push_cast
  rw [hq']; linear_combination (4 * q : ℤ) * h i

theorem exists_g_properties (h4 : 4 ∣ M) (hM : 0 < M) (c₀ : separating_model_data g M) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r)
    (n0 : theta_series_lie_algebra.co M T (none, c₀) ≠ 0) : ∃ U, is_valid_cover U ∧ ∀ c ∈ U, theta_series_lie_algebra.co M T c ≠ 0 := by
  classical
  choose f f1 f2 using fun e => existence_nonvanishing_coefficient h4 hM c₀ hT n0 none (unit_factor_of_two e)
  refine ⟨Finset.univ.filter fun c => theta_series_lie_algebra.co M T c ≠ 0, ⟨⟨Finset.univ.image f, ⟨?_, fun a => ?_⟩, fun c hc => ?_⟩,
    fun o => (existence_nonvanishing_coefficient h4 hM c₀ hT n0 o 0).imp fun c h => by simpa using h.2⟩, fun c hc => (Finset.mem_filter.1 hc).2⟩
  · rw [Finset.card_image_of_injective _ fun e e' h => funext fun i => Fin.ext ?_]
    · simp [pow_add, ← mul_pow]
    · obtain ⟨k, hk⟩ := f1 e i
      obtain ⟨k', hk'⟩ := f1 e' i
      rw [h] at hk
      have : unit_factor_of_two e i - unit_factor_of_two e' i = 2 * (k' - k) := mul_left_cancel₀ (Nat.cast_ne_zero.2 hM.ne' : (M : ℤ) ≠ 0)
        (by linear_combination hk' - hk)
      have a := (e i).2
      have b := (e' i).2
      simp only [unit_factor_of_two] at this
      omega
  · refine ⟨_, Finset.mem_image_of_mem f (Finset.mem_univ fun i => ⟨(a i % 2).toNat, by omega⟩), fun i => ?_⟩
    obtain ⟨k, hk⟩ := f1 (fun i => ⟨(a i % 2).toNat, by omega⟩) i
    have : unit_factor_of_two (fun i => (⟨(a i % 2).toNat, by omega⟩ : Fin 2)) i = a i - 2 * (a i / 2) := by simp only [unit_factor_of_two]; omega
    exact ⟨k - a i / 2, by rw [this] at hk; linear_combination hk⟩
  · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hc
    simpa using f2 e

theorem valuation_sum_bound_valuation_height_approximation {Γ ι : Type} [LinearOrderedCommGroupWithZero Γ] {ν : ℂ →*₀ Γ} {t γ : Γ} (h : rule_entry ν t) (s : Finset ι)
    {f : ι → ℂ} (hf : ∀ i, ν (f i) ≤ γ) : ν (∑ i ∈ s, f i) ≤ t ^ s.card * γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact (h.2 _ _).trans (mul_le_mul' le_rfl (max_le ((hf i).trans (le_mul_of_one_le_left' (one_le_pow₀ h.1))) ih))

theorem ext_implies_blowup_chart_existence : lie_algebra_height_and_submodule.hypotheses_implies_blowup_group_action_analytic_solution := by
  rintro ⟨-, -, -, -, -, ⟨-, bound_iterated, -⟩, -⟩ tr - g
  obtain ⟨e, gb⟩ := coeff_lift_derivations_and_valuations compatible_complex_real_algebra_structure.base_instance tr
  refine ⟨(Fintype.card (fin_g_coproduct g → Fin 2) + (g + 1)) * e, fun r M h4 hM T hT c₀ n0 N n x m hN hm Γ _ ν t hp => ?_⟩
  rw [← (((bound_iterated g r).1 T hT).2.2.2 M (none, c₀)).2] at n0 ⊢
  obtain ⟨p, hR⟩ := @Finite.exists_max _ _ _ ⟨(0, (none, c₀), (none, c₀))⟩ _
    fun p : Fin 2 × coefficient_sum_type g r M × coefficient_sum_type g r M => ν (![1, 1 / 2] p.1 * scaling_factor_existence (theta_series_lie_algebra.co M T) p.2)
  obtain ⟨R, modular_e6⟩ : ∃ R, R = ν (![1, 1 / 2] p.1 * scaling_factor_existence (theta_series_lie_algebra.co M T) p.2) := ⟨_, rfl⟩
  rw [← modular_e6] at hR
  have height_zero_real : ∀ a b, ν (theta_series_lie_algebra.co M T a / theta_series_lie_algebra.co M T b) ≤ R := fun a b => (congrArg ν (one_mul _).symm).trans_le (hR (0, a, b))
  have r1 : 1 ≤ R := by have := height_zero_real (none, c₀) (none, c₀); rwa [div_self n0, map_one] at this
  have r2 : ν (1 / 2) ≤ R := (congrArg ν (by simp [scaling_factor_existence, n0])).trans_le (hR (1, (none, c₀), (none, c₀)))
  have p_adic_prime_nonzero : 0 < M * N := Nat.mul_pos hM hN
  have := (gb g r M c₀ h4 hM T hT n0 N hN Γ ν ⊤ (R ^ g * t ^ Fintype.card (fin_g_coproduct g → Fin 2)) R
    (one_le_mul (one_le_pow₀ r1) (one_le_pow₀ hp.1)) r1 (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * N) ^ 2) (by positivity)).1 (by
      rw [← map_pow, inverse_left_action p_adic_prime_nonzero, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ν (f i)
      refine ⟨i, ?_⟩
      rw [show x = (1 / 2) ^ g * ∑ i, f i by rw [← e, ← mul_assoc, ← mul_pow]; simp, map_mul, map_pow, mul_assoc]
      exact mul_le_mul' (pow_le_pow_left' r2 g) (valuation_sum_bound_valuation_height_approximation hp _ hi)) (fun a => by
      obtain ⟨m, hm⟩ := (eval_satisfies_valuation_height_approximation compatible_complex_real_algebra_structure.base_instance p_adic_prime_nonzero c₀ hT n0).nz a
      exact ⟨(2 : ℤ) • m, (map_ne_zero ν).2 (by rwa [inclusion_smul, ← mul_smul, mul_comm _ (2 : ℤ)])⟩) (fun c => height_zero_real _ _)
    ((exists_g_properties h4 hM c₀ hT n0).imp fun U h => ⟨h.1, fun c hc => le_of_eq_of_le (by
      rw [← map_mul, F.proportional_entries_from, div_mul_div_cancel₀ (h.2 c hc), div_self n0, map_one]) (mul_le_mul' (height_zero_real (none, c₀) c) le_rfl)⟩)
    ((M : ℤ) • ((4 : ℕ) : ℤ) • (p_is_unit x + up (-(N : ℤ) • m))) n (scalar_mul_preserves_l1_bound M (by
      simp only [Pi.smul_apply, Pi.add_apply, inclusion_inr_natAdd_zero, up, Sum.elim_inr, Fin.addCases_right, zero_add, smul_eq_mul, abs_mul,
        abs_neg, Nat.abs_cast, ← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)) (by norm_num)))).1
  rw [eval_scale_invariant hM, compatible_complex_real_algebra_structure.eq_normalized_sum_divided_by_co, ← evaluation_scalar_multiple_invariance four_pos, ← evaluation_scaling_identity bound_iterated hT hN, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul,
    ← pow_mul, mul_comm] at this
  refine Finset.sup_le fun i _ => ?_
  rw [Subsingleton.elim i 0, mul_assoc]
  refine this.trans (mul_le_mul' (pow_le_pow_right₀ hp.1 (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    ((pow_le_pow_right₀ r1 (Nat.mul_le_mul_right _ (Nat.le_add_left _ (Fintype.card (fin_g_coproduct g → Fin 2))))).trans ?_))
  rw [modular_e6, ← map_pow]
  exact Finset.le_sup (f := fun p : Fin 2 × coefficient_sum_type g r M × coefficient_sum_type g r M => ν ((![1, 1 / 2] p.1 * scaling_factor_existence (theta_series_lie_algebra.co M T) p.2) ^ _))
    (Finset.mem_univ p)

open Classical in
def trace_sequence {K : ℕ} (d : fin_g_coproduct (g + r) × fin_g_coproduct (g + r) → Fin K) (a : lie_algebra_basis_structure (g + r)) : lie_algebra_basis_structure (g + r) := fun i =>
  if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d (i, j)).1 : ℤ)) *ᵥ a) i

theorem matrix_mod_K_approximation {K : ℕ} (K0 : 0 < K) {A : matrix_over (g + r) ℤ}
    (row : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) :
    ∃ d : fin_g_coproduct (g + r) × fin_g_coproduct (g + r) → Fin K, ∀ a, (∀ i, (K : ℤ) ∣ (A *ᵥ a) i - trace_sequence d a i) ∧ compatible_complex_real_algebra_structure.filter_mul_step (A *ᵥ a) = compatible_complex_real_algebra_structure.filter_mul_step (trace_sequence d a) := by
  have index_three : ∀ x : ℤ, 0 ≤ x % K := fun x => Int.emod_nonneg _ (by positivity)
  refine ⟨fun p => ⟨(A p.1 p.2 % K).toNat, (Int.toNat_lt (index_three _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩,
    fun a => ⟨fun i => ?_, (compatible_complex_real_algebra_structure.quadratic_form_preserved_by_diagonal_action row a).trans (funext fun j => (if_pos ⟨j, rfl⟩).symm)⟩⟩
  rw [trace_sequence]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    exact ⟨0, by rw [mul_zero, sub_eq_zero]; exact congrFun (compatible_complex_real_algebra_structure.quadratic_form_preserved_by_diagonal_action row a) j⟩
  · refine symplectic_congruence_valuation.matrix_congruence_implies_divisibility (fun i j => ?_) a i
    rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (index_three _)]
    exact Int.dvd_self_sub_emod

theorem ext_hypotheses_imply_theta_rationality_bound : lie_algebra_height_and_submodule.ext_implies_lie_algebra_height_and_submodule_6 := by
  rintro ⟨-, -, -, -, -, ⟨-, bound_iterated, -⟩, -⟩ g r M hM
  classical
  obtain ⟨c, hc⟩ := ((rho_structure.const 2).mul (rho_structure.identity_is_polynomial_growth.pow 2)).mul (((rho_structure.const 2).mul (((rho_structure.const M).mul rho_structure.identity_is_polynomial_growth).pow 2)).pow
    (Fintype.card (fin_g_coproduct (g + r) × fin_g_coproduct (g + r))))
  refine ⟨c, fun T k _ N 𝓜 hN mk => ?_⟩
  have hT := (mk (RingEquiv.refl ℂ) fun _ _ => rfl).choose_spec.src
  have p_adic_prime_nonzero : 0 < M * N := Nat.mul_pos hM hN
  have p2 : 0 < 2 * N ^ 2 := by positivity
  have : NeZero (2 * N ^ 2) := ⟨p2.ne'⟩
  have pr := symplectic_congruence_valuation.primitive_root_exp_one_over_n p2
  let s : lie_algebra_basis_structure (g + r) → ℂ := fun a => filtration_matroid T fun i => (a i : ℚ) / (M * N : ℕ)
  let κ := separating_model_data g M × (fin_g_coproduct g → Fin (2 * N ^ 2)) × 𝓜
  let a₁ : κ → lie_algebra_basis_structure (g + r) := fun p => (M : ℤ) • (p_is_unit (fun i => ((p.2.1 i : ℕ) : ℤ)) + up (-(N : ℤ) • p.2.2.1))
  let a₀ : κ → lie_algebra_basis_structure (g + r) := fun p => (N : ℤ) • compatible_complex_real_algebra_structure.construct_vector_from_key (none, p.1)
  obtain ⟨k', fd, le, rk, mem⟩ := bilinear_form_shift_operator.factorial_le_f bilinear_form_shift_operator.hypothesis_implication_opaque k (Option κ)
    (fun o => o.elim (ex (1 / (2 * N ^ 2 : ℕ))) fun p => s (a₁ p) / s (a₀ p))
    (Finset.univ.image fun (d : Fin (2 * N ^ 2) × (fin_g_coproduct (g + r) × fin_g_coproduct (g + r) → Fin (2 * (M * N) ^ 2))) o =>
      o.elim (ex (1 / (2 * N ^ 2 : ℕ)) ^ d.1.1) fun p => s (trace_sequence d.2 (a₁ p)) / s (trace_sequence d.2 (a₀ p))) fun σ hσ => by
    obtain ⟨u, m⟩ := mk σ hσ
    obtain ⟨z, z0, hz⟩ := m.val
    obtain ⟨d, hd⟩ := matrix_mod_K_approximation (K := 2 * (M * N) ^ 2) (by positivity) (m.row (2 * (M * N) ^ 2))
    have e : ∀ a, σ (s a) = z * s (trace_sequence d a) := fun a =>
      (hz _ _ (by positivity) dvd_rfl a).trans (congrArg _ (compatible_complex_real_algebra_structure.joint_condition_transfer hT.1 p_adic_prime_nonzero (hd a).1 (hd a).2))
    obtain ⟨i, hi, block_index_injection⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / (2 * N ^ 2 : ℕ)))) (by
      rw [← map_pow, pr.pow_eq_one, map_one])
    refine Finset.mem_image.2 ⟨(⟨i, hi⟩, d), Finset.mem_univ _, funext fun o => ?_⟩
    cases o with
    | none => exact block_index_injection
    | some p => simp only [Option.elim_some]; rw [map_div₀, e, e, mul_div_mul_left _ _ z0]
  refine ⟨k', fd, le, rk.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans (le_trans ?_ (hc (N + 2) (by omega))))),
    mem none, fun c₀ x m hm => ?_⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    beta_reduce
    gcongr <;> omega
  · have index_three : ∀ x : ℤ, 0 ≤ x % (2 * N ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
    let x' : fin_g_coproduct g → Fin (2 * N ^ 2) := fun i => ⟨(x i % (2 * N ^ 2 : ℕ)).toNat,
      (Int.toNat_lt (index_three _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
    have d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ x i - (x' i : ℕ) := fun i => by
      rw [Int.toNat_of_nonneg (index_three _)]; exact Int.dvd_self_sub_emod
    clear_value x'
    choose y hy using d
    rw [← (((bound_iterated g r).1 T hT).2.2.2 M (none, c₀)).2, evaluation_scaling_identity bound_iterated hT hN, compatible_complex_real_algebra_structure.co_gaussian_formula hM, evaluation_scalar_multiple_invariance hN M, mul_comm N,
      compatible_complex_real_algebra_structure.joint_condition_transfer hT.1 hN (b := p_is_unit (fun i => ((x' i : ℕ) : ℤ)) + up (-(N : ℤ) • m)) (fun i => ⟨p_is_unit y i, by
        rw [show x = (fun i => ((x' i : ℕ) : ℤ)) + ((2 * N ^ 2 : ℕ) : ℤ) • y from funext fun i => eq_add_of_sub_eq' (hy i),
          inclusion_additive, inclusion_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩) (funext fun j => by simp), evaluation_scalar_multiple_invariance hM N]
    exact mem (some (c₀, x', ⟨m, hm⟩))

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
