module
public import Proofs.galois_torsion_weierstrass
public import Proofs.elliptic_invariants_lattice
public import Proofs.q_expansion_conjecture_2
public import Proofs.valuation_ramification_sum
public import Proofs.valuation_construction_weierstrass
public import Proofs.unipotent_conjugacy_structure
public import Proofs.matrix_congruence_subgroup
public import Proofs.partial_sum_valuation_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem height_one_spectrum_bound_under_many_hypotheses
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (power_ineq_hy1 : galois_compatibility_of_beta_valuation_height_bounds_5) (noetherian_implies_local_constancy : theta_cubic_identities)
    (h_tau : distinct_vectors_ratio_approximation) (h_intro_var_14 : sl2_action_polynomial_identity) (h_jacobian_comp : matrix_factorization_finite_set) (h_gen_membership : j_invariant_surjective_equiv)
    (h_all_in_o : j_invariant_ramification_order_valuation_height_bounds_5_2) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (h_vars_subset : valuation_root_bound_valuation_height_bounds_5) (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3)
    (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3) (card_lower_bound_2 : two_variable_q_expansion_conjecture_valuation_height_bounds_5_3)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (delta_ne_zero : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : Weierstrass_cyclotomic_data F L W₁ p ι ζ)
    (P₂ : Weierstrass_cyclotomic_data F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : pseudodifferential_structure t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ) (h_delta_bound_3 : ρ ≠ 0)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v)
    (le_self_pow_six : valuation_log_at v (6 * p : F) = 0)
    (M : ℕ) (hM : M ^ 2 ≤ p) (h₁ : 0 < -valuation_log_at v (j_invariant_variant W₁) ∧ -valuation_log_at v (j_invariant_variant W₁) < M)
    (h₂ : 0 < -valuation_log_at v (j_invariant_variant W₂) ∧ -valuation_log_at v (j_invariant_variant W₂) < M)
    (h_step : ∃ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), valuation_fixed_by_galois_valuation_height_bounds_5 w σ ∧
      galois_action_on_torsion_valuation_height_bounds_5 P₁.e σ M₁ ∧ galois_action_on_torsion_valuation_height_bounds_5 P₂.e σ M₂ ∧ (∀ s : ZMod p, M₁ ≠ s • 1) ∧
      matrix_intertwining_or_commuting ψ M₁ M₂) :
    height_one_spectrum_bound_condition_valuation_height_bounds_5 p A N ρ (algebraMap F L (j_invariant_variant W₁)) (algebraMap F L (j_invariant_variant W₂)) w
      (ramification_index_of_height_one (F := F) w * p_to_the_half_bound p) := by
  obtain ⟨σ, M₁, M₂, hσ, hM₁, hM₂, hns, hc⟩ := h_step
  have hpP : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpP.pos
  obtain ⟨n₁, hn₁⟩ := Int.eq_ofNat_of_zero_le h₁.1.le
  obtain ⟨n₂, hn₂⟩ := Int.eq_ofNat_of_zero_le h₂.1.le
  have h_integral_multiple : 0 < n₁ := by have := h₁.1; rw [hn₁] at this; exact_mod_cast this
  have n2_pos : 0 < n₂ := by have := h₂.1; rw [hn₂] at this; exact_mod_cast this
  have h_n1_lt_m : n₁ < M := by have := h₁.2; rw [hn₁] at this; exact_mod_cast this
  have h_n2_lt_m : n₂ < M := by have := h₂.2; rw [hn₂] at this; exact_mod_cast this
  have h_n1_sq_lt_p : n₁ ^ 2 < p := lt_of_lt_of_le (Nat.pow_lt_pow_left h_n1_lt_m two_ne_zero) hM
  have h_n2_sq_lt_p : n₂ ^ 2 < p := lt_of_lt_of_le (Nat.pow_lt_pow_left h_n2_lt_m two_ne_zero) hM
  have hMp : M ≤ p := le_trans (Nat.le_self_pow two_ne_zero M) hM
  have h_n1_lt_p : n₁ < p := by nlinarith
  have h_n2_lt_p : n₂ < p := by nlinarith
  have he : 0 < ramification_index_of_height_one (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  set e := ramification_index_of_height_one (F := F) w with e_def
  obtain ⟨K, hK, hsum⟩ := partial_sum_lower_bound_valuation_height_bounds_5 hp h_integral_multiple n2_pos h_n1_sq_lt_p h_n2_sq_lt_p
  set Λ : ℝ := (valuation_log_at w (n : L) : ℝ) + N * (e * p_to_the_half_bound p) with hΛ
  obtain ⟨Ω, _, _, ν, κ, x₁, x₂, g₁, g₂, ε₁, ε₂, r₁, r₂, D₁, hν, hκ, hx₁, hx₂, hg₁, hg₂, hε₁, hε₂,
    obtain_last_component, obtain_last, hr, obtain_extra⟩ := main_valuation_construction_valuation_height_bounds_5 det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau h_intro_var_14 h_jacobian_comp h_gen_membership h_all_in_o left_kernel_of_one_minus_eps h_vars_subset h_q_plus_one_bound
      h_q_lt_two_pow card_lower_bound_2 hΔ₁ delta_ne_zero hp hζ P₁ P₂ hR ψ hψ ρ hρ hwv le_self_pow_six
      ⟨h₁.1, by rw [hn₁]; exact_mod_cast h_n1_lt_p⟩ ⟨h₂.1, by rw [hn₂]; exact_mod_cast h_n2_lt_p⟩
      σ M₁ M₂ hσ hM₁ hM₂ Λ
  set ψ' := g₂⁻¹ * ψ * g₁ with hψ'
  have hdet' : ψ'.det = t := by
    rw [hψ', Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hg₁, hg₂, hψ]
    simp
  have hr₁ : r₁ ≠ 0 := by
    rintro rfl
    apply hns ε₁
    rw [obtain_last_component]
    have h1 : !![(1 : ZMod p), 0; 0, 1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h1, mul_one, Matrix.mul_nonsing_inv _ (by rw [hg₁]; exact isUnit_one)]
  have h_squared_norm_mul : ∀ k : ℕ, 0 < k → k < p → (k : ZMod p) ≠ 0 := by
    intro k hk hkp h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hk h) (not_le.2 hkp)
  have h_lin_indep_3 : r₁ * (n₂ : ZMod p) = r₂ * n₁ := by
    rw [hn₁, hn₂] at hr
    simpa using hr
  obtain ⟨eval_sum_result, h_degree_cond⟩ := conjugated_unipotent_intertwiner_structure (by omega) hg₁ hg₂ hε₁ hε₂ obtain_last_component obtain_last
    (h_squared_norm_mul n₁ h_integral_multiple h_n1_lt_p) (h_squared_norm_mul n₂ n2_pos h_n2_lt_p) h_lin_indep_3 hr₁ (hψ ▸ ht) hc
  let f : ℕ → ℕ × ZMod p × ℕ := fun k => (k * n₂, ((k * n₂ : ℕ) : ZMod p) / ψ' 0 0 * ψ' 0 1, k * n₁)
  let s : Finset (ℕ × ZMod p × ℕ) := (Finset.Icc 1 K).image f
  have hf : Set.InjOn f (Finset.Icc 1 K : Set ℕ) := by
    intro k _ k' _ h
    exact Nat.eq_of_mul_eq_mul_right n2_pos (congrArg Prod.fst h)
  have h_lattice_approx_conclusion : ∀ z ∈ s, bounded_matrix_condition_valuation_height_bounds_5 ψ' !![(z.1 : ℤ), (z.2.1.val : ℤ); 0, (z.2.2 : ℤ)] := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
    exact matrix_congruence_subgroup_element (hdet' ▸ ht) eval_sum_result h_degree_cond (Finset.mem_Icc.1 hk).1 h_integral_multiple n2_pos
      (hK k hk).1 (hK k hk).2
  obtain ⟨ht_result_2, G, -, hcusp⟩ := hR.construct_lattice_data ψ' s hdet' h_lattice_approx_conclusion
  set l₁ : ℝ := e * n₁ / p with hl₁
  set l₂ : ℝ := e * n₂ / p with hl₂
  have h_l1_pos : 0 < l₁ := by positivity
  have h_l2_pos : 0 < l₂ := by positivity
  have h_x1_prop : ν x₁ = l₁ := by rw [hx₁, hn₁]; simp [hl₁]; rfl
  have hx₂' : ν x₂ = l₂ := by rw [hx₂, hn₂]; simp [hl₂]; rfl
  have hs : ∀ z ∈ s, (z.1 : ℝ) * l₁ = z.2.2 * l₂ := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [f, hl₁, hl₂]
    push_cast
    ring
  obtain ⟨D₂, d_bound⟩ := valuation_lower_bound_main_valuation_height_bounds_5_2 ν κ hκ h_l1_pos h_l2_pos h_x1_prop hx₂' ht_result_2 G N s hs
  set D := max D₁ D₂
  set g : ℕ → ℕ → cyclotomic_subring p := fun a b => MvPowerSeries.coeff
    (Finsupp.single 0 a + Finsupp.single 1 b) (G * ∏ z ∈ s, (MvPowerSeries.X 1 ^ z.2.2 -
      MvPowerSeries.C (ht_result_2 ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^ N) with hg
  have h_diag_approx : truncated_bilinear_form_valuation_height_bounds_5 κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D =
      (n : Ω) * truncated_bilinear_form_valuation_height_bounds_5 κ g x₁ x₂ D := by
    unfold truncated_bilinear_form_valuation_height_bounds_5
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := hcusp (Finsupp.single 0 a + Finsupp.single 1 b)
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ite_true, one_ne_zero,
      zero_ne_one, ite_false, add_zero, zero_add] at h
    dsimp only [g]
    rw [h, map_mul, map_natCast]
    ring
  have scaled_bound_lower : (n : L) ≠ 0 := by exact_mod_cast hR.pos.2.ne'
  have h_rho : ν (algebraMap L Ω (n : L)) = ((valuation_log_at w (n : L) : ℝ) : WithTop ℝ) := hν _ scaled_bound_lower
  have hT : (((valuation_log_at w (n : L) : ℝ) + N * (e * p_to_the_half_bound p) : ℝ) : WithTop ℝ) ≤
      ν (truncated_bilinear_form_valuation_height_bounds_5 κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D) := by
    rw [h_diag_approx, AddValuation.map_mul, ← map_natCast (algebraMap L Ω), h_rho, WithTop.coe_add]
    refine add_le_add le_rfl (le_trans ?_ (d_bound D (le_max_right _ _)))
    refine WithTop.coe_le_coe.2 ?_
    have hsum' : ∑ z ∈ s, (z.1 : ℝ) * l₁ = e * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * n₂ * n₁ / p := by
      rw [Finset.sum_image hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [f, hl₁]
      push_cast
      ring
    rw [hsum']
    have coroot_commutes_with_other_e : (0 : ℝ) ≤ e := by positivity
    unfold p_to_the_half_bound
    have := mul_le_mul_of_nonneg_left hsum coroot_commutes_with_other_e
    have hN : (0 : ℝ) ≤ N := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hN]
  have hX := AddValuation.map_add ν
    (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
      truncated_bilinear_form_valuation_height_bounds_5 κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D)
    (truncated_bilinear_form_valuation_height_bounds_5 κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D)
  rw [sub_add_cancel] at hX
  have h_log_bound_22 : ((Λ : ℝ) : WithTop ℝ) ≤ ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A) :=
    le_trans (le_min (obtain_extra D (le_max_left _ _)) hT) hX
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow,
    map_mul, AddValuation.map_mul, h_rho, hν ρ h_delta_bound_3, h_x1_prop, hx₂'] at h_log_bound_22
  have key : Λ ≤ (valuation_log_at w (n : L) : ℝ) + valuation_log_at w ρ + A * l₁ + A * l₂ := by
    rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add, ← WithTop.coe_add,
      ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul] at h_log_bound_22
    exact h_log_bound_22
  unfold height_one_spectrum_bound_condition_valuation_height_bounds_5 height_one_weighted_sum
  rw [valuation_compatibility_algebra_map hwv, valuation_compatibility_algebra_map hwv]
  have hv₁ : valuation_log_at v (j_invariant_variant W₁) = -(n₁ : ℤ) := by omega
  have hv₂ : valuation_log_at v (j_invariant_variant W₂) = -(n₂ : ℤ) := by omega
  rw [hv₁, hv₂]
  have hm₁ : min 0 (((e : ℤ) * -(n₁ : ℤ) : ℤ) : ℝ) = -(e * n₁ : ℝ) := by
    push_cast
    rw [min_eq_right (by nlinarith [he, h_integral_multiple])]
    ring
  have hm₂ : min 0 (((e : ℤ) * -(n₂ : ℤ) : ℤ) : ℝ) = -(e * n₂ : ℝ) := by
    push_cast
    rw [min_eq_right (by nlinarith [he, n2_pos])]
    ring
  rw [hm₁, hm₂]
  rw [hΛ, hl₁, hl₂] at key
  have hA : (A : ℝ) / p * (-(e * n₁ : ℝ) + -(e * n₂)) = -(A * (e * n₁ / p) + A * (e * n₂ / p)) := by
    field_simp
    ring
  rw [hA]
  linarith

end valuation_height_bounds_4
