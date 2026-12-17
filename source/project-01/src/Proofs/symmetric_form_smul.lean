import Proofs.theta_galois_modular_compatibility
import Proofs.periodic_invariant_nonvanishing

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : abelian_variety_data g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem sym_smul_left_matrix_quadratic_forms (n : ℕ) (a b : V (Fin g)) : sym (n • a) b = n * sym a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry]

theorem sym_smul_right_matrix_quadratic_forms (n : ℕ) (a b : V (Fin g)) : sym a (n • b) = n * sym a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry]

theorem scalar_cancel_natural {n : ℕ} (h : n ≠ 0) (a : V (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]

namespace abelian_variety_data

theorem sym_integer_valued {a b : V (Fin g)} (ha : X.map a = 0) (hb : X.map b = 0) : ∃ z : ℤ, sym a b = z := by
  obtain ⟨l, rfl⟩ := X.integral a ha
  obtain ⟨l', rfl⟩ := X.integral b hb
  exact ⟨_, approximation_hypotheses_valuation_definitions.sym_of_embed_pair_formula l l'⟩

theorem map_smul_divisibility {m n : ℕ} {a : V (Fin g)} (h : X.map (m • a) = 0) (hn : m ∣ n) : X.map (n • a) = 0 := by
  obtain ⟨c, rfl⟩ := hn
  rw [mul_comm, mul_smul, map_nsmul, h, smul_zero]

theorem map_smul_equiv_under_action {a a' : V (Fin g)} (h : X.action σ (X.map a) = X.map a') (n : ℕ) :
    X.map (n • a') = 0 ↔ X.map (n • a) = 0 := by
  rw [map_nsmul, ← h, ← map_nsmul, ← map_nsmul]
  refine ⟨fun z => ?_, fun z => by rw [z, map_zero]⟩
  simpa [← Module.End.mul_apply, ← map_mul] using congrArg (X.action σ⁻¹) z

theorem action_surjectivity_on_map (σ : Γ) (a' : V (Fin g)) : ∃ a, X.action σ (X.map a) = X.map a' :=
  (X.surjective (X.action σ⁻¹ (X.map a'))).imp fun a e => by simp [e, ← Module.End.mul_apply, ← map_mul]

theorem is_theta_compatible.smul (h : X.is_theta_compatible F) (c : ℂ) : X.is_theta_compatible (c • F) :=
  ⟨h.1.smul c, fun l hl => by rw [approximation_hypotheses_valuation_definitions.smul_compat_theta_exponential_symmetry, h.2 l hl]⟩

theorem is_theta_compatible.sqrt_eight_lambda_eta (h : X.is_theta_compatible F) {b : V (Fin g)} (hb : ∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym b l = z) :
    X.is_theta_compatible (sqrt_eight_lambda_eta 1 b F) := by
  refine ⟨h.1.sqrt_eight_lambda_eta X.symm_implies b, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := hb l hl
  conv_rhs => rw [← h.2 l hl]
  rw [gaussian_shift_composition, gaussian_shift_composition, add_comm, approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry _ b, sym_smul_right_matrix_quadratic_forms, Nat.cast_ofNat, hz, approximation_hypotheses_valuation_definitions.ex_periodic_mod_two z]
  push_cast
  ring

theorem is_theta_compatible.predicate_periodicity_16 (h : X.is_theta_compatible F) {l y : V (Fin g)} (hl : X.map l = 0) {z : ℤ} (hz : 8 * sym l y = z) :
    F (y + 16 • l) = F y := by
  have e := congrFun (h.2 l hl) y
  rwa [ring_automorphism_lifting.K.sqrt_eight_lambda_eta, sym_smul_left_matrix_quadratic_forms, approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (t := 0) z (by norm_cast; push_cast; linarith), approximation_hypotheses_valuation_definitions.ex_zero, one_mul] at e

theorem omega_satisfies_predicate : X.is_theta_compatible (relation_data_fast_growing_bounds_algebraic X.Ω) := by
  refine ⟨X.symm_implies.c_prime_is_valid, fun l hl => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral l hl
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_natCast, ← approximation_hypotheses_valuation_definitions.embed_int_smul, X.symm_implies.gaussian_shift_on_base, Even.neg_one_zpow, one_smul]
  rw [Prod.smul_fst, smul_dotProduct]
  exact Even.mul_right (by decide) _

theorem is_theta_compatible.modular_form_even_weight (h : X.is_theta_compatible F) : periodic_eigenform_structure (16 * k) X.Ω 1 F := by
  refine ⟨by simpa using h.1, fun l => ?_⟩
  rw [Nat.cast_smul_eq_nsmul, mul_smul, Nat.cast_one]
  exact h.2 _ (X.exponent l)

theorem satisfies_predicate (b) : X.is_theta_compatible (X.sigma_eval_def b) := by
  unfold sigma_eval_def
  split_ifs with h
  · exact omega_satisfies_predicate.sqrt_eight_lambda_eta fun l hl => approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry _ l 16 ▸ h l hl
  · simpa using (omega_satisfies_predicate (X := X)).smul 0

theorem vanishing_from_theta_galois_modular {r : ℕ} (h : periodic_eigenform_structure (16 * k) X.Ω r F) (M₀ : M ≠ 0) (hM : 16 * k * r * k ∣ M)
    (z : ∀ x, X.map (M • x) = 0 → F x = 0) : F = 0 := by
  obtain ⟨c, rfl⟩ := hM
  by_contra F₀
  have h₀ : 16 * k * r ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  obtain ⟨l, hl⟩ := h.even_integer_representation X.symm_implies (Even.mul_right (by decide) k) h₀ dvd_rfl F₀
  refine hl (z _ (map_smul_divisibility ?_ (dvd_mul_right _ c)))
  rw [mul_comm, mul_smul, main_result_degree_four, scalar_cancel_natural h₀, X.exponent]

theorem equivariant_lift_on_kernel (σ : Γ) (M₀ : M ≠ 0) {x' : V (Fin g)} (h : X.map (M • x') = 0) : ∃ x, X.map (M • x) = 0 ∧
    ∀ F F', X.galois_theta_compatibility σ F F' → F' x' = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  obtain ⟨a, ha⟩ := X.action_surjectivity_on_map σ (((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x')
  have e : (16 * M) ^ 2 = M * (16 * (16 * M)) := by ring
  have h₁ : X.map ((16 * M) ^ 2 • a) = 0 := by rw [← map_smul_equiv_under_action ha, e, mul_smul, scalar_cancel_natural h₀, h]
  refine ⟨(16 * (16 * M)) • a, by rw [← mul_smul, ← e, h₁], fun F F' k => ?_⟩
  rw [k _ a _ (by omega) h₁ ha, scalar_cancel_natural h₀]

theorem galois_theta_compatibility.equivariance_under_fixed_points (h : X.galois_theta_compatibility σ F F') (M₀ : M ≠ 0)
    (fixed : ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y) {x} (hx : X.map (M • x) = 0) : F' x = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  have h₁ : X.map ((16 * M) ^ 2 • ((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x) = 0 := by
    rw [show (16 * M) ^ 2 = M * (16 * (16 * M)) by ring, mul_smul, scalar_cancel_natural h₀, hx]
  simpa only [scalar_cancel_natural h₀] using (h _ _ _ (by omega) h₁ (fixed _ (map_nsmul X.map _ _ ▸ h₁))).symm

theorem galois_theta_compatibility.trans (h : X.galois_theta_compatibility σ F F') (h' : X.galois_theta_compatibility τ F' F'') : X.galois_theta_compatibility (τ * σ) F F'' := by
  intro n a a'' n₀ ha e
  obtain ⟨a', ha'⟩ := X.surjective (X.action σ (X.map a))
  rw [map_mul, Module.End.mul_apply, ← ha'] at e
  rw [← h' n a' a'' n₀ ((map_smul_equiv_under_action ha'.symm _).2 ha) e, ← h n a a' n₀ ha ha'.symm]
  rfl

theorem action_transfer_with_integrality (hF : X.is_theta_compatible F) {n : ℕ} (n₀ : n ≠ 0) {U : V (Fin g) →ₗ[ℝ] V (Fin g)} {d : ℂ}
    (hU : ∀ a, X.map (n • a) = 0 → X.action σ (X.map a) = X.map (U a) ∧ σ.1 (relation_data_fast_growing_bounds_algebraic X.Ω (4 • a)) = d * F (4 • U a) ∧
      ∀ b, X.map (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b)))
    {β β' : V (Fin g)} (hβ : X.map (n • β) = 0) (e : X.action σ (X.map β) = X.map β')
    (dual : ∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym (32 • β) l = z) :
    (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym (32 • β') l = z) ∧ ∀ (m : ℕ) a a', m ^ 2 ∣ n → X.map (m ^ 2 • a) = 0 →
      X.action σ (X.map a) = X.map a' →
        σ.1 (ring_automorphism_lifting.K.sqrt_eight_lambda_eta 1 (32 • β) (relation_data_fast_growing_bounds_algebraic X.Ω) ((16 * m) • a)) = d * ring_automorphism_lifting.K.sqrt_eight_lambda_eta 1 (32 • β') F ((16 * m) • a') := by
  have mul {a} (ha : X.map (n • a) = 0) (c : ℕ) : X.map (n • c • a) = 0 := by rw [smul_comm, map_nsmul, ha, smul_zero]
  have sub {a a'} (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') : ∃ l, X.map l = 0 ∧ U a = a' + l :=
    ⟨U a - a', by rw [map_sub, ← (hU a ha).1, e, sub_self], by simp⟩
  obtain ⟨μ, μ₀, hμ⟩ := sub hβ e
  have rational_independence_exponentiation (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * sym (32 • β') l = z := by
    obtain ⟨y, hy⟩ := X.action_surjectivity_on_map σ ((n : ℝ)⁻¹ • l)
    have y₀ : X.map (n • y) = 0 := by rw [← map_smul_equiv_under_action hy, scalar_cancel_natural n₀, hl]
    obtain ⟨ν, w_measure, hν⟩ := sub y₀ hy
    obtain ⟨z, hz⟩ := dual _ y₀
    have h₁ := (hU _ (mul (mul hβ 32) 2)).2.2 _ (mul y₀ n)
    rw [sym_smul_left_matrix_quadratic_forms, approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (t := 0) z (by norm_cast; push_cast; linarith), approximation_hypotheses_valuation_definitions.ex_zero, map_one] at h₁
    obtain ⟨z₁, h₂⟩ := ex_eq_one_implies_integer_complex_exponential_fundamentals (r := 8 * sym (U (2 • 32 • β)) (U (n • y))) (by rw [h₁]; congr 1; push_cast; ring)
    obtain ⟨z₂, h₃⟩ := sym_integer_valued ((map_smul_equiv_under_action e n).2 hβ) w_measure
    obtain ⟨z₃, h₄⟩ := sym_integer_valued μ₀ hl
    obtain ⟨h_sl2_point, h₅⟩ := sym_integer_valued μ₀ w_measure
    simp only [map_nsmul, hμ, hν, smul_add, scalar_cancel_natural n₀, approximation_hypotheses_valuation_definitions.sym_add_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_add_right_theta_exponential_symmetry, sym_smul_left_matrix_quadratic_forms,
      sym_smul_right_matrix_quadratic_forms, h₄, h₅] at h₂ h₃ ⊢
    exact ⟨z₁ - 512 * (z₂ + z₃ + n * h_sl2_point), by push_cast at h₂ ⊢; linear_combination h₂ - 512 * h₃⟩
  refine ⟨rational_independence_exponentiation, fun m a a' hm ha e' => ?_⟩
  have a₀ := map_smul_divisibility ha hm
  obtain ⟨ν, w_measure, hν⟩ := sub a₀ e'
  obtain ⟨z, hz⟩ := rational_independence_exponentiation μ μ₀
  obtain ⟨w, hw⟩ := sym_integer_valued w_measure ((map_smul_equiv_under_action e' _).2 ha)
  have h₁ : ring_automorphism_lifting.K.sqrt_eight_lambda_eta 1 (32 • β') F = ring_automorphism_lifting.K.sqrt_eight_lambda_eta 1 (32 • U β) F := by
    conv_lhs => rw [← hF.2 (2 • μ) (by rw [map_nsmul, μ₀, smul_zero])]
    rw [gaussian_shift_composition, approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry, sym_smul_right_matrix_quadratic_forms, sym_smul_right_matrix_quadratic_forms, approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (t := 0) (-z) (by norm_cast; push_cast; linarith),
      approximation_hypotheses_valuation_definitions.ex_zero, one_smul, hμ, smul_add, smul_smul]
    rfl
  have h₂ := (hU ((4 * m) • a + 8 • β) (by rw [smul_add, map_add, mul a₀, mul hβ, add_zero])).2.1
  have h₃ := (hU _ (mul hβ 32)).2.2 _ (mul a₀ m)
  rw [← (hF.sqrt_eight_lambda_eta rational_independence_exponentiation).predicate_periodicity_16 (l := m • ν) (z := 128 * w) (by rw [map_nsmul, w_measure, smul_zero])
    (by rw [sym_smul_right_matrix_quadratic_forms] at hw ⊢; rw [sym_smul_left_matrix_quadratic_forms]; push_cast at hw ⊢; linear_combination 128 * hw),
    smul_smul, ← smul_add, ← hν, h₁]
  simp only [map_add, map_nsmul, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul] at h₂ h₃
  simp only [ring_automorphism_lifting.K.sqrt_eight_lambda_eta, map_mul, mul_smul 16 m, sym_smul_right_matrix_quadratic_forms 16, Complex.ofReal_one, one_mul, Complex.ofReal_mul,
    Nat.cast_ofNat, Complex.ofReal_ofNat, h₃]
  rw [← mul_smul, ← mul_smul, h₂]
  ring

theorem equivariant_predicate_existence (σ : Γ) (b) : ∃ F', X.is_theta_compatible F' ∧ X.galois_theta_compatibility σ (X.sigma_eval_def b) F' := by
  unfold sigma_eval_def
  split_ifs with hb
  swap
  · exact ⟨0, by simpa using (omega_satisfies_predicate (X := X)).smul 0, fun _ _ _ _ _ _ => map_zero _⟩
  simp only [integer_symplectic_pairing, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry] at hb
  obtain ⟨F, h₁, h₂, hF⟩ := X.conjugate σ
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (nonvanishing_of_nonzero_coefficients X.symm_implies even_two two_ne_zero 0)
  have k₀ := X.ne_zero
  have order {N : ℕ} (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) (N₀ : N ≠ 0) : X.map ((k * N * 32) • ((32 : ℕ) : ℝ)⁻¹ • scaled_y0 b) = 0 := by
    rw [mul_smul, scalar_cancel_natural (by omega), mul_smul, approximation_hypotheses_valuation_definitions.eq_scaled_up, scalar_cancel_natural N₀, X.exponent]
  have dual (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * sym (scaled_y0 c) l = z := by
    simpa only [approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry] using scaled_vector_integer_pairing (Λ := X.map.ker) X.integral c l hl
  obtain ⟨β, hβ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • scaled_y0 b)))
  obtain ⟨γ, hγ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • scaled_y0 c)))
  have key (m : ℕ) (m₀ : m ≠ 0) : (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym (32 • β) l = z) ∧ ∀ a a',
      X.map (m ^ 2 • a) = 0 → X.action σ (X.map a) = X.map a' → σ.1 (ring_automorphism_lifting.K.sqrt_eight_lambda_eta 1 (scaled_y0 b) (relation_data_fast_growing_bounds_algebraic X.Ω) ((16 * m) • a)) =
        σ.1 (evaluation_2 2 X.Ω 0 c) / ring_automorphism_lifting.K.sqrt_eight_lambda_eta 1 (32 • γ) F 0 * ring_automorphism_lifting.K.sqrt_eight_lambda_eta 1 (32 • β) F ((16 * m) • a') := by
    have n₀ : k * (16 * k) * 32 * m ^ 2 ≠ 0 := by positivity
    obtain ⟨U, d, hU⟩ := hF _ n₀
    have u := action_transfer_with_integrality ⟨h₁, h₂⟩ n₀ hU (map_smul_divisibility (order b (by omega)) (dvd_mul_right _ _)) hβ.symm
      (by rwa [scalar_cancel_natural (by omega)])
    have v := (action_transfer_with_integrality ⟨h₁, h₂⟩ n₀ hU (map_smul_divisibility (order c two_ne_zero) ⟨8 * k * m ^ 2, by ring⟩) hγ.symm
      (by rwa [scalar_cancel_natural (by omega)])).2 1 0 0 (by simp) (by simp) (by simp)
    rw [scalar_cancel_natural (by omega)] at u v
    rw [smul_zero, ← theta_shift_identity_matrix_quadratic_forms_2 X.symm_implies] at v
    rw [v, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (v ▸ (map_ne_zero σ.1).2 hc))]
    exact ⟨u.1, fun a a' => u.2 m a a' (dvd_mul_left _ _)⟩
  exact ⟨_, (is_theta_compatible.sqrt_eight_lambda_eta ⟨h₁, h₂⟩ (key 1 one_ne_zero).1).smul _, fun m a a' m₀ => (key m m₀).2 a a'⟩

end abelian_variety_data

end matrix_quadratic_forms_2
