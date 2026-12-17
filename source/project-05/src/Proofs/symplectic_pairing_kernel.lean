import Proofs.integral_homogeneous_degree
import Proofs.theta_function_system

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : abelian_data g k C Γ}
  {F F' F'' G G' : phase_space_pair (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → phase_space_pair (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem pairing_smul_left_matrix_quadratic_forms (n : ℕ) (a b : phase_space_pair (Fin g)) :
    symplectic_form_gaussian_sum_identities (n • a) b = n * symplectic_form_gaussian_sum_identities a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, bilinear_smul_left]

theorem pairing_smul_right_matrix_quadratic_forms_2 (n : ℕ) (a b : phase_space_pair (Fin g)) :
    symplectic_form_gaussian_sum_identities a (n • b) = n * symplectic_form_gaussian_sum_identities a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, bilinear_smul_right]

theorem smul_inv_smul_cancel_matrix_quadratic_forms_2 {n : ℕ} (h : n ≠ 0) (a : phase_space_pair (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]

namespace abelian_data

theorem pairing_is_integer_on_ker {a b : phase_space_pair (Fin g)} (ha : X.map a = 0) (hb : X.map b = 0) :
    ∃ z : ℤ, symplectic_form_gaussian_sum_identities a b = z := by
  obtain ⟨l, rfl⟩ := X.integral a ha
  obtain ⟨l', rfl⟩ := X.integral b hb
  exact ⟨_, bilinear_on_lattice_components l l'⟩

theorem kernel_divisibility_theta_galois_modular {m n : ℕ} {a : phase_space_pair (Fin g)} (h : X.map (m • a) = 0) (hn : m ∣ n) :
    X.map (n • a) = 0 := by
  obtain ⟨c, rfl⟩ := hn
  rw [mul_comm, mul_smul, map_nsmul, h, smul_zero]

theorem kernel_equiv_under_action {a a' : phase_space_pair (Fin g)} (h : X.action σ (X.map a) = X.map a') (n : ℕ) :
    X.map (n • a') = 0 ↔ X.map (n • a) = 0 := by
  rw [map_nsmul, ← h, ← map_nsmul, ← map_nsmul]
  refine ⟨fun z => ?_, fun z => by rw [z, map_zero]⟩
  simpa [← Module.End.mul_apply, ← map_mul] using congrArg (X.action σ⁻¹) z

theorem action_surjective_on_image (σ : Γ) (a' : phase_space_pair (Fin g)) : ∃ a, X.action σ (X.map a) = X.map a' :=
  (X.surjective (X.action σ⁻¹ (X.map a'))).imp fun a e => by
    simp [e, ← Module.End.mul_apply, ← map_mul]

theorem is_theta_function.smul (h : X.is_theta_function F) (c : ℂ) : X.is_theta_function (c • F) :=
  ⟨h.1.smul c, fun l hl => by rw [translation_smul_compat, h.2 l hl]⟩

theorem is_theta_function.gauss_kernel_twist (h : X.is_theta_function F) {b : phase_space_pair (Fin g)} (hb : ∀ l, X.map l = 0 →
    ∃ z : ℤ, 16 * symplectic_form_gaussian_sum_identities b l = z) :
    X.is_theta_function (gaussian_sum_identities.gauss_kernel_twist 1 b F) := by
  refine ⟨h.1.gauss_kernel_twist X.symmetric_implies b, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := hb l hl
  conv_rhs => rw [← h.2 l hl]
  rw [gaussian_integral_composition, gaussian_integral_composition, add_comm,
    bilinear_antisymmetric _ b, pairing_smul_right_matrix_quadratic_forms_2, Nat.cast_ofNat, hz, periodic_mod_two z]
  push_cast
  ring

theorem is_theta_function.periodic_shift_by_16_l (h : X.is_theta_function F) {l y : phase_space_pair (Fin g)} (hl : X.map l = 0) {z : ℤ}
    (hz : 8 * symplectic_form_gaussian_sum_identities l y = z) :
    F (y + 16 • l) = F y := by
  have e := congrFun (h.2 l hl) y
  rwa [gaussian_sum_identities.gauss_kernel_twist, pairing_smul_left_matrix_quadratic_forms, periodic_mod_two (t := 0) z (by
    norm_cast; push_cast; linarith), complex_exp_zero, one_mul] at e

theorem omega_is_modular : X.is_theta_function (gauss_sum_shifted X.Ω) := by
  refine ⟨X.symmetric_implies.theta_analytic_one, fun l hl => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral l hl
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_natCast, ← lattice_map_smul_gaussian_sum_identities,
    X.symmetric_implies.theta_shift_sign, Even.neg_one_zpow, one_smul]
  rw [Prod.smul_fst, smul_dotProduct]
  exact Even.mul_right (by decide) _

theorem is_theta_function.lattice_function_even_multiple (h : X.is_theta_function F) : periodic_function_structure (16 * k) X.Ω 1 F := by
  refine ⟨by simpa using h.1, fun l => ?_⟩
  rw [Nat.cast_smul_eq_nsmul, mul_smul, Nat.cast_one]
  exact h.2 _ (X.exponent l)

theorem eisenstein_is_modular (b) : X.is_theta_function (X.torsion_theta_value b) := by
  unfold torsion_theta_value
  split_ifs with h
  · exact abelian_data.omega_is_modular.gauss_kernel_twist fun l hl => bilinear_smul_left _ l 16 ▸ h l hl
  · simpa using (abelian_data.omega_is_modular (X := X)).smul 0

theorem vanishing_modular_form_theta_galois_modular {r : ℕ} (h : periodic_function_structure (16 * k) X.Ω r F) (M₀ : M ≠ 0)
    (hM : 16 * k * r * k ∣ M)
    (z : ∀ x, X.map (M • x) = 0 → F x = 0) : F = 0 := by
  obtain ⟨c, rfl⟩ := hM
  by_contra F₀
  have h₀ : 16 * k * r ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  obtain ⟨l, hl⟩ := h.nonzero_at_lattice_point_divisibility X.symmetric_implies (Even.mul_right (by decide) k) h₀ dvd_rfl F₀
  refine hl (z _ (kernel_divisibility_theta_galois_modular ?_ (dvd_mul_right _ c)))
  rw [mul_comm, mul_smul, scaled_lattice_vector_matrix_quadratic_forms_3, smul_inv_smul_cancel_matrix_quadratic_forms_2 h₀, X.exponent]

theorem equivariant_lift_exists (σ : Γ) (M₀ : M ≠ 0) {x' : phase_space_pair (Fin g)} (h : X.map (M • x') = 0) :
    ∃ x, X.map (M • x) = 0 ∧
    ∀ F F', X.conjugation_compatibility_theta_galois_modular σ F F' → F' x' = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  obtain ⟨a, ha⟩ := X.action_surjective_on_image σ (((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x')
  have e : (16 * M) ^ 2 = M * (16 * (16 * M)) := by ring
  have h₁ : X.map ((16 * M) ^ 2 • a) = 0 := by
    rw [← kernel_equiv_under_action ha, e, mul_smul, smul_inv_smul_cancel_matrix_quadratic_forms_2 h₀, h]
  refine ⟨(16 * (16 * M)) • a, by rw [← mul_smul, ← e, h₁], fun F F' k => ?_⟩
  rw [k _ a _ (by omega) h₁ ha, smul_inv_smul_cancel_matrix_quadratic_forms_2 h₀]

theorem conjugation_compatibility_theta_galois_modular.equivariant_relation_on_torsion (h : X.conjugation_compatibility_theta_galois_modular σ F F') (M₀ : M ≠ 0)
    (fixed : ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y) {x} (hx : X.map (M • x) = 0) :
      F' x = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  have h₁ : X.map ((16 * M) ^ 2 • ((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x) = 0 := by
    rw [show (16 * M) ^ 2 = M * (16 * (16 * M)) by ring, mul_smul, smul_inv_smul_cancel_matrix_quadratic_forms_2 h₀, hx]
  simpa only [smul_inv_smul_cancel_matrix_quadratic_forms_2 h₀] using (h _ _ _ (by
    omega) h₁ (fixed _ (map_nsmul X.map _ _ ▸ h₁))).symm

theorem conjugation_compatibility_theta_galois_modular.trans (h : X.conjugation_compatibility_theta_galois_modular σ F F') (h' : X.conjugation_compatibility_theta_galois_modular τ F' F'') :
    X.conjugation_compatibility_theta_galois_modular (τ * σ) F F'' := by
  intro n a a'' n₀ ha e
  obtain ⟨a', ha'⟩ := X.surjective (X.action σ (X.map a))
  rw [map_mul, Module.End.mul_apply, ← ha'] at e
  rw [← h' n a' a'' n₀ ((kernel_equiv_under_action ha'.symm _).2 ha) e, ← h n a a' n₀ ha ha'.symm]
  rfl

theorem equivariant_beta_transfer (hF : X.is_theta_function F) {n : ℕ} (n₀ : n ≠ 0)
    {U : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)} {d : ℂ}
    (hU : ∀ a, X.map (n • a) = 0 → X.action σ (X.map a) = X.map (U a) ∧
      σ.1 (gauss_sum_shifted X.Ω (4 • a)) = d * F (4 • U a) ∧
      ∀ b, X.map (n • b) = 0 → σ.1 (complex_exponential_factor (16 * symplectic_form_gaussian_sum_identities a b)) = complex_exponential_factor (16 * symplectic_form_gaussian_sum_identities
        (U a) (U b)))
    {β β' : phase_space_pair (Fin g)} (hβ : X.map (n • β) = 0) (e : X.action σ (X.map β) = X.map β')
    (dual : ∀ l, X.map l = 0 → ∃ z : ℤ, 16 * symplectic_form_gaussian_sum_identities (32 • β) l = z) :
    (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * symplectic_form_gaussian_sum_identities (32 • β') l = z) ∧ ∀ (m : ℕ) a a', m ^ 2 ∣ n →
      X.map (m ^ 2 • a) = 0 →
      X.action σ (X.map a) = X.map a' →
        σ.1 (gauss_kernel_twist 1 (32 • β) (gauss_sum_shifted X.Ω) ((16 * m) • a)) = d * gauss_kernel_twist 1
          (32 • β') F ((16 * m) • a') := by
  have mul {a} (ha : X.map (n • a) = 0) (c : ℕ) : X.map (n • c • a) = 0 := by
    rw [smul_comm, map_nsmul, ha, smul_zero]
  have sub {a a'} (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') :
    ∃ l, X.map l = 0 ∧ U a = a' + l :=
    ⟨U a - a', by rw [map_sub, ← (hU a ha).1, e, sub_self], by simp⟩
  obtain ⟨μ, μ₀, hμ⟩ := sub hβ e
  have rational_independence_exponentiation (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * symplectic_form_gaussian_sum_identities (32 • β') l = z := by
    obtain ⟨y, hy⟩ := X.action_surjective_on_image σ ((n : ℝ)⁻¹ • l)
    have y₀ : X.map (n • y) = 0 := by rw [← kernel_equiv_under_action hy, smul_inv_smul_cancel_matrix_quadratic_forms_2 n₀, hl]
    obtain ⟨ν, w_measure, hν⟩ := sub y₀ hy
    obtain ⟨z, hz⟩ := dual _ y₀
    have h₁ := (hU _ (mul (mul hβ 32) 2)).2.2 _ (mul y₀ n)
    rw [pairing_smul_left_matrix_quadratic_forms, periodic_mod_two (t := 0) z (by norm_cast; push_cast; linarith),
      complex_exp_zero, map_one] at h₁
    obtain ⟨z₁, h₂⟩ :=
      unit_character_implies_integer (r := 8 * symplectic_form_gaussian_sum_identities (U (2 • 32 • β)) (U (n • y))) (by
        rw [h₁]; congr 1; push_cast; ring)
    obtain ⟨z₂, h₃⟩ := abelian_data.pairing_is_integer_on_ker ((kernel_equiv_under_action e n).2 hβ) w_measure
    obtain ⟨z₃, h₄⟩ := abelian_data.pairing_is_integer_on_ker μ₀ hl
    obtain ⟨h_sl2_point, h₅⟩ := abelian_data.pairing_is_integer_on_ker μ₀ w_measure
    simp only [map_nsmul, hμ, hν, smul_add, smul_inv_smul_cancel_matrix_quadratic_forms_2 n₀, bilinear_add_left_gaussian_sum_identities,
      bilinear_add_right_gaussian_sum_identities, pairing_smul_left_matrix_quadratic_forms,
      pairing_smul_right_matrix_quadratic_forms_2, h₄, h₅] at h₂ h₃ ⊢
    exact ⟨z₁ - 512 * (z₂ + z₃ + n * h_sl2_point), by push_cast at h₂ ⊢; linear_combination h₂ - 512 * h₃⟩
  refine ⟨rational_independence_exponentiation, fun m a a' hm ha e' => ?_⟩
  have a₀ := kernel_divisibility_theta_galois_modular ha hm
  obtain ⟨ν, w_measure, hν⟩ := sub a₀ e'
  obtain ⟨z, hz⟩ := rational_independence_exponentiation μ μ₀
  obtain ⟨w, hw⟩ := abelian_data.pairing_is_integer_on_ker w_measure ((kernel_equiv_under_action e' _).2 ha)
  have h₁ : gauss_kernel_twist 1 (32 • β') F = gauss_kernel_twist 1 (32 • U β) F := by
    conv_lhs => rw [← hF.2 (2 • μ) (by rw [map_nsmul, μ₀, smul_zero])]
    rw [gaussian_integral_composition, bilinear_antisymmetric, pairing_smul_right_matrix_quadratic_forms_2,
      pairing_smul_right_matrix_quadratic_forms_2, periodic_mod_two (t := 0) (-z) (by norm_cast; push_cast; linarith),
      complex_exp_zero, one_smul, hμ, smul_add, smul_smul]
    rfl
  have h₂ := (hU ((4 * m) • a + 8 • β) (by rw [smul_add, map_add, mul a₀, mul hβ, add_zero])).2.1
  have h₃ := (hU _ (mul hβ 32)).2.2 _ (mul a₀ m)
  rw [← (hF.gauss_kernel_twist rational_independence_exponentiation).periodic_shift_by_16_l (l := m • ν) (z := 128 * w) (by
    rw [map_nsmul, w_measure, smul_zero])
    (by
      rw [pairing_smul_right_matrix_quadratic_forms_2] at hw ⊢
      rw [pairing_smul_left_matrix_quadratic_forms]
      push_cast at hw ⊢
      linear_combination 128 * hw),
    smul_smul, ← smul_add, ← hν, h₁]
  simp only [map_add, map_nsmul, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul] at h₂ h₃
  simp only [gauss_kernel_twist, map_mul, mul_smul 16 m, pairing_smul_right_matrix_quadratic_forms_2 16,
    Complex.ofReal_one, one_mul, Complex.ofReal_mul,
    Nat.cast_ofNat, Complex.ofReal_ofNat, h₃]
  rw [← mul_smul, ← mul_smul, h₂]
  ring

theorem equivariant_form_exists (σ : Γ) (b) :
    ∃ F', X.is_theta_function F' ∧ X.conjugation_compatibility_theta_galois_modular σ (X.torsion_theta_value b) F' := by
  unfold torsion_theta_value
  split_ifs with hb
  swap
  · exact ⟨0, by simpa using (abelian_data.omega_is_modular
      (X := X)).smul 0, fun _ _ _ _ _ _ => map_zero _⟩
  simp only [lattice_pairing_integer_def, bilinear_smul_left] at hb
  obtain ⟨F, h₁, h₂, hF⟩ := X.conjugate σ
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (nonzero_matrix_quadratic_forms_3 X.symmetric_implies even_two two_ne_zero 0)
  have k₀ := X.ne_zero
  have order {N : ℕ} (b : pair_of_fin_functions (Fin g) N) (N₀ : N ≠ 0) :
    X.map ((k * N * 32) • ((32 : ℕ) : ℝ)⁻¹ • scale_lattice_point b) = 0 := by
    rw [mul_smul, smul_inv_smul_cancel_matrix_quadratic_forms_2 (by omega), mul_smul, canonical_rep_formula,
      smul_inv_smul_cancel_matrix_quadratic_forms_2 N₀, X.exponent]
  have dual (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * symplectic_form_gaussian_sum_identities (scale_lattice_point c) l = z := by
    simpa only [bilinear_smul_left] using scaled_element_in_lattice_matrix_quadratic_forms
      (Λ := X.map.ker) X.integral c l hl
  obtain ⟨β, hβ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • scale_lattice_point b)))
  obtain ⟨γ, hγ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • scale_lattice_point c)))
  have key (m : ℕ) (m₀ : m ≠ 0) : (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * symplectic_form_gaussian_sum_identities (32 • β) l = z) ∧
    ∀ a a',
      X.map (m ^ 2 • a) = 0 → X.action σ (X.map a) = X.map a' →
        σ.1 (gauss_kernel_twist 1 (scale_lattice_point b) (gauss_sum_shifted X.Ω) ((16 * m) • a)) =
        σ.1 (lift_to_away_den 2 X.Ω 0 c) / gauss_kernel_twist 1 (32 • γ) F 0 * gauss_kernel_twist 1 (32 • β) F
          ((16 * m) • a') := by
    have n₀ : k * (16 * k) * 32 * m ^ 2 ≠ 0 := by positivity
    obtain ⟨U, d, hU⟩ := hF _ n₀
    have u := abelian_data.equivariant_beta_transfer ⟨h₁, h₂⟩ n₀ hU (kernel_divisibility_theta_galois_modular (order b (by
      omega)) (dvd_mul_right _ _)) hβ.symm
      (by rwa [smul_inv_smul_cancel_matrix_quadratic_forms_2 (by omega)])
    have v := (abelian_data.equivariant_beta_transfer ⟨h₁, h₂⟩ n₀ hU (kernel_divisibility_theta_galois_modular (order c two_ne_zero)
      ⟨8 * k * m ^ 2, by ring⟩) hγ.symm
      (by rwa [smul_inv_smul_cancel_matrix_quadratic_forms_2 (by omega)])).2 1 0 0 (by simp) (by simp) (by simp)
    rw [smul_inv_smul_cancel_matrix_quadratic_forms_2 (by omega)] at u v
    rw [smul_zero, ← equals_matrix_quadratic_forms X.symmetric_implies] at v
    rw [v, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (v ▸ (map_ne_zero σ.1).2 hc))]
    exact ⟨u.1, fun a a' => u.2 m a a' (dvd_mul_left _ _)⟩
  exact ⟨_, (is_theta_function.gauss_kernel_twist ⟨h₁, h₂⟩ (key 1 one_ne_zero).1).smul _, fun m a a' m₀ =>
    (key m m₀).2 a a'⟩

end abelian_data

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : abelian_data g k C Γ}
  {F F' F'' G G' : phase_space_pair (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → phase_space_pair (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

namespace abelian_data

theorem is_theta_function.add (h : X.is_theta_function F) (h' : X.is_theta_function G) : X.is_theta_function (F + G) :=
  ⟨h.1.add h'.1, fun l hl => funext fun a => by
    have e := congrFun (h.2 l hl) a
    have e' := congrFun (h'.2 l hl) a
    simp only [gaussian_sum_identities.gauss_kernel_twist, Pi.add_apply] at e e' ⊢
    rw [mul_add, e, e']⟩

theorem conjugation_compatibility_theta_galois_modular.add (h : X.conjugation_compatibility_theta_galois_modular σ F F') (h' : X.conjugation_compatibility_theta_galois_modular σ G G') :
    X.conjugation_compatibility_theta_galois_modular σ (F + G) (F' + G') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.add_apply, Pi.add_apply, map_add, h n a a' h₀ h₁ h₂, h' n a a' h₀ h₁ h₂]

theorem conjugation_compatibility_theta_galois_modular.smul (h : X.conjugation_compatibility_theta_galois_modular σ F F') (c : ℂ) :
    X.conjugation_compatibility_theta_galois_modular σ (c • F) (σ.1 c • F') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, h n a a' h₀ h₁ h₂]

theorem conjugation_compatibility_theta_galois_modular.symm (h : X.conjugation_compatibility_theta_galois_modular σ F F') : X.conjugation_compatibility_theta_galois_modular σ⁻¹ F' F :=
  fun n a' a h₀ h₁ h₂ => by
    have e₁ : X.map (n ^ 2 • a) = 0 := by
      rw [map_nsmul, ← h₂, ← map_nsmul, ← map_nsmul, h₁, map_zero]
    have e₂ : X.action σ (X.map a) = X.map a' := by
      rw [← h₂, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [← h n a a' h₀ e₁ e₂]
    exact σ.1.symm_apply_apply _

theorem is_theta_function.ext (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.is_theta_function F) (h' : X.is_theta_function G)
    (e : ∀ x, X.map (M • x) = 0 → F x = G x) : F = G := by
  have z := vanishing_modular_form_theta_galois_modular (h.add (h'.smul (-1))).lattice_function_even_multiple M₀ (by rwa [mul_one]) fun x hx => by
    simp [e x hx]
  rwa [neg_one_smul, add_neg_eq_zero] at z

theorem conjugation_compatibility_theta_galois_modular.unique_2 (h : X.conjugation_compatibility_theta_galois_modular σ F F') (h' : X.conjugation_compatibility_theta_galois_modular σ F F'')
    (t : X.is_theta_function F') (t' : X.is_theta_function F'') : F' = F'' := by
  have M₀ : 16 * k * k ≠ 0 := by simp [X.ne_zero]
  refine t.ext M₀ dvd_rfl t' fun x hx => ?_
  obtain ⟨y, -, e⟩ := equivariant_lift_exists σ M₀ hx
  rw [e _ _ h, e _ _ h']

variable (X) in
def modular_forms_submodule : Submodule ℂ (phase_space_pair (Fin g) → ℂ) where
  carrier := {F | X.is_theta_function F ∧ ∀ σ : Γ, ∃ F', X.is_theta_function F' ∧ X.conjugation_compatibility_theta_galois_modular σ F F'}
  add_mem' := fun ⟨t, h⟩ ⟨t', h'⟩ => ⟨t.add t', fun σ =>
    let ⟨_, u, v⟩ := h σ
    let ⟨_, u', v'⟩ := h' σ
    ⟨_, u.add u', v.add v'⟩⟩
  zero_mem' := by
    have t : X.is_theta_function 0 :=
      ⟨by simpa using X.symmetric_implies.theta_analytic_one.smul 0,
        fun l _ => funext fun a => by simp [gauss_kernel_twist]⟩
    exact ⟨t, fun σ => ⟨0, t, fun _ _ _ _ _ _ => by simp⟩⟩
  smul_mem' := fun c _ ⟨t, h⟩ => ⟨t.smul c, fun σ =>
    let ⟨_, u, v⟩ := h σ
    ⟨_, u.smul _, v.smul c⟩⟩

private theorem exists_compatible_element_theta_galois_modular (σ : Γ) (w : X.modular_forms_submodule) :
    ∃ w' : X.modular_forms_submodule, X.conjugation_compatibility_theta_galois_modular σ w.1 w'.1 := by
  obtain ⟨F, t, h⟩ := w.2.2 σ
  refine ⟨⟨F, t, fun τ => ?_⟩, h⟩
  obtain ⟨G, u, v⟩ := w.2.2 (τ * σ)
  exact ⟨G, u, by simpa using h.symm.trans v⟩

theorem module_endomorphism_existence :
    ∃ a : Γ → X.modular_forms_submodule →+ X.modular_forms_submodule, (∀ σ w, X.conjugation_compatibility_theta_galois_modular σ w.1 (a σ w).1) ∧
    (∀ σ τ w, a (σ * τ) w = a σ (a τ w)) ∧ ∀ σ (c : ℂ) w, a σ (c • w) = σ.1 c • a σ w := by
  choose a ha using exists_compatible_element_theta_galois_modular (X := X)
  have u : ∀ σ (w w' : X.modular_forms_submodule), X.conjugation_compatibility_theta_galois_modular σ w.1 w'.1 → a σ w = w' := fun σ w w' h =>
    Subtype.ext ((ha σ w).unique_2 h (a σ w).2.1 w'.2.1)
  exact ⟨fun σ => AddMonoidHom.mk' (a σ) fun w w' => u _ _ _ ((ha σ w).add (ha σ w')), ha,
    fun σ τ w => u _ _ _ ((ha τ w).trans (ha σ _)), fun σ c w => u _ _ _ ((ha σ w).smul c)⟩

theorem algebraic_and_bounded_theta.preserved_under_relation (M₀ : M ≠ 0) (h : X.algebraic_and_bounded_theta M B F)
    (e : X.conjugation_compatibility_theta_galois_modular σ F F') :
    X.algebraic_and_bounded_theta M B F' where
  instance_construction_discriminant_height_main n x n₀ hx := by
    obtain ⟨y, hy, e'⟩ := equivariant_lift_exists σ n₀ hx
    rw [e' _ _ e]
    exact (h.instance_construction_discriminant_height_main n y n₀ hy).algHom σ.1.toRingHom.toRatAlgHom
  low x hx := by
    obtain ⟨y, hy, e'⟩ := equivariant_lift_exists σ M₀ hx
    rw [e' _ _ e]
    exact (h.low y hy).map _

end abelian_data

theorem abelian_data.bounded_family_with (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.bounded_orbit_point M B ω) {c : ℂ}
    (c₀ : c ≠ 0)
    (low : ∀ b, X.algebraic_and_bounded_theta M B (c • X.torsion_theta_value b))
    (fixed : ∀ b (σ : Γ), σ.1 ω = ω → ∀ x, X.map (M • x) = 0 →
      σ.1 (c * X.torsion_theta_value b x) = c * X.torsion_theta_value b x) :
    ∃ m ≤ (16 * k) ^ (2 * g) * B, ∃ ψ : Fin m → phase_space_pair (Fin g) → ℂ, X.theta_system ψ ∧
      ∀ i, X.algebraic_and_bounded_theta M (filtration_product_bound_instance B B) (ψ i) := by
  obtain ⟨r, hr, s, hs⟩ := galois_module_invariant_span h.orbit
  obtain ⟨a, ha, mul, lin⟩ := module_endomorphism_existence (X := X)
  let w : pair_of_fin_functions (Fin g) (16 * k) → X.modular_forms_submodule := fun b =>
    c • ⟨X.torsion_theta_value b, eisenstein_is_modular b, fun σ => equivariant_form_exists σ b⟩
  have hw : ∀ b (σ : Γ), σ.1 ω = ω → a σ (w b) = w b := fun b σ e =>
    Subtype.ext ((a σ (w b)).2.1.ext M₀ hM (w b).2.1 fun x hx =>
      ((ha σ (w b)).equivariant_relation_on_torsion M₀ (h.fixed σ e) hx).trans (fixed b σ e x hx))
  let φ : pair_of_fin_functions (Fin g) (16 * k) × Fin r → X.modular_forms_submodule := fun p =>
    ∑ j, (s j).1 ω ^ (p.2 : ℕ) • a (s j) (w p.1)
  let e := (Fintype.equivFin (pair_of_fin_functions (Fin g) (16 * k) × Fin r)).symm
  have lw : ∀ b j, X.algebraic_and_bounded_theta M B (a (s j) (w b)).1 :=
    fun b j => (low b).preserved_under_relation M₀ (ha (s j) (w b))
  have val : ∀ p x, (φ p).1 x = ∑ j, (s j).1 ω ^ (p.2 : ℕ) * (a (s j) (w p.1)).1 x := fun p x => by
    simp [φ]
  refine ⟨_, ?_, fun i => (φ (e i)).1, ⟨fun i => (φ (e i)).2.1, fun σ i => ?_, fun b => ?_⟩,
    fun i => ⟨fun n x n₀ hx => ?_, fun x hx => ?_⟩⟩
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ]
    rw [← pow_add, ← two_mul]
    exact Nat.mul_le_mul_left _ hr
  · have k₁ := ha σ (φ (e i))
    rwa [show a σ (φ (e i)) = φ (e i) from (hs _ a mul lin _ (hw _)).1 _ σ] at k₁
  · have k₁ := Submodule.mem_map_of_mem (f := X.modular_forms_submodule.subtype) (hs _ a mul lin _ (hw b)).2
    rw [Submodule.map_span] at k₁
    have k₂ : X.torsion_theta_value b = c⁻¹ • X.modular_forms_submodule.subtype (w b) := (inv_smul_smul₀ c₀ _).symm
    rw [k₂]
    refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ k₁)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨e.symm (b, i), by simp only [Equiv.apply_symm_apply]; rfl⟩
  · beta_reduce
    rw [val]
    exact Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((h.low.map _).extension_is_algebraic.pow _).mul ((lw _ j).instance_construction_discriminant_height_main n x n₀ hx)
  · beta_reduce
    rw [val]
    exact bounded_log_height.trace hr ((e i).2.2.le.trans hr) (fun j => h.low.map _) fun j => (lw _ j).low x hx

end matrix_quadratic_forms

end
