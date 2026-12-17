module
public import Proofs.effective_nullstellensatz_5

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.witt_vector_frobenius_jacobian

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2

section Taylor

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

def iterated_eval_coeff (E : Derivation K A A) (δ₀ : A) : ℕ → A → A
  | 0, F => F
  | j + 1, F => δ₀ * E (iterated_eval_coeff E δ₀ j F) - (2 * j : A) * E δ₀ * iterated_eval_coeff E δ₀ j F

def weighted_derivation_sum_witt_vector_frobenius_jacobian (p : ℕ) (E : Derivation K A A) (δ₀ ρ F : A) : A :=
  ∑ j ∈ Finset.range p,
    ((j.factorial : K)⁻¹) • ((-ρ) ^ j * δ₀ ^ (2 * (p - 1 - j)) * iterated_eval_coeff E δ₀ j F)

variable (p : ℕ) (E : Derivation K A A) (δ₀ ρ ρ₁ : A)

theorem iterated_derivation_additive_witt_vector_frobenius_jacobian (j : ℕ) (F G : A) :
    iterated_eval_coeff E δ₀ j (F + G) = iterated_eval_coeff E δ₀ j F + iterated_eval_coeff E δ₀ j G := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [iterated_eval_coeff, ih, map_add]
    ring

theorem iterated_derivation_commutes_with_killed_element {s : A} (hs : E s = 0) (j : ℕ) (F : A) :
    iterated_eval_coeff E δ₀ j (s * F) = s * iterated_eval_coeff E δ₀ j F := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [iterated_eval_coeff, ih, Derivation.leibniz, hs, smul_eq_mul, mul_zero, add_zero]
    ring

theorem weighted_derivation_sum_additive (F G : A) :
    weighted_derivation_sum_witt_vector_frobenius_jacobian p E δ₀ ρ (F + G) = weighted_derivation_sum_witt_vector_frobenius_jacobian p E δ₀ ρ F + weighted_derivation_sum_witt_vector_frobenius_jacobian p E δ₀ ρ G := by
  simp only [weighted_derivation_sum_witt_vector_frobenius_jacobian, iterated_derivation_additive_witt_vector_frobenius_jacobian, mul_add, smul_add, Finset.sum_add_distrib]

theorem iterated_op_zero_index (j : ℕ) : iterated_eval_coeff E δ₀ j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [iterated_eval_coeff, ih, map_zero, mul_zero, sub_zero]

theorem operator_additive_over_finset {β : Type} (s : Finset β) (f : β → A) :
    weighted_derivation_sum_witt_vector_frobenius_jacobian p E δ₀ ρ (∑ b ∈ s, f b) = ∑ b ∈ s, weighted_derivation_sum_witt_vector_frobenius_jacobian p E δ₀ ρ (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weighted_derivation_sum_witt_vector_frobenius_jacobian, iterated_op_zero_index]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, weighted_derivation_sum_additive, ih]

theorem operator_mul_left_annihilated {s : A} (hs : E s = 0) (F : A) :
    weighted_derivation_sum_witt_vector_frobenius_jacobian p E δ₀ ρ (s * F) = s * weighted_derivation_sum_witt_vector_frobenius_jacobian p E δ₀ ρ F := by
  simp only [weighted_derivation_sum_witt_vector_frobenius_jacobian, Finset.mul_sum, iterated_derivation_commutes_with_killed_element E δ₀ hs, mul_smul_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem operator_algebra_map_eval (hp : 0 < p) (φ : A →ₐ[K] K) (hρ : φ ρ = 0) (F : A) :
    φ (weighted_derivation_sum_witt_vector_frobenius_jacobian p E δ₀ ρ F) = φ δ₀ ^ (2 * (p - 1)) * φ F := by
  rw [weighted_derivation_sum_witt_vector_frobenius_jacobian, map_sum, Finset.sum_eq_single 0]
  · simp [iterated_eval_coeff]
  · intro j _ hj
    rw [map_smul, map_mul, map_mul, map_pow, map_neg, hρ, neg_zero, zero_pow hj, zero_mul,
      zero_mul, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hp) h

theorem iterated_op_succ_mul_rho (hρ : E ρ = δ₀) (F : A) (j : ℕ) :
    iterated_eval_coeff E δ₀ (j + 1) (ρ * F) =
      ρ * iterated_eval_coeff E δ₀ (j + 1) F + ((j + 1 : ℕ) : A) * δ₀ ^ 2 * iterated_eval_coeff E δ₀ j F := by
  induction j with
  | zero =>
    simp only [iterated_eval_coeff, Derivation.leibniz, hρ, smul_eq_mul]
    push_cast
    ring
  | succ j ih =>
    have hX : iterated_eval_coeff E δ₀ (j + 1) F =
        δ₀ * E (iterated_eval_coeff E δ₀ j F) - (2 * j : A) * E δ₀ * iterated_eval_coeff E δ₀ j F := rfl
    have hL : iterated_eval_coeff E δ₀ (j + 1 + 1) (ρ * F) = δ₀ * E (iterated_eval_coeff E δ₀ (j + 1) (ρ * F)) -
        (2 * ((j + 1 : ℕ) : A)) * E δ₀ * iterated_eval_coeff E δ₀ (j + 1) (ρ * F) := rfl
    have hR : iterated_eval_coeff E δ₀ (j + 1 + 1) F = δ₀ * E (iterated_eval_coeff E δ₀ (j + 1) F) -
        (2 * ((j + 1 : ℕ) : A)) * E δ₀ * iterated_eval_coeff E δ₀ (j + 1) F := rfl
    rw [hL, hR, ih]
    have hn : ∀ n : ℕ, E (n : A) = 0 := fun n => E.map_natCast n
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, hρ, hn, smul_eq_mul,
      nsmul_eq_mul, mul_zero, add_zero]
    rw [hX]
    push_cast
    ring

theorem operator_mul_rho_expansion [CharP K p] (hp : p.Prime) (hρ : E ρ = δ₀) (F : A) :
    weighted_derivation_sum_witt_vector_frobenius_jacobian p E δ₀ ρ (ρ * F) =
      ρ ^ p * (-((((p - 1).factorial : K)⁻¹) • ((-1) ^ p * iterated_eval_coeff E δ₀ (p - 1) F))) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  set g : ℕ → A := fun j =>
    ((j.factorial : K)⁻¹) • ((-ρ) ^ (j + 1) * δ₀ ^ (2 * (n + 1 - 1 - j)) * iterated_eval_coeff E δ₀ j F)
  have hcast : ∀ j : ℕ, j + 1 ≤ n → ((j + 1 : ℕ) : K) ≠ 0 := by
    intro j hj h
    rw [CharP.cast_eq_zero_iff K (n + 1)] at h
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (by omega) h
  have key : ∀ m, m ≤ n → ∑ j ∈ Finset.range (m + 1),
      ((j.factorial : K)⁻¹) • ((-ρ) ^ j * δ₀ ^ (2 * (n + 1 - 1 - j)) *
        iterated_eval_coeff E δ₀ j (ρ * F)) = -g m := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [g, Finset.sum_range_one, iterated_eval_coeff, pow_zero, one_mul, zero_add, pow_one]
      rw [← smul_neg]
      congr 1
      ring
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), iterated_op_succ_mul_rho E δ₀ ρ hρ]
      have hc := hcast m hm
      have hfac : ((m + 1).factorial : K)⁻¹ * ((m + 1 : ℕ) : K) = (m.factorial : K)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have : (m.factorial : K) ≠ 0 := by
          rw [Ne, CharP.cast_eq_zero_iff K (n + 1)]
          exact (Nat.Prime.dvd_factorial hp).not.2 (by omega)
        field_simp
      have house_pow_le_pow_house : δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) * δ₀ ^ 2 = δ₀ ^ (2 * (n + 1 - 1 - m)) := by
        rw [← pow_add]
        congr 1
        omega
      simp only [g]
      rw [mul_add, smul_add]
      have h2 : ((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
          (((m + 1 : ℕ) : A) * δ₀ ^ 2 * iterated_eval_coeff E δ₀ m F)) =
          (m.factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - m)) *
            iterated_eval_coeff E δ₀ m F) := by
        rw [← hfac, mul_smul, ← house_pow_le_pow_house]
        congr 1
        rw [← map_natCast (algebraMap K A), Algebra.smul_def]
        ring
      rw [h2]
      have h1 : ((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
          (ρ * iterated_eval_coeff E δ₀ (m + 1) F)) =
          -(((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1 + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
            iterated_eval_coeff E δ₀ (m + 1) F)) := by
        rw [← smul_neg]
        congr 1
        ring
      rw [h1]
      abel
  rw [weighted_derivation_sum_witt_vector_frobenius_jacobian, key n le_rfl]
  simp only [g, Nat.add_sub_cancel, Nat.sub_self, mul_zero, pow_zero, mul_one]
  rw [neg_pow ρ (n + 1), mul_neg, mul_smul_comm]
  congr 2
  ring

variable (step_function_structure_entropy_decomposition_determinant : ℝ → Submodule K A)

theorem filtration_power_mul_membership
    (hmul : ∀ a b x y, x ∈ step_function_structure_entropy_decomposition_determinant a → y ∈ step_function_structure_entropy_decomposition_determinant b → x * y ∈ step_function_structure_entropy_decomposition_determinant (a + b)) {y x : A} {b a : ℝ}
    (hy : y ∈ step_function_structure_entropy_decomposition_determinant b) (hx : x ∈ step_function_structure_entropy_decomposition_determinant a) (n : ℕ) : y ^ n * x ∈ step_function_structure_entropy_decomposition_determinant (n * b + a) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have := hmul _ _ _ _ hy ih
    rw [pow_succ', mul_assoc]
    convert this using 2
    push_cast
    ring

theorem iterated_eval_coeff_bound
    (hmul : ∀ a b x y, x ∈ step_function_structure_entropy_decomposition_determinant a → y ∈ step_function_structure_entropy_decomposition_determinant b → x * y ∈ step_function_structure_entropy_decomposition_determinant (a + b))
    (hmono : ∀ a b, a ≤ b → step_function_structure_entropy_decomposition_determinant a ≤ step_function_structure_entropy_decomposition_determinant b) {c e d : ℝ}
    (hδ : δ₀ ∈ step_function_structure_entropy_decomposition_determinant c) (hE : ∀ a x, x ∈ step_function_structure_entropy_decomposition_determinant a → E x ∈ step_function_structure_entropy_decomposition_determinant (a + e)) {F : A} (hF : F ∈ step_function_structure_entropy_decomposition_determinant d)
    (j : ℕ) : iterated_eval_coeff E δ₀ j F ∈ step_function_structure_entropy_decomposition_determinant (d + j * (c + e)) := by
  induction j with
  | zero => simp only [iterated_eval_coeff, Nat.cast_zero, zero_mul, add_zero]; exact hF
  | succ j ih =>
    simp only [iterated_eval_coeff]
    refine Submodule.sub_mem _ ?_ ?_
    · refine hmono _ _ (le_of_eq ?_) (hmul _ _ _ _ hδ (hE _ _ ih))
      push_cast
      ring
    · have h2 := hmul _ _ _ _ (hE _ _ hδ) ih
      have h3 : ((2 * j : ℕ) : A) * (E δ₀ * iterated_eval_coeff E δ₀ j F) ∈
          step_function_structure_entropy_decomposition_determinant (c + e + (d + j * (c + e))) := by
        have h5 := nsmul_mem h2 (2 * j)
        rwa [nsmul_eq_mul] at h5
      have h4 : (2 * j : A) * E δ₀ * iterated_eval_coeff E δ₀ j F =
          ((2 * j : ℕ) : A) * (E δ₀ * iterated_eval_coeff E δ₀ j F) := by
        push_cast; ring
      rw [h4]
      refine hmono _ _ (le_of_eq ?_) h3
      push_cast
      ring

theorem operator_filtration_bound
    (hmul : ∀ a b x y, x ∈ step_function_structure_entropy_decomposition_determinant a → y ∈ step_function_structure_entropy_decomposition_determinant b → x * y ∈ step_function_structure_entropy_decomposition_determinant (a + b))
    (hmono : ∀ a b, a ≤ b → step_function_structure_entropy_decomposition_determinant a ≤ step_function_structure_entropy_decomposition_determinant b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ step_function_structure_entropy_decomposition_determinant c) (hρ : ρ ∈ step_function_structure_entropy_decomposition_determinant r) (hE : ∀ a x, x ∈ step_function_structure_entropy_decomposition_determinant a → E x ∈ step_function_structure_entropy_decomposition_determinant (a + e)) {F : A}
    (hF : F ∈ step_function_structure_entropy_decomposition_determinant d) : weighted_derivation_sum_witt_vector_frobenius_jacobian p E δ₀ ρ F ∈ step_function_structure_entropy_decomposition_determinant (d + ((p - 1 : ℕ) : ℝ) * (r + 2 * c + e)) := by
  unfold weighted_derivation_sum_witt_vector_frobenius_jacobian
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  have h_nonneg : j ≤ p - 1 := by have := Finset.mem_range.1 hj; omega
  have hG := iterated_eval_coeff_bound (E := E) (δ₀ := δ₀) (step_function_structure_entropy_decomposition_determinant := step_function_structure_entropy_decomposition_determinant) hmul hmono hδ hE hF j
  have h1 := filtration_power_mul_membership step_function_structure_entropy_decomposition_determinant hmul hδ hG (2 * (p - 1 - j))
  have h_neg_mem : -ρ ∈ step_function_structure_entropy_decomposition_determinant r := Submodule.neg_mem _ hρ
  have h2 := filtration_power_mul_membership step_function_structure_entropy_decomposition_determinant hmul h_neg_mem h1 j
  rw [mul_assoc]
  refine hmono _ _ ?_ h2
  have hj' : (j : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h_nonneg
  have hcast : ((2 * (p - 1 - j) : ℕ) : ℝ) = 2 * (((p - 1 : ℕ) : ℝ) - j) := by
    rw [Nat.cast_mul, Nat.cast_sub h_nonneg]; push_cast; ring
  rw [hcast]
  nlinarith [mul_nonneg (sub_nonneg.2 hj') hr, mul_nonneg (sub_nonneg.2 hj') he,
    mul_nonneg (sub_nonneg.2 hj') hc, mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) hc]

theorem iterated_op_rho1_mul_decomposition (jacobian_criterion_eq_ghost : E ρ = δ₀) (h_psi_prop_3 : E ρ₁ = -(ρ ^ (p - 1) * δ₀))
    (hmul : ∀ a b x y, x ∈ step_function_structure_entropy_decomposition_determinant a → y ∈ step_function_structure_entropy_decomposition_determinant b → x * y ∈ step_function_structure_entropy_decomposition_determinant (a + b))
    (hmono : ∀ a b, a ≤ b → step_function_structure_entropy_decomposition_determinant a ≤ step_function_structure_entropy_decomposition_determinant b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ step_function_structure_entropy_decomposition_determinant c) (hρ : ρ ∈ step_function_structure_entropy_decomposition_determinant r) (hE : ∀ a x, x ∈ step_function_structure_entropy_decomposition_determinant a → E x ∈ step_function_structure_entropy_decomposition_determinant (a + e)) {F : A}
    (hF : F ∈ step_function_structure_entropy_decomposition_determinant d) (j : ℕ) : ∃ Y, j ≤ p → Y ∈ step_function_structure_entropy_decomposition_determinant (d + j * (r + 2 * c + e)) ∧
      iterated_eval_coeff E δ₀ j (ρ₁ * F) = ρ₁ * iterated_eval_coeff E δ₀ j F + ρ ^ (p - j) * Y := by
  induction j with
  | zero => exact ⟨0, fun _ => ⟨Submodule.zero_mem _, by simp [iterated_eval_coeff]⟩⟩
  | succ j ih =>
    obtain ⟨Y, hY⟩ := ih
    set G := iterated_eval_coeff E δ₀ j F with h_zero
    refine ⟨-(ρ ^ j * (δ₀ * (δ₀ * G))) + ((p - j : ℕ) : A) * (δ₀ * (δ₀ * Y)) +
      ρ * (δ₀ * E Y) - ((2 * j : ℕ) : A) * (ρ * (E δ₀ * Y)), fun hj => ?_⟩
    obtain ⟨eval_option_bound, tau_im_bound⟩ := hY (by omega)
    have hG := iterated_eval_coeff_bound (E := E) (δ₀ := δ₀) (step_function_structure_entropy_decomposition_determinant := step_function_structure_entropy_decomposition_determinant) hmul hmono hδ hE hF j
    rw [← h_zero] at hG
    constructor
    · have hs : 0 ≤ r + 2 * c + e := by linarith
      have hjn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.neg_mem _ ?_) ?_) ?_) ?_
      · have := filtration_power_mul_membership step_function_structure_entropy_decomposition_determinant hmul     hρ (hmul _ _ _ _ hδ (hmul _ _ _ _ hδ hG)) j
        refine hmono _ _ ?_ this
        push_cast
        nlinarith [mul_nonneg hjn hc, mul_nonneg hjn hr, mul_nonneg hjn he]
      · have h5 := nsmul_mem (hmul _ _ _ _ hδ (hmul _ _ _ _ hδ eval_option_bound)) (p - j)
        rw [nsmul_eq_mul] at h5
        refine hmono _ _ ?_ h5
        push_cast
        nlinarith
      · refine hmono _ _ ?_ (hmul _ _ _ _ hρ (hmul _ _ _ _ hδ (hE _ _ eval_option_bound)))
        push_cast
        nlinarith
      · have h5 := nsmul_mem (hmul _ _ _ _ hρ (hmul _ _ _ _ (hE _ _ hδ) eval_option_bound)) (2 * j)
        rw [nsmul_eq_mul] at h5
        refine hmono _ _ ?_ h5
        push_cast
        nlinarith
    · obtain ⟨m, hm⟩ : ∃ m, p = m + j + 1 := ⟨p - j - 1, by omega⟩
      have e1 : p - j = m + 1 := by omega
      have e2 : p - (j + 1) = m := by omega
      have phi_preserves_sum_condition : p - 1 = m + j := by omega
      rw [e1] at tau_im_bound
      rw [e2]
      simp only [iterated_eval_coeff]
      rw [tau_im_bound, ← h_zero, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow,
        h_psi_prop_3, jacobian_criterion_eq_ghost, phi_preserves_sum_condition, e1]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring

theorem operator_rho1_mul_decomposition (jacobian_criterion_eq_ghost : E ρ = δ₀)
    (h_psi_prop_3 : E ρ₁ = -(ρ ^ (p - 1) * δ₀))
    (hmul : ∀ a b x y, x ∈ step_function_structure_entropy_decomposition_determinant a → y ∈ step_function_structure_entropy_decomposition_determinant b → x * y ∈ step_function_structure_entropy_decomposition_determinant (a + b))
    (hmono : ∀ a b, a ≤ b → step_function_structure_entropy_decomposition_determinant a ≤ step_function_structure_entropy_decomposition_determinant b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ step_function_structure_entropy_decomposition_determinant c) (hρ : ρ ∈ step_function_structure_entropy_decomposition_determinant r) (hE : ∀ a x, x ∈ step_function_structure_entropy_decomposition_determinant a → E x ∈ step_function_structure_entropy_decomposition_determinant (a + e)) {F : A}
    (hF : F ∈ step_function_structure_entropy_decomposition_determinant d) : ∃ Y ∈ step_function_structure_entropy_decomposition_determinant (d + ((p - 1 : ℕ) : ℝ) * (r + 2 * c + e)),
      weighted_derivation_sum_witt_vector_frobenius_jacobian p E δ₀ ρ (ρ₁ * F) = ρ₁ * weighted_derivation_sum_witt_vector_frobenius_jacobian p E δ₀ ρ F + ρ ^ p * Y := by
  have key := fun j => iterated_op_rho1_mul_decomposition p E δ₀ ρ ρ₁ step_function_structure_entropy_decomposition_determinant jacobian_criterion_eq_ghost h_psi_prop_3 hmul hmono hc he hr hδ hρ
    hE hF j
  choose bool_independent_t finite_set_x using key
  refine ⟨∑ j ∈ Finset.range p, ((j.factorial : K)⁻¹) •
    ((-1 : A) ^ j * (δ₀ ^ (2 * (p - 1 - j)) * bool_independent_t j)), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    have h_nonneg : j ≤ p - 1 := by have := Finset.mem_range.1 hj; omega
    obtain ⟨eval_option_bound, -⟩ := finite_set_x j (by omega)
    have h1 := filtration_power_mul_membership step_function_structure_entropy_decomposition_determinant hmul hδ eval_option_bound (2 * (p - 1 - j))
    have approx_alt_form : (-1 : A) ^ j * (δ₀ ^ (2 * (p - 1 - j)) * bool_independent_t j) =
        ((-1 : K) ^ j) • (δ₀ ^ (2 * (p - 1 - j)) * bool_independent_t j) := by
      rw [Algebra.smul_def]; simp
    rw [approx_alt_form]
    refine Submodule.smul_mem _ _ (hmono _ _ ?_ h1)
    have hj' : (j : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h_nonneg
    have hcast : ((2 * (p - 1 - j) : ℕ) : ℝ) = 2 * (((p - 1 : ℕ) : ℝ) - j) := by
      rw [Nat.cast_mul, Nat.cast_sub h_nonneg]; push_cast; ring
    rw [hcast]
    nlinarith [mul_nonneg (sub_nonneg.2 hj') hr, mul_nonneg (sub_nonneg.2 hj') he,
      mul_nonneg (sub_nonneg.2 hj') hc]
  · unfold weighted_derivation_sum_witt_vector_frobenius_jacobian
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h_nonneg : j ≤ p := (Finset.mem_range.1 hj).le
    obtain ⟨-, tau_im_bound⟩ := finite_set_x j h_nonneg
    rw [tau_im_bound, mul_smul_comm, mul_smul_comm, ← smul_add]
    congr 1
    have house_pow_le_pow_house : ρ ^ p = ρ ^ (p - j) * ρ ^ j := by rw [← pow_add, Nat.sub_add_cancel h_nonneg]
    rw [house_pow_le_pow_house, neg_pow]
    ring

end Taylor

end bounded_height_framework_2.gaussian_theta_transformations.witt_vector_frobenius_jacobian
