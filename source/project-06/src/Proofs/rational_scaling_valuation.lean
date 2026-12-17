module
public import Proofs.dual_derivations_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness

namespace rational_scaling_and_valuation

theorem exists_integer_scaling_of_rational_mv_poly {σ : Type*} (P : MvPolynomial σ ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ P' : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) P' = C (d : ℚ) * P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, by exact_mod_cast a.den_nz, C a.num, ?_⟩
    rw [map_C, ← C_mul]
    congr 1
    rw [mul_comm]
    push_cast
    exact (Rat.mul_den_eq_num a).symm
  | add P Q hP hQ =>
    obtain ⟨d₁, h₁, P₁, e₁⟩ := hP
    obtain ⟨d₂, h₂, Q₁, e₂⟩ := hQ
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, C d₂ * P₁ + C d₁ * Q₁, ?_⟩
    simp only [map_add, map_mul, map_C, e₁, e₂, Int.cast_mul, C_mul]
    simp only [algebraMap_int_eq, eq_intCast]
    ring
  | mul_X P j hP =>
    obtain ⟨d, hd, P₁, e₁⟩ := hP
    exact ⟨d, hd, P₁ * X j, by rw [map_mul, map_X, e₁, mul_assoc]⟩

theorem nat_le_two_pow_algebraic_independence_bounding (s : ℕ) : s ≤ 2 ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    have : 0 < 2 ^ k := by positivity
    rw [pow_succ]
    omega

theorem mv_polynomial_exists_decomposition {σ : Type} (c : MvPolynomial σ ℤ) : ∃ h, main_estimates_and_descent h c :=
  ⟨c.totalDegree + ∑ a ∈ c.support, (c.coeff a).natAbs, Nat.le_add_right _ _,
    (nat_le_two_pow_algebraic_independence_bounding _).trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))⟩

variable {K : Type} [Field K] [CharZero K]

theorem nonzero_rational_valuation_one {O : ValuationSubring K} (hQ : ∀ q : ℚ, (q : K) ∈ O) {q : ℚ} (hq : q ≠ 0) :
    O.valuation (q : K) = 1 := by
  have hq' : (q : K) ≠ 0 := Rat.cast_ne_zero.mpr hq
  refine (O.valuation_eq_one_iff ⟨q, hQ q⟩).mp (isUnit_iff_exists_inv.mpr ⟨⟨((q⁻¹ : ℚ) : K), hQ _⟩, ?_⟩)
  ext
  simp [hq']

theorem rename_avoids_variable_divisibility {σ τ : Type*} [DecidableEq τ] {f : σ → τ} {i : τ} (hf : ∀ j, f j ≠ i)
    {P : MvPolynomial σ ℤ} (hP : rename f P ≠ 0) : ¬ X i ∣ rename f P := by
  rintro ⟨r, hr⟩
  let φ : MvPolynomial τ ℤ →ₐ[ℤ] MvPolynomial τ ℤ := aeval fun j ↦ if j = i then 0 else X j
  have h1 : φ (rename f P) = rename f P := by
    rw [aeval_rename]
    have : ((fun j ↦ if j = i then 0 else X j) ∘ f : σ → MvPolynomial τ ℤ) = X ∘ f :=
      funext fun j ↦ if_neg (hf j)
    rw [this]
    conv_rhs => rw [← aeval_X_left_apply (rename f P), aeval_rename]
  have h2 : φ (rename f P) = 0 := by
    rw [hr, map_mul]
    simp [φ]
  exact hP (h1.symm.trans h2)

end rational_scaling_and_valuation

open rational_scaling_and_valuation in
theorem nonzero_coord_implies_valuation_subring : rational_scaling_and_valuation := by
  intro K _ _ O n z i norm_nonneg_z hO
  obtain ⟨⟨hQ, h_xj_in_o⟩, hlt, -⟩ := hO 0
  refine ⟨fun a ↦ ?_, fun htop ↦ ?_, ?_⟩
  · rw [eq_ratCast]
    exact hQ a
  · have hu : IsUnit (⟨z i, h_xj_in_o i⟩ : O) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨(z i)⁻¹, htop ▸ ValuationSubring.mem_top _⟩, ?_⟩
      ext
      exact mul_inv_cancel₀ norm_nonneg_z
    exact (ne_of_lt hlt) ((O.valuation_eq_one_iff _).mp hu)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  let f : Fin (m + 1 - 1) → Fin (m + 1) := fun j ↦ i.succAbove (Fin.cast (Nat.add_sub_cancel m 1) j)
  have hf : Function.Injective f := (Fin.succAbove_right_injective).comp (Fin.cast_injective _)
  refine ⟨z ∘ f, fun j ↦ h_xj_in_o (f j), fun P hP ↦ ?_⟩
  obtain ⟨d, hd, P', hP'⟩ := exists_integer_scaling_of_rational_mv_poly P
  have p_ne_zero : P' ≠ 0 := by
    rintro rfl
    rw [map_zero] at hP'
    exact mul_ne_zero (by rw [Ne, C_eq_zero]; exact_mod_cast hd) hP hP'.symm
  have hc0 : rename f P' ≠ 0 := (map_ne_zero_iff _ (rename_injective f hf)).mpr p_ne_zero
  obtain ⟨h, hb⟩ := mv_polynomial_exists_decomposition (rename f P')
  have boolean_component_weight := (hO h).2.2 (rename f P') hb (rename_avoids_variable_divisibility (fun j ↦ Fin.succAbove_ne i _) hc0)
  have key : aeval z (rename f P') = ((d : ℚ) : K) * aeval (z ∘ f) P := by
    rw [aeval_rename, ← aeval_map_algebraMap ℚ (z ∘ f) P', hP', map_mul, aeval_C, eq_ratCast]
  rw [key, map_mul, nonzero_rational_valuation_one hQ (Int.cast_ne_zero.mpr hd), one_mul] at boolean_component_weight
  exact boolean_component_weight

end bounded_height_framework.height_bound_valuation_framework
