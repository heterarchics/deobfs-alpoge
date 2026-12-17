import Proofs.pth_power_sum_form

section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] [Fact p.Prime] in
private theorem derivation_pth_power_vanishes_char_p_frobenius_coefficients (D : Derivation k F F) (c : F) : D (c ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] [Algebra k F] in
private theorem nat_cast_pth_power_eq_self (n : ℕ) : (n : F) ^ p = n := by
  have h := map_natCast (frobenius F p) n
  rwa [frobenius_def] at h

omit [Fact p.Prime] in
private theorem formal_derivative_monomial_char_p_frobenius_coefficients (hx : transcendental_separable_char_p_frobenius_coefficients k x) (c : F) (n : ℕ) :
    dual_derivation k x (c ^ p * x ^ n) = c ^ p * ((n : F) * x ^ (n - 1)) := by
  rw [Derivation.leibniz, derivation_pth_power_vanishes_char_p_frobenius_coefficients p (dual_derivation k x) c, Derivation.leibniz_pow,
    derivation_at_smooth_point_evaluates_to_one hx]
  simp [smul_eq_mul, nsmul_eq_mul]

private theorem hasse_derivative_top_coefficient (hx : transcendental_separable_char_p_frobenius_coefficients k x) {h : F} (c : Fin p → F)
    (hc : h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ)) :
    artin_schreier_root_char_p_frobenius_coefficients p x h = c ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ := by
  have hu := unique_pth_power_sum_representation p hx h
  unfold artin_schreier_root_char_p_frobenius_coefficients artin_schreier_unique_roots
  simp only [hu, ↓reduceDIte]
  rw [hu.unique hu.exists.choose_spec hc]

private theorem hasse_derivative_zero (hx : transcendental_separable_char_p_frobenius_coefficients k x) : artin_schreier_root_char_p_frobenius_coefficients p x 0 = 0 := by
  have h := as_map_additive p hx 0 0
  rw [add_zero] at h
  exact (left_eq_add.mp h)

private theorem hasse_derivative_additive (hx : transcendental_separable_char_p_frobenius_coefficients k x) {ι : Type} (s : Finset ι) (f : ι → F) :
    artin_schreier_root_char_p_frobenius_coefficients p x (∑ i ∈ s, f i) = ∑ i ∈ s, artin_schreier_root_char_p_frobenius_coefficients p x (f i) :=
  map_sum (AddMonoidHom.mk' (artin_schreier_root_char_p_frobenius_coefficients p x) (as_map_additive p hx)) f s

private theorem hasse_derivative_natural_scalar (hx : transcendental_separable_char_p_frobenius_coefficients k x) (n : ℕ) (h : F) :
    artin_schreier_root_char_p_frobenius_coefficients p x (n * h) = n * artin_schreier_root_char_p_frobenius_coefficients p x h := by
  conv_lhs => rw [← nat_cast_pth_power_eq_self p n]
  exact as_map_frobenius_mul p hx _ h

private theorem hasse_derivative_low_monomial_vanishes (hx : transcendental_separable_char_p_frobenius_coefficients k x) {m : ℕ} (hm : m < p - 1) :
    artin_schreier_root_char_p_frobenius_coefficients p x (x ^ m) = 0 := by
  have hmp : m < p := by omega
  rw [hasse_derivative_top_coefficient p hx (fun i => if (i : ℕ) = m then 1 else 0)]
  · simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    omega
  · rw [Finset.sum_eq_single ⟨m, hmp⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ m := fun h => hb (Fin.ext h)
      simp [this, (Fact.out : p.Prime).ne_zero]
    · simp

theorem hasse_derivative_of_formal_derivative_zero (hx : transcendental_separable_char_p_frobenius_coefficients k x) (u : F) : artin_schreier_root_char_p_frobenius_coefficients p x (dual_derivation k x u) = 0 := by
  obtain ⟨c, hc, -⟩ := unique_pth_power_sum_representation p hx u
  rw [hc, map_sum, hasse_derivative_additive p hx]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [formal_derivative_monomial_char_p_frobenius_coefficients p hx, as_map_frobenius_mul p hx, hasse_derivative_natural_scalar p hx]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · simp [h0]
  · rw [hasse_derivative_low_monomial_vanishes p hx (by omega), mul_zero, mul_zero]

private theorem hasse_derivative_of_scaled_formal_derivative_zero (hx : transcendental_separable_char_p_frobenius_coefficients k x) (u : F) {i : ℕ} (hi : i < p - 1) :
    artin_schreier_root_char_p_frobenius_coefficients p x (u ^ i * dual_derivation k x u) = 0 := by
  have kernel_nonzero : ((i + 1 : ℕ) : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega)
  have key : ((i + 1 : ℕ) : F) * (u ^ i * dual_derivation k x u) = dual_derivation k x (u ^ (i + 1)) := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
  have := congrArg (artin_schreier_root_char_p_frobenius_coefficients p x) key
  rw [hasse_derivative_natural_scalar p hx, hasse_derivative_of_formal_derivative_zero p hx] at this
  exact (mul_eq_zero.mp this).resolve_left kernel_nonzero

variable (k) in
private def hasse_derivative_composite (x f : F) : F := artin_schreier_root_char_p_frobenius_coefficients p x (f ^ (p - 1) * dual_derivation k x f)

private theorem hasse_derivative_composite_leviv (hx : transcendental_separable_char_p_frobenius_coefficients k x) (f g : F) :
    hasse_derivative_composite k p x (f * g) = f * hasse_derivative_composite k p x g + g * hasse_derivative_composite k p x f := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 :=
    ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).pos).symm⟩
  have e : (f * g) ^ (p - 1) * dual_derivation k x (f * g) =
      f ^ p * (g ^ (p - 1) * dual_derivation k x g) + g ^ p * (f ^ (p - 1) * dual_derivation k x f) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hq, Nat.add_sub_cancel]
    ring
  simp only [hasse_derivative_composite]
  rw [e, as_map_additive p hx, as_map_frobenius_mul p hx, as_map_frobenius_mul p hx]

private theorem hasse_derivative_composite_one_plus_u (hx : transcendental_separable_char_p_frobenius_coefficients k x) (u : F) :
    hasse_derivative_composite k p x (1 + u) = hasse_derivative_composite k p x u := by
  simp only [hasse_derivative_composite]
  rw [map_add, Derivation.map_one_eq_zero, zero_add, add_comm, add_pow, Finset.sum_mul,
    hasse_derivative_additive p hx, Finset.sum_eq_single (p - 1)]
  · simp
  · intro b hb kernel_nonzero
    have hb' : b < p - 1 := by
      rw [Finset.mem_range] at hb
      omega
    have e : u ^ b * 1 ^ (p - 1 - b) * ((p - 1).choose b : F) * dual_derivation k x u =
        ((p - 1).choose b : F) * (u ^ b * dual_derivation k x u) := by ring
    rw [e, hasse_derivative_natural_scalar p hx, hasse_derivative_of_scaled_formal_derivative_zero p hx u hb', mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

private theorem derivation_additivity (hx : transcendental_separable_char_p_frobenius_coefficients k x) (f g : F) :
    hasse_derivative_composite k p x (f + g) = hasse_derivative_composite k p x f + hasse_derivative_composite k p x g := by
  by_cases hf : f = 0
  · subst hf
    simp [hasse_derivative_composite, hasse_derivative_zero p hx]
  · have e : f + g = f * (1 + g / f) := by field_simp
    have e2 : g = f * (g / f) := by field_simp
    rw [e, hasse_derivative_composite_leviv p hx, hasse_derivative_composite_one_plus_u            p hx]
    conv_rhs => rw [e2, hasse_derivative_composite_leviv p hx]
    ring

private def mk_derivation_char_p_frobenius_coefficients (hx : transcendental_separable_char_p_frobenius_coefficients k x) : Derivation k F F :=
  Derivation.mk'
    { toFun := hasse_derivative_composite k p x
      map_add' := derivation_additivity p hx
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [hasse_derivative_composite_leviv p hx]
        simp [hasse_derivative_composite, Derivation.map_algebraMap, hasse_derivative_zero p hx] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      exact hasse_derivative_composite_leviv p hx f g

private theorem frobenius_twisted_power_identity (hx : transcendental_separable_char_p_frobenius_coefficients k x) (t : F) :
    artin_schreier_root_char_p_frobenius_coefficients p x (t ^ (p - 1) * dual_derivation k x t) = dual_derivation k x t := by
  have h := congrArg (fun d : Derivation k F F => d t)
    (derivation_decomposition_at_smooth_point hx (mk_derivation_char_p_frobenius_coefficients p hx))
  have h1 : mk_derivation_char_p_frobenius_coefficients p hx x = 1 := by
    change artin_schreier_root_char_p_frobenius_coefficients p x (x ^ (p - 1) * dual_derivation k x x) = 1
    rw [derivation_at_smooth_point_evaluates_to_one hx, mul_one, as_map_x_pow_p_minus_one p hx]
  simp only [h1, one_smul] at h
  exact h

theorem frobenius_mul_twisted {t : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (ht : transcendental_separable_char_p_frobenius_coefficients k t) (h : F) :
    artin_schreier_root_char_p_frobenius_coefficients p x (h * dual_derivation k x t) = artin_schreier_root_char_p_frobenius_coefficients p t h * dual_derivation k x t := by
  obtain ⟨c, hc, -⟩ := unique_pth_power_sum_representation p ht h
  rw [hasse_derivative_top_coefficient p ht c hc, hc, Finset.sum_mul, hasse_derivative_additive p hx,
    Finset.sum_eq_single ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩]
  · rw [mul_assoc, as_map_frobenius_mul p hx, frobenius_twisted_power_identity p hx]
  · intro i _ hi
    have hi' : (i : ℕ) < p - 1 := by
      have h1 := i.2
      have h2 : (i : ℕ) ≠ p - 1 := fun e => hi (Fin.ext e)
      omega
    rw [mul_assoc, as_map_frobenius_mul p hx, hasse_derivative_of_scaled_formal_derivative_zero p hx t hi', mul_zero]
  · simp

theorem frobenius_kernel_characterization (hx : transcendental_separable_char_p_frobenius_coefficients k x) (h : F) :
    artin_schreier_root_char_p_frobenius_coefficients p x h = 0 ↔ ∃ u : F, h = dual_derivation k x u := by
  refine ⟨fun h0 => ?_, fun ⟨u, hu⟩ => hu ▸ hasse_derivative_of_formal_derivative_zero p hx u⟩
  have hlt : p - 1 < p := Nat.sub_lt (Fact.out : p.Prime).pos one_pos
  obtain ⟨c, hc, -⟩ := unique_pth_power_sum_representation p hx h
  have hc0 : c ⟨p - 1, hlt⟩ = 0 := by rw [← hasse_derivative_top_coefficient p hx c hc]; exact h0
  refine ⟨∑ i : Fin p, (c i * (((i : ℕ) + 1 : ℕ) : F)⁻¹) ^ p * x ^ ((i : ℕ) + 1), ?_⟩
  rw [hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [formal_derivative_monomial_char_p_frobenius_coefficients p hx, Nat.add_sub_cancel, mul_pow, inv_pow, nat_cast_pth_power_eq_self p]
  by_cases hi : (i : ℕ) = p - 1
  · have : i = ⟨p - 1, hlt⟩ := Fin.ext hi
    rw [this, hc0]
    simp [(Fact.out : p.Prime).ne_zero]
  · have kernel_nonzero : (((i : ℕ) + 1 : ℕ) : F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff F p]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by have := i.2; omega)
    field_simp

end multivariate_polynomial_homogeneous.valuation_trace_derivations
