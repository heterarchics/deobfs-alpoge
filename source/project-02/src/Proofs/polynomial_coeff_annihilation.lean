import Proofs.linear_independence_aeval

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ f : A} {b : Fin k → A}

theorem coeff_uniqueness (hφ : leading_term_at_k k φ.1) (hf : leading_term_at_k (k + 1) f.1) {c c' : configuration_type_transcendence_size_parameter_2 k → ℂ} (h : denominator_2 c φ f = 0)
    (h' : denominator_2 c' φ f = 0) : c = c' := by
  have e := congrArg Subtype.val (h.trans h'.symm)
  rw [coe_hahn_series, coe_hahn_series, add_right_inj, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e
  simp only [← sub_smul] at e
  exact funext fun p => sub_eq_zero.1 (linear_independence_of_finite_support pair_to_nat_injective.injOn
    (fun p _ => valuation_order_mul_pow_product hφ hf p) e p (Finset.mem_univ p))

private theorem dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.exists_polynomial_annihilation (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) (f : A) :
    ∃ q : Fin k → ℂ[X], f ^ k + ∑ j, aeval φ (q j) * f ^ (j : ℕ) = 0 := by
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin k) (Fin k) ℂ[X], ∀ a, f * b a = ∑ a', aeval φ (N a a') * b a' := by
    choose N hN using fun a => (hb (f * b a)).exists
    exact ⟨Matrix.of N, hN⟩
  let σ : ℂ[X][X] →+* A := eval₂RingHom (aeval φ : ℂ[X] →ₐ[ℂ] A) f
  have corollary_Q : b ≠ 0 := by
    rintro rfl
    obtain ⟨q, hq⟩ := (hb 1).exists
    simp at hq
  have det_bound_divisibility : (σ.mapMatrix N.charmatrix).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨b, corollary_Q, funext fun a => ?_⟩
    have e : ∀ a', σ (N.charmatrix a a') = (if a = a' then f else 0) - aeval φ (N a a') := fun a' => by
      rw [Matrix.charmatrix_apply, Matrix.diagonal_apply, map_sub, apply_ite σ]
      simp [σ]
    simp [Matrix.mulVec, dotProduct, e, sub_mul, ← hN]
  have hd : N.charpoly.natDegree = k := by simp
  refine ⟨fun j => N.charpoly.coeff j, ?_⟩
  rw [← RingHom.map_det, ← Matrix.charpoly, N.charpoly_monic.as_sum, hd, Finset.sum_range] at det_bound_divisibility
  simpa [σ, eval₂_finsetSum] using det_bound_divisibility

private theorem coeff_sum_reindex (φ f : ℂ⸨X⸩) {q : Fin k → ℂ[X]}
    (hq : ∀ (j : Fin k) (e : ℕ), k * (k + 1) ≤ e * k + j * (k + 1) → (q j).coeff e = 0) :
    ∑ p : configuration_type_transcendence_size_parameter_2 k, (q p.1.2).coeff p.1.1 • (φ ^ (p.1.1 : ℕ) * f ^ (p.1.2 : ℕ)) = ∑ j, aeval φ (q j) * f ^ (j : ℕ) := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin (k + 1) × Fin k => p.1 * k + p.2 * (k + 1) < k * (k + 1))
    (by simp) fun p => (q p.2).coeff p.1 • (φ ^ (p.1 : ℕ) * f ^ (p.2 : ℕ)), Finset.sum_filter_of_ne,
    Fintype.sum_prod_type_right]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hd : (q j).natDegree ≤ k := natDegree_le_iff_coeff_eq_zero.2 fun e he => hq j e (by nlinarith)
    rw [aeval_polynomial_finite_sum φ (Nat.lt_succ_of_le hd), Finset.sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (smul_mul_right_hahn_series _ _ _).symm
  · intro p _ hp
    by_contra h
    exact hp (by rw [hq p.2 p.1 (not_lt.1 h), zero_smul])

theorem dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.exists_coeff_annihilation (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) (hk : 0 < k) (hφ : leading_term_at_k k φ.1) (hf : leading_term_at_k (k + 1) f.1) :
    ∃ c : configuration_type_transcendence_size_parameter_2 k → ℂ, denominator_2 c φ f = 0 := by
  obtain ⟨q, hq⟩ := hb.exists_polynomial_annihilation f
  let q' : Fin k → ℂ[X] := fun j => q j + if j = ⟨0, hk⟩ then X ^ (k + 1) else 0
  have e : ∑ j, aeval φ.1 (q' j) * f.1 ^ (j : ℕ) = φ.1 ^ (k + 1) - f.1 ^ k := by
    have e' := congrArg Subtype.val hq
    simp only [Subalgebra.coe_add, Subalgebra.coe_pow, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul,
      aeval_coe_eq, Subalgebra.coe_zero] at e'
    simp only [q', map_add, add_mul, Finset.sum_add_distrib, apply_ite (aeval φ.1),
      map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_pow, aeval_X, pow_zero, mul_one]
    linear_combination e'
  have hp : pole_bound_property ((k * (k + 1) : ℕ) - 1) (∑ j, aeval φ.1 (q' j) * f.1 ^ (j : ℕ)) := by
    have h₁ : leading_term_at_k (k * (k + 1)) (φ.1 ^ (k + 1)) := mul_comm k (k + 1) ▸ hφ.pow (k + 1)
    simpa only [e, h₁.1, one_smul] using (hf.pow k).has_finite_support_reduce h₁.unit_series_implies_valuation
  refine ⟨fun p => (q' p.1.2).coeff p.1.1, Subtype.ext ?_⟩
  rw [coe_hahn_series, coeff_sum_reindex (q := q') _ _ fun j e h => (coprime_powers_independent hf).coeff_zero_below_vanishing_bound hφ hp (by omega), e]
  simp

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
