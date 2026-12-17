module
public import Proofs.linear_recurrence_solution

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

private lemma aevalAeval_expand {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (x y : A)
    (p : R[X][Y]) {m : ℕ} (hm : p.natDegree ≤ m) :
    aevalAeval x y p = ∑ i ∈ Finset.range (m + 1), aeval x (p.coeff i) * y ^ i := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hm)]
  simp [map_sum, map_mul, map_pow]

private lemma monic_poly_root_power_expression {T k K : Type} [CommRing T] [Field k] [Field K] [Algebra k K]
    {n : ℕ} (P : T[X][Y]) (h1 : P.coeff n = 1) (hd : P.natDegree ≤ n) (ev : T →+* k) (t u : K)
    (hu : aevalAeval t u (P.map (mapRingHom ev)) = 0) :
    u ^ n = ∑ i ∈ Finset.range n, algebraMap k⟮t⟯ K
      (((aeval (AdjoinSimple.gen k t)).toRingHom.comp (mapRingHom ev)) (-P.coeff i)) * u ^ i := by
  rw [aevalAeval_expand t u _ ((natDegree_map_le).trans hd), Finset.sum_range_succ] at hu
  simp only [coeff_map, h1, map_one, one_mul] at hu
  rw [eq_neg_of_add_eq_zero_right hu, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

variable {T κ : Type} [CommRing T] [Fintype κ] {n N : ℕ} {χ : κ → T[X][Y]}
  {τ : (κ → Fin N) → T[X]}

theorem trace_product_formula_linear_recurrence_and_polynomial_bounds_3 (Ψ : filtered_ring_structure_linear_recurrence_and_polynomial_bounds T[X]) (hn : n ≤ N) {c₀ c₁ : ℤ} (hc : 0 ≤ c₀)
    (hχ₁ : ∀ c, (χ c).coeff n = 1) (nat_degree_le_n : ∀ c, (χ c).natDegree ≤ n)
    (hχ : ∀ c, ∀ i < n, (χ c).coeff i ∈ Ψ.F c₀ 0) (hτ : ∀ γ, τ γ ∈ Ψ.F c₁ 0) (β : κ → ℕ) :
    ∃ Q ∈ Ψ.F (c₁ + c₀ * (∑ c, β c : ℕ)) 0,
      ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (ev : T →+* k) (t : K) (u : κ → K),
        (∀ c, aevalAeval t (u c) ((χ c).map (mapRingHom ev)) = 0) →
        (∀ γ : κ → Fin N, Algebra.trace k⟮t⟯ K (∏ c, u c ^ (γ c : ℕ)) =
          aeval (AdjoinSimple.gen k t) ((τ γ).map ev)) →
        Algebra.trace k⟮t⟯ K (∏ c, u c ^ β c) = aeval (AdjoinSimple.gen k t) (Q.map ev) := by
  classical
  let τ₀ : (κ → ℕ) → T[X] := fun β => if h : ∀ a, β a < N then τ (fun a => ⟨β a, h a⟩) else 0
  obtain ⟨Q, hQ, h_comap_eq_6⟩ := recurrence_universal_solution Ψ hc (χ := fun a i => -(χ a).coeff i)
    (fun a i hi => neg_mem (hχ a i hi)) (τ₀ := τ₀)
    (fun β _ => by
      simp only [τ₀]
      split_ifs
      exacts [hτ _, zero_mem _])
  refine ⟨Q β, hQ β, ?_⟩
  intro k K _ _ _ ev t u hu pred_trace
  exact h_comap_eq_6 k⟮t⟯ ((aeval (AdjoinSimple.gen k t)).toRingHom.comp (mapRingHom ev))
    (fun β => Algebra.trace k⟮t⟯ K (∏ a, u a ^ β a))
    (trace_satisfies_recurrence (Algebra.trace k⟮t⟯ K)
      fun a => monic_poly_root_power_expression (χ a) (hχ₁ a) (nat_degree_le_n a) ev t (u a) (hu a))
    (fun β hβ => by
      have hN : ∀ a, β a < N := fun a => (hβ a).trans_le hn
      have h0 : τ₀ β = τ fun a => ⟨β a, hN a⟩ := by simp [τ₀, hN]
      rw [h0]
      exact pred_trace fun a => ⟨β a, hN a⟩) β

theorem trace_product_formula_univariate (Φ : filtered_ring_structure_linear_recurrence_and_polynomial_bounds T) (hn : n ≤ N)
    (hχ₁ : ∀ c, (χ c).coeff n = 1) (nat_degree_le_n : ∀ c, (χ c).natDegree ≤ n)
    (hχ : ∀ c, ∀ i < n, ∀ e, ((χ c).coeff i).coeff e ∈ Φ.F 1 0)
    (hτ : ∀ γ e, (τ γ).coeff e ∈ Φ.F 1 0) (β : κ → ℕ) :
    ∃ Q : T[X], (∀ e, Q.coeff e ∈ Φ.F ((∑ c, β c : ℕ) + 1) 0) ∧
      ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (ev : T →+* k) (t : K) (u : κ → K),
        (∀ c, aevalAeval t (u c) ((χ c).map (mapRingHom ev)) = 0) →
        (∀ γ : κ → Fin N, Algebra.trace k⟮t⟯ K (∏ c, u c ^ (γ c : ℕ)) =
          aeval (AdjoinSimple.gen k t) ((τ γ).map ev)) →
        Algebra.trace k⟮t⟯ K (∏ c, u c ^ β c) = aeval (AdjoinSimple.gen k t) (Q.map ev) := by
  obtain ⟨Q, hQ, h_comap_eq_6⟩ := trace_product_formula_linear_recurrence_and_polynomial_bounds_3 (Φ.polynomial_filtration 0) hn zero_le_one hχ₁ nat_degree_le_n
    (fun c i hi => Φ.polynomial_filtration_iff.mpr fun e => by simpa using hχ c i hi e)
    (fun γ => Φ.polynomial_filtration_iff.mpr fun e => by simpa using hτ γ e) β
  refine ⟨Q, fun e => ?_, h_comap_eq_6⟩
  have h := Φ.polynomial_filtration_iff.mp hQ e
  simpa [add_comm] using h

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
