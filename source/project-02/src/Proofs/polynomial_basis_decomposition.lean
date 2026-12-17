import Proofs.linear_independence_aeval

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : integral_data k d}

private theorem polynomial_basis_decomposition_discriminant_fiber_algebra (hA : order_gap_property A γ) (hφ : leading_term_at_k k φ.1) {n : Fin k → ℕ}
    (hb : ∀ a, leading_term_at_k (n a) (b a).1) (hn : ∀ (j : ℕ) (z : A), leading_term_at_k j z.1 → ∃ a e, e * k + n a = j) (m : ℕ)
    (y : A) (hy : pole_bound_property (m - 1) y.1) : ∃ q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * b a := by
  classical
  induction m generalizing y with
  | zero => exact ⟨0, by simpa using hA.maps_to_zero y.2 (by simpa using hy)⟩
  | succ m ih =>
    replace hy : pole_bound_property m y.1 := hy.mono (by omega)
    by_cases hc : y.1.coeff (-m) = 0
    · exact ih y (hy.valuation_decrease hc)
    obtain ⟨a, e, he⟩ := hn m ((y.1.coeff (-m))⁻¹ • y) (by
      rw [subalgebra_smul_coe_hahn_series]
      exact ⟨by rw [HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc], hy.smul _⟩)
    have hz : leading_term_at_k m (φ ^ e * b a).1 := he ▸ (hφ.pow e).mul (hb a)
    obtain ⟨q, hq⟩ := ih (y - y.1.coeff (-m) • (φ ^ e * b a)) (by
      rw [Subalgebra.coe_sub, subalgebra_smul_coe_hahn_series]
      exact hz.has_finite_support_reduce hy)
    refine ⟨q + Pi.single a (C (y.1.coeff (-m)) * X ^ e), ?_⟩
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, ← hq]
    rw [Finset.sum_eq_single a (fun a' _ h => by simp [h]) (by simp)]
    simp [Algebra.smul_def, mul_assoc]

theorem existence_of_n_and_b (hA : order_gap_property A γ) (hk : 0 < k) (hφ : leading_term_at_k k φ.1) (hf : leading_term_at_k (k + 1) f.1) :
    ∃ (n : Fin k → ℕ) (b : Fin k → A), distinct_residues_monic_family n (fun a => (b a).1) ∧ dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b := by
  classical
  have hex : ∀ a : Fin k, ∃ n : ℕ, n % k = a ∧ ∃ y : A, leading_term_at_k n y.1 := fun a =>
    ⟨a * (k + 1), by rw [Nat.mul_succ, Nat.mul_add_mod', Nat.mod_eq_of_lt a.2], f ^ (a : ℕ), hf.pow a⟩
  choose b hb using fun a => (Nat.find_spec (hex a)).2
  have hn : ∀ a, Nat.find (hex a) % k = a := fun a => (Nat.find_spec (hex a)).1
  have hg : distinct_residues_monic_family (fun a => Nat.find (hex a)) fun a => (b a).1 :=
    ⟨hb, fun a a' h => Fin.ext ((hn a).symm.trans (Eq.trans h (hn a')))⟩
  refine ⟨_, b, hg, fun y => existsUnique_of_exists_of_unique ?_ fun q q' hq hq' => ?_⟩
  · obtain ⟨m, hm⟩ := valuation_exists_nat y.1
    refine polynomial_basis_decomposition_discriminant_fiber_algebra hA hφ hb (fun j z hz => ?_) (m + 1) y (hm.mono (by omega))
    let a : Fin k := ⟨j % k, Nat.mod_lt j hk⟩
    obtain ⟨e, he⟩ := (Nat.modEq_iff_dvd' (Nat.find_min' (hex a) ⟨rfl, z, hz⟩)).1 (hn a)
    have hle : Nat.find (hex a) ≤ j := Nat.find_min' (hex a) ⟨rfl, z, hz⟩
    exact ⟨a, e, by rw [mul_comm, ← he, Nat.sub_add_cancel hle]⟩
  · refine sub_eq_zero.1 (hg.maps_to_zero hφ ?_)
    have h := congrArg Subtype.val (hq.symm.trans hq')
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, aeval_coe_eq] at h
    simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
