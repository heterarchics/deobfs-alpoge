import Proofs.hahn_series_algebra

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {R : Type} [CommRing R] {k : ℕ}

structure distinct_residues_monic_family (n : Fin k → ℕ) (b : Fin k → R⸨X⸩) : Prop where
  monic : ∀ a, leading_term_at_k (n a) (b a)
  inj : ∀ a a', n a ≡ n a' [MOD k] → a = a'

variable {φ f : R⸨X⸩} {n : Fin k → ℕ} {b : Fin k → R⸨X⸩} {q : Fin k → R[X]} {m : ℤ}

private theorem aeval_sum_expansion_discriminant_fiber_algebra (φ : R⸨X⸩) (b : Fin k → R⸨X⸩) (q : Fin k → R[X]) (e : ℕ) :
    ∃ N, e < N ∧ ∑ a, aeval φ (q a) * b a =
      ∑ p ∈ Finset.univ ×ˢ Finset.range N, (q p.1).coeff p.2 • (φ ^ p.2 * b p.1) := by
  refine ⟨(Finset.univ.sup fun a => (q a).natDegree) + e + 1, by omega, ?_⟩
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => ?_
  have := Finset.le_sup (f := fun a => (q a).natDegree) ha
  rw [aeval_polynomial_finite_sum φ (n := (Finset.univ.sup fun a => (q a).natDegree) + e + 1) (by omega), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => smul_mul_right_hahn_series _ _ _

private theorem distinct_residues_monic_family.degree_index_injective (hb : distinct_residues_monic_family n b) :
    Function.Injective fun p : Fin k × ℕ => p.2 * k + n p.1 := by
  rintro ⟨a, e⟩ ⟨a', e'⟩ h
  simp only at h
  obtain rfl : a = a' := hb.inj a a' (by
    have := congrArg (· % k) h
    simpa only [Nat.ModEq, Nat.mul_add_mod_of_lt, Nat.mul_add_mod'] using this)
  rw [Nat.eq_of_mul_eq_mul_right a.pos (Nat.add_right_cancel h)]

theorem distinct_residues_monic_family.coeff_zero_below_vanishing_bound (hb : distinct_residues_monic_family n b) (hφ : leading_term_at_k k φ) (h : pole_bound_property m (∑ a, aeval φ (q a) * b a))
    {a : Fin k} {e : ℕ} (hm : m < (e * k + n a : ℕ)) : (q a).coeff e = 0 := by
  obtain ⟨N, hN, h'⟩ := aeval_sum_expansion_discriminant_fiber_algebra φ b q e
  rw [h'] at h
  exact finite_support_sum_implies_coeff_zero hb.degree_index_injective.injOn (fun p _ => (hφ.pow p.2).mul (hb.monic p.1)) h (a, e)
    (by simpa using hN) hm

theorem distinct_residues_monic_family.algHom_coeff_linear (hb : distinct_residues_monic_family n b) (hφ : leading_term_at_k k φ) {a : Fin k} {e : ℕ}
    (h : pole_bound_property (e * k + n a : ℕ) (∑ a, aeval φ (q a) * b a)) :
    (∑ a, aeval φ (q a) * b a).coeff (-(e * k + n a : ℕ)) = (q a).coeff e := by
  obtain ⟨N, hN, h'⟩ := aeval_sum_expansion_discriminant_fiber_algebra φ b q e
  rw [h']
  exact coeff_finset_sum_smul hb.degree_index_injective.injOn (fun p _ => (hφ.pow p.2).mul (hb.monic p.1)) (i := (a, e))
    (by simpa using hN) fun p _ hp => hb.coeff_zero_below_vanishing_bound hφ h (Int.ofNat_lt.2 hp)

theorem distinct_residues_monic_family.maps_to_zero (hb : distinct_residues_monic_family n b) (hφ : leading_term_at_k k φ) (h : ∑ a, aeval φ (q a) * b a = 0) : q = 0 := by
  ext a e
  exact hb.coeff_zero_below_vanishing_bound (m := -1) hφ (h ▸ pole_bound_property.zero_2) (by omega)

private theorem mul_succ_mod_cancel {a a' : Fin k} (h : a * (k + 1) ≡ a' * (k + 1) [MOD k]) : a = a' :=
  Fin.ext (by simpa only [Nat.ModEq, Nat.mul_succ, Nat.mul_add_mod', Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt a'.2]
    using h)

theorem coprime_powers_independent (hf : leading_term_at_k (k + 1) f) : distinct_residues_monic_family (fun j : Fin k => j * (k + 1)) fun j => f ^ (j : ℕ) :=
  ⟨fun j => hf.pow j, fun _ _ => mul_succ_mod_cancel⟩

theorem shifted_independence {l : ℕ} (hb : ∀ a : Fin k, leading_term_at_k (l + a) (b a)) : distinct_residues_monic_family (fun a : Fin k => l + a) b :=
  ⟨hb, fun a a' h => Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' l h) a.2 a'.2)⟩

def masked_perturbed_ratio_flat_main_constructions (p : configuration_type_transcendence_size_parameter_2 k) : ℕ := p.1.1 * k + p.1.2 * (k + 1)

theorem pair_to_nat_injective : Function.Injective (masked_perturbed_ratio_flat_main_constructions : configuration_type_transcendence_size_parameter_2 k → ℕ) := by
  rintro ⟨⟨i, j⟩, _⟩ ⟨⟨i', j'⟩, _⟩ h
  simp only [masked_perturbed_ratio_flat_main_constructions] at h
  obtain rfl : j = j' := mul_succ_mod_cancel (by
    have := congrArg (· % k) h
    simpa only [Nat.ModEq, Nat.mul_add_mod'] using this)
  obtain rfl : i = i' := Fin.ext (Nat.eq_of_mul_eq_mul_right j.pos (Nat.add_right_cancel h))
  rfl

theorem valuation_order_mul_pow_product (hφ : leading_term_at_k k φ) (hf : leading_term_at_k (k + 1) f) (p : configuration_type_transcendence_size_parameter_2 k) :
    leading_term_at_k (masked_perturbed_ratio_flat_main_constructions p) (φ ^ (p.1.1 : ℕ) * f ^ (p.1.2 : ℕ)) :=
  (hφ.pow _).mul (hf.pow _)

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
