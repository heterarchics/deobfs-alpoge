import Proofs.linear_independence_aeval

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem coefficient_uniqueness {R : Type} [CommRing R] {k : ℕ} {φ f : R⸨X⸩} (hφ : leading_term_at_k k φ) (hf : leading_term_at_k (k + 1) f) :
    ∃ e : configuration_type_transcendence_size_parameter_2 k → R, ∀ (ρ : R →+* ℂ) (A : Subalgebra ℂ ℂ⸨X⸩) (φ' f' : A) (c : configuration_type_transcendence_size_parameter_2 k → ℂ), φ'.1 = φ.map ρ →
      f'.1 = f.map ρ → denominator_2 c φ' f' = 0 → c = ρ ∘ e := by
  obtain ⟨e, he⟩ := exists_coefficient_adjustment (s := Finset.univ) pair_to_nat_injective.injOn
    (fun p _ => valuation_order_mul_pow_product hφ hf p) (f ^ k - φ ^ (k + 1))
  refine ⟨e, fun ρ A φ' f' c h₁ h₂ h₃ => funext fun p => (sub_eq_zero.1 ?_).symm⟩
  have h₄ := (coe_hahn_series c φ' f').symm.trans (congrArg Subtype.val h₃)
  rw [h₁, h₂] at h₄
  refine coeff_vanishing_implies_coeff_zero (s := Finset.univ) (m := -1) (c := fun p => (ρ ∘ e) p - c p) pair_to_nat_injective.injOn
    (fun p _ => valuation_order_mul_pow_product (hφ.map ρ) (hf.map ρ) p) (fun q hq _ => ?_) p (Finset.mem_univ p) (by omega)
  have h₅ : ∑ j : configuration_type_transcendence_size_parameter_2 k, ((ρ ∘ e) j - c j) • (φ.map ρ ^ (j.1.1 : ℕ) * f.map ρ ^ (j.1.2 : ℕ)) =
      map_data ρ (f ^ k - φ ^ (k + 1) + ∑ j : configuration_type_transcendence_size_parameter_2 k, e j • (φ ^ (j.1.1 : ℕ) * f ^ (j.1.2 : ℕ))) := by
    simp only [map_add, map_sub, map_sum, hahn_series_map_ring_hom_smul, map_mul, map_pow, sub_smul, Finset.sum_sub_distrib,
      Function.comp_apply]
    simp only [hahn_series_map_ring_hom_apply_hahn_series_integralize]
    rw [eq_neg_of_add_eq_zero_left h₄]
    abel
  rw [h₅, hahn_series_map_ring_hom_apply_hahn_series_integralize, HahnSeries.map_coeff, he q hq, map_zero]

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
