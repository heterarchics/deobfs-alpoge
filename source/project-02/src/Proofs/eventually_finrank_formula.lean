import Proofs.dedekind_ideal_order_bound
import Proofs.integral_closure_power
import Proofs.ideal_quotient_finite_dim

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle
open differential_operator_structure (order_gap_property)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ} {A : Subalgebra k k⸨X⸩}
  {j : K →ₐ[k] k⸨X⸩} {ι : A →ₐ[k] K}

theorem eventually_linear_plus_g {l : ℕ → ℕ} {g n D e : ℕ} {c : ℤ} (hn : 0 < n) (hc : ∀ m : ℕ, |(l m : ℤ) - m * n| ≤ c)
    (h₁ : ∀ m, m * e + 3 * g ≤ m * D → l m + g + m * e = m * D + 1) (h₂ : D ≤ e → ∀ m, l m ≤ 2 * g + 1) :
    ∀ᶠ m in atTop, l m + g = m * n + 1 := by
  have := Int.self_le_toNat c
  have hD : e < D := lt_of_not_ge fun h => by
    have := (abs_le.1 (hc (c.toNat + 2 * g + 2))).1
    have := h₂ h (c.toNat + 2 * g + 2)
    push_cast at *
    nlinarith
  have H : ∀ m, 3 * g ≤ m → l m + g + m * e = m * D + 1 := fun m hm => h₁ m (by nlinarith)
  obtain rfl : D = e + n := by
    have := abs_le.1 (hc (c.toNat + 3 * g + 2))
    have := H (c.toNat + 3 * g + 2) (by omega)
    zify at *
    refine le_antisymm (le_of_not_gt fun _ => ?_) (le_of_not_gt fun _ => ?_) <;> nlinarith
  filter_upwards [eventually_ge_atTop (3 * g)] with m hm
  have := H m hm
  rw [mul_add] at this
  omega

theorem eventually_finrank_formula [PerfectField k] (c : pair_with_step_bound) (s : power_condition) (i : dimension_formula_conjecture) (h : order_gap_property g A)
    (hn : IsIntegrallyClosed A) (hι : ∀ a, j (ι a) = a) (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) {φ : K}
    (hφ : Transcendental k φ) [FiniteDimensional k⟮φ⟯ K] :
    ∀ᶠ m in atTop, finrank k (integral_submodule_height_bound_conjectures_3 k φ m) + g = m * finrank k⟮φ⟯ K + 1 := by
  have := dedekind_domain_from_hypothesis c h hn
  have inj : Function.Injective ι := fun a b e => Subtype.ext (by rw [← hι, ← hι, e])
  obtain ⟨a, b, index_three, hab⟩ := hK φ
  have phi_is_nonzero : φ ≠ 0 := fun e => hφ (e ▸ isAlgebraic_zero)
  have exponential_size_bound : ι b ≠ 0 := (map_ne_zero_iff ι inj).2 index_three
  have a0 : a ≠ 0 := by rintro rfl; simp [phi_is_nonzero, exponential_size_bound] at hab
  obtain ⟨D, hD⟩ : ∃ D : ℕ, min a.1.order b.1.order = -D :=
    ⟨(-min a.1.order b.1.order).toNat, by have := h.1 _ a.2; omega⟩
  have combined_index_type_admissible_pair_data_bundle : (Ideal.span {a, b} : Ideal A) ≠ ⊥ := by simp [a0]
  let W (m d : ℕ) : Submodule k A := (Ideal.span {a, b} ^ m : Ideal A).restrictScalars k ⊓ step_three A d
  have hW (m d : ℕ) := i k g d A _ (W m d) h (pow_ne_zero m combined_index_type_admissible_pair_data_bundle) fun _ => Iff.rfl
  simp only [finrank_quotient_pow_ideal (fun _ => quotient_finite_dimensional c h) combined_index_type_admissible_pair_data_bundle] at hW
  have hL (m : ℕ) : finrank k (integral_submodule_height_bound_conjectures_3 k φ m) = finrank k (W m (m * D)) := by
    have measurable_bounded_implies_integrable_measurable_bounded_integra := pow_ne_zero m exponential_size_bound
    have ho : -((m * D : ℕ) : ℤ) = m * min a.1.order b.1.order := by simp [hD]
    rw [(Submodule.equivMapOfInjective (LinearMap.mulRight k (ι b ^ m)) (mul_left_injective₀ measurable_bounded_implies_integrable_measurable_bounded_integra) _).finrank_eq,
      (Submodule.equivMapOfInjective ι.toLinearMap inj _).finrank_eq]
    refine congrArg (fun U : Submodule k K => finrank k U) (le_antisymm ?_ ?_)
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨z, hz, hz', e⟩ := dedekind_ideal_order_bound h hι hK a0 index_three hab hf
      exact ⟨z, ⟨hz, ho.trans_le hz'⟩, e⟩
    · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      have e := div_mul_cancel₀ (ι z) measurable_bounded_implies_integrable_measurable_bounded_integra
      exact ⟨_, element_in_integral_closure_power c h hι hK a0 index_three hab hz (ho.symm.trans_le hz') e.symm, e⟩
  obtain ⟨r, hr⟩ := s k K φ hφ inferInstance
  refine eventually_linear_plus_g finrank_pos hr (fun m hm => hL m ▸ hW m _ hm) fun hD m => ?_
  have := hW m _ le_rfl
  have := (val_submodule_finite_dimensional c h (m * finrank k (A ⧸ Ideal.span {a, b}) + 3 * g)).1
  have : finrank k (W m (m * D)) ≤ finrank k (W m (m * finrank k (A ⧸ Ideal.span {a, b}) + 3 * g)) :=
    Submodule.finrank_mono (inf_le_inf_left _ fun f hf =>
      le_trans (by have := Nat.mul_le_mul_left m hD; omega) (mem_val_order_iff.1 hf))
  rw [hL]
  omega

end bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
