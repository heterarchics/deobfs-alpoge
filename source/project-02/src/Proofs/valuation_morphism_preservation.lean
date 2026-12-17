import Proofs.valuation_ring_membership_2

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

theorem extension_data_valuation_ring_integral_closure.valuation_preservation_under_morphism (D : extension_data_valuation_ring_integral_closure F K g) (cl : frame_element_transcendence) (pl : main_hypotheses_bundle_main_approximation_theorem) (m_theorem : analytic_extension_into_cone) (on : surjective_pair_condition)
    (j : K →ₐ[F] F⸨X⸩) (hj : D.finite_generation_condition j) (j' : D.L →ₐ[D.κ] D.κ⸨X⸩) (s u : D.ring D.φ.1)
    (complex_sign_to_zmod2 : ∀ f : D.ring D.φ.1, 0 ≤ (j' (D.subgroup_map f)).order ∧
      ∃ c : D.O, (j f).coeff 0 = c ∧ (j' (D.subgroup_map f)).coeff 0 = D.τ c)
    (hs : 0 < (j' (D.subgroup_map s)).order) (hu : (j' (D.subgroup_map u)).coeff 0 ≠ 0)
    (gauss_valuation_on_polynomials : ∀ f ∈ D.ring D.φ.1, (j f).coeff 0 = 0 → u * f / s ∈ D.ring D.φ.1) (f : D.V) (hf : field_membership_via_valuation_subring j f.1) :
    field_membership_via_valuation_subring j' (D.ρ f) := by
  rintro P hκ ⟨y, h_y_exists_8, hy⟩
  have clear : ∀ ψ v : D.V, ψ.1 ∈ ({D.φ.1, D.φ.1⁻¹} : Set K) → v.1 ∈ D.ring ψ.1 →
      (0 ≤ (j ψ).order → (j v).coeff 0 = 0) → D.ρ ψ ∈ P → P.valuation (D.ρ v) = 1 → D.ρ f ∈ P := by
    intro ψ v hψ frame_derivative_formula cons_le_sum_pairs hP h1
    obtain ⟨d, hd⟩ := D.power_of_linear_factor_in_subalgebra pl m_theorem j hj.1 hψ frame_derivative_formula cons_le_sum_pairs f.2 hf
    have h := D.valuation_subring_closure_adjoin_valuation_ring_extension P hκ (f := v ^ d * f) hP hd
    rwa [← P.valuation_le_one_iff, map_mul, map_pow, map_mul, map_pow, h1, one_pow, one_mul,
      P.valuation_le_one_iff] at h
  have hconst : ∀ a, P.valuation (algebraMap D.κ D.L a) ≤ 1 := fun a => (P.valuation_le_one_iff _).2 (hκ a)
  by_cases hφ : D.ρ D.φ ∈ P
  · by_contra hfP
    have split : ∀ a : D.ring D.φ.1, ∃ b : D.ring D.φ.1, (j b).coeff 0 = 0 ∧
        D.subgroup_map a = D.subgroup_map b + algebraMap D.κ D.L ((j' (D.subgroup_map a)).coeff 0) := fun a => by
      obtain ⟨-, c, hc, hc'⟩ := complex_sign_to_zmod2 a
      refine ⟨a - ⟨_, (D.ring_contains_psi_and_O _).2 c⟩, ?_, ?_⟩
      · rw [AddSubgroupClass.coe_sub, map_sub, HahnSeries.coeff_sub, hc, (algebra_map_mem_valuation_ring_and_residue j _).2, sub_self]
      · rw [hc', D.tau_commutes_with_rho, map_sub]
        exact (sub_add_cancel _ _).symm
    have small : ∀ b : D.ring D.φ.1, (j b).coeff 0 = 0 → P.valuation (D.subgroup_map b) < 1 := fun b hb =>
      ((P.valuation_le_one_iff _).2 (D.valuation_subring_closure_adjoin_valuation_ring_extension P hκ (f := D.hahn_series_algebra_map_eventual_arithmetic_properties b) hφ b.2)).lt_of_ne fun h =>
        hfP (clear D.φ (D.hahn_series_algebra_map_eventual_arithmetic_properties b) (Or.inl rfl) b.2 (fun _ => hb) hφ h)
    have hy0 : y ≠ 0 := fun h => by simp [h] at hy
    have hs0 : D.subgroup_map s ≠ 0 := fun h => by simp [h] at hs
    have hs1 : (s : K) ≠ 0 := fun h => hs0 (by rw [show s = 0 from Subtype.ext h, map_zero])
    have hyi : 0 < (j' y⁻¹).order := by rw [order_neg_of_inverse_valuation_ring_integral_closure]; omega
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hb, hab⟩ := valuation_ring_fraction_representation j' D.subgroup_map.range
      (by rintro _ ⟨a, rfl⟩; exact (complex_sign_to_zmod2 a).1) (fun y => by
        obtain ⟨a, b, hb, h⟩ := (D.is_dedekind_and_fraction_field cl m_theorem on).2 y
        exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hb, h⟩) hs ⟨u, rfl⟩ hu (by
        rintro _ ⟨a, rfl⟩ ha
        obtain ⟨b, hb, hab⟩ := split a
        refine ⟨⟨_, gauss_valuation_on_polynomials b b.2 hb⟩, ?_⟩
        rw [hab, ha, map_zero, add_zero, eq_div_iff hs0, ← map_mul, ← map_mul]
        exact congrArg _ (Subtype.ext (div_mul_cancel₀ _ hs1))) hyi.le
    have corollary_Q : D.subgroup_map b ≠ 0 := fun h => by simp [h] at hb
    rw [eq_div_iff corollary_Q] at hab
    have ha : (j' (D.subgroup_map a)).coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_order <| by
      rw [← hab, order_multiplicative_valuation_ring_integral_closure j' (inv_ne_zero hy0) corollary_Q]
      linarith [(complex_sign_to_zmod2 b).1]
    obtain ⟨a', ha', h_idempotent_6⟩ := split a
    obtain ⟨b', hb', h_place_height_2⟩ := split b
    have h1 : P.valuation (algebraMap D.κ D.L ((j' (D.subgroup_map b)).coeff 0)) = 1 := (hconst _).antisymm <| by
      have h := hconst ((j' (D.subgroup_map b)).coeff 0)⁻¹
      rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using hb))] at h
    have h2 : P.valuation (D.subgroup_map b) = 1 := by
      rw [h_place_height_2, Valuation.map_add_eq_of_lt_right _ (h1 ▸ small b' hb'), h1]
    have h3 := small a' ha'
    rw [ha, map_zero, add_zero] at h_idempotent_6
    rw [← h_idempotent_6, ← hab, map_mul, h2, mul_one, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using hy0))] at h3
    exact h3.not_ge ((P.valuation_le_one_iff _).2 h_y_exists_8)
  · have hlt : P.valuation (D.ρ D.one_inv_x) < 1 := by
      rw [D.range_closed_under_inverse_quadratic_adjoin_valuation, map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (P.valuation_le_one_iff _).1 hφ))
    have phi_bound : D.φ.1 ≠ 0 := fun h => by simpa [h] using D.valuation_phi_equals_one
    refine clear D.one_inv_x (1 - D.const ⟨_, hj.2.2⟩ * D.one_inv_x) (Or.inr rfl)
      (sub_mem (one_mem _) (mul_mem ((D.ring_contains_psi_and_O _).2 ⟨_, hj.2.2⟩) (D.ring_contains_psi_and_O _).1)) (fun h => ?_)
      ((P.valuation_le_one_iff _).1 hlt.le) (by
        rw [map_sub, map_one, map_mul, ← D.tau_commutes_with_rho, Valuation.map_one_sub_of_lt]
        rw [map_mul]
        exact (mul_le_of_le_one_left' (hconst _)).trans_lt hlt)
    change (j (1 - algebraMap F K ((j D.φ.1).coeff 0) * D.one_inv_x)).coeff 0 = 0
    rw [map_sub, map_mul, HahnSeries.coeff_sub, witt_vector_mul_coeff_zero (order_of_algebra_map_is_zero j _).ge h, (algebra_map_mem_valuation_ring_and_residue j _).2,
      ← witt_vector_mul_coeff_zero hj.2.1 h, ← map_mul, show D.φ.1 * D.one_inv_x = 1 from mul_inv_cancel₀ phi_bound, sub_self]

end bounded_height_framework.height_bound_conjectures_2.Field
