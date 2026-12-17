import Proofs.modular_form_axioms

namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open CategoryTheory AlgebraicGeometry derivation_interpolation_data geometric_setup_field_extension_valuation

theorem five_hypothesis_implication_holds : five_hypothesis_implication_modular_axioms_implications := by
  intro b _ R p k Φ
  obtain ⟨ν, U, P, a, hU, h⟩ := R Φ
  refine ⟨ν, U, P, hU, fun j => ⟨(h j).1, fun m hm => ?_⟩⟩
  obtain ⟨-, le, u, c⟩ := h j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
  have r : ∀ z ∈ U j, ∀ s, (P j).ι s ∈ stalk_image_subring z := fun z hz s => ((b.val_ring_axioms Φ.X).2.2 _ (P j).mem s z (le hz)).1
  have key : ∀ η, ∀ z ∈ U j, η / (Φ.log_of_bounded z ^ (m + 1) * Φ.f z) ∈ stalk_image_subring z →
      η * (P j).ι (a j) ^ m / (P j).e ^ (m + 1) ∈ stalk_image_subring z := fun η z hz H => by
    have v := (P j).unit z (le hz)
    obtain ⟨e0, c0⟩ := div_ne_zero_iff.1 v.1
    have pair_zero_eq_encode_decode_state := (div_ne_zero_iff.1 (u z hz).1).2
    convert mul_mem (mul_mem H (pow_mem v.2.2 (m + 1))) (pow_mem (u z hz).2.1 m) using 1
    rw [geometric_setup_structure.log_of_bounded, inv_div, div_pow, div_pow, div_pow, pow_succ (Φ.f z)]
    field_simp
  rcases c with c | c
  · refine ⟨_, p _ (P j) (U j) _ le, fun η => ⟨((((Set.finite_range _).union (Set.finite_range _)).union
      ((P j).finite.image2 _ Set.finite_univ)).image _).insert _, fun z hz H => ?_⟩⟩
    rintro _ (rfl | ⟨s, -, rfl⟩)
    · have := mul_mem (key η z hz H) (pow_mem (c z hz).2.2 m)
      rwa [inv_pow, ← div_eq_mul_inv, div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ (c z hz).1)] at this
    · exact r z hz s
  · refine ⟨_, k _ (P j) (U j) (a j) _ hm le c, fun η => ⟨Set.toFinite _, fun z hz H => ?_⟩⟩
    rintro _ (rfl | rfl)
    · exact r z hz _
    · have := mul_mem (key η z hz H) (pow_mem (c z hz).2.2 (m + 1))
      rwa [inv_pow, ← div_eq_mul_inv, div_div, ← mul_pow] at this

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
