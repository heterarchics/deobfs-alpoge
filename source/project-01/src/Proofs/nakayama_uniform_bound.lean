module
public import Proofs.nakayama_differential_complex
public import Proofs.uniform_twist_vanishing

@[expose] public section

universe u

namespace bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous

open MvPolynomial graded_complex

theorem composition_eventual_graded_flatness (h_vanishing_graded : eventual_vanishing_property_graded_flatness_complex_2.{u})
    (eventually_near_zero : flat_graded_piece_induction_base.{u}) (homogeneous_lift_valuation_coefficient_matrix_encoding : flat_graded_full_induction_step.{u}) :
    flat_eventual_graded_flatness.{u} := by
  intro ι B _ _ _ _ C 𝔞 d₀ h_const_apply h_zero_locus_prop hex hloc
  obtain ⟨n₀, hn₀⟩ := h_vanishing_graded ι B C d₀ hex
  exact ⟨n₀, fun d hd => homogeneous_lift_valuation_coefficient_matrix_encoding ι B C d (fun n hn => hn₀ d hd n hn)
    (fun J left_kernel_of_one_minus_eps => eventually_near_zero ι B C 𝔞 h_const_apply h_zero_locus_prop hloc J left_kernel_of_one_minus_eps d)⟩

theorem card_lt_q_vanishing {ι B : Type u} [Fintype ι] [LinearOrder ι] [CommRing B]
    (C : graded_complex ι B) (q : ℕ) (m : ℤ) (hq : Fintype.card ι < q) :
    C.decomposition_property_graded_complex_exactness 0 q m := by
  intro c e hc _ _ _
  have hc0 : c = 0 := by
    funext J
    by_contra left_kernel_of_one_minus_eps
    have := hc.card_eq J left_kernel_of_one_minus_eps
    have := J.card_le_univ
    omega
  refine ⟨0, 0, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ?_⟩
  funext J
  simp [hc0, alternating_sum_over_subsets, apply_diff_matrix]

theorem main_existence_nakayama_uniform_bound (huni : base_change_eventual_vanishing_graded_flatness_complex_2.{0})
    (log_height_eq_2 : flat_eventual_graded_flatness.{0}) (hpres : differential_complex_existence_statement.{0})
    (h_flatness : flat_base_change_vanishing_graded_flatness_complex_2.{0}) (hbc : differential_complex_base_change.{0})
    (h_homogeneous_in_set : complex_to_nakayama_step_graded_flatness_complex_2.{0}) (h_generic : nakayama_base_change_statement.{0})
    (hempty : nakayama_empty_index_statement.{0}) : nakayama_uniform_bound_statement := by
  intro B ι _ _ _ _ 𝔞 hhom hloc
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, fun B' ν _ _ q m hm => hempty ι B B' ν 𝔞 q m hm⟩
  obtain ⟨C, hrank, h_const_apply, h_zero_locus_prop, hex⟩ := hpres ι B 𝔞 hhom
  obtain ⟨n₁, hn₁⟩ := log_height_eq_2 ι B C 𝔞 0 h_const_apply h_zero_locus_prop (fun j _ => hex j 0) hloc
  obtain ⟨n₀, hn₀⟩ := huni ι B C
  refine ⟨n₀.toNat, fun B' ν _ _ q m hm => ?_⟩
  apply h_generic ι B B' ν 𝔞 q m
  have hex' : ∀ j, j + 2 ≤ Fintype.card ι → (C.map_graded_complex (algebraMap B B')).exactness_above_degree j n₁ :=
    fun j hj => h_flatness ι B B' C n₁ (Fintype.card ι) (fun j' _ => hex j' n₁) hn₁ j (by omega)
  have graded_exactness : (C.map_graded_complex (algebraMap B B')).decomposition_property_graded_complex_exactness 0 q m := by
    rcases le_or_gt q (Fintype.card ι) with hq | hq
    · exact hn₀ B' (algebraMap B B') n₁ hex' m (by omega) q hq
    · exact card_lt_q_vanishing _ q m hq
  exact h_homogeneous_in_set ι B' (C.map_graded_complex (algebraMap B B')) (𝔞.map (MvPolynomial.map (algebraMap B B')))
    hrank h_const_apply (hbc ι B B' (algebraMap B B') C 𝔞 h_zero_locus_prop) q m graded_exactness

end bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous
