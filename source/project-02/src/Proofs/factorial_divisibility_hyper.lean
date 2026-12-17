import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data




def factorial_as_pos_nat_scheme_function_field_main_construction (k : ℕ) : ℕ+ := ⟨(k + 1).factorial, Nat.factorial_pos _⟩

lemma factorial_divisibility_hyperfilter (M : ℕ+) :
    ∀ᶠ k in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      (M : ℕ) ∣ (factorial_as_pos_nat_scheme_function_field_main_construction k : ℕ) := by
  apply Filter.hyperfilter_le_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop (M : ℕ)] with k hk
  exact Nat.dvd_factorial M.pos (by omega)

lemma beta_monotone_divisibility_scheme_function_field_main_construction {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : norm_structure_extended_scheme_height_properties β)
    {M N : ℕ+}
    (h : (M : ℕ) ∣ (N : ℕ)) : β M ⊆ β N := by
  obtain ⟨c, hc⟩ := h
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · simp [h0] at hc
    · exact h0
  have hN : N = M * c.toPNat hc0 := PNat.eq (by rw [PNat.mul_coe]; exact hc)
  rw [hN]
  exact hβ.mono _ _

theorem six_hypotheses_implication_p : valuation_ring_implication_p := by
  intro _ _ hLE factorization_eq hLP hSp X _ b _ ι _ U S hU hS
  classical
  by_contra hneg
  have key : ∀ N : ℕ+, ∃ (L : Type) (_ : Field L)
      (p : AlgebraicGeometry.Spec (CommRingCat.of L) ⟶ X) (β : ℕ+ → Set L),
      norm_structure_extended_scheme_height_properties β ∧ ∀ i, ¬ frame_condition_D p (β N) (U i) (S i) := by
    intro N
    by_contra h
    apply hneg
    refine ⟨N, fun L _ p β hβ => ?_⟩
    by_contra h'
    exact h ⟨L, inferInstance, p, β, hβ, fun i hi => h' ⟨i, hi⟩⟩
  choose L hF p β hβ hnb using key
  let _ : ∀ N, Field (L N) := hF
  let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let fac := factorial_as_pos_nat_scheme_function_field_main_construction
  obtain ⟨⟨Ω, _, ℓ, hℓ⟩, -⟩ := hLE 𝒰 (fun k => L (fac k))
  obtain ⟨O, hO, h_main_implication_4⟩ :=
    factorization_eq 𝒰 (fun k => L (fac k)) Ω ℓ (fun k => β (fac k)) hℓ (fun k => hβ (fac k))
  have : CompactSpace X := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace b
  obtain ⟨q, tail_in_u, hqV⟩ := hLP X 𝒰 (fun k => L (fac k)) Ω ℓ (fun k => p (fac k)) hℓ
  obtain ⟨y, hy, h_key_input⟩ := hSp X b Ω q O h_main_implication_4
  obtain ⟨i, hi⟩ : ∃ i, y ∈ U i := by
    have : y ∈ (⨆ i, U i) := by rw [hU]; trivial
    exact TopologicalSpace.Opens.mem_iSup.mp this
  have h_inv_ge_one : derivative_region q ∈ U i := hy.mem_open (U i).isOpen hi
  have hf : ∀ f ∈ S i, ∀ᶠ k in (𝒰 : Filter ℕ),
      ∃ z ∈ β (fac k) (fac k), stalk_eval_at_point (p (fac k)) f z := by
    intro f bilinear_form_action_on_f_i
    obtain ⟨z, h_xj_in_o, hz⟩ := h_key_input f ((hS i).2 f bilinear_form_action_on_f_i y hi)
    obtain ⟨w, hw, hwv⟩ := hqV f z hz
    rw [← hw] at h_xj_in_o
    obtain ⟨M, hM⟩ := (hO w).1 h_xj_in_o
    filter_upwards [hM, hwv, factorial_divisibility_hyperfilter M] with k h1 h2 h3
    exact ⟨w k, beta_monotone_divisibility_scheme_function_field_main_construction (hβ _) h3 h1, h2⟩
  have cubic_diophantine_bound_for_helper_fn : ∀ᶠ k in (𝒰 : Filter ℕ),
      ∀ f ∈ S i, ∃ z ∈ β (fac k) (fac k), stalk_eval_at_point (p (fac k)) f z :=
    (Filter.eventually_all_finite (hS i).1).2 hf
  obtain ⟨k, from_membership, transfer_prop_a⟩ := ((tail_in_u (U i) h_inv_ge_one).and cubic_diophantine_bound_for_helper_fn).exists
  exact hnb (fac k) i ⟨from_membership, transfer_prop_a⟩

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
