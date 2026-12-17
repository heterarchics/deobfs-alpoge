import Proofs.ultraproduct_fiber_transfer

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework

namespace truncated_valuation_properties

open Module reduced_basis_valuation IntermediateField Filter
open scoped Classical

section One

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (L : conjecture_bundle_reduced_basis_valuation)
include L

theorem height_one_valuation_one (P : valuation_subring_data_reduced_basis_valuation k F) : P.to_fin_conversion 1 = 0 := by
  simpa using L.trivial_on_base k F P 1 one_ne_zero

theorem valuation_nat_pow_scales (P : valuation_subring_data_reduced_basis_valuation k F) {a : F} (ha : a ≠ 0) (c : ℕ) : P.to_fin_conversion (a ^ c) = c * P.to_fin_conversion a := by
  induction c with
  | zero => simp [height_one_valuation_one L P]
  | succ c ih =>
    rw [pow_succ, L.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem valuation_inv_negates (P : valuation_subring_data_reduced_basis_valuation k F) {a : F} (ha : a ≠ 0) : P.to_fin_conversion a⁻¹ = -P.to_fin_conversion a := by
  have h := L.valuation_log_index_multiplicative_height_valuation_decompositio k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, height_one_valuation_one L P] at h
  omega

theorem valuation_of_quotient_power_truncated_valuation_properties (P : valuation_subring_data_reduced_basis_valuation k F) {f y : F} (hf : f ≠ 0) (hy : y ≠ 0) (c : ℕ) :
    P.to_fin_conversion (f / y ^ c) = P.to_fin_conversion f - c * P.to_fin_conversion y := by
  rw [div_eq_mul_inv, L.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ hf (inv_ne_zero (pow_ne_zero _ hy)),
    valuation_inv_negates L P (pow_ne_zero _ hy), valuation_nat_pow_scales L P hy]
  ring

theorem valuation_agrees_with {y : F} (hy : y ≠ 0) (P : valuation_subring_data_reduced_basis_valuation k F) : property_closed_under_division k y P = P.to_fin_conversion y := by
  have h : (Function.support fun P : valuation_subring_data_reduced_basis_valuation k F => P.to_fin_conversion y).Finite := L.valuation_finite_support_3 k F y hy
  unfold property_closed_under_division divisor_data.witt_vector_curry
  simp only [h, ↓reduceDIte]
  rfl

omit L

def neg_val_definition (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (y : F) (c : ℕ) : divisor_data k F :=
  (c : ℤ) • (property_closed_under_division k y).mapRange (fun n => max 0 (-n)) (by simp)

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem truncated_valuation_eval (y : F) (c : ℕ) (P : valuation_subring_data_reduced_basis_valuation k F) :
    neg_val_definition k y c P = c * max 0 (-(property_closed_under_division k y P)) := by
  simp [neg_val_definition]

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem truncated_valuation_support (y : F) (c : ℕ) : (neg_val_definition k y c).degree_2 = c * (property_closed_under_division k y).derivation_negativity_degree := by
  unfold neg_val_definition divisor_data.degree_2 divisor_data.derivation_negativity_degree
  rw [Finsupp.sum_smul_index (by simp), Finsupp.sum_mapRange_index (by simp), Finsupp.mul_sum]

include L

theorem membership_in_truncated_valuation_submodule {y : F} (hy : y ≠ 0) (c : ℕ) (f : F) : f ∈ bounded_element_submodule k (neg_val_definition k y c) ↔
    ∀ P : valuation_subring_data_reduced_basis_valuation k F, (y ∈ P.R → f ∈ P.R) ∧ (y ∉ P.R → f / y ^ c ∈ P.R) := by
  rw [L.valuation_ring_membership k F]
  refine forall_congr' fun P => ?_
  rw [truncated_valuation_eval, valuation_agrees_with L hy, L.valuation_ring_char k F P y, L.valuation_ring_char k F P f, L.valuation_ring_char k F P (f / y ^ c)]
  simp only [valuation_subring_data_reduced_basis_valuation.upper_tail_sup, hy, false_or]
  by_cases hf : f = 0
  · simp [hf]
  have hq : f / y ^ c ≠ 0 := div_ne_zero hf (pow_ne_zero _ hy)
  simp only [hf, hq, false_or, valuation_of_quotient_power_truncated_valuation_properties L P hf hy]
  rcases le_or_gt 0 (P.to_fin_conversion y) with h | h
  · rw [max_eq_left (by omega)]
    simp [h]
  · rw [max_eq_right (by omega)]
    have h' : ¬ 0 ≤ P.to_fin_conversion y := by omega
    simp only [h', false_imp_iff, true_and, not_false_eq_true, forall_const]
    constructor <;> intro h2 <;> linarith

theorem truncated_valuation_rank_upper_bound {y : F} (hy : ∀ c : k, y ≠ algebraMap k F c) (c : ℕ) :
    (finrank k (bounded_element_submodule k (neg_val_definition k y c)) : ℤ) ≤ c * finrank k⟮y⟯ F + 1 := by
  obtain ⟨_, hp⟩ := L.derivation_negativity_degree k F y hy
  have h := L.rank_upper_bound_2 k F (neg_val_definition k y c) (by rw [truncated_valuation_support, hp]; positivity)
  rwa [truncated_valuation_support, hp] at h

theorem truncated_valuation_rank_lower_bound {y : F} (hy : ∀ c : k, y ≠ algebraMap k F c) (c : ℕ) :
    (c * finrank k⟮y⟯ F : ℤ) + 1 - genus_2 k F ≤ finrank k (bounded_element_submodule k (neg_val_definition k y c)) := by
  obtain ⟨_, hp⟩ := L.derivation_negativity_degree k F y hy
  obtain ⟨D, hD⟩ := L.exists_derivation_unit k F y hy
  have h := L.linear_dim_growth k F ⟨y, D, hD⟩ (neg_val_definition k y c)
  rw [truncated_valuation_support, hp] at h
  have h0 : (0 : ℤ) ≤ finrank k (bounded_element_submodule k ((⟨y, D, hD⟩ : Frame k F).K - neg_val_definition k y c)) := by positivity
  linarith

omit L

theorem transcendental_from_spanning {y : F} {s : ℕ} (e : Fin s → F) (h : Submodule.span k⟮y⟯ (Set.range e) = ⊤) :
    ∀ c : k, y ≠ algebraMap k F c := by
  rintro c rfl
  have : Module.Finite k⟮algebraMap k F c⟯ F :=
    ⟨h ▸ Submodule.fg_span (Set.finite_range e)⟩
  have : FiniteDimensional k k⟮algebraMap k F c⟯ := adjoin.finiteDimensional isIntegral_algebraMap
  have : Module.Finite k F := Module.Finite.trans k⟮algebraMap k F c⟯ F
  obtain ⟨z, hz, _⟩ := alg_closed_char_zero_with_transcendental_ext.finite_type_integral_finitely_generated (k := k) (F := F)
  exact hz (Algebra.IsAlgebraic.isAlgebraic z)

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem finrank_le_of_spanning_set {y : F} {s : ℕ} (e : Fin s → F) (h : Submodule.span k⟮y⟯ (Set.range e) = ⊤) :
    finrank k⟮y⟯ F ≤ s := by
  have h1 := finrank_range_le_card (R := k⟮y⟯) e
  rw [Set.finrank, h, finrank_top, Fintype.card_fin] at h1
  exact h1

end One

section frame_unbounded_filtration

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i}

theorem eventually_valuation_ring_divisibility [∀ i, Nonempty (valuation_subring_data_reduced_basis_valuation k (F i))] (hL : structure_good_function U φ Φ)
    (hQ : ∀ Q : ∀ i, valuation_subring_data_reduced_basis_valuation k (F i), independent_pair_structure U Φ Q ∨ ∃ P : valuation_subring_data_reduced_basis_valuation k₀ F₀, filter_convergence_of_ideals U Φ Q P) {x f : F₀} {c : ℕ}
    (hf : ∀ P : valuation_subring_data_reduced_basis_valuation k₀ F₀, (x ∈ P.R → f ∈ P.R) ∧ (x ∉ P.R → f / x ^ c ∈ P.R)) :
    ∀ᶠ i in U, ∀ Q : valuation_subring_data_reduced_basis_valuation k (F i),
      (Φ i x ∈ Q.R → Φ i f ∈ Q.R) ∧ (Φ i x ∉ Q.R → Φ i f / Φ i x ^ c ∈ Q.R) := by
  refine ultrafilter_eventually_forall U (fun i (Q : valuation_subring_data_reduced_basis_valuation k (F i)) =>
    (Φ i x ∈ Q.R → Φ i f ∈ Q.R) ∧ (Φ i x ∉ Q.R → Φ i f / Φ i x ^ c ∈ Q.R)) fun Q => ?_
  have hd : ∀ᶠ i in U, Φ i (f / x ^ c) = Φ i f / Φ i x ^ c := by
    filter_upwards [hL.hom.property_closed_under_division f (x ^ c), hL.hom.pow x c] with i h1 h2
    rw [h1, h2]
  rcases hQ Q with hF | ⟨P, hP⟩
  · filter_upwards [hF f, hF (f / x ^ c), hd] with i h1 h2 h3
    exact ⟨fun _ => h1, fun _ => h3 ▸ h2⟩
  · by_cases hx : x ∈ P.R
    · filter_upwards [(hP f).mp ((hf P).1 hx), (hP x).mp hx] with i h1 h2
      exact ⟨fun _ => h1, fun h => absurd h2 h⟩
    · have hx' : ∀ᶠ i in U, Φ i x ∉ (Q i).R :=
        Ultrafilter.eventually_not.mpr fun h => hx ((hP x).mpr h)
      filter_upwards [(hP _).mp ((hf P).2 hx), hd, hx'] with i h1 h2 h3
      exact ⟨fun h => absurd h h3, fun _ => h2 ▸ h1⟩

end frame_unbounded_filtration

end truncated_valuation_properties

open Module reduced_basis_valuation IntermediateField Filter truncated_valuation_properties

theorem opaque_prop_e_holds : prop_i_field_extension_valuation := by
  intro L _ hI hC hS I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL x hx
  have : ∀ i, Nonempty (valuation_subring_data_reduced_basis_valuation k (F i)) := fun i =>
    have := L.infinitely_many_valuations_2 k (F i); Infinite.nonempty _
  obtain ⟨hfin, _⟩ := L.derivation_negativity_degree k₀ F₀ x hx
  have bound_monotone_exponent := hS I U k₀ F₀ k F φ Φ hL x _ (fun j => Module.finBasis k₀⟮x⟯ F₀ j)
    (by simp [Basis.span_eq])
  have hx0 : x ≠ 0 := fun h => hx 0 (by simp [h])
  have := L.h_finite_dim_7 k₀ F₀ (neg_val_definition k₀ x (genus_2 k₀ F₀ + 1))
  let b := Module.finBasis k₀ (bounded_element_submodule k₀ (neg_val_definition k₀ x (genus_2 k₀ F₀ + 1)))
  let f : Fin (finrank k₀ (bounded_element_submodule k₀ (neg_val_definition k₀ x (genus_2 k₀ F₀ + 1)))) → F₀ := fun j => b j
  have hfi : LinearIndependent k₀ f := b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have h_nilpotent_3 := fun j => (membership_in_truncated_valuation_submodule L hx0 _ (f j)).mp (b j).2
  have homogeneous_form_eval_diophantine_approximation_main_2 := eventually_all.mpr fun j => eventually_valuation_ring_divisibility U hL
    (fun Q => (hC I U k₀ F₀ k F φ Φ hL Q).1) (h_nilpotent_3 j)
  have hind := hI I U k₀ F₀ k F φ Φ hL _ f hfi
  have hlo := truncated_valuation_rank_lower_bound L hx (genus_2 k₀ F₀ + 1)
  filter_upwards [bound_monotone_exponent, homogeneous_form_eval_diophantine_approximation_main_2, hind] with i h1 h2 h3
  have hy := transcendental_from_spanning _ h1
  refine ⟨hy, ?_⟩
  have hle := finrank_le_of_spanning_set _ h1
  have hy0 : Φ i x ≠ 0 := fun h => hy 0 (by simp [h])
  have hyi := truncated_valuation_rank_upper_bound L hy (genus_2 k₀ F₀ + 1)
  have := L.h_finite_dim_7 k (F i) (neg_val_definition k (Φ i x) (genus_2 k₀ F₀ + 1))
  have hmem : ∀ j, Φ i (f j) ∈ bounded_element_submodule k (neg_val_definition k (Φ i x) (genus_2 k₀ F₀ + 1)) := fun j =>
    (membership_in_truncated_valuation_submodule L hy0 _ _).mpr (h2 j)
  have hm := LinearIndependent.fintype_card_le_finrank
    (b := fun j => (⟨Φ i (f j), hmem j⟩ : bounded_element_submodule k (neg_val_definition k (Φ i x) (genus_2 k₀ F₀ + 1))))
    (LinearIndependent.of_comp (Submodule.subtype _) h3)
  rw [Fintype.card_fin] at hm
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hlt' : (finrank k⟮Φ i x⟯ (F i) : ℤ) + 1 ≤ finrank k₀⟮x⟯ F₀ := by exact_mod_cast hlt
  have hm' : (finrank k₀ (bounded_element_submodule k₀ (neg_val_definition k₀ x (genus_2 k₀ F₀ + 1))) : ℤ) ≤
      finrank k (bounded_element_submodule k (neg_val_definition k (Φ i x) (genus_2 k₀ F₀ + 1))) := by exact_mod_cast hm
  push_cast at hlo hyi
  have hg : (0 : ℤ) ≤ genus_2 k₀ F₀ := by positivity
  nlinarith

end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework
