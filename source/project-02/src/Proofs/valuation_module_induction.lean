import Proofs.height_divisor_axioms
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K F J : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] [Fintype J] {t : Ω} {x : K} {y : F} {B : lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ} [IsAlgClosed K]
  {S₀ : Finset F} {S : J → Finset F}

omit [Algebra Ω F] in
theorem valuation_sum_bound_valuation_module_main_theorems (h : ∀ j, finset_nontrivial (S j)) (α : J →₀ ℕ) : equivalent_characters L Ω (tag_of K S₀ S α) (norm_of_finset K S₀ + norm_of_finset K (∏ j, S j ^ α j)) :=
  fun V hV => by rw [tag_of, S_bound_add_le_shift, S_bound_add_le_shift, equiv_mono h α V hV]

omit [Algebra Ω F] in
theorem element_in_valuation_subring_valuation_module_main_theorems (h₀ : finset_nontrivial S₀) (h : ∀ j, finset_nontrivial (S j)) (α : J →₀ ℕ) {V : ValuationSubring K} (hV : Over L Ω V) {s : F}
    (hs : s ∈ cross_product_finset S₀ S α) : s ∈ line_chart F (tag_of K S₀ S α) V := by
  have n := finset_nontrivial.finprod_2 Finset.univ fun j _ => (h j).pow (α j)
  have := valuation_of_element_le_integral_closure (h₀.mul n) V hs
  rwa [valuation_of_integral_closure_mul h₀ n, ← S_bound_add_le_shift, ← valuation_sum_bound_valuation_module_main_theorems h α V hV] at this

theorem ideal_mul_single_index (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) (j : J) :
    cross_product_finset S₀ S (α + Finsupp.single j 1) = cross_product_finset S₀ S α * S j := by
  simp only [cross_product_finset, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, mul_assoc]
  congr 2
  rw [Finset.prod_eq_single j (fun i _ h => by simp [h]) (by simp)]
  simp

omit [IsAlgClosed K] in
theorem tail_sum_recursion (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) (j : J) :
    tag_of K S₀ S (α + Finsupp.single j 1) = tag_of K S₀ S α + norm_of_finset K (S j) := by
  rw [tag_of, tag_of, mono_additive, mono_single, add_assoc]

theorem local_bound_for_weighted_sum [alg_closed_char_zero_with_transcendental_ext Ω F] (h_extra_35 : height_and_divisor_axioms) {E : lattice_integral_closure K → divisor_data Ω F} {l : lattice_integral_closure K → valuation_subring_data_reduced_basis_valuation Ω F → ring_hom_data L t → ℝ≥0}
    (hL : Loc y B E l) (h : ∀ j, field_setup Ω S₀ (S j)) (j : J) (α : J →₀ ℕ) : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 L t y B (tag_of K S₀ S α) := by
  have n := finset_nontrivial.finprod_2 Finset.univ fun j _ => (h j).2.1.pow (α j)
  have s := valuation_sum_bound_valuation_module_main_theorems (L := L) (Ω := Ω) (K := K) (S₀ := S₀) (fun j => (h j).2.1) α
  have d := ((integral_closure_is_integral_element (h j).1).add (integral_closure_is_integral_element n)).congr s
  refine ⟨d, ?_⟩
  rw [hL.deg _ d, (hL.add _ _ _ (integral_closure_is_integral_element (h j).1) (integral_closure_is_integral_element n) s).1, (hL.cl _ (h j).1).1, (hL.cl _ n).1, divisor_data.add_is_additive]
  have h1 := ((h_extra_35 Ω F).1 _ n).2.1
  have h2 := (h j).2.2.2
  exact_mod_cast by omega

omit [Fintype J] in
theorem finsupp_induction {p : (J →₀ ℕ) → Prop} (h0 : p 0) (h : ∀ α j, p α → p (α + Finsupp.single j 1)) (α : J →₀ ℕ) :
    p α := by
  induction α using Finsupp.induction₂ with
  | zero => exact h0
  | add_single j n α _ hn ih =>
    clear hn
    induction n with
    | zero => simpa using ih
    | succ n ih' => rw [Finsupp.single_add, ← add_assoc]; exact h _ j ih'

end

theorem main_theorem_38 : conjecture_12 := by
  intro _ h_extra_35 h_integrality_bounds h_main_implication_6 h_last_component_13 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ S₀ S hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := h_integrality_bounds L Ω K t x ht hx B hB F y hy
  have sc_J_pow_floor : ∀ j, finset_nontrivial (S j) := fun j => (hW j).2.1
  choose a Z h_k_g_snd hmem using fun j => h_main_implication_6 L Ω K t x ht hx B hB F y hy E l hL (S j) (sc_J_pow_floor j) (hW j).2.2.2.1 J S sc_J_pow_floor
  choose C hC using fun j => h_last_component_13 L Ω K t x ht hx B hB F y hy E l hL S₀ (S j) (a j) (Z j) (hW j) (h_k_g_snd j)
  obtain ⟨C', hC'⟩ := (Set.finite_range fun j => C j + scaled_finrank_bilinear_form Ω y B (norm_of_finset K S₀) (norm_of_finset K (S j)) -
    scaled_finrank_bilinear_form Ω y B (norm_of_finset K (S j)) (norm_of_finset K (S j)) / 2).bddAbove
  refine ⟨C', fun j => ?_⟩
  obtain ⟨c, hc⟩ := (h_k_g_snd j).2.1
  refine ⟨c, a j, hc, fun α β hβ ν ν' U U' hI hr hI' hm hH => ?_⟩
  have e := tail_sum_recursion (K := K) S₀ S α j
  rw [← hβ] at e
  obtain ⟨h1, h2⟩ := hC j _ _ _ (finset_nontrivial.finprod_2 Finset.univ fun j _ => (sc_J_pow_floor j).pow (β j)) (local_bound_for_weighted_sum h_extra_35 hL hW j α)
    (fun V _ => by rw [e]) (valuation_sum_bound_valuation_module_main_theorems sc_J_pow_floor β) ν ν' U U' hI hr hI' hm hH
  refine ⟨h1, ?_⟩
  have h3 := hmem j β
  have h4 := hC' ⟨j, rfl⟩
  have e' : tag_of K S₀ S α = norm_of_finset K S₀ + mono (fun j => norm_of_finset K (S j)) β - norm_of_finset K (S j) := eq_sub_of_add_eq e.symm
  rw [e', tag_of]
  generalize mono (fun j => norm_of_finset K (S j)) β = R at h3 ⊢
  simp only [scaled_finrank_bilinear_form, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hB.symm (norm_of_finset K (S j)) R,
    hB.symm (norm_of_finset K (S j)) (norm_of_finset K S₀)] at h3 h4 ⊢
  linarith

end bounded_height_framework.scheme_height_bounds.integral_element_structure
