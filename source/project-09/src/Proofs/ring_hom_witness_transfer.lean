import Proofs.primrec_rational_decomposition

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.rational_function_pair_decomposition

open MvPolynomial V.extended_scheme_height_properties V.algebraic_independence_bounding Height

theorem aeval_ring_hom_commute_rational_function_pair_decomposition {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (w : σ → R)
    (P : MvPolynomial σ ℤ) : f (aeval w P) = aeval (f ∘ w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

def def_list_substitution_polynomial (T : List ℕ) (D : signed_nat_list) : MvPolynomial ℕ ℤ := D.val (indicator_fin2 T X)

theorem aeval_list_substitution_polynomial {E : Type} [CommRing E] (T : List ℕ) (D : signed_nat_list) (w : ℕ → E) :
    aeval w (def_list_substitution_polynomial T D) = D.val (indicator_fin2 T w) := by
  have hX : ((aeval w : MvPolynomial ℕ ℤ →ₐ[ℤ] E) : MvPolynomial ℕ ℤ →+* E) ∘ X = w :=
    funext fun i => aeval_X w i
  have h := ring_hom_commutes_with_poly_eval_alt ((aeval w : MvPolynomial ℕ ℤ →ₐ[ℤ] E) : MvPolynomial ℕ ℤ →+* E) (indicator_fin2 T X) D
  rw [select_map_commute _ (map_zero _), hX] at h
  exact h

def def_zero_pad_extension {F : Type} [Zero F] {N : ℕ} (y : Fin N → F) (l : ℕ) : F := if h : l < N then y ⟨l, h⟩ else 0

theorem zero_pad_range_idempotent {F : Type} [Zero F] {N : ℕ} (y : Fin N → F) : indicator_fin2 (List.range N) (def_zero_pad_extension y) = def_zero_pad_extension y := by
  funext l
  rw [range_eq_ite]
  split_ifs with h
  · rfl
  · simp [def_zero_pad_extension, h]

variable {c : certificate_type} {N : ℕ} {T : List ℕ} {η x : ℕ → ℂ}

theorem ring_hom_zero_pad_compose {F : Type} [Field F] (i : F →+* ℂ) {y : Fin N → F} (hy : ∀ j, i (y j) = x j) :
    i ∘ def_zero_pad_extension y = indicator_fin2 (List.range N) x := by
  funext l
  rw [Function.comp_apply, range_eq_ite, def_zero_pad_extension]
  split_ifs with h
  · exact hy _
  · exact map_zero i

theorem witness_transfer_via_ring_hom {e : ℕ} {F : Type} [Field F] (i : F →+* ℂ) (u : Fin T.length → F)
    (hu : ∀ l, i (u l) = x (T.get l)) (h : has_small_degree_annihilator e u) : indexed_height_bound e T x := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have h1 := congrArg i h0
  rw [aeval_ring_hom_commute_rational_function_pair_decomposition, map_zero] at h1
  rw [← h1]
  congr 2
  funext l
  exact (hu l).symm

theorem vanishing_transfer_to_index (hC : computable_polynomial_axioms) (hB : polynomial_l1_norm_height) (boolean_component_weight : c.good_hypotheses N T η) {e : ℕ}
    (he : size c.1 ≤ e) (hD : c.1.val (indicator_fin2 T x) = 0) : indexed_height_bound e T x := by
  let v : ℕ → MvPolynomial (Fin T.length) ℤ := fun k => if h : k < T.length then X ⟨k, h⟩ else 0
  have hv' : ∀ w : ℕ → ℂ, c.1.val (indicator_fin2 T w) = aeval (fun l => w (T.get l)) (c.1.val v) := by
    intro w
    rw [← AlgHom.coe_toRingHom, ring_hom_commutes_with_poly_eval_alt]
    congr 1
    funext k
    by_cases h : k < T.length
    · simp [v, h, list_lookup_in_range _ _ h]
    · simp [v, h, select_list_ge_length _ _ (not_lt.1 h)]
  refine ⟨c.1.val v, fun h0 => boolean_component_weight.1 ?_, poly_degree_monotone_algebraic_independence_bounding hB he (hC.bounded c.1 v fun k => ?_), ?_⟩
  · rw [hv' η, h0, map_zero]
  · by_cases h : k < T.length
    · exact Or.inr ⟨⟨k, h⟩, by simp [v, h]⟩
    · exact Or.inl (by simp [v, h])
  · rw [← hv' x]
    exact hD

variable (boolean_component_weight : c.good_hypotheses N T η) (hT : ∀ i ∈ T, i < N) (hbelow : equiv_structure N η x)
  (hD : c.1.val (indicator_fin2 T x) ≠ 0) {F : Type} [Field F] (i : F →+* ℂ) {y : Fin N → F} (hy : ∀ j, i (y j) = x j)

include boolean_component_weight hT hbelow hD hy in
theorem transfer (Φ : MvPolynomial ℕ ℤ)
    (h : aeval (cons_nat (1 / c.1.val (indicator_fin2 T η)) (indicator_fin2 (List.range N) η)) Φ = 0) :
    aeval (cons_nat (1 / c.1.val (indicator_fin2 T (def_zero_pad_extension y))) (def_zero_pad_extension y)) Φ = 0 := by
  obtain ⟨k, Ψ, hΨ⟩ := clear_denominators_polynomial_pair (def_list_substitution_polynomial T c.1) Φ
  have hη : aeval (indicator_fin2 (List.range N) η) (def_list_substitution_polynomial T c.1) = c.1.val (indicator_fin2 T η) := by
    rw [aeval_list_substitution_polynomial, select_range_then_T_eq_select_T hT]
  have h1 := hΨ ℂ (indicator_fin2 (List.range N) η) (by rw [hη]; exact boolean_component_weight.1)
  rw [hη, ← one_div, h, zero_mul] at h1
  let ker_cod_restrict : MvPolynomial (Fin N) ℤ := aeval (fun l => if h : l < N then X ⟨l, h⟩ else 0) Ψ
  have injectivity_proof : ∀ w : ℕ → ℂ, aeval (fun j : Fin N => w j) ker_cod_restrict = aeval (indicator_fin2 (List.range N) w) Ψ := by
    intro w
    rw [aeval_aeval_composition_derivation_valuation_fundamentals]
    congr 2
    funext l
    rw [range_eq_ite]
    split_ifs <;> simp
  have h2 : aeval (indicator_fin2 (List.range N) x) Ψ = 0 := by
    rw [← injectivity_proof]
    exact hbelow ker_cod_restrict (by rw [injectivity_proof]; exact h1.symm)
  have hd : c.1.val (indicator_fin2 T (def_zero_pad_extension y)) ≠ 0 := by
    intro e
    apply hD
    have h5 := congrArg i e
    rw [map_zero, ring_hom_commutes_with_poly_eval_alt, select_map_commute _ (map_zero _), ring_hom_zero_pad_compose i hy, select_range_then_T_eq_select_T hT] at h5
    exact h5
  have h3 : aeval (def_zero_pad_extension y) Ψ = 0 := by
    apply i.injective
    rw [aeval_ring_hom_commute_rational_function_pair_decomposition, ring_hom_zero_pad_compose i hy, h2, map_zero]
  have h_g_bound_2 : aeval (def_zero_pad_extension y) (def_list_substitution_polynomial T c.1) = c.1.val (indicator_fin2 T (def_zero_pad_extension y)) := aeval_list_substitution_polynomial _ _ _
  have h4 := hΨ F (def_zero_pad_extension y) (by rw [h_g_bound_2]; exact hd)
  rw [h_g_bound_2, h3, ← one_div] at h4
  exact (mul_eq_zero.1 h4).resolve_right (pow_ne_zero _ hd)

include boolean_component_weight hT hbelow hD hy in
theorem aeval_equality_transfer (Φ₁ Φ₂ : MvPolynomial ℕ ℤ)
    (h : aeval (cons_nat (1 / c.1.val (indicator_fin2 T η)) (indicator_fin2 (List.range N) η)) Φ₁ =
      aeval (cons_nat (1 / c.1.val (indicator_fin2 T η)) (indicator_fin2 (List.range N) η)) Φ₂) :
    aeval (cons_nat (1 / c.1.val (indicator_fin2 T (def_zero_pad_extension y))) (def_zero_pad_extension y)) Φ₁ = aeval (cons_nat (1 / c.1.val (indicator_fin2 T (def_zero_pad_extension y))) (def_zero_pad_extension y)) Φ₂ := by
  have := transfer boolean_component_weight hT hbelow hD i hy (Φ₁ - Φ₂) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.rational_function_pair_decomposition
