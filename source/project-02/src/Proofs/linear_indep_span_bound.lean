import Proofs.valuation_size_bounds

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module Set
open scoped NNReal

namespace house_bound_transfer

open MvPolynomial

theorem char_poly_eval_bound {R P κ : Type} [CommRing R] [Nontrivial R] [CommRing P] [Fintype κ] (ρ : R →+* P) {r : ℕ}
    (u : Fin r → P) (g : κ → P) (hu : ∀ c : Fin r → R, ∑ l, ρ (c l) * u l = 0 → ∀ l, c l = 0)
    (hs : ∀ l, ∃ t : κ → R, u l = ∑ k, ρ (t k) * g k) : r ≤ Fintype.card κ := by
  choose T hT using hs
  have : LinearIndependent R T := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine hu c ?_
    simp_rw [hT, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := congrFun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [← Finset.sum_mul, ← map_sum, this, map_zero, zero_mul]
  simpa using this.fintype_card_le_finrank

variable {F M σ : Type} [Field F] [Field M] [Algebra F M]

theorem algebraic_independent_cons {r : ℕ} {f : Fin r → M} (hf : LinearIndependent F f) (c : Fin r → MvPolynomial σ F)
    (h : ∑ l, map (algebraMap F M) (c l) * C (f l) = 0) (l : Fin r) : c l = 0 := by
  ext α
  refine Fintype.linearIndependent_iff.1 hf (fun l => (c l).coeff α) ?_ l
  have := eq_zero_iff.1 h α
  rw [coeff_sum] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, coeff_C_mul, coeff_map, Algebra.smul_def, mul_comm]

theorem mvpoly_span_decomposition {d : ℕ} (h : Fin d → M) (Q : MvPolynomial σ M) (hQ : ∀ α, Q.coeff α ∈ Submodule.span F (range h)) :
    ∃ t : Fin d → MvPolynomial σ F, Q = ∑ j, map (algebraMap F M) (t j) * C (h j) := by
  simp_rw [Submodule.mem_span_range_iff_exists_fun] at hQ
  choose β hβ using hQ
  refine ⟨fun j => ∑ α ∈ Q.support, monomial α (β α j), ?_⟩
  simp_rw [map_sum, Finset.sum_mul, map_monomial]
  rw [Finset.sum_comm]
  conv_lhs => rw [Q.as_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← hβ α, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, C_mul_monomial, Algebra.smul_def, mul_comm]

theorem index_one_index_type_constructors_3 (x : σ → M) {e : ℕ} (t : Fin e → M) (ht : ∀ k, t k ∈ adjoin F (range x)) :
    ∃ (δ : MvPolynomial σ F) (c : Fin e → MvPolynomial σ F), δ ≠ 0 ∧ ∀ k, aeval x δ * t k = aeval x (c k) := by
  have : ∀ k, ∃ a b : MvPolynomial σ F, b ≠ 0 ∧ aeval x b * t k = aeval x a := fun k => by
    obtain ⟨a, b, h⟩ := (mem_adjoin_range_iff F x (t k)).1 (ht k)
    by_cases hb : aeval x b = 0
    · exact ⟨0, 1, one_ne_zero, by simp [h, hb]⟩
    · exact ⟨a, b, fun h0 => hb (by simp [h0]), by rw [h]; field_simp⟩
  choose a b hb hab using this
  refine ⟨∏ k, b k, fun k => (∏ j ∈ Finset.univ.erase k, b j) * a k, Finset.prod_ne_zero_iff.2 fun k _ => hb k,
    fun k => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), map_mul, map_mul, mul_assoc, hab]

end house_bound_transfer

open house_bound_transfer MvPolynomial in
theorem pair_implication_holds_valuation_implication_chain_2 : main_log_height_bound := by
  intro hD F M E _ _ _ _ _ _ _ ι a s w y hy hw _ φ d e hd he r ⟨f, hf, hl⟩
  obtain ⟨d', h, hd', -, -, hh⟩ := hd.comb_factorization_exists
  obtain ⟨e', g', coroot_commutes_with_other_e, hg', -, hg⟩ := he.comb_factorization_exists
  choose g h_g_property_3 hgg using hg'
  have hr : range (fun o : Option ι => o.elim y w) = insert y (range w) := by
    ext z
    simp [Option.exists, eq_comm]
  have key : ∀ l, ∃ δ : MvPolynomial (Option ι) F, δ ≠ 0 ∧ ∃ t : Fin d' ⊕ Fin e' → MvPolynomial (Option ι) F,
      map (algebraMap F M) δ * C (f l) = ∑ k, map (algebraMap F M) (t k) *
        Sum.elim (fun j => (X none - ∑ i ∈ s, X (some i) * C (a i)) * C (h j)) (fun k => C (g k)) k := fun l => by
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hg ⟨f l, hf l, rfl⟩)
    obtain ⟨δ, c, hδ, hc⟩ := index_one_index_type_constructors_3 (F := F) (fun o : Option ι => o.elim y w) (fun k => (t k : E))
      fun k => by rw [hr]; exact (t k).2
    obtain ⟨Q, hQ, hQe⟩ := hD F M E ι a s w hw φ (e' + 1) (Fin.cons (f l) g) (Fin.cons δ fun k => -c k)
      (Fin.cases (hf l) h_g_property_3) (by
        rw [← hy, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, map_neg, ← hc, hgg, ← ht, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [IntermediateField.smul_def, smul_eq_mul]
        ring)
    obtain ⟨t', ht'⟩ := mvpoly_span_decomposition h Q fun α => hh (hQ α)
    refine ⟨δ, hδ, Sum.elim t' c, ?_⟩
    rw [Fin.sum_univ_succ] at hQe
    simp only [Fin.cons_zero, Fin.cons_succ, map_neg, neg_mul, Finset.sum_neg_distrib] at hQe
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add] at hQe
    rw [hQe, ht', Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  choose δ hδ ht using key
  have := char_poly_eval_bound (map (algebraMap F M)) (fun l => map (algebraMap F M) (δ l) * C (f l)) _ (fun c hc l => by
    simp_rw [← mul_assoc, ← map_mul] at hc
    exact (mul_eq_zero.1 (algebraic_independent_cons hl _ hc l)).resolve_right (hδ l)) ht
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  omega

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
