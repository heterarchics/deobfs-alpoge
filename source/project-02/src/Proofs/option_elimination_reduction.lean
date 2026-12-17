module
public import Proofs.elimination_option_reduction

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_elimination_reduction
open MvPolynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

namespace elimination_injection_lemmas

theorem height_rename_injective_number_field_approximation_and_witt_vectors {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (h : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

theorem map_rename_aeval_commute {σ τ F : Type} [CommRing F] (P : Polynomial (MvPolynomial σ ℤ)) (ρ : σ → τ)
    (v : τ → F) :
    (P.map (rename ρ).toRingHom).map (aeval v).toRingHom = P.map (aeval (v ∘ ρ)).toRingHom := by
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext fun q => by
    change aeval v (rename ρ q) = aeval (v ∘ ρ) q
    rw [aeval_rename]

theorem sum_option_reassoc_injective {γ ι : Type} : Function.Injective (sum_option_elim : γ ⊕ Option ι → (γ ⊕ Unit) ⊕ ι) := by
  rintro (a | _ | a) (b | _ | b) h <;> simp_all [sum_option_elim]

def sum_elim_injection_elimination_injection_lemmas {γ ι : Type} (l : ι) : (γ ⊕ Unit) ⊕ {i // i ≠ l} → γ ⊕ ι :=
  Sum.elim (Sum.elim Sum.inl fun _ => Sum.inr l) fun i => Sum.inr i.1

theorem sum_elim_injection_is_injective {γ ι : Type} (l : ι) : Function.Injective (sum_elim_injection_elimination_injection_lemmas (γ := γ) l) := by
  rintro ((a | _) | ⟨a, ha⟩) ((b | _) | ⟨b, hb⟩) h <;> simp only [sum_elim_injection_elimination_injection_lemmas, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq] at h ⊢
  · exact h
  · exact hb h.symm
  · exact ha h
  · exact Subtype.ext h

def algebraic_element_condition {γ ι F : Type} [Field F] (E : ℕ) (c : γ → F) (y : ι → AlgebraicClosure F) (n : ι → ℕ)
    (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (l : ι) : Prop :=
  y l = n l ∨ ((P l).natDegree ≤ E ∧ (∀ k, bounded_height_number_field_structure E ((P l).coeff k)) ∧
    (P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom ≠ 0 ∧
    Polynomial.aeval (y l) ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom) = 0)

theorem index_type_constructor (reduce_polynomial_identity_to_S : elimination_with_option_statement) (m : ℕ) : ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F]
    [CharZero F] (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F) (S : Finset ι), S.card = m →
    card ι ≤ M → (∀ i, bounded_height_number_field_structure g (Y i)) → bounded_height_framework.option_elimination_reduction.fiber_nonempty_noether_lemma_and_nullstellensatz Y (algebraMap F (AlgebraicClosure F) ∘ c) →
    ∃ (y : ι → AlgebraicClosure F) (n : ι → ℕ) (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) ∧
      ∀ l, n l ≤ bounded_height_framework.option_elimination_reduction.aux_bound_exp M g ∧ (l ∈ S → algebraic_element_condition (bounded_height_framework.option_elimination_reduction.aux_bound_exp M g) c y n P l) := by
  induction m with
  | zero =>
    intro γ ι κ F _ _ _ _ _ M g Y c S hS _ _ h_solution_exists
    obtain ⟨y, hy⟩ := h_solution_exists
    refine ⟨y, 0, 0, hy, fun l => ⟨Nat.zero_le _, fun hl => ?_⟩⟩
    simp [Finset.card_eq_zero.mp hS] at hl
  | succ m ih =>
    intro γ ι κ F _ _ _ _ _ M g Y c S hS hM hY h_solution_exists
    classical
    obtain ⟨l, hl⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have hS' : (S.erase l).card = m := by rw [Finset.card_erase_of_mem hl, hS]; rfl
    set φ := Equiv.optionSubtypeNe l
    set Y' : κ → MvPolynomial (γ ⊕ Option {i // i ≠ l}) ℤ := fun k => rename (Sum.map id φ.symm) (Y k) with hY'
    have hinj : Function.Injective (Sum.map id φ.symm : γ ⊕ ι → _) :=
      Sum.map_injective.mpr ⟨Function.injective_id, φ.symm.injective⟩
    have hM' : card (Option {i // i ≠ l}) ≤ M := by rw [Fintype.card_congr φ]; exact hM
    have h_bounded_height_10 : ∀ k, bounded_height_number_field_structure g (Y' k) := fun k => height_rename_injective_number_field_approximation_and_witt_vectors hinj (hY k)
    have hcomp : ∀ w : ι → AlgebraicClosure F,
        Sum.elim (algebraMap F _ ∘ c) (w ∘ φ) ∘ Sum.map id φ.symm = Sum.elim (algebraMap F _ ∘ c) w := by
      intro w; funext x; rcases x with j | i <;> simp
    rcases reduce_polynomial_identity_to_S γ {i // i ≠ l} κ F M g Y' c hM' h_bounded_height_10 with ⟨t, ht, reduce_poly_result⟩ | ⟨Q, hq_exists, hQb, h_log_height_nonneg_2, h_polynomial_case⟩
    ·
      set S'' : Finset {i // i ≠ l} := (S.erase l).subtype (· ≠ l)
      have hS'' : S''.card = m := by
        rw [Finset.card_subtype, Finset.filter_true_of_mem fun i hi => Finset.ne_of_mem_erase hi, hS']
      obtain ⟨y', n', P', hy', h'⟩ := ih (γ ⊕ Unit) {i // i ≠ l} κ F M g (fun k => rename sum_option_elim (Y' k))
        (Sum.elim c fun _ => (t : F)) S'' hS'' ((Fintype.card_subtype_le _).trans hM)
        (fun k => height_rename_injective_number_field_approximation_and_witt_vectors sum_option_reassoc_injective (h_bounded_height_10 k)) reduce_poly_result
      set ρ : (γ ⊕ Unit) ⊕ {i // i ≠ l} → γ ⊕ ι := sum_elim_injection_elimination_injection_lemmas l
      have hρ : Function.Injective ρ := sum_elim_injection_is_injective l
      let y : ι → AlgebraicClosure F := fun i => if h : i = l then (t : AlgebraicClosure F) else y' ⟨i, h⟩
      let n : ι → ℕ := fun i => if h : i = l then t else n' ⟨i, h⟩
      let P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ) :=
        fun i => if h : i = l then 0 else (P' ⟨i, h⟩).map (rename ρ).toRingHom
      have h_sum_elim_eq_2 : (Sum.elim (algebraMap F _ ∘ Sum.elim c fun _ => (t : F)) y' ∘ sum_option_elim) ∘ Sum.map id φ.symm =
          Sum.elim (algebraMap F _ ∘ c) y := by
        funext x
        rcases x with j | i
        · simp [sum_option_elim]
        · by_cases hi : i = l
          · subst hi; simp [φ, sum_option_elim, y]
          · simp [φ, sum_option_elim, y, hi, Equiv.optionSubtypeNe_symm_of_ne hi]
      have frame_derivative_formula : (Sum.elim c fun i => (n i : F)) ∘ ρ = Sum.elim (Sum.elim c fun _ => (t : F)) fun i => (n' i : F) := by
        funext x
        rcases x with (j | _) | ⟨j, hj⟩
        · simp [ρ, sum_elim_injection_elimination_injection_lemmas]
        · simp [ρ, sum_elim_injection_elimination_injection_lemmas, n]
        · simp [ρ, sum_elim_injection_elimination_injection_lemmas, n, hj]
      refine ⟨y, n, P, fun k => ?_, fun i => ⟨?_, fun hiS => ?_⟩⟩
      · have := hy' k
        rwa [hY', aeval_rename, aeval_rename, h_sum_elim_eq_2] at this
      · by_cases hi : i = l
        · simpa [n, hi] using ht
        · simpa [n, hi] using (h' ⟨i, hi⟩).1
      · by_cases hi : i = l
        · left; simp [y, n, hi]
        · have hmem : (⟨i, hi⟩ : {i // i ≠ l}) ∈ S'' := Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hi, hiS⟩)
          rcases (h' ⟨i, hi⟩).2 hmem with h1 | ⟨hd, hb, h0, hr⟩
          · left; simpa [y, n, hi] using h1
          · right
            simp only [y, P, hi, ↓reduceDIte]
            rw [map_rename_aeval_commute, frame_derivative_formula]
            refine ⟨Polynomial.natDegree_map_le.trans hd, fun k => ?_, h0, hr⟩
            rw [Polynomial.coeff_map]
            exact height_rename_injective_number_field_approximation_and_witt_vectors hρ (hb k)
    · obtain ⟨y, n, P, hy, h⟩ := ih γ ι κ F M g Y c (S.erase l) hS' hM hY h_solution_exists
      refine ⟨y, n, fun i => if i = l then Q.map (rename Sum.inl).toRingHom else P i, hy, fun i => ⟨(h i).1, ?_⟩⟩
      intro hi
      by_cases zero_set_degree_bound_degree_bounds_and_linear_dependence : i = l
      · subst zero_set_degree_bound_degree_bounds_and_linear_dependence
        have complex_sign_to_zmod2 : (Q.map (rename Sum.inl).toRingHom).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom =
            Q.map (aeval c).toRingHom := by
          rw [map_rename_aeval_commute]; rfl
        right
        simp only [↓reduceIte, complex_sign_to_zmod2]
        refine ⟨Polynomial.natDegree_map_le.trans hq_exists, fun k => ?_, h_log_height_nonneg_2, ?_⟩
        · rw [Polynomial.coeff_map]; exact height_rename_injective_number_field_approximation_and_witt_vectors Sum.inl_injective (hQb k)
        · have := h_polynomial_case (y ∘ φ) fun k => by
            rw [hY', aeval_rename, hcomp]; exact hy k
          simpa [φ] using this
      · have := (h i).2 (Finset.mem_erase.mpr ⟨zero_set_degree_bound_degree_bounds_and_linear_dependence, hi⟩)
        simpa only [algebraic_element_condition, zero_set_degree_bound_degree_bounds_and_linear_dependence, ↓reduceIte] using this

end elimination_injection_lemmas

theorem option_elim_implies_plain_elimination_option_elimination_reduction_3 : elimination_injection_lemmas := by
  intro reduce_polynomial_identity_to_S γ ι κ F _ _ _ _ _ M g Y c hM hY h_solution_exists
  obtain ⟨y, n, P, hy, h⟩ := elimination_injection_lemmas.index_type_constructor reduce_polynomial_identity_to_S _ γ ι κ F M g Y c Finset.univ rfl hM hY h_solution_exists
  exact ⟨y, n, P, hy, fun l => ⟨(h l).1, (h l).2 (Finset.mem_univ l)⟩⟩

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_elimination_reduction
