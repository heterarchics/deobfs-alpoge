module

public import Proofs.signed_nat_list_evaluation

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.extended_scheme_height_properties.cone_extension

open MvPolynomial Encodable bounded_height_framework.V.algebraic_independence_bounding

section section_name_36

lemma rename_fin_val_supported {N : ℕ} (b : MvPolynomial (Fin N) ℤ) :
    rename (Fin.val : Fin N → ℕ) b ∈ supported ℤ (Set.Iio N) := by
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename _ _)).trans ?_
  intro t ht
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact i.2

lemma list_choice_exists_cone_extension {α β : Type} (p : β → α → Bool) (l : List α)
    (h : ∀ x ∈ l, ∃ y, p y x = true) :
    ∃ Y_sum_component : List β, Y_sum_component.length = l.length ∧ (Y_sum_component.zip l).all (fun q => p q.1 q.2) = true := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨Y_sum_component, hlen, cubic_diophantine_bound_for_helper_fn⟩ := ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    exact ⟨y :: Y_sum_component, by simp [hlen], by simp [hy, cubic_diophantine_bound_for_helper_fn]⟩

variable (hL : eval_ring_homomorphism_properties)
include hL

lemma inner_product_list_mul (p q : List signed_nat_list) :
    eval_at_X (signed_nat_list.mul_polynomials_signed_list_polynomial_verification p q) = (List.zipWith (fun r s => eval_at_X r * eval_at_X s) p q).sum := by
  induction p generalizing q with
  | nil => simp [signed_nat_list.mul_polynomials_signed_list_polynomial_verification, signed_nat_list.val]
  | cons r p ih =>
    cases q with
    | nil => simp [signed_nat_list.mul_polynomials_signed_list_polynomial_verification, signed_nat_list.val]
    | cons s q =>
      have := ih q
      simp only [signed_nat_list.mul_polynomials_signed_list_polynomial_verification] at this ⊢
      rw [List.zipWith_cons_cons, List.flatten_cons, eval_at_X_additive hL, eval_at_X_multiplicative hL, this,
        List.zipWith_cons_cons, List.sum_cons]

lemma inner_product_of_fn {m : ℕ} (c d : Fin m → signed_nat_list) :
    eval_at_X (signed_nat_list.mul_polynomials_signed_list_polynomial_verification (List.ofFn c) (List.ofFn d)) = ∑ i, eval_at_X (c i) * eval_at_X (d i) := by
  rw [inner_product_list_mul hL]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ,
      ih]


lemma inner_product_mixed_list {m : ℕ} (c : Fin m → signed_nat_list) (q : List signed_nat_list) (hq : q.length = m) :
    eval_at_X (signed_nat_list.mul_polynomials_signed_list_polynomial_verification (List.ofFn c) q) =
      ∑ i : Fin m, eval_at_X (c i) * eval_at_X (q[(i : ℕ)]'(by omega)) := by
  rw [inner_product_list_mul hL]
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
    cases q with
    | nil => simp at hq
    | cons s q =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hq
      rw [List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ,
        ih (fun i => c i.succ) q hq]
      rfl

lemma nullstellensatz_certificate {K : Type} [Field K] (N : ℕ) (ζ : ℕ → K) (W : signed_nat_list)
    (fr : List (signed_nat_list × signed_nat_list))
    (hD : ∀ d : Fin fr.length, eval_at_X fr[d].1 ∈ supported ℤ (Set.Iio N))
    (hp : ∀ d : Fin fr.length, eval_at_X fr[d].2 ∈ supported ℤ (Set.Iio (N + 1)))
    (aeval_ne_zero_4 : ∀ d : Fin fr.length, aeval ζ (eval_at_X fr[d].1) ≠ 0) (h_w_nonneg : aeval ζ (eval_at_X W) = 0)
    (hζ : ∀ d : Fin fr.length,
      aeval ζ (eval_at_X fr[d].1) * ζ (N + 1 + d) = aeval ζ (eval_at_X fr[d].2))
    (existence_of_differentiable_determinant_function : ∀ f ∈ supported ℤ (Set.Iio (N + 1)), aeval ζ f = 0 → eval_at_X W ∣ f)
    (q : signed_nat_list) (hq : eval_at_X q ∈ supported ℤ (Set.Iio (N + 1 + fr.length)))
    (zero_character_bounded_denominator : aeval ζ (eval_at_X q) = 0) :
    ∃ cert : signed_nat_list × List signed_nat_list, cert.1.is_witness N = true ∧
      ((cert.1.mul q).sub_2 (signed_nat_list.mul_polynomials_signed_list_polynomial_verification cert.2
        (problem_type.equations (W, fr, [], [], []) N))).is_valid_partition = true := by
  classical
  obtain ⟨E, hE, h_ideal_mem, hmem⟩ := schmidt_bass_elimination N fr.length ζ (eval_at_X W)
    (fun d => eval_at_X fr[d].1) (fun d => eval_at_X fr[d].2) hD hp aeval_ne_zero_4 h_w_nonneg hζ existence_of_differentiable_determinant_function _ hq zero_character_bounded_denominator
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hmem
  obtain ⟨exp_quadratic_approx, h_aeval_map_zero, term_beriwm⟩ := exists_bounded_vars_representative hL E N [] (by
    intro i hi
    left
    have := (mem_supported.1 hE) hi
    simpa using this)
  choose rc hrc using fun i => injective_encoding_into_fintype hL (c i)
  refine ⟨(exp_quadratic_approx, List.ofFn rc), ?_, ?_⟩
  · simp only [signed_nat_list.is_witness, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨term_beriwm, ?_⟩
    have : ¬ exp_quadratic_approx.is_valid_partition = true := by
      rw [eq_zero_iff_2 hL, h_aeval_map_zero]
      rintro rfl
      simp at h_ideal_mem
    simpa using this
  · rw [eq_zero_iff_2 hL, eval_at_X_subtractive hL, eval_at_X_multiplicative hL, sub_eq_zero, h_aeval_map_zero, ← hc]
    rw [inner_product_mixed_list hL rc _ (by simp [problem_type.equations])]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    congr 1
    · simp [problem_type.equations, (hrc 0).1]
    · refine Finset.sum_congr rfl fun d _ => ?_
      have heq : (problem_type.equations (W, fr, [], [], []) N)[(d.succ : ℕ)]'(by
          simp [problem_type.equations]) = (fr[d].1.mul [(false, [N + 1 + (d : ℕ)])]).sub_2 fr[d].2 := by
        simp [problem_type.equations]
      have hX : eval_at_X [(false, [N + 1 + (d : ℕ)])] = X (N + 1 + d) := by simp [signed_nat_list.val]
      rw [heq, (hrc d.succ).1, Fin.cons_succ, eval_at_X_subtractive hL, eval_at_X_multiplicative hL, hX]

lemma valuation_subring_polynomial_bound_cone_extension {K : Type} [Field K] [CharZero K] (a B : ℕ) (ζ : ℕ → K)
    (ch : List ℕ) (hch : ∀ i ∈ ch, a ≤ i ∧ i < B) (term_qmixkq : a ≤ B) (x : Fin ch.length → K)
    (hxz : ∀ j, x j * ζ ch[j] = 1)
    (hcov : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) → ∃ j, x j ∈ O) :
    ∃ e P : signed_nat_list, e.is_witness a = true ∧ P.bounded_by_signed_list_polynomial_verification a ch = true ∧
      P.all (fun m => m.2.any (a ≤ ·)) = true ∧
      eval_at_X (e.sub_2 P) ∈ supported ℤ (Set.Iio B) ∧ aeval ζ (eval_at_X (e.sub_2 P)) = 0 := by
  classical
  obtain ⟨e₀, he₀, g, hg, independent_on_Z⟩ := valuation_covering_ideal_existence (fun i : Fin a => ζ i) x
    (fun j => ζ ch[j]) hxz hcov
  set ι : Fin a ⊕ Fin ch.length → ℕ := Sum.elim (fun i => (i : ℕ)) fun j => ch[j]
  have hι : ζ ∘ ι = Sum.elim (fun i : Fin a => ζ i) fun j => ζ ch[j] := by
    funext i
    rcases i with i | i <;> rfl
  have vars_lt_or_mem : ∀ i ∈ (rename ι g).vars, i < a ∨ i ∈ ch := by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (vars_rename ι g hi)
    rcases k with k | k
    · exact Or.inl k.2
    · exact Or.inr (List.getElem_mem _)
  obtain ⟨re, hasFDeriv_re_of_hasDerivAt, h_bounded_vars_rep⟩ := exists_bounded_vars_representative hL (rename (Fin.val : Fin a → ℕ) e₀) a [] (by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ e₀ hi)
    exact Or.inl k.2)
  obtain ⟨subtype_mem_t, h_aeval_in_p, h_inj_encoding⟩ := injective_encoding_into_fintype hL (rename ι g)
  have h_aeval_eq_4 : aeval ζ (eval_at_X re) = aeval (fun i : Fin a => ζ i) e₀ := by
    rw [hasFDeriv_re_of_hasDerivAt, aeval_rename]
    rfl
  have aeval_eval_eq : aeval ζ (eval_at_X subtype_mem_t) = aeval (fun i : Fin a => ζ i) e₀ := by
    rw [h_aeval_in_p, aeval_rename, hι, independent_on_Z]
  have h_deformation : rename ι g ∈ Ideal.span (X '' Set.range fun j : Fin ch.length => ch[j]) := by
    have := Ideal.mem_map_of_mem (rename ι : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ) hg
    rw [Ideal.map_span] at this
    convert this using 2
    ext f
    simp only [Set.mem_image, Set.mem_range, exists_exists_and_eq_and, rename_X]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, rfl⟩
  refine ⟨re, subtype_mem_t, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [signed_nat_list.is_witness, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨h_bounded_vars_rep, ?_⟩
    have : ¬ re.is_valid_partition = true := by
      rw [eq_zero_iff_2 hL]
      intro h0
      rw [h0, map_zero] at h_aeval_eq_4
      exact he₀ h_aeval_eq_4.symm
    simpa using this
  · simp only [signed_nat_list.bounded_by_signed_list_polynomial_verification, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_iff_mem]
    intro m hm i hi
    refine vars_lt_or_mem i ((mem_vars_iff_mem_support i).2 ⟨_, h_inj_encoding m hm, ?_⟩)
    simpa [Multiset.toFinsupp_support] using hi
  · simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
    intro m hm
    obtain ⟨i, hi, hmi⟩ := (mem_ideal_span_X_image.1 h_deformation) _ (h_inj_encoding m hm)
    obtain ⟨j, rfl⟩ := hi
    refine ⟨ch[j], ?_, (hch _ (List.getElem_mem _)).1⟩
    have : (m.2 : Multiset ℕ).count ch[j] ≠ 0 := by simpa [Multiset.toFinsupp_apply] using hmi
    simpa using Multiset.count_ne_zero.1 this
  · rw [eval_at_X_subtractive hL]
    refine Subalgebra.sub_mem _ ?_ ?_
    · rw [hasFDeriv_re_of_hasDerivAt]
      exact supported_mono (Set.Iio_subset_Iio term_qmixkq) (rename_fin_val_supported e₀)
    · rw [h_aeval_in_p, mem_supported]
      intro i hi
      rcases vars_lt_or_mem i hi with h | h
      · exact lt_of_lt_of_le h term_qmixkq
      · exact (hch i h).2
  · rw [eval_at_X_subtractive hL, map_sub, h_aeval_eq_4, aeval_eval_eq, sub_self]

end section_name_36

end bounded_height_framework.V.extended_scheme_height_properties.cone_extension
