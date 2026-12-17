module
public import Proofs.quadratic_field_height_bounds_5

public section

noncomputable section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open NumberField Height IsDedekindDomain Module Real diophantine_approximation_height_bounds
open valuation_height_bounds_4.mordell_heights_and_laurent_derivatives valuation_height_bounds_4.collinear_cospherical_decomposition

variable {L : Type} [Field L] [NumberField L]

private lemma valuation_nonunit_finite {y : L} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 L) | v.valuation L y ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) y).union
    (HeightOneSpectrum.Support.finite (𝓞 L) y⁻¹)).subset fun v boolean_component_weight => ?_
  rcases lt_or_gt_of_ne boolean_component_weight with h | h
  · right
    change 1 < v.valuation L y⁻¹
    rwa [(v.valuation L).one_lt_val_iff (inv_ne_zero hy), inv_inv]
  · exact Or.inl h

private lemma finite_bad_separating_primes {N : ℕ} {e : Fin N → L} (he : distinct_nonzero_tuple e) :
    {v : HeightOneSpectrum (𝓞 L) | ¬ unit_valuation_at_e e v}.Finite := by
  have hroots := Set.finite_iUnion fun a => valuation_nonunit_finite (he.2 a)
  have hdiff : (⋃ a, ⋃ b, {v : HeightOneSpectrum (𝓞 L) |
      a ≠ b ∧ v.valuation L (e a - e b) ≠ 1}).Finite := by
    refine Set.finite_iUnion fun a => Set.finite_iUnion fun b => ?_
    by_cases hab : a = b
    · simp [hab]
    · exact (valuation_nonunit_finite (sub_ne_zero.2 (he.1.ne hab))).subset fun v boolean_component_weight => boolean_component_weight.2
  refine (hroots.union hdiff).subset fun v boolean_component_weight => ?_
  simp only [unit_valuation_at_e, not_forall, not_and_or] at boolean_component_weight
  obtain ⟨a, h | ⟨b, hab, h⟩⟩ := boolean_component_weight
  · exact Or.inl (Set.mem_iUnion.2 ⟨a, h⟩)
  · exact Or.inr (Set.mem_iUnion₂.2 ⟨a, b, hab, h⟩)

private lemma finite_special_primes_two_tuples {N : ℕ} (e e' : Fin N → L) {x : L}
    (hx : ∀ a, x ≠ e a) :
    {v : HeightOneSpectrum (𝓞 L) | unit_valuation_at_e e v ∧ unit_valuation_at_e e' v ∧
      (1 < v.valuation L x ∨ ∃ a, v.valuation L (x - e a) < 1)}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) x).union (Set.finite_iUnion fun a =>
    valuation_nonunit_finite (sub_ne_zero.2 (hx a)))).subset fun v boolean_component_weight => ?_
  rcases boolean_component_weight.2.2 with h | ⟨a, h⟩
  · exact Or.inl h
  · exact Or.inr (Set.mem_iUnion.2 ⟨a, h.ne⟩)

private lemma tsum_of_decidable_pred_eq_finset_sum {α : Type*} (p : α → Prop) [DecidablePred p] (f : α → ℝ)
    (s : Finset α) (hs : ∀ a, p a → a ∈ s) :
    ∑ᶠ (a) (_ : p a), f a = ∑ a ∈ s, if p a then f a else 0 := by
  rw [finsum_eq_sum_of_support_subset _ (s := s) fun a ha => ?_]
  · exact Finset.sum_congr rfl fun a _ => finsum_eq_if
  · rw [Function.mem_support, finsum_eq_if] at ha
    by_contra h
    exact ha (ite_eq_right fun hp => h (hs a hp))

private lemma tsum_cover_bound {α ι : Type*} [Fintype ι] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {p q₁ q₂ : α → Prop} {r : ι → α → Prop} (h₁ : {a | q₁ a}.Finite) (h₂ : {a | q₂ a}.Finite)
    (hr : ∀ j, {a | r j a}.Finite) (h : ∀ a, p a → q₁ a ∨ q₂ a ∨ ∃ j, r j a) :
    ∑ᶠ (a) (_ : p a), f a ≤
      ∑ᶠ (a) (_ : q₁ a), f a + ∑ᶠ (a) (_ : q₂ a), f a + ∑ j, ∑ᶠ (a) (_ : r j a), f a := by
  classical
  have hW := (h₁.union h₂).union (Set.finite_iUnion hr)
  have hmem : ∀ a, (q₁ a ∨ q₂ a ∨ ∃ j, r j a) → a ∈ hW.toFinset := fun a ha => by
    simpa [or_assoc] using ha
  have hnn : ∀ a (q : Prop) [Decidable q], 0 ≤ if q then f a else 0 := fun a q _ => by
    split_ifs
    exacts [hf a, le_rfl]
  rw [tsum_of_decidable_pred_eq_finset_sum p f _ fun a ha => hmem a (h a ha),
    tsum_of_decidable_pred_eq_finset_sum q₁ f _ fun a ha => hmem a (Or.inl ha),
    tsum_of_decidable_pred_eq_finset_sum q₂ f _ fun a ha => hmem a (Or.inr (Or.inl ha)),
    Finset.sum_congr rfl fun j _ =>
      tsum_of_decidable_pred_eq_finset_sum (r j) f _ fun a ha => hmem a (Or.inr (Or.inr ⟨j, ha⟩)),
    Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hp : p a
  · simp only [hp, ↓reduceIte]
    have hs := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hnn a (r j a)
    rcases h a hp with hq | hq | ⟨j, hj⟩
    · simp only [hq, ↓reduceIte]
      linarith [hnn a (q₂ a)]
    · simp only [hq, ↓reduceIte]
      linarith [hnn a (q₁ a)]
    · have hle := Finset.single_le_sum (f := fun j => if r j a then f a else 0)
        (fun j _ => hnn a (r j a)) (Finset.mem_univ j)
      simp only [hj, ↓reduceIte] at hle
      linarith [hnn a (q₁ a), hnn a (q₂ a)]
  · simp only [hp, ↓reduceIte]
    exact add_nonneg (add_nonneg (hnn a _) (hnn a _)) (Finset.sum_nonneg fun j _ => hnn a _)

private lemma height_bound_two_separating_tuples {N k : ℕ} {e e' : Fin N → L} {x : Fin k → L}
    (he : distinct_nonzero_tuple e) (coroot_commutes_with_other_e : distinct_nonzero_tuple e') (hx : ∀ i a, x i ≠ e a) :
    extended_height_sum e x ≤ bad_height_sum e + bad_height_sum e' +
      ∑ i, top_val e e' fun v => 1 < v.valuation L (x i) ∨ ∃ a, v.valuation L (x i - e a) < 1 := by
  unfold extended_height_sum bad_height_sum top_val
  rw [← Finset.sum_div, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right (tsum_cover_bound (fun v => Real.log_natCast_nonneg _)
    (finite_bad_separating_primes he) (finite_bad_separating_primes coroot_commutes_with_other_e)
    (fun i => finite_special_primes_two_tuples e e' (hx i)) fun v boolean_component_weight => ?_) (Nat.cast_nonneg _)
  by_cases hg : unit_valuation_at_e e v
  · by_cases hg' : unit_valuation_at_e e' v
    · refine Or.inr (Or.inr ?_)
      rcases boolean_component_weight with ⟨a, h⟩ | ⟨i, h⟩ | ⟨a, b, hab, h⟩ | ⟨i, a, h⟩
      · exact absurd (hg a).1 h
      · exact ⟨i, hg, hg', Or.inl h⟩
      · exact absurd ((hg a).2 b hab) h.ne
      · exact ⟨i, hg, hg', Or.inr ⟨a, h⟩⟩
    · exact Or.inr (Or.inl hg')
  · exact Or.inl hg

private lemma logHeight_cons_le_sum_logHeight_one {n : ℕ} (w : Fin n → L) :
    logHeight (Fin.cons (α := fun _ => L) 1 w) ≤ ∑ j, logHeight₁ (w j) := by
  classical
  have H_product_rule := logHeight_fun_prod_eq (K := L) (x := fun j : Fin n => ![w j, 1])
    fun j h => by simpa using congrFun h 1
  simp only [← logHeight₁_eq_logHeight] at H_product_rule
  rw [← H_product_rule]
  refine le_of_eq_of_le ?_ (logHeight_comp_le
    (Fin.cons (α := fun _ => Fin n → Fin 2) (fun _ => 1) fun j l => if l = j then 0 else 1) _)
  congr 1
  funext m
  refine Fin.cases ?_ (fun j => ?_) m
  · simp
  · simp only [Function.comp_apply, Fin.cons_succ]
    rw [Finset.prod_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
    simp

private lemma height_bound_with_aux_sequence {N k : ℕ} (e : Fin N → L) (x : Fin k → L) :
    normalized_log_height_height_bounds_special_sets (prepend_one_append e x) ≤ sum_of_heights_height_bounds_special_sets e + ∑ i, ht (x i) := by
  unfold normalized_log_height_height_bounds_special_sets prepend_one_append sum_of_heights_height_bounds_special_sets ht
  rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
  refine div_le_div_of_nonneg_right ((logHeight_cons_le_sum_logHeight_one _).trans (le_of_eq ?_))
    (Nat.cast_nonneg _)
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

theorem evaluation_difference_bound_main : evaluation_difference_bound_quadratic_field_height_bounds := by
  intro L _ _ N k e e' x he coroot_commutes_with_other_e hx
  refine ⟨?_, height_bound_with_aux_sequence e x⟩
  simp only [defect_at_b, sub_sub_cancel]
  exact height_bound_two_separating_tuples he coroot_commutes_with_other_e hx

end valuation_height_bounds_4.quadratic_field_height_bounds
