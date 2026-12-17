import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

namespace periodic_weight_decomposition

open Function

theorem periodic_weight_sum_decomposition {α : Type} (f : α → α) (hf : ∀ x, 0 < minimalPeriod f x) (Z : Finset α) : (∀ x, f x ∈ Z ↔ x ∈ Z) →
    ∃ R ⊆ Z, (∀ x ∈ Z, f x = x → x ∈ R) ∧
      ∀ w : α → ℤ, (∀ x, w (f x) = w x) → ∑ x ∈ Z, w x = ∑ x ∈ R, minimalPeriod f x * w x := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    intro morphism_evaluation_at_points
    rcases Z.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · exact ⟨∅, Subset.rfl, by simp, by simp⟩
    let O := (range (minimalPeriod f y)).image fun k => f^[k] y
    have h_aeval_in_o : ∀ x, x ∈ O ↔ ∃ k, f^[k] y = x := fun x => ⟨fun h => (mem_image.1 h).imp fun _ h => h.2, fun ⟨k, h⟩ =>
      mem_image.2 ⟨_, mem_range.2 (Nat.mod_lt k (hf y)), iterate_mod_minimalPeriod_eq.trans h⟩⟩
    have it : ∀ {β : Type} (w : α → β), (∀ x, w (f x) = w x) → ∀ x ∈ O, w x = w y := fun w hw x hx => by
      obtain ⟨k, rfl⟩ := (h_aeval_in_o x).1 hx
      clear hx
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', hw, ih]
    have h_eval_eq_5 : O ⊆ Z := fun x hx => (it (· ∈ Z) (fun x => propext (morphism_evaluation_at_points x)) x hx).symm ▸ hy
    have measurable_option_wrap : y ∈ O := (h_aeval_in_o y).2 ⟨0, rfl⟩
    have back : ∀ x, f^[minimalPeriod f x - 1] (f x) = x := fun x => by
      rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel (hf x), iterate_minimalPeriod]
    obtain ⟨R, r1, r2, real_inequality_convexity⟩ := ih (Z \ O) (sdiff_ssubset h_eval_eq_5 ⟨y, measurable_option_wrap⟩) fun x => by
      rw [mem_sdiff, mem_sdiff, morphism_evaluation_at_points, h_aeval_in_o, h_aeval_in_o]
      exact and_congr_right fun _ => not_congr ⟨fun ⟨k, h⟩ => ⟨_, by rw [iterate_add_apply, h, back]⟩,
        fun ⟨k, h⟩ => ⟨k + 1, by rw [iterate_succ_apply', h]⟩⟩
    refine ⟨insert y R, insert_subset hy (r1.trans sdiff_subset), fun x hx h => ?_, fun w hw => ?_⟩
    · by_cases h1 : x ∈ O
      · refine mem_insert.2 (.inl ?_)
        refine (it (x = ·) (fun z => propext ⟨fun e => ?_, fun e => e ▸ h.symm⟩) x h1) ▸ rfl
        rw [← back z, ← e, iterate_fixed h]
      · exact mem_insert_of_mem (r2 x (mem_sdiff.2 ⟨hx, h1⟩) h)
    · rw [sum_insert fun h => (mem_sdiff.1 (r1 h)).2 measurable_option_wrap, ← real_inequality_convexity w hw, ← sum_sdiff h_eval_eq_5, add_comm, sum_congr rfl (it w hw),
        sum_const, card_image_of_injOn (by simpa using iterate_injOn_Iio_minimalPeriod), card_range, nsmul_eq_mul]

end periodic_weight_decomposition

theorem main_result_275 : ramification_decomposition_from_group_action := by
  intro hA hH L K _ _ _ _ X E φ e ζ d s hp
  have hφ : IsOfFinOrder φ := isOfFinOrder_iff_pow_eq_one.2 ⟨e, hp.pos, hp.pow⟩
  have pr := ((hA L K X).2.2 φ φ).2.2.2.2.2.1 hφ
  obtain ⟨h, Z, derivation_pair_in_closure, total_scale⟩ := hH L K φ hφ
  have inv : ∀ P, galois_action_period φ (base_tag_true φ P) = galois_action_period φ P := fun P =>
    Function.minimalPeriod_apply (Function.minimalPeriod_pos_iff_mem_periodicPts.1 (pr P).1)
  obtain ⟨R, r1, r2, real_inequality_convexity⟩ := periodic_weight_decomposition.periodic_weight_sum_decomposition (base_tag_true φ) (fun P => (pr P).1) (Z ∪ E.support) fun P => by
    simp only [mem_union, derivation_pair_in_closure, inv, Finsupp.mem_support_iff, hp.inv]
  have e1 : (s : ℤ) = ∑ Q ∈ R, E Q * galois_action_period φ Q := by
    rw [← hp.card, divisor_data.degree_2, Finsupp.sum_of_support_subset _ subset_union_right _ fun _ _ => rfl, real_inequality_convexity _ hp.inv]
    exact sum_congr rfl fun Q _ => mul_comm _ _
  refine ⟨h, R, ?_, e1, fun Q hQ => ?_, fun P h1 h2 => r2 P (mem_union_right _ (by simp [h1])) h2⟩
  · rw [sum_subset subset_union_left (s₂ := Z ∪ E.support) fun P _ hP => by
      rw [not_not.1 (mt (derivation_pair_in_closure P).2 hP), Nat.div_self hφ.orderOf_pos]; rfl, real_inequality_convexity _ fun P => by rw [inv]] at total_scale
    have e2 : (d : ℤ) + 2 = 2 * genus_2 L K + s := by exact_mod_cast hp.deg
    rw [show (d : ℤ) = 2 * genus_2 L K - 2 + s by omega, total_scale, e1, add_assoc, ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun Q _ => ?_)
    have : (galois_action_period φ Q : ℤ) * (orderOf φ / galois_action_period φ Q : ℕ) = orderOf φ := by exact_mod_cast Nat.mul_div_cancel' (pr Q).2
    change (galois_action_period φ Q : ℤ) * _ + _ = _
    linear_combination this
  · refine (mem_union.1 (r1 hQ)).symm.imp (fun h => (hp.red Q).resolve_left (Finsupp.mem_support_iff.1 h)) fun h => ?_
    exact (Nat.le_of_dvd hφ.orderOf_pos (pr Q).2).lt_of_ne ((derivation_pair_in_closure Q).1 h)

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
