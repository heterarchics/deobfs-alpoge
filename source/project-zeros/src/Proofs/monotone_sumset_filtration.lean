module
public import Proofs.function_encoding_boundedness

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.sub_base_case

def finset_support_sum {l : ℕ} (L : Finset (Fin l)) (s : bool_vec l) : bool_vec l := ∑ i ∈ L, Pi.single i (s i)

private lemma sum_inl_preserved {ι B : Type} {f : (ι → F) → F} (h : depends_on_single_coord f) : depends_on_single_coord fun y : ι ⊕ B → F => f fun j => y (.inl j) := by
  obtain ⟨i, φ, hφ⟩ := h
  exact ⟨.inl i, φ, fun y => hφ _⟩

private lemma projection_is_monotone {ι : Type} (i : ι) : depends_on_single_coord fun x : ι → F => x i := ⟨i, id, fun _ => rfl⟩

lemma monotone_composition_with_shift {l : ℕ} {Q K : Type} [Fintype Q] [Fintype K] (r : K → bool_vec l × Q) (L : Finset (Fin l)) :
    ∀ {ι : Type} {s : (ι → F) → bool_vec l} {u : (ι → F) → bool_vec l × Q → F} {v : (ι → F) → K → F},
      (∀ i, depends_on_single_coord (s · i)) → (∀ p, depends_on_single_coord (u · p)) → (∀ k, depends_on_single_coord (v · k)) →
      expressible_by_small_circuit (129 * #L * card (bool_vec l × Q) + card K) fun x =>
        of_submodule (∀ k, v x k = u x ((r k).1 + finset_support_sum L (s x), (r k).2)) := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    intro ι s u v hs hu boolean_component_weight
    refine (universal_quantifier_measure_bound fun k => measurable_ternary_op (boolean_component_weight k) (hu (r k)) (boolean_component_weight k) fun a b _ => a = b).mono (by simp) fun x => ?_
    simp [finset_support_sum]
  | @insert i L hi ih =>
    intro ι s u v hs hu boolean_component_weight
    have lift_sign_type_complexity : expressible_by_small_circuit (card (bool_vec l × Q) * 128) fun y : ι ⊕ (bool_vec l × Q) → F =>
        of_submodule (∀ p : bool_vec l × Q, y (.inr p) = if s (fun j => y (.inl j)) i = 1
          then u (fun j => y (.inl j)) (p.1 + Pi.single i 1, p.2) else u (fun j => y (.inl j)) p) :=
      universal_quantifier_measure_bound fun p => four_argument_predicate_bound (projection_is_monotone (Sum.inr p : ι ⊕ (bool_vec l × Q))) (sum_inl_preserved (hs i)) (sum_inl_preserved (hu p)) (sum_inl_preserved (hu _))
        fun a b c e => a = if b = 1 then e else c
    have h := conjunction_measure_additive lift_sign_type_complexity (ih (ι := ι ⊕ (bool_vec l × Q)) (s := fun y => s fun j => y (.inl j))
      (u := fun y p => y (.inr p)) (v := fun y => v fun j => y (.inl j)) (fun j => sum_inl_preserved (hs j))
      (fun p => projection_is_monotone (Sum.inr p : ι ⊕ (bool_vec l × Q))) (fun k => sum_inl_preserved (boolean_component_weight k)))
    refine degree_monotone_circuit_complexity_encoding (sum_elimination_measure (q := fun x => ∀ k, v x k = u x ((r k).1 + finset_support_sum (insert i L) (s x), (r k).2)) h
      (fun x p => u x (p.1 + Pi.single i (s x i), p.2)) fun x b => ?_) ?_
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have hsum : finset_support_sum (insert i L) (s x) = finset_support_sum L (s x) + Pi.single i (s x i) := by
        rw [finset_support_sum, finset_support_sum, Finset.sum_insert hi, add_comm]
      constructor
      · rintro ⟨h1, h2⟩
        have hb : b = fun p => u x (p.1 + Pi.single i (s x i), p.2) := by
          funext p
          rcases binary_field_element_circuit_complexity_encoding_3 (s x i) with h | h <;> simp [h, h1 p]
        refine ⟨hb, fun k => ?_⟩
        rw [h2 k, hb, hsum]
        simp only [add_assoc]
      · rintro ⟨rfl, h⟩
        refine ⟨fun p => ?_, fun k => ?_⟩
        · rcases binary_field_element_circuit_complexity_encoding_3 (s x i) with h | h <;> simp [h]
        · rw [h k, hsum]
          simp only [add_assoc]
    · rw [Finset.card_insert_of_notMem hi]
      apply le_of_eq
      ring

lemma monotone_composition_without_fintype_filter {l : ℕ} {Q K ι : Type} [Fintype Q] [Fintype K] (r : K → bool_vec l × Q) {s : (ι → F) → bool_vec l}
    {u : (ι → F) → bool_vec l × Q → F} {v : (ι → F) → K → F} (hs : ∀ i, depends_on_single_coord (s · i)) (hu : ∀ p, depends_on_single_coord (u · p))
    (boolean_component_weight : ∀ k, depends_on_single_coord (v · k)) :
    expressible_by_small_circuit (129 * l * card (bool_vec l × Q) + card K) fun x => of_submodule (∀ k, v x k = u x ((r k).1 + s x, (r k).2)) := by
  simpa [finset_support_sum, Finset.univ_sum_single] using monotone_composition_with_shift r Finset.univ hs hu boolean_component_weight

lemma monotone_shift_consistency {l T : ℕ} (τ : bool_vec l → bool_vec T) (Q K : Type) [Fintype Q] [Fintype K] (r : K → bool_vec l × Q) :
    expressible_by_small_shifted_circuit (card (bool_vec l × Q) + ((129 * l * card (bool_vec l × Q) + card (bool_vec l × Q)) +
      (129 * l * card (bool_vec l × Q) + card K))) fun z : bool_vec T → Fin l ⊕ bool_vec l × Q ⊕ K → F =>
      of_submodule (∀ g k, ∀ d, d = (r k).1 + (fun i => z g (.inl i)) →
        z g (.inr (.inr k)) = z (g + τ d) (.inr (.inl (d + fun i => z (g + τ d) (.inl i), (r k).2)))) := by
  classical
  have h1 := monotone_composition_without_fintype_filter (ι := bool_vec T × ((Fin l ⊕ bool_vec l × Q ⊕ K) ⊕ bool_vec l × Q)) (K := bool_vec l × Q) id
    (s := fun x i => x (0, .inl (.inl i))) (u := fun x p => x (0, .inl (.inr (.inl p))))
    (v := fun x p => x (0, .inr p)) (fun _ => projection_is_monotone _) (fun _ => projection_is_monotone _) (fun _ => projection_is_monotone _)
  have h2 := monotone_composition_without_fintype_filter (ι := bool_vec T × ((Fin l ⊕ bool_vec l × Q ⊕ K) ⊕ bool_vec l × Q)) r
    (s := fun x i => x (0, .inl (.inl i))) (u := fun x p => x (τ p.1, .inr p))
    (v := fun x k => x (0, .inl (.inr (.inr k)))) (fun _ => projection_is_monotone _) (fun _ => projection_is_monotone _) (fun _ => projection_is_monotone _)
  refine approx_monotone_increasing (approx_sum_type_extend (B := bool_vec l × Q) (approx_product_shift (T := T) (conjunction_measure_additive h1 h2))) le_rfl fun z => ?_
  simp only [← truth_value_universal_product]
  symm
  refine h_sum_indicator_eq.indicator_delta_left (fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2)))) fun b => ?_
  simp only [add_zero, Sum.elim_inl, Sum.elim_inr, id]
  constructor
  · intro H
    have hb : b = fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2))) :=
      funext fun g => funext fun p => (H g).1 p
    refine ⟨hb, fun g k d hd => ?_⟩
    subst hd
    rw [(H g).2 k, hb]
  · rintro ⟨rfl, H⟩
    exact fun g => ⟨fun p => rfl, fun k => H g k _ rfl⟩

theorem monotone_equivariant_swap {T' l T : ℕ} (ε : bool_vec T' × bool_vec l ≃+ bool_vec T) (Q : Type) [Fintype Q] (S : bool_vec l → Prop) :
    expressible_by_small_shifted_circuit_single (1000 * (l + 1) * 2 ^ l * card Q) T fun x : bool_vec T → bool_vec l × Q ⊕ Q × {j // S j} → F =>
      of_submodule (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  classical
  have two : ∀ a : bool_vec l, a + a = 0 := fun a => funext fun i => by
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize a i = x
    revert x
    decide
  have hε : ∀ g' (a d : bool_vec l), ε (g', a) + ε (0, d) = ε (g', a + d) := fun g' a d => by
    rw [← map_add, Prod.mk_add_mk, add_zero]
  have hl : l ≤ T := by
    have h := Fintype.card_congr ε.toEquiv
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add] at h
    have := Nat.pow_right_injective (le_refl 2) h
    omega
  have h := monotone_shift_consistency (fun d => ε (0, d)) Q (Q × {j // S j}) fun k => (k.2.1, k.1)
  refine ⟨Fin l, inferInstance, _, fun _ g i => (ε.symm g).2 i, by simpa using hl, approx_monotone_increasing h ?_ fun _ => rfl, ?_⟩
  · have hK : card (Q × {j // S j}) ≤ 2 ^ l * card Q := by
      rw [Fintype.card_prod, mul_comm]
      exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (by simp))
    have hB : card (bool_vec l × Q) = 2 ^ l * card Q := by simp
    rw [hB]
    calc _ ≤ 1000 * (l + 1) * (2 ^ l * card Q) := by nlinarith [Nat.zero_le (l * (2 ^ l * card Q))]
      _ = _ := by ring
  · intro _ x
    show of_submodule _ = of_submodule _
    congr 1
    apply propext
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · intro H g' a q j
      have := H (ε (g', a)) (q, j) (j.1 + a) (by simp)
      rw [hε, add_comm a, add_assoc, two, add_zero] at this
      simpa [add_comm j.1 a, add_assoc, two] using this
    · intro H g k d hd
      obtain ⟨⟨g', a⟩, rfl⟩ := ε.surjective g
      obtain ⟨q, j⟩ := k
      simp only [AddEquiv.symm_apply_apply] at hd
      subst hd
      rw [hε, add_comm _ a, ← add_assoc, two, zero_add]
      simpa [add_comm j.1 a, add_assoc, two] using H g' a q j

end
end entropy_decomposition_determinant.circuit_complexity_encoding
