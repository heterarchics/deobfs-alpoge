module
public import Proofs.local_consistency_domain

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace sign_decomposition_obstruction

section h_section_41
variable {I : Type} [Fintype I] {w : I → ℕ} {i i' : I} {k k' s : ℕ}

def identity_lift_in_equivalence_class (w : I → ℕ) (i : I) : ℕ := ∑ i', if Fintype.equivFin I i' < Fintype.equivFin I i then w i' else 0

lemma partial_sum_plus_weight_eq_prefix_sum (w : I → ℕ) (i : I) :
    identity_lift_in_equivalence_class w i + w i = ∑ i', if Fintype.equivFin I i' ≤ Fintype.equivFin I i then w i' else 0 := by
  have hw : w i = ∑ i', if i' = i then w i' else 0 := by simp
  rw [identity_lift_in_equivalence_class, hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rcases lt_trichotomy (Fintype.equivFin I i') (Fintype.equivFin I i) with h | h | h
  · have : i' ≠ i := fun e => by subst e; exact lt_irrefl _ h
    simp [h, h.le, this]
  · obtain rfl := (Fintype.equivFin I).injective h
    simp
  · have : i' ≠ i := fun e => by subst e; exact lt_irrefl _ h
    simp [not_lt.2 h.le, not_le.2 h, this]

lemma partial_sum_monotone_bounded_encoding_sum_decomposition (h : Fintype.equivFin I i < Fintype.equivFin I i') : identity_lift_in_equivalence_class w i + w i ≤ identity_lift_in_equivalence_class w i' := by
  rw [partial_sum_plus_weight_eq_prefix_sum, identity_lift_in_equivalence_class]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans_lt h) h2
  · exact Nat.zero_le _
  · exact le_rfl

lemma partial_sum_plus_weight_le_total (w : I → ℕ) (i : I) : identity_lift_in_equivalence_class w i + w i ≤ ∑ i, w i := by
  rw [partial_sum_plus_weight_eq_prefix_sum]
  exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp

lemma partial_sum_decomposition_unique_index (hk : k < w i) (hk' : k' < w i') (h : identity_lift_in_equivalence_class w i + k = identity_lift_in_equivalence_class w i' + k') : i = i' := by
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I i') with h' | h' | h'
  · have := partial_sum_monotone_bounded_encoding_sum_decomposition (w := w) h'; omega
  · exact (Fintype.equivFin I).injective h'
  · have := partial_sum_monotone_bounded_encoding_sum_decomposition (w := w) h'; omega

lemma exists_partial_sum_decomposition (hs : s < ∑ i, w i) : ∃ i k, k < w i ∧ identity_lift_in_equivalence_class w i + k = s := by
  let f : (Σ i, Fin (w i)) → Fin (∑ i, w i) := fun a =>
    ⟨identity_lift_in_equivalence_class w a.1 + a.2, by have := partial_sum_plus_weight_le_total w a.1; omega⟩
  have hf : f.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h : identity_lift_in_equivalence_class w i + k = identity_lift_in_equivalence_class w i' + k' := congrArg Fin.val h
    obtain rfl := partial_sum_decomposition_unique_index k.2 k'.2 h
    obtain rfl : k = k' := Fin.ext (by omega)
    rfl
  obtain ⟨⟨i, k⟩, hk⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2 ⟨s, hs⟩
  exact ⟨i, k, k.2, congrArg Fin.val hk⟩
end h_section_41

variable {𝓦 : gate_structure} {V P E I S Λ U C : Type} [Fintype V] [Fintype P] [Fintype I] [Fintype S] [Fintype U] [Fintype C]
  {z M N : ℕ} {en : P → Bool → V}

def lift_to_QD (en : P → Bool → V) (sl : S → Fin z) (θ : S → P → 𝓦.W) (v : V) (s : P × Fin z) : 𝓦.W :=
  if ∃ b, en s.1 b = v then Function.extend sl (fun a => θ a s.1) 0 s.2 else 0

lemma en_sl_theta_eval {sl : S → Fin z} (hi : sl.Injective) (θ : S → P → 𝓦.W) {v : V} {p : P} (h : ∃ b, en p b = v)
    (a : S) : lift_to_QD en sl θ v (p, sl a) = θ a p := by
  simp [lift_to_QD, h, hi.extend_apply]

lemma sum_reindex_with_en_sl {sl : S → Fin z} (hi : sl.Injective) (hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M)
    (Φ : (V → P × Fin z → 𝓦.W) → p_adic_condition) : ∑ θ : S → P → 𝓦.W, Φ (lift_to_QD en sl θ) =
      ∑ y : V → P × Fin z → 𝓦.W, lift_equiv (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) * Φ y *
        lift_equiv (fast_growing_structure en (fun _ => M) y) := by
  have h0 : ∀ (θ : S → P → 𝓦.W) v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → lift_to_QD en sl θ v s = 0 := by
    intro θ v s hs
    unfold lift_to_QD
    split_ifs with boolean_component_weight
    · exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hs ⟨boolean_component_weight, (hr _).1 ⟨a, ha⟩⟩
    · rfl
  have hg : ∀ θ : S → P → 𝓦.W, fast_growing_structure en (fun _ => M) (lift_to_QD en sl θ) := by
    intro θ p j hj
    obtain ⟨a, rfl⟩ := (hr j).2 hj
    rw [en_sl_theta_eval hi θ ⟨false, rfl⟩, en_sl_theta_eval hi θ ⟨true, rfl⟩]
  refine Finset.sum_of_injOn (lift_to_QD en sl) (fun θ _ θ' _ h => ?_) (by simp [Set.MapsTo])
    (fun y _ hy => ?_) (fun θ _ => ?_)
  · funext a p
    have := congrFun (congrFun h (en p false)) (p, sl a)
    rwa [en_sl_theta_eval hi θ ⟨false, rfl⟩, en_sl_theta_eval hi θ' ⟨false, rfl⟩] at this
  · by_contra kernel_nonzero
    have h1 := prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul (left_ne_zero_of_mul kernel_nonzero))
    have h2 := prop_to_field_indicator_nonzero_implies_true (right_ne_zero_of_mul kernel_nonzero)
    refine hy ⟨fun a p => y (en p true) (p, sl a), by simp, funext fun v => funext fun s => ?_⟩
    obtain ⟨p, j⟩ := s
    by_cases hs : (∃ b, en p b = v) ∧ j < M
    · obtain ⟨⟨b, rfl⟩, hM⟩ := hs
      obtain ⟨a, rfl⟩ := (hr j).2 hM
      rw [en_sl_theta_eval hi _ ⟨b, rfl⟩]
      cases b
      · exact (h2 p (sl a) hM).symm
      · rfl
    · rw [h0 _ _ _ hs, h1 v _ hs]
  · rw [positive_eq_one (h0 θ), positive_eq_one (hg θ)]
    ring

variable [hz : Fact (2 ≤ z)]
def build_triple (z : ℕ) [hz : Fact (2 ≤ z)] (n : ℕ) : Fin z := ⟨n % z, Nat.mod_lt _ (by have := hz.out; omega)⟩
lemma bounded_by {n : ℕ} (h : n < z) : (build_triple z n : ℕ) = n := by
  simp [build_triple, Nat.mod_eq_of_lt h]

def lift_assignment_with_offset (eg : V → E → P) {m : ℕ} (A : V → (Λ ⊕ E × Fin m → 𝓦.W) → p_adic_condition) (on : Prop) (o : ℕ) (v : V)
    (w : Λ ⊕ P × Fin z → 𝓦.W) : p_adic_condition :=
  if on then A v fun l => w (l.map id fun q => (eg v q.1, build_triple z (o + q.2))) else 1

lemma construction_bounded_encoding_sum_decomposition (eg : V → E → P) {m : ℕ} {A : V → (Λ ⊕ E × Fin m → 𝓦.W) → p_adic_condition} (hA : ∀ v, 𝓦.shift_le_x _ (A v)) (on : Prop)
    (o : ℕ) (v : V) : 𝓦.shift_le_x (Λ ⊕ P × Fin z) (lift_assignment_with_offset eg A on o v) := by
  unfold lift_assignment_with_offset
  split_ifs
  · exact gate_structure.comp (hA v) _
  · exact 𝓦.ring_hom_agreement_on_vanishing_elements 1 (.inr rfl)

lemma product_bound_bounded_encoding_sum_decomposition (eg : V → E → P) (h_surjective_family : ∀ v e, ∃ b, en (eg v e) b = v) (on : I → Prop) (m : I → ℕ)
    (A : ∀ i, V → (Λ ⊕ E × Fin (m i) → 𝓦.W) → p_adic_condition) (hA : ∀ i v, 𝓦.shift_le_x _ (A i v)) {wd : I → ℕ}
    (hw : ∀ i, wd i = if on i then m i else 0) (hM : M = ∑ i, wd i) (h_m_le_z : M ≤ z) :
    decomposition_bounded_approximation_arrays (card V * (card P * M + count_in_set on)) en (fun _ => M)
      (fun x => ∏ i, if on i then
        ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) else 1)
      (id : P × Fin z → P × Fin z) (fun v s => (∃ b, en s.1 b = v) ∧ s.2 < M)
      fun v i => lift_assignment_with_offset eg (A i) (on i) (identity_lift_in_equivalence_class wd i) v := by
  have hm : ∀ i, on i → wd i = m i := fun i h => by rw [hw, ite_eq_left h]
  have hle : ∀ i, identity_lift_in_equivalence_class wd i + wd i ≤ M := fun i => hM ▸ partial_sum_plus_weight_le_total wd i
  let sl : (Σ i : {i // on i}, Fin (m i)) → Fin z := fun a => build_triple z (identity_lift_in_equivalence_class wd a.1.1 + a.2)
  have group_action_jet_smoothness : ∀ a, (sl a : ℕ) = identity_lift_in_equivalence_class wd a.1.1 + a.2 := fun a => bounded_by (by
    have := hle a.1.1; have := hm _ a.1.2; have := a.2.2; omega)
  have hi : sl.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h := congrArg Fin.val h
    simp only [group_action_jet_smoothness] at h
    obtain rfl : i = i' := Subtype.ext (partial_sum_decomposition_unique_index (by rw [hm _ i.2]; exact k.2) (by rw [hm _ i'.2]; exact k'.2) h)
    obtain rfl : k = k' := Fin.ext (by omega)
    rfl
  have hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M := by
    intro s
    constructor
    · rintro ⟨⟨i, k⟩, rfl⟩
      simp only [group_action_jet_smoothness]
      have := hle i.1; have := hm _ i.2; have := k.2; omega
    · intro hs
      obtain ⟨i, k, hk, he⟩ := exists_partial_sum_decomposition (w := wd) (hM ▸ hs)
      have hon : on i := by_contra fun h => by rw [hw, ite_eq_right h] at hk; omega
      exact ⟨⟨⟨i, hon⟩, ⟨k, hm i hon ▸ hk⟩⟩, Fin.ext (by rw [group_action_jet_smoothness]; exact he)⟩
  have hoff : ∀ i v (w : Λ ⊕ P × Fin z → 𝓦.W), ¬ on i → lift_assignment_with_offset eg (A i) (on i) (identity_lift_in_equivalence_class wd i) v w = 1 := fun _ _ _ hn => ite_eq_right hn
  refine ⟨fun v i => construction_bounded_encoding_sum_decomposition eg (hA i) _ _ v, ?_, fun x => ?_⟩
  ·
    have hl : ∀ v, count_in_set (fun s : P × Fin z => (∃ b, en s.1 b = v) ∧ s.2 < M) ≤ card P * M := fun v => by
      rw [count_product_decomposition]
      calc _ ≤ ∑ p : P, count_in_set (fun j : Fin z => (j : ℕ) < M) :=
            Finset.sum_le_sum fun p _ => count_monotonicity fun j h => h.2
        _ = card P * M := by simp [eq_card, Fin.card_filter_val_lt, min_eq_right h_m_le_z]
    have ho : ∀ v, count_in_set (fun i => lift_assignment_with_offset eg (A i) (on i) (identity_lift_in_equivalence_class wd i) v ≠ 1) ≤ count_in_set on := fun v =>
      count_monotonicity fun i h => by_contra fun hn => h (funext fun w => hoff i v w hn)
    calc _ ≤ ∑ v : V, (card P * M + count_in_set on) :=
          Finset.sum_le_sum fun v _ => Nat.add_le_add (hl v) (ho v)
      _ = _ := by simp
  ·
    have hF : ∀ (θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W) (i : {i // on i}) v,
        lift_assignment_with_offset eg (A i) (on i) (identity_lift_in_equivalence_class wd i) v (Sum.elim (x v) (lift_to_QD en sl θ v)) =
          A i v (Sum.elim (x v) fun q => θ ⟨i, q.2⟩ (eg v q.1)) := by
      intro θ i v
      rw [lift_assignment_with_offset, ite_eq_left i.2]
      congr 1
      funext l
      rcases l with l | q
      · rfl
      · exact en_sl_theta_eval hi θ (h_surjective_family v q.1) ⟨i, q.2⟩
    dsimp only
    symm
    calc _ = ∑ y : V → P × Fin z → 𝓦.W, lift_equiv (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) *
            (∏ v, ∏ i, lift_assignment_with_offset eg (A i) (on i) (identity_lift_in_equivalence_class wd i) v (Sum.elim (x v) (y v))) *
              lift_equiv (fast_growing_structure en (fun _ => M) y) :=
          Finset.sum_congr rfl fun y _ => by
            simp only [Finset.prod_mul_distrib, entropy_decomposition_determinant.circuit_complexity_encoding.indicator_prod_eq_forall, id]
      _ = ∑ θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W,
            ∏ v, ∏ i, lift_assignment_with_offset eg (A i) (on i) (identity_lift_in_equivalence_class wd i) v (Sum.elim (x v) (lift_to_QD en sl θ v)) :=
          (sum_reindex_with_en_sl hi hr _).symm
      _ = ∑ θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W,
            ∏ i : {i // on i}, ∏ v, A i v (Sum.elim (x v) fun q => θ ⟨i, q.2⟩ (eg v q.1)) := by
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [Finset.prod_comm, ← Finset.prod_filter_of_ne (p := on) fun i _ h => by_contra fun hn =>
              h (Finset.prod_eq_one fun v _ => hoff i v _ hn),
            Finset.prod_subtype (p := on) (univ.filter on) (by simp)]
          exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun v _ => hF θ i v
      _ = ∏ i : {i // on i}, ∑ u : Fin (m i) → P → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => u q.2 (eg v q.1)) :=
          sum_prod_distrib_sigma (U := fun i : {i // on i} => Fin (m i)) fun i (u : Fin (m i) → P → 𝓦.W) => ∏ v, A i v (Sum.elim (x v) fun q => u q.2 (eg v q.1))
      _ = _ := by
          symm
          rw [← Finset.prod_filter_of_ne (p := on) fun i _ h => by_contra fun hn => h (ite_eq_right hn),
            Finset.prod_subtype (p := on) (univ.filter on) (by simp)]
          exact Finset.prod_congr rfl fun i _ => by
            rw [ite_eq_left i.2]
            exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl

lemma decomposition_bounded_approximation_arrays.guard [Nonempty V] {n : P → ℕ} {g : (V → Λ → 𝓦.W) → p_adic_condition} {cl : P × Fin z → U} {lv : V → U → Prop}
    {op : V → C → (Λ ⊕ U → 𝓦.W) → p_adic_condition} (h : decomposition_bounded_approximation_arrays N en n g cl lv op) (option_condition : I → Prop) :
    decomposition_bounded_approximation_arrays (N + card V * count_in_set option_condition) en n (fun x => lift_equiv (∀ i, ¬ option_condition i) * g x) cl lv
      fun v (c : C ⊕ I) => c.elim (op v) fun i _ => lift_equiv (¬ option_condition i) := by
  refine ⟨fun v c => ?_, ?_, fun x => ?_⟩
  · rcases c with c | i
    · exact h.1 v c
    · refine 𝓦.ring_hom_agreement_on_vanishing_elements (lift_equiv (¬ option_condition i)) ?_
      by_cases hb : option_condition i <;> simp [lift_equiv, hb]
  · dsimp only
    have hb : ∀ v, count_in_set (fun c : C ⊕ I => c.elim (op v) (fun i _ => lift_equiv (¬ option_condition i)) ≠ 1) ≤
        count_in_set (op v · ≠ 1) + count_in_set option_condition := fun v => by
      rw [count_sum_decomposition]
      exact Nat.add_le_add_left (count_monotonicity fun i hi => by_contra fun hb => hi (funext fun _ => by simp [lift_equiv, hb])) _
    calc _ ≤ ∑ v, (count_in_set (lv v) + count_in_set (op v · ≠ 1) + count_in_set option_condition) :=
          Finset.sum_le_sum fun v _ => by have := hb v; omega
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        exact Nat.add_le_add_right h.2.1 _
  · dsimp only
    rw [h.2.2 x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib,
      entropy_decomposition_determinant.circuit_complexity_encoding.indicator_prod_eq_forall, forall_const]
    ring

end sign_decomposition_obstruction

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
