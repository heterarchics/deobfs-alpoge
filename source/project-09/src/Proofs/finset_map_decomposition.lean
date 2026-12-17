import Proofs.computable_poly_axioms

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

namespace computable_enumeration_axioms

open Finset

variable {ι κ γ : Type}

theorem finset_prod_map_bind_decomposition [Fintype ι] [Fintype κ] (F : ι × κ → γ) :
    (univ : Finset (ι × κ)).val.map F = (univ : Finset ι).val.bind fun i =>
      (univ : Finset κ).val.map fun k => F (i, k) := by
  rw [← Finset.univ_product_univ, Finset.product_val]
  change Multiset.map F ((univ : Finset ι).val.bind fun i => (univ : Finset κ).val.map (i, ·)) = _
  rw [Multiset.map_bind]
  simp only [Multiset.map_map]
  rfl

theorem fin_pi_succ_map_cons_decomposition [Fintype ι] (m : ℕ) (F : (Fin (m + 1) → ι) → γ) :
    (univ : Finset (Fin (m + 1) → ι)).val.map F = (univ : Finset ι).val.bind fun i =>
      (univ : Finset (Fin m → ι)).val.map fun g => F (Fin.cons i g) := by
  rw [← Multiset.map_univ_val_equiv (Fin.consEquiv fun _ : Fin (m + 1) => ι), Multiset.map_map]
  exact finset_prod_map_bind_decomposition (ι := ι) (κ := Fin m → ι) _

def feasible_set_def {β : Type} (p : List β × ℕ) : List (List β) :=
  Nat.rec (motive := fun _ => List (List β)) [[]] (fun _ ws => p.1.flatMap fun b => ws.map (b :: ·)) p.2

theorem all_sequences_computable_instance {β : Type} [Primcodable β] : Computable (feasible_set_def (β := β)) :=
  (Primrec.nat_rec (f := fun _ : List β => [[]])
    (g := fun l (p : ℕ × List (List β)) => l.flatMap fun b => p.2.map (b :: ·)) (Primrec.const _)
    (Primrec.list_flatMap Primrec.fst (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂).to_comp

theorem all_sequences_from_list_equals_finset_map {β : Type} [Fintype ι] (e : ι → β) (L : List β)
    (hL : (L : Multiset β) = (univ : Finset ι).val.map e) (m : ℕ) :
    (feasible_set_def (L, m) : Multiset (List β)) =
      (univ : Finset (Fin m → ι)).val.map fun f => List.ofFn fun i => e (f i) := by
  induction m with
  | zero => simp [feasible_set_def, Finset.univ_unique]
  | succ m ih =>
    rw [fin_pi_succ_map_cons_decomposition]
    have : (feasible_set_def (L, m + 1) : Multiset (List β)) =
        (L : Multiset β).bind fun b => (feasible_set_def (L, m) : Multiset (List β)).map (b :: ·) := by
      simp only [Multiset.map_coe]
      rw [Multiset.coe_bind]
      rfl
    rw [this, ih, hL, Multiset.bind_map]
    simp only [Multiset.map_map, Function.comp_def, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

theorem flat_map_pair_primrec {β γ : Type} [Primcodable β] [Primcodable γ] :
    Primrec₂ fun (l : List β) (l' : List γ) => l.flatMap fun b => l'.map (Prod.mk b) :=
  (Primrec.list_flatMap Primrec.fst (Primrec.list_map (Primrec.snd.comp Primrec.fst)
    (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)

end computable_enumeration_axioms

open computable_enumeration_axioms in
theorem instance_computable_polynomial_axioms_and_schanuel_2 : computable_enumeration_axioms where
  fin {α} _ {n} hn := ⟨fun a => List.range (n a), Primrec.list_range.to_comp.comp hn, fun a => by
    rw [Fin.univ_val_map]
    congr 1
    exact List.ext_getElem (by simp) (by simp)⟩
  prod {α β γ} _ _ _ {ι κ} _ _ {e e'} := by
    rintro ⟨l, hl, hle⟩ ⟨l', hl', hle'⟩
    refine ⟨fun a => (l a).flatMap fun b => (l' a).map (Prod.mk b),
      flat_map_pair_primrec.to_comp.comp hl hl', fun a => ?_⟩
    rw [finset_prod_map_bind_decomposition, ← Multiset.coe_bind, hle, Multiset.bind_map]
    simp only [← Multiset.map_coe, hle', Multiset.map_map, Function.comp_def]
  pi {α β} _ _ {ι} _ {e n} hn := by
    rintro ⟨l, hl, hle⟩
    exact ⟨fun a => feasible_set_def (l a, n a), all_sequences_computable_instance.comp (hl.pair hn),
      fun a => all_sequences_from_list_equals_finset_map (e a) (l a) (hle a) (n a)⟩
  comp {α β γ} _ _ _ {ι} _ {e f} := by
    rintro ⟨l, hl, hle⟩ hf
    exact ⟨fun c => l (f c), hl.comp hf, fun c => hle (f c)⟩

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
