module

public import Proofs.finsupp_circuit_complexity_norm
public import Auxiliary.permutation_centralizer_bounds
public import Auxiliary.inverse_decode_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
noncomputable section
variable {K X V W ι α : Type} [CommRing K]

def lift_equiv (p : Prop) : K := if p then 1 else 0
lemma indep_congr_x (p : Prop) [Decidable p] : (lift_equiv p : K) = if p then 1 else 0 := by
  unfold lift_equiv; congr
@[simp] lemma prop_to_field_indicator_true : (lift_equiv True : K) = 1 := by simp [lift_equiv]
@[simp] lemma prop_to_field_indicator_false : (lift_equiv False : K) = 0 := by simp [lift_equiv]
lemma prop_to_field_indicator_mul (p q : Prop) : (lift_equiv p * lift_equiv q : K) = lift_equiv (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
lemma negative_eq_zero {p : Prop} (h : ¬ p) : (lift_equiv p : K) = 0 := by simp [h]
lemma positive_eq_one {p : Prop} (h : p) : (lift_equiv p : K) = 1 := by simp [h]
lemma prop_to_field_indicator_iff {p q : Prop} (h : p ↔ q) : (lift_equiv p : K) = lift_equiv q := by rw [propext h]
lemma prop_to_field_indicator_nonzero_implies_true {p : Prop} (h : (lift_equiv p : K) ≠ 0) : p := by by_contra hp; simp [hp] at h
variable [Fintype X] [Fintype V] [Fintype W]
lemma indicator_prod_eq_forall (p : X → Prop) : (∏ i, lift_equiv (p i) : K) = lift_equiv (∀ i, p i) := by
  simp only [indep_congr_x, prod_boole]; congr 1; simp
@[simp] lemma indicator_delta_left (a : X) (f : X → K) : ∑ i, lift_equiv (a = i) * f i = f a := by simp [indep_congr_x]
@[simp] lemma indicator_delta_right (a : X) (f : X → K) : ∑ i, lift_equiv (i = a) * f i = f a := by simp [indep_congr_x]
lemma sum_indicator_unique_exists [Fintype α] {Q : α → Prop} {p : Prop} (h1 : ∀ a, Q a → p)
    (h2 : p → ∃! a, Q a) : ∑ a, (lift_equiv (Q a) : K) = lift_equiv p := by
  by_cases hp : p
  · obtain ⟨a, ha, hu⟩ := h2 hp
    rw [Fintype.sum_eq_single a fun b hb => by simp [mt (hu b) hb]]; simp [*]
  · simp [hp, fun a => mt (h1 a) hp]
lemma sum_prod_distrib_finite {X : V → Type} [∀ v, Fintype (X v)] (F : ∀ v, X v → K) :
    ∑ y : ∀ v, X v, ∏ v, F v (y v) = ∏ v, ∑ y, F v y := (Fintype.prod_sum F).symm
lemma sum_prod_distrib_sigma {U : ι → Type} [Fintype ι] [∀ i, Fintype (U i)] (F : ∀ i, (U i → W) → K) :
    ∑ u : (Σ i, U i) → W, ∏ i, F i (fun j => u ⟨i, j⟩) = ∏ i, ∑ u, F i u := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => W) _ _ fun _ => rfl
lemma sum_split_sum_type_circuit_complexity_encoding_2 {U U' : Type} [Fintype U] [Fintype U'] (F : (U ⊕ U' → W) → K) :
    ∑ u, F u = ∑ u, ∑ v, F (Sum.elim u v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ W).symm _ _ fun _ => rfl).symm
lemma sum_extend_by_default {Y A : Type} [Fintype Y] [Fintype A] (d : A) (pl : X → Y) (hp : pl.Injective)
    (F : (X → A) → K) :
    ∑ a : Y → A, lift_equiv (∀ y, (¬ ∃ x, pl x = y) → a y = d) * F (fun x => a (pl x)) = ∑ a, F a := by
  refine (Fintype.sum_of_injective (fun a => Function.extend pl a fun _ => d) (fun a b h => ?_)
    _ _ (fun a ha => ?_) fun a => ?_).symm
  · ext x; simpa [hp.extend_apply] using congrFun h (pl x)
  · by_contra kernel_nonzero
    refine ha ⟨fun x => a (pl x), funext fun y => ?_⟩
    by_cases hy : ∃ x, pl x = y
    · obtain ⟨x, rfl⟩ := hy; exact hp.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hy).trans (prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul kernel_nonzero) y hy).symm
  · rw [prop_to_field_indicator_iff (iff_true_intro fun y hy => Function.extend_apply' _ _ _ hy)]
    simp [hp.extend_apply]
lemma sum_curry_pair {S Λ : Type} [Fintype S] [Fintype Λ] (F : (X → S × Λ → W) → K) :
    ∑ a, F a = ∑ a : X × S → Λ → W, F fun x l => a (x, l.1) l.2 :=
  Fintype.sum_equiv ⟨fun a y l => a y.1 (y.2, l), fun a x l => a (x, l.1) l.2, fun _ => rfl,
    fun _ => rfl⟩ _ _ fun _ => rfl
lemma sum_curry_pair_type {A B : Type} [Fintype A] [Fintype B] (f : (A → B → V) → K) :
    ∑ u : A × B → V, f (fun a b => u (a, b)) = ∑ u, f u := (Equiv.curry A B V).sum_comp f

def is_sign_type_value (w : K) : Prop := ∃ s : SignType, w = s
lemma is_sign_type_value.lift_equiv (p : Prop) : is_sign_type_value (lift_equiv p : K) := by
  by_cases h : p
  exacts [⟨1, by simp [h]⟩, ⟨0, by simp [h]⟩]
lemma is_sign_type_value.one_2 : is_sign_type_value (1 : K) := ⟨1, by simp⟩
lemma is_sign_type_value.integrable_zero_2 : is_sign_type_value (0 : K) := ⟨0, by simp⟩
lemma is_sign_type_value.is_sign_type_value_neg_one : is_sign_type_value (-1 : K) := ⟨-1, by simp⟩
lemma is_sign_type_value.coe (s : SignType) : is_sign_type_value (s : K) := ⟨s, rfl⟩
lemma is_sign_type_value.mul {a b : K} (h : is_sign_type_value a) (h' : is_sign_type_value b) : is_sign_type_value (a * b) :=
  let ⟨s, e⟩ := h; let ⟨t, e'⟩ := h'; ⟨s * t, by simp [e, e']⟩
lemma is_sign_type_value.height_prod_le {f : X → K} (h : ∀ i, is_sign_type_value (f i)) : is_sign_type_value (∏ i, f i) :=
  Finset.prod_induction _ _ (fun _ _ => is_sign_type_value.mul) is_sign_type_value.one_2 fun i _ => h i
lemma is_sign_type_value.ite_bound {p : Prop} {_ : Decidable p} {a b : K} (h : is_sign_type_value a) (h' : is_sign_type_value b) : is_sign_type_value (if p then a else b) := by
  split_ifs <;> assumption
macro "tactic_2" : tactic => `(tactic| (intros; repeat' first
  | exact is_sign_type_value.lift_equiv _ | exact is_sign_type_value.one_2 | exact is_sign_type_value.integrable_zero_2 | exact is_sign_type_value.is_sign_type_value_neg_one | exact is_sign_type_value.coe _ | assumption
  | apply is_sign_type_value.ite_bound | apply is_sign_type_value.mul))
end
end entropy_decomposition_determinant.circuit_complexity_encoding
