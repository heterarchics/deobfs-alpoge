module

public import Proofs.circuit_complexity_encoding_5

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

section
variable {D i u m m' : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {X A weight_support_and_adic_conditions : Type} [Fintype A] [Fintype weight_support_and_adic_conditions] {f : X → valuation_and_derivative_properties}
  {f' : X → A → valuation_and_derivative_properties} {n : X → A → Bool → ℕ}
lemma relation_pointwise_lift (h : ∀ x, subexponential_growth_ultrafilter_limit_independence D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x) :
    subexponential_growth_ultrafilter_limit_independence D i p u m f f' n :=
  fun x => h x ()
lemma relation_pointwise_instantiate (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n) (x : X) :
    subexponential_growth_ultrafilter_limit_independence D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x :=
  fun _ => h x
lemma relation_zero_functions (h : ∀ x, f x = 0) (h' : ∀ x a, f' x a = 0) : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n :=
  ((subexponential_growth_ultrafilter_limit_independence.const (f := fun _ : X => (0 : valuation_and_derivative_properties)) (m := 0) (fun _ => support_in_range.zero_2) fun _ => by simp).mono
    (Nat.zero_le _) (Nat.zero_le _)).congr h fun _ _ => by simp [h']
lemma relation_scalar_multiply (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n) (M : X → valuation_and_derivative_properties) (he : ∀ x, support_in_range 0 i (M x))
    (hn : ∀ x, norm_from_origin D (M x) ≤ 2 ^ m') :
    subexponential_growth_ultrafilter_limit_independence D i p u (m' + m) (fun x => M x * f x) (fun x a => M x * f' x a) n :=
  (h.derivative_region (fun x (_ : Unit) => M x) (fun x _ => x) (fun x _ => he x) fun x => by
    simpa using hn x).congr (fun _ => by simp) fun _ _ => by simp [Fintype.sum_prod_type]
lemma relation_n_extension (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n) {n' : X → A → Bool → ℕ}
    (e : ∀ x a, f' x a ≠ 0 → n' x a = n x a) :
    subexponential_growth_ultrafilter_limit_independence D i p u m f f' n' :=
  h.congr (fun _ => rfl) fun x _ => sum_congr rfl fun a _ => by
    by_cases z : f' x a = 0 <;> simp [z, e]
lemma relation_sum_type_decomposition {f' : X → (A → F) → valuation_and_derivative_properties} {g : X → (A → F) → Bool × weight_support_and_adic_conditions → F}
    (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' fun x a c => wt fun j => g x a (c, j)) :
    subexponential_growth_ultrafilter_limit_independence D i p u m f (fun x (a : A ⊕ Bool × weight_support_and_adic_conditions → F) =>
      of_submodule ((fun q => a (.inr q)) = g x fun k => a (.inl k)) * f' x fun k => a (.inl k))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine h.congr (fun _ => rfl) fun x k => ?_
  rw [sum_sum_elim_split]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single (g x a) fun b hb => by simp [hb]]
  simp
end

section
variable {J V : Type} [Fintype J] [Fintype V] {π : J → J} {R : J → Prop}
lemma involution_product_reindexing (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
    (G : ({j // R j} → V) → valuation_and_derivative_properties) (f : J → V → valuation_and_derivative_properties) :
    ∑ u : J → V, G (fun j => u j) * (of_submodule (∀ j, u j = u (π j)) * ∏ j, f j (u j)) =
      ∑ v : {j // R j} → V,
        G v * ∏ j : {j // R j}, (f j (v j) * if π j = j then 1 else f (π j) (v j)) := by
  have hπ : ∀ j, ¬ R j → R (π j) := by grind
  let φ : ({j // R j} → V) → J → V := fun v j => if c : R j then v ⟨j, c⟩ else v ⟨π j, hπ j c⟩
  have hR : ∀ v (j : {j // R j}), φ v j = v j := fun v j => by simp [φ, j.2]
  have hP : ∀ v j, φ v (π j) = φ v j := fun v j => by simp only [φ]; split_ifs <;> grind
  symm
  refine sum_of_injOn φ (fun v _ w _ e => funext fun j => by simpa only [hR] using congrFun e j)
    (by simp) (fun u _ hu => ?_) fun v _ => ?_
  · rw [negative_eq_zero, zero_mul, mul_zero]
    refine fun hc => hu ⟨fun j => u j, by simp, funext fun j => ?_⟩
    by_cases c : R j <;> simp [φ, c, hc j]
  · rw [positive_eq_one fun j => (hP v j).symm, one_mul, prod_pair h]
    simp only [hR, hP]
end

section
variable {I I' : Type} [Fintype I] [Fintype I']
lemma wt_eq_count_ones (a : I → F) : wt a = ∑ j, if a j = 1 then 1 else 0 := by
  simp [wt]
lemma wt_sum_additivity (a : I ⊕ I' → F) : wt a = wt (fun j => a (.inl j)) + wt fun j => a (.inr j) := by
  simp only [wt_eq_count_ones, Fintype.sum_sum_type]
lemma wt_prod_fubini (a : I × I' → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt_eq_count_ones, Fintype.sum_prod_type]
lemma wt_sum_swap (a : I → I' → F) : ∑ i, wt (a i) = ∑ j, wt fun i => a i j := by
  simp only [wt_eq_count_ones]
  exact sum_comm
lemma wt_zero_is_zero_weighted_index_constructions_3 : wt (fun _ : I => (0 : F)) = 0 := by
  simp [wt]
lemma wt_le_card_weight_encoding_bounds (a : I → F) : wt a ≤ card I :=
  card_le_univ _
end

section
variable {K J T T' V : Type} [Fintype K] (e : K ⊕ T ↪ T') (determinant_nat_abs : J → K)
def gray_code_list (y : J × ((Bool ⊕ T) ⊕ V) → F) (p : J × ((Bool ⊕ T') ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => y (p.1, .inl (.inl b)))
    (Function.extend e (Sum.elim (fun κ => of_submodule (κ = determinant_nat_abs p.1)) fun t => y (p.1, .inl (.inr t))) 0))
    fun v => y (p.1, .inr v)
lemma wt_product_decomposition_over_fibers {I : K → Type} (ν : ∀ κ, I κ → J) (hk : ∀ κ i, determinant_nat_abs (ν κ i) = κ)
    (hi : ∀ κ, (ν κ).Injective) (hs : ∀ j, ∃ i, ν (determinant_nat_abs j) i = j) (y : J × ((Bool ⊕ T) ⊕ V) → F) :
    well_typed_assignment (gray_code_list e determinant_nat_abs y) = ∏ κ, well_typed_assignment fun p : I κ × _ => y (ν κ p.1, p.2) := by
  refine product_factorization_circuit_complexity_encoding (fun κ p => y (ν κ p.1, p.2)) _ ν (fun j hj => ?_) fun κ i _ =>
    ⟨fun _ => rfl, fun _ => rfl, fun κ' j m => ?_, fun j _ => ⟨fun q => hi κ q, ?_⟩⟩
  · obtain ⟨i, q⟩ := hs j
    exact ⟨determinant_nat_abs j, i, by rw [q]; exact hj, q⟩
  · have q := m.2.2 (e (.inl κ))
    simp only [gray_code_list, Sum.elim_inl, Sum.elim_inr, e.injective.extend_apply, hk] at q
    exact indicator_prop_eq_one_iff.1 (q.symm.trans (positive_eq_one trivial))
  · simp only [gray_code_list, Sum.elim_inl, Sum.elim_inr]
    rw [extend_injective_iff_circuit_complexity_encoding_3]
    simp [Sum.forall, hk]
lemma multilinear_map_eval_pointwise {ι : Type} [Nonempty ι] {y : (ι → F) → J × ((Bool ⊕ T) ⊕ V) → F}
    (h : ∀ p, depends_on_single_coord (y · p)) (p) :
    depends_on_single_coord fun z => gray_code_list e determinant_nat_abs (y z) p := by
  obtain ⟨j, (b | t) | v⟩ := p
  · exact h (j, .inl (.inl b))
  · by_cases q : ∃ a, e a = t
    · obtain ⟨a | t, rfl⟩ := q <;>
        simp only [gray_code_list, Sum.elim_inl, Sum.elim_inr, e.injective.extend_apply]
      exacts [depends_on_single_coord.const _, h (j, .inl (.inr t))]
    · simp only [gray_code_list, Sum.elim_inl, Sum.elim_inr, Function.extend_apply' _ _ _ q, Pi.zero_apply]
      exact depends_on_single_coord.const _
  · exact h (j, .inr v)
end

lemma multilinear_map_split_product {K K' I I' T T' V : Type} [Fintype K] [Fintype K'] (e : (K ⊕ K') ⊕ T ↪ T')
    (y : (K × I ⊕ K' × I') × ((Bool ⊕ T) ⊕ V) → F) :
    well_typed_assignment (gray_code_list e (Sum.map Prod.fst Prod.fst) y) =
      (∏ κ, well_typed_assignment fun p : I × _ => y (.inl (κ, p.1), p.2)) *
        ∏ κ, well_typed_assignment fun p : I' × _ => y (.inr (κ, p.1), p.2) :=
  (wt_product_decomposition_over_fibers e _ (I := Sum.elim (fun _ => I) fun _ => I')
    (fun | .inl κ => fun i => .inl (κ, i) | .inr κ => fun i => .inr (κ, i))
    (by rintro (κ | κ) i <;> rfl) (by rintro (κ | κ) a b ⟨⟩ <;> rfl)
    (by rintro (⟨κ, i⟩ | ⟨κ, i⟩) <;> exact ⟨i, rfl⟩) y).trans (Fintype.prod_sum_type _)

end
end entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
