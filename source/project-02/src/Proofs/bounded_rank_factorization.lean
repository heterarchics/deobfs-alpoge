module

public import Proofs.circuit_complexity_encoding_6

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

section
variable {D i u m m' : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {X A weight_support_and_adic_conditions : Type} [Fintype A] [Fintype weight_support_and_adic_conditions] {f : X → nnreal_weighted_index} {f' : X → A → nnreal_weighted_index}
  {n : X → A → Bool → ℕ}
lemma intro_unit (h : ∀ x, subexponential_growth_ultrafilter_limit_independence D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x) : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n :=
  fun x => h x ()
lemma elim_pointwise (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n) (x : X) :
    subexponential_growth_ultrafilter_limit_independence D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x := fun _ => h x
lemma zero_functions (h : ∀ x, f x = 0) (h' : ∀ x a, f' x a = 0) : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n :=
  ((subexponential_growth_ultrafilter_limit_independence.const (f := fun _ : X => 0) (m := m) (fun _ => support_in_range.zero_2) fun _ => by simp).mono u.zero_le le_rfl).congr h
    fun x k => by simp [h']
lemma mul_bound_weighted_index_constructions (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n) (M : X → nnreal_weighted_index) (he : ∀ x, support_in_range 0 i (M x)) (hn : ∀ x, norm_from_origin D (M x) ≤ 2 ^ m') :
    subexponential_growth_ultrafilter_limit_independence D i p u (m' + m) (fun x => M x * f x) (fun x a => M x * f' x a) n :=
  (h.derivative_region (B := Unit) (fun x _ => M x) (fun x _ => x) (fun x _ => he x) fun x => by simpa using hn x).congr
    (fun x => by simp) fun x k => by simp [Fintype.sum_prod_type]
lemma n_replace (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n) {n' : X → A → Bool → ℕ} (e : ∀ x a, f' x a ≠ 0 → n' x a = n x a) :
    subexponential_growth_ultrafilter_limit_independence D i p u m f f' n' := h.congr (fun _ => rfl) fun x k => sum_congr rfl fun a _ => by
  by_cases z : f' x a = 0
  exacts [by simp [z], by rw [e x a z]]
lemma sum_type_reindex {f' : X → (A → F) → nnreal_weighted_index} {g : X → (A → F) → Bool × weight_support_and_adic_conditions → F}
    (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' fun x a c => wt fun j => g x a (c, j)) :
    subexponential_growth_ultrafilter_limit_independence D i p u m f (fun x (a : A ⊕ Bool × weight_support_and_adic_conditions → F) =>
      is_unit_of_is_unit_submodule ((fun q => a (.inr q)) = g x fun k => a (.inl k)) * f' x fun k => a (.inl k))
      fun _ a c => wt fun j => a (.inr (c, j)) := h.congr (fun _ => rfl) fun x k => by
  rw [eval_poly_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, mul_left_comm _ (is_unit_of_is_unit_submodule (_ = g x _))]
  exact sum_ite_eq_right (g x a) fun b => is_unit_of_is_unit_submodule ((fun c => wt fun j => b (c, j)) = k) * f' x a
end

section
variable {J V : Type} [Fintype J] [Fintype V] {π : J → J} {R : J → Prop}
lemma involution_sum_restriction (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
    (G : ({j // R j} → V) → nnreal_weighted_index) (f : J → V → nnreal_weighted_index) :
    ∑ u : J → V, G (fun j => u j) * (is_unit_of_is_unit_submodule (∀ j, u j = u (π j)) * ∏ j, f j (u j)) =
      ∑ v : {j // R j} → V, G v * ∏ j : {j // R j}, (f j (v j) * if π j = j then 1 else f (π j) (v j)) := by
  refine (sum_of_injOn (fun (v : {j // R j} → V) j => if c : R j then v ⟨j, c⟩ else v ⟨π j, by grind⟩)
    (fun v _ v' _ e => funext fun j => by simpa [j.2] using congrFun e j) (by simp) (fun u _ n => ?_)
    fun v _ => ?_).symm
  · exact mul_eq_zero_of_right _ (mul_eq_zero_of_left
      (indicator_of_false fun e => n ⟨fun j => u j, by simp, funext fun j => by grind⟩) _)
  · rw [prod_pair h, prop_to_field_indicator_iff (iff_true_intro (by grind)), prop_to_field_indicator_true, one_mul]
    congr 1
    · exact congrArg G (funext fun j => by simp [j.2])
    · exact prod_congr rfl fun j _ => by grind
end

section
variable {I I' : Type} [Fintype I] [Fintype I']
lemma wt_eq_sum_indicator (a : I → F) : wt a = ∑ j, if a j = 1 then 1 else 0 := card_filter ..
lemma wt_sum_additivity (a : I ⊕ I' → F) : wt a = wt (fun j => a (.inl j)) + wt fun j => a (.inr j) := by
  simp only [wt_eq_sum_indicator, Fintype.sum_sum_type]
lemma wt_prod_fubini (a : I × I' → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt_eq_sum_indicator, Fintype.sum_prod_type]
lemma wt_curried_sum_swap (a : I → I' → F) : ∑ i, wt (a i) = ∑ j, wt fun i => a i j := by
  simp only [wt_eq_sum_indicator]; exact sum_comm
lemma linear_form_eval_zero : wt (fun _ : I => (0 : F)) = 0 := by simp [wt]
lemma weight_bound_from_phi_gap (a : I → F) : wt a ≤ card I := card_le_univ _
end

section
variable {K J T T' V : Type} [Fintype K] (e : K ⊕ T ↪ T') (determinant_nat_abs : J → K)
def gray_code_list (y : J × ((Bool ⊕ T) ⊕ V) → F) (p : J × ((Bool ⊕ T') ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => y (p.1, .inl (.inl b)))
    (Function.extend e (Sum.elim (fun κ => is_unit_of_is_unit_submodule (κ = determinant_nat_abs p.1)) fun t => y (p.1, .inl (.inr t))) 0))
    fun v => y (p.1, .inr v)
lemma extend_weighted_product_decomposition {I : K → Type} (ν : ∀ κ, I κ → J) (hk : ∀ κ i, determinant_nat_abs (ν κ i) = κ) (hi : ∀ κ, (ν κ).Injective)
    (hs : ∀ j, ∃ i, ν (determinant_nat_abs j) i = j) (y : J × ((Bool ⊕ T) ⊕ V) → F) :
    pair_type_of_A_F (gray_code_list e determinant_nat_abs y) = ∏ κ, pair_type_of_A_F fun p : I κ × _ => y (ν κ p.1, p.2) := by
  have tg : ∀ i j, (∀ k, gray_code_list e determinant_nat_abs y (i, .inl (.inr k)) = gray_code_list e determinant_nat_abs y (j, .inl (.inr k))) ↔
      (∀ κ, (is_unit_of_is_unit_submodule (κ = determinant_nat_abs i) : F) = is_unit_of_is_unit_submodule (κ = determinant_nat_abs j)) ∧ ∀ t, y (i, .inl (.inr t)) = y (j, .inl (.inr t)) := fun i j =>
    (extend_injective_iff_circuit_complexity_encoding_2 e (Sum.elim (fun κ => is_unit_of_is_unit_submodule (κ = determinant_nat_abs i)) fun t => y (i, .inl (.inr t)))
      (Sum.elim (fun κ => is_unit_of_is_unit_submodule (κ = determinant_nat_abs j)) fun t => y (j, .inl (.inr t)))).trans Sum.forall
  refine product_decomposition_via_embedding _ _ ν (fun j m => ?_) fun κ i _ => ⟨fun _ => rfl, fun _ => rfl, fun κ' j m => ?_,
    fun j _ => ⟨fun o => hi κ o, ?_⟩⟩
  · obtain ⟨i, hi⟩ := hs j
    exact ⟨_, i, by rw [hi]; exact m, hi⟩
  · have := ((tg _ _).1 m.2.2).1 κ
    simp only [hk, prop_to_field_indicator_true] at this
    exact bool_to_field_eq_one_iff_circuit_complexity_encoding_3.1 this.symm
  · simp [tg, hk]
lemma extend_weighted_preserves_property {ι : Type} [Nonempty ι] {y : (ι → F) → J × ((Bool ⊕ T) ⊕ V) → F} (h : ∀ p, depends_on_single_coord (y · p)) (p) :
    depends_on_single_coord fun z => gray_code_list e determinant_nat_abs (y z) p := by
  rcases p with ⟨j, (b | t) | v⟩
  · exact h _
  · simp only [gray_code_list, Sum.elim_inl, Sum.elim_inr, Function.extend_def]
    refine depends_on_single_coord.depends_on_single_coord_if (fun q => ?_) fun _ => .const _
    generalize Classical.choose q = a
    rcases a with a | a
    exacts [depends_on_single_coord.const (ι := ι) (is_unit_of_is_unit_submodule (a = determinant_nat_abs j)), h _]
  · exact h _
end

lemma extend_weighted_sum_decomposition {K K' I I' T T' V : Type} [Fintype K] [Fintype K'] (e : (K ⊕ K') ⊕ T ↪ T')
    (y : (K × I ⊕ K' × I') × ((Bool ⊕ T) ⊕ V) → F) : pair_type_of_A_F (gray_code_list e (Sum.map Prod.fst Prod.fst) y) =
      (∏ κ, pair_type_of_A_F fun p : I × _ => y (.inl (κ, p.1), p.2)) * ∏ κ, pair_type_of_A_F fun p : I' × _ => y (.inr (κ, p.1), p.2) := by
  rw [extend_weighted_product_decomposition e _ (I := Sum.elim (fun _ => I) fun _ => I')
    (Sum.rec (fun κ i => .inl (κ, i)) fun κ i => .inr (κ, i)) (by rintro (_ | _) _ <;> rfl)
    (by rintro (_ | _) a b h <;> exact congrArg Prod.snd (by simpa using h))
    (by rintro (j | j) <;> exact ⟨j.2, rfl⟩), Fintype.prod_sum_type]
  rfl

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.weighted_index_constructions
