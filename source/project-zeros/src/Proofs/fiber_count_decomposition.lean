module
public import Proofs.circuit_complexity_encoding_10

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.polynomial_eval_degree
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T s s' : ℕ}

lemma eliminate_auxiliary_type {B : Type} [Fintype B] {p : (bool_vec T → ι ⊕ B → F) → Prop} {q : (bool_vec T → ι → F) → Prop}
    (h : expressible_by_small_shifted_circuit s fun x => of_submodule (p x)) (f : (bool_vec T → ι → F) → bool_vec T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : expressible_by_small_shifted_circuit (card B + s) fun x => of_submodule (q x) := by
  exact approx_monotone_increasing (approx_sum_type_extend h) le_rfl fun x => (h_sum_indicator_eq.indicator_delta_left (f x) (e x)).symm

lemma counting_conjunction {p q : (bool_vec T → ι → F) → Prop} (h : expressible_by_small_shifted_circuit s fun x => of_submodule (p x)) (h' : expressible_by_small_shifted_circuit s' fun x => of_submodule (q x)) :
    expressible_by_small_shifted_circuit (s + s') fun x => of_submodule (p x ∧ q x) := by
  exact approx_monotone_increasing (approx_mul_circuit_complexity_encoding_3 h h') le_rfl fun x => truth_value_conjunction_multiplicative _ _

lemma product_count_multiplicativity {J : Type} [Fintype J] {Θ : J → (bool_vec T → ι → F) → valuation_and_derivative_properties} (h : ∀ j, expressible_by_small_shifted_circuit s (Θ j)) :
    expressible_by_small_shifted_circuit (card J * s) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, expressible_by_small_shifted_circuit (#S * s) fun x => ∏ j ∈ S, Θ j x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact approx_monotone_increasing (frobenius_power_apply.loc (constant_one_complexity (ι := ι) (s := 0))) (by simp) fun x => by simp
    | insert j S hj ih =>
      exact approx_monotone_increasing (approx_mul_circuit_complexity_encoding_3 (h j) ih) (by rw [card_insert_of_notMem hj]; nlinarith)
        fun x => prod_insert hj
  simpa using key univ

lemma finite_conjunction_bound {J : Type} [Fintype J] {p : J → (bool_vec T → ι → F) → Prop} (h : ∀ j, expressible_by_small_shifted_circuit s fun x => of_submodule (p j x)) :
    expressible_by_small_shifted_circuit (card J * s) fun x => of_submodule (∀ j, p j x) := by
  exact approx_monotone_increasing (product_count_multiplicativity h) le_rfl fun x => truth_value_universal_product _

lemma forall_shift_bound {p : (ι → F) → Prop} (h : expressible_by_small_circuit s fun x => of_submodule (p x)) :
    expressible_by_small_shifted_circuit s fun x : bool_vec T → ι → F => of_submodule (∀ g, p (x g)) := by
  exact approx_monotone_increasing (frobenius_power_apply.loc h) le_rfl fun x => truth_value_universal_product _

lemma forall_shift_pair_bound {p : (bool_vec T × ι → F) → Prop} (h : expressible_by_small_circuit s fun x => of_submodule (p x)) :
    expressible_by_small_shifted_circuit s fun x : bool_vec T → ι → F => of_submodule (∀ g, p fun q => x (g + q.1) q.2) := by
  exact approx_monotone_increasing (approx_product_shift h) le_rfl fun x => truth_value_universal_product _

def subset_sum_eval (f : bool_vec T → ℕ) (S : Finset (Fin T)) (g : bool_vec T) : ℕ :=
  ∑ U ∈ S.powerset, f (g + ∑ i ∈ U, Pi.single i 1)

omit [Val] in
lemma partial_sum_empty (f : bool_vec T → ℕ) (g : bool_vec T) : subset_sum_eval f ∅ g = f g := by
  simp [subset_sum_eval]

omit [Val] in
lemma partial_sum_insert (f : bool_vec T → ℕ) {S : Finset (Fin T)} {i : Fin T} (hi : i ∉ S) (g : bool_vec T) :
    subset_sum_eval f (insert i S) g = subset_sum_eval f S g + subset_sum_eval f S (g + Pi.single i 1) := by
  unfold subset_sum_eval
  rw [sum_powerset_insert hi]
  congr 1
  refine sum_congr rfl fun U hU => ?_
  have : i ∉ U := fun h => hi (mem_powerset.1 hU h)
  rw [sum_insert this, add_assoc]

omit [Val] in
lemma partial_sum_univ (f : bool_vec T → ℕ) (g : bool_vec T) : subset_sum_eval f univ g = ∑ g', f g' := by
  unfold subset_sum_eval
  rw [powerset_univ]
  have hinj : Function.Injective fun U : Finset (Fin T) => g + ∑ i ∈ U, (Pi.single i 1 : bool_vec T) := by
    intro U U' hU
    have h2 := add_left_cancel hU
    ext j
    have := congrFun h2 j
    simp only [Finset.sum_apply, Pi.single_apply, sum_ite_eq', eq_comm (a := j)] at this
    by_cases a : j ∈ U <;> by_cases b : j ∈ U' <;> simp_all
  have hbij : Function.Bijective fun U : Finset (Fin T) => g + ∑ i ∈ U, (Pi.single i 1 : bool_vec T) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
  exact Fintype.sum_bijective _ hbij _ _ fun _ => rfl

lemma partial_sum_approx_bound {w : ℕ} (S : Finset (Fin T)) : ∀ {ι : Type} [Nonempty ι] {a o : (ι → F) → Fin w → F},
    (∀ i, depends_on_single_coord (a · i)) → (∀ i, depends_on_single_coord (o · i)) → expressible_by_small_shifted_circuit (#S * (7 * w + 1) + w) fun x : bool_vec T → ι → F =>
      of_submodule (∀ g, fin_function_fin_equiv_combinatorics (o (x g)) = subset_sum_eval (fun g => fin_function_fin_equiv_combinatorics (a (x g))) S g) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine approx_monotone_increasing (forall_shift_bound (equality_indicator_bound ho ha)) (by simp) fun x => prop_to_field_indicator_iff ?_
    simp only [partial_sum_empty]
    exact forall_congr' fun g => encoding_injective_combinatorics.eq_iff
  | insert i S hi ih =>
    intro ι _ a o ha ho
    have h1 := ih (ι := ι ⊕ Fin w) (a := fun y => a fun j => y (.inl j)) (o := fun y k => y (.inr k))
      (fun k => (ha k).reindex_2 _) (fun k => depends_on_single_coord.block_to_move _)
    have h2 := forall_shift_pair_bound (T := T) (field_element_equality_decoding w (ι := bool_vec T × (ι ⊕ Fin w))
      (a := fun y k => y (0, .inr k)) (b := fun y k => y (Pi.single i 1, .inr k))
      (c := fun y k => o (fun j => y (0, .inl j)) k) (ci := fun _ => 0)
      (fun k => depends_on_single_coord.block_to_move _) (fun k => depends_on_single_coord.block_to_move _) (fun k => (ho k).reindex_2 _) (depends_on_single_coord.const 0))
    refine approx_monotone_increasing (eliminate_auxiliary_type (q := fun x => ∀ g, fin_function_fin_equiv_combinatorics (o (x g)) = subset_sum_eval (fun g => fin_function_fin_equiv_combinatorics (a (x g))) (insert i S) g)
      (counting_conjunction h1 h2) (fun x g => inv_fun_decode w (subset_sum_eval (fun g => fin_function_fin_equiv_combinatorics (a (x g))) S g)) ?_)
      (by rw [card_insert_of_notMem hi, Fintype.card_fin]; ring_nf; omega) fun _ => rfl
    intro x b
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ZMod.val_zero]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨funext fun g => encode_injective_circuit_complexity_encoding_4 (h1 g), fun g => ?_⟩
      rw [h2 g, partial_sum_insert _ hi, h1, h1]
    · rintro ⟨rfl, hq⟩
      have hlt : ∀ g, subset_sum_eval (fun g => fin_function_fin_equiv_combinatorics (a (x g))) S g < 2 ^ w := fun g => by
        have h3 := hq g
        rw [partial_sum_insert _ hi] at h3
        have := encoding_bounded_by_power (o (x g))
        omega
      refine ⟨fun g => binary_inverse_left (hlt g), fun g => ?_⟩
      rw [binary_inverse_left (hlt _), binary_inverse_left (hlt _), ← partial_sum_insert _ hi, hq]

lemma total_sum_approx_bound [Nonempty ι] {w : ℕ} {a o : (ι → F) → Fin w → F} (ha : ∀ i, depends_on_single_coord (a · i)) (ho : ∀ i, depends_on_single_coord (o · i)) :
    expressible_by_small_shifted_circuit (T * (7 * w + 1) + w) fun x : bool_vec T → ι → F => of_submodule (∀ g, fin_function_fin_equiv_combinatorics (o (x g)) = ∑ g', fin_function_fin_equiv_combinatorics (a (x g'))) := by
  exact approx_monotone_increasing (partial_sum_approx_bound univ ha ho) (by simp) fun x => prop_to_field_indicator_iff (forall_congr' fun g => by rw [partial_sum_univ])

variable {C : Type} [Fintype C] {r v w : ℕ}

omit [Val] in
lemma sum_fiber_reindex (vr : C → Fin r) (n : C → ℕ) (j : Fin r) :
    ∑ k : {k // k ≤ j}, ∑ c : {c // vr c = k.1}, n c = ∑ c with vr c ≤ j, n c := by
  rw [← sum_fiberwise_of_maps_to (s := {c | vr c ≤ j}) (t := {k | k ≤ j}) (g := vr) (by simp)]
  rw [sum_subtype ({k | k ≤ j} : Finset (Fin r)) (p := fun k => k ≤ j) (by simp)]
  refine sum_congr rfl fun k _ => (sum_subtype _ (fun c => ?_) n).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ k.2, h⟩⟩

lemma fiber_sum_approx_bound [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, depends_on_single_coord (y · c i)) (ho : ∀ k i, depends_on_single_coord (o · k i)) : expressible_by_small_circuit (1000 * (card C * (v + 1) + r * (w + 1))) fun x =>
      of_submodule (∀ k, fin_function_fin_equiv_combinatorics (o x k) = ∑ c : {c // vr c = k}, fin_function_fin_equiv_combinatorics (y x c)) := by
  have hk : ∀ k : Fin r, expressible_by_small_circuit (1000 * (card {c // vr c = k} * (v + 1) + w + 1))
      fun x => of_submodule (fin_function_fin_equiv_combinatorics (o x k) = ∑ c : {c // vr c = k}, fin_function_fin_equiv_combinatorics (y x c)) := fun k =>
    sum_decoding_complexity (J := {c // vr c = k}) (a := fun x c => y x c.1) (o := fun x => o x k) (fun c i => hy c i)
      (fun i => ho k i)
  have hC : ∑ k : Fin r, card {c // vr c = k} = card C := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv vr)]
  refine expressible_by_small_circuit.mono (expressible_by_small_circuit.prod_complexity hk) ?_ fun x => (truth_value_universal_product _).symm
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, hC]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring_nf; omega

lemma prefix_sum_approx_bound [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, depends_on_single_coord (y · c i)) (ho : ∀ k i, depends_on_single_coord (o · k i)) :
    expressible_by_small_circuit (1000 * (card C * (v + 1) + r * (r + 3) * (w + 1))) fun x =>
      of_submodule (∀ j, fin_function_fin_equiv_combinatorics (o x j) = ∑ c with vr c ≤ j, fin_function_fin_equiv_combinatorics (y x c)) := by
  have hf := fiber_sum_approx_bound vr (ι := ι ⊕ (Fin r × Fin w)) (v := v) (w := w)
    (y := fun (x : ι ⊕ (Fin r × Fin w) → F) c i => y (fun j => x (.inl j)) c i)
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (k : Fin r) (i : Fin w) => x (.inr (k, i))) (fun c i => (hy c i).reindex_2 _) (fun k i => depends_on_single_coord.block_to_move _)
  have ht : ∀ j : Fin r, expressible_by_small_circuit (1000 * (r * (w + 1) + w + 1)) fun x : ι ⊕ (Fin r × Fin w) → F =>
      of_submodule (fin_function_fin_equiv_combinatorics (fun i => o (fun l => x (.inl l)) j i) = ∑ k : {k // k ≤ j}, fin_function_fin_equiv_combinatorics fun i => x (.inr (k.1, i))) := fun j =>
    degree_monotone_circuit_complexity_encoding (sum_decoding_complexity (ι := ι ⊕ (Fin r × Fin w)) (J := {k // k ≤ j}) (v := w) (w := w)
      (a := fun (x : ι ⊕ (Fin r × Fin w) → F) (k : {k // k ≤ j}) (i : Fin w) => x (.inr (k.1, i)))
      (o := fun (x : ι ⊕ (Fin r × Fin w) → F) i => o (fun l => x (.inl l)) j i) (fun k i => depends_on_single_coord.block_to_move _) (fun i => (ho j i).reindex_2 _))
      (by have := Fintype.card_subtype_le (fun k : Fin r => k ≤ j); simp only [Fintype.card_fin] at this; nlinarith)
  refine degree_monotone_circuit_complexity_encoding (sum_elimination_measure (q := fun x => ∀ j, fin_function_fin_equiv_combinatorics (o x j) = ∑ c with vr c ≤ j, fin_function_fin_equiv_combinatorics (y x c)) (conjunction_measure_additive hf (universal_quantifier_measure_bound ht))
    (fun x p => inv_fun_decode w (∑ c : {c // vr c = p.1}, fin_function_fin_equiv_combinatorics (y x c)) p.2) ?_) (by simp only [Fintype.card_prod, Fintype.card_fin]; ring_nf; omega)
  intro x b
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun p => congrFun (encode_injective_circuit_complexity_encoding_4 (h1 p.1)) p.2, fun j => ?_⟩
    rw [h2 j, ← sum_fiber_reindex vr (fun c => fin_function_fin_equiv_combinatorics (y x c)) j]
    exact sum_congr rfl fun k _ => h1 k.1
  · rintro ⟨rfl, hq⟩
    have hlt : ∀ k, ∑ c : {c // vr c = k}, fin_function_fin_equiv_combinatorics (y x c) < 2 ^ w := fun k => by
      have h3 : ∑ c : {c // vr c = k}, fin_function_fin_equiv_combinatorics (y x c) ≤ ∑ c with vr c ≤ k, fin_function_fin_equiv_combinatorics (y x c) := by
        rw [← sum_fiber_reindex vr (fun c => fin_function_fin_equiv_combinatorics (y x c)) k]
        exact single_le_sum (f := fun k' : {k' // k' ≤ k} => ∑ c : {c // vr c = k'.1}, fin_function_fin_equiv_combinatorics (y x c))
          (fun _ _ => Nat.zero_le _) (mem_univ ⟨k, le_rfl⟩)
      have := encoding_bounded_by_power (o x k)
      rw [hq k] at this
      omega
    refine ⟨fun k => binary_inverse_left (hlt k), fun j => ?_⟩
    rw [hq j, ← sum_fiber_reindex vr (fun c => fin_function_fin_equiv_combinatorics (y x c)) j]
    exact sum_congr rfl fun k _ => (binary_inverse_left (hlt k.1)).symm

lemma shifted_prefix_sum_approx_bound [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, depends_on_single_coord (y · c i)) (ho : ∀ k i, depends_on_single_coord (o · k i)) :
    expressible_by_small_shifted_circuit (1000 * (card C * (v + 1) + r * (T + r + 4) * (w + 1))) fun x : bool_vec T → ι → F =>
      of_submodule (∀ j g, fin_function_fin_equiv_combinatorics (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, fin_function_fin_equiv_combinatorics (y (x g') c)) := by
  have hl := forall_shift_bound (T := T) (prefix_sum_approx_bound vr (ι := ι ⊕ (Fin r × Fin w))
    (v := v) (w := w) (y := fun (x : ι ⊕ (Fin r × Fin w) → F) c i => y (fun j => x (.inl j)) c i)
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (j : Fin r) (i : Fin w) => x (.inr (j, i)))
    (fun c i => (hy c i).reindex_2 _) (fun k i => depends_on_single_coord.block_to_move _))
  have ht := finite_conjunction_bound (T := T) fun j : Fin r => total_sum_approx_bound (ι := ι ⊕ (Fin r × Fin w)) (T := T) (w := w)
    (a := fun (x : ι ⊕ (Fin r × Fin w) → F) (i : Fin w) => x (.inr (j, i)))
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (i : Fin w) => o (fun k => x (.inl k)) j i) (fun i => depends_on_single_coord.block_to_move _)
    (fun i => (ho j i).reindex_2 _)
  refine approx_monotone_increasing (eliminate_auxiliary_type (q := fun x => ∀ j g, fin_function_fin_equiv_combinatorics (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, fin_function_fin_equiv_combinatorics (y (x g') c))
    (counting_conjunction hl ht) (fun x g p => inv_fun_decode w (∑ c with vr c ≤ p.1, fin_function_fin_equiv_combinatorics (y (x g) c)) p.2) ?_)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; ring_nf; omega) fun _ => rfl
  intro x b
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun g => funext fun p => congrFun (encode_injective_circuit_complexity_encoding_4 (h1 g p.1)) p.2, fun j g => ?_⟩
    rw [h2 j g]
    exact sum_congr rfl fun g' _ => h1 g' j
  · rintro ⟨rfl, hq⟩
    have hlt : ∀ g j, ∑ c with vr c ≤ j, fin_function_fin_equiv_combinatorics (y (x g) c) < 2 ^ w := fun g j => by
      have h3 := single_le_sum (f := fun g' => ∑ c with vr c ≤ j, fin_function_fin_equiv_combinatorics (y (x g') c))
        (fun _ _ => Nat.zero_le _) (mem_univ g)
      have := encoding_bounded_by_power (o (x g) j)
      rw [hq j g] at this
      omega
    refine ⟨fun g j => binary_inverse_left (hlt g j), fun j g => ?_⟩
    rw [hq j g]
    exact sum_congr rfl fun g' _ => (binary_inverse_left (hlt g' j)).symm

end
end entropy_decomposition_determinant.circuit_complexity_encoding.polynomial_eval_degree
