module

public import Proofs.poly_circuit_encoding

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_zero_count
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T s s' : ℕ}

lemma cardinality_extension_lemma {B : Type} [Fintype B] {p : (bool_vec T → ι ⊕ B → F) → Prop} {q : (bool_vec T → ι → F) → Prop}
    (h : expressible_by_small_shifted_circuit s fun x => is_unit_of_is_unit_submodule (p x)) (f : (bool_vec T → ι → F) → bool_vec T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : expressible_by_small_shifted_circuit (card B + s) fun x => is_unit_of_is_unit_submodule (q x) :=
  complexity_monotone_extension (sum_over_auxiliary_low_complexity h) le_rfl fun x => (decomposition_data_ball_containment_transcendence.h_sum_indicator_eq.sum_ite_eq_left _ (e x)).symm

lemma conj_two_properties {p q : (bool_vec T → ι → F) → Prop} (h : expressible_by_small_shifted_circuit s fun x => is_unit_of_is_unit_submodule (p x)) (h' : expressible_by_small_shifted_circuit s' fun x => is_unit_of_is_unit_submodule (q x)) :
    expressible_by_small_shifted_circuit (s + s') fun x => is_unit_of_is_unit_submodule (p x ∧ q x) :=
  complexity_monotone_extension (product_complexity_additive h h') le_rfl fun _ => card_conj _ _

lemma card_mul_product_of_props {J : Type} [Fintype J] {Θ : J → (bool_vec T → ι → F) → weight_data} (h : ∀ j, expressible_by_small_shifted_circuit s (Θ j)) :
    expressible_by_small_shifted_circuit (card J * s) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, expressible_by_small_shifted_circuit (#S * s) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact complexity_monotone_extension (frobenius_power_apply.loc (constant_one_is_low_complexity (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih =>
      exact complexity_monotone_extension (product_complexity_additive (h j) ih) (by rw [card_insert_of_notMem hj]; linarith) fun _ => prod_insert hj
  exact key univ

lemma conj_finite_family {J : Type} [Fintype J] {p : J → (bool_vec T → ι → F) → Prop} (h : ∀ j, expressible_by_small_shifted_circuit s fun x => is_unit_of_is_unit_submodule (p j x)) :
    expressible_by_small_shifted_circuit (card J * s) fun x => is_unit_of_is_unit_submodule (∀ j, p j x) :=
  complexity_monotone_extension (card_mul_product_of_props h) le_rfl fun _ => card_forall _

lemma card_forall_pointwise_prop {p : (ι → F) → Prop} (h : is_pi_partial_homeomorph s fun x => is_unit_of_is_unit_submodule (p x)) :
    expressible_by_small_shifted_circuit s fun x : bool_vec T → ι → F => is_unit_of_is_unit_submodule (∀ g, p (x g)) :=
  complexity_monotone_extension (frobenius_power_apply.loc h) le_rfl fun _ => card_forall _

lemma subset_sum_shift_equiv {p : (bool_vec T × ι → F) → Prop} (h : is_pi_partial_homeomorph s fun x => is_unit_of_is_unit_submodule (p x)) :
    expressible_by_small_shifted_circuit s fun x : bool_vec T → ι → F => is_unit_of_is_unit_submodule (∀ g, p fun q => x (g + q.1) q.2) :=
  complexity_monotone_extension (product_shift_low_complexity h) le_rfl fun _ => card_forall _

def subset_sum_eval (f : bool_vec T → ℕ) (S : Finset (Fin T)) (g : bool_vec T) : ℕ :=
  ∑ U ∈ S.powerset, f (g + ∑ i ∈ U, Pi.single i 1)

omit [Val] in
lemma subset_sum_eval_empty (f : bool_vec T → ℕ) (g : bool_vec T) : subset_sum_eval f ∅ g = f g := by simp [subset_sum_eval]

omit [Val] in
lemma subset_sum_eval_insert (f : bool_vec T → ℕ) {S : Finset (Fin T)} {i : Fin T} (hi : i ∉ S) (g : bool_vec T) :
    subset_sum_eval f (insert i S) g = subset_sum_eval f S g + subset_sum_eval f S (g + Pi.single i 1) := by
  rw [subset_sum_eval, sum_powerset_insert hi]
  refine congrArg _ (sum_congr rfl fun U hU => ?_)
  rw [sum_insert fun h => hi (mem_powerset.1 hU h), add_assoc]

omit [Val] in
lemma subset_sum_eval_univ (f : bool_vec T → ℕ) (g : bool_vec T) : subset_sum_eval f univ g = ∑ g', f g' := by
  have val : ∀ (U : Finset (Fin T)) (k : Fin T), (∑ i ∈ U, Pi.single i 1 : bool_vec T) k = if k ∈ U then 1 else 0 :=
    fun U k => by simp [Finset.sum_apply, Pi.single_apply]
  have inj : Function.Injective fun U : Finset (Fin T) => g + ∑ i ∈ U, Pi.single i 1 := fun U U' h => by
    ext k
    have := congrFun (add_left_cancel h) k
    rw [val, val] at this
    by_cases h1 : k ∈ U <;> by_cases h2 : k ∈ U' <;> simp_all
  rw [subset_sum_eval, powerset_univ]
  exact ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp⟩).sum_comp f

lemma subset_sum_polynomial_identity {w : ℕ} (S : Finset (Fin T)) : ∀ {ι : Type} [Nonempty ι] {a o : (ι → F) → Fin w → F},
    (∀ i, depends_on_single_coord (a · i)) → (∀ i, depends_on_single_coord (o · i)) → expressible_by_small_shifted_circuit (#S * (7 * w + 1) + w) fun x : bool_vec T → ι → F =>
      is_unit_of_is_unit_submodule (∀ g, fin_function_fin_equiv_combinatorics (o (x g)) = subset_sum_eval (fun g => fin_function_fin_equiv_combinatorics (a (x g))) S g) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine complexity_monotone_extension (card_forall_pointwise_prop (agreement_indicator_degree_bound ho ha)) (by simp) fun x => prop_to_field_indicator_iff ?_
    simp only [subset_sum_eval_empty, encode_injective_combinatorics.eq_iff]
  | insert i S hi ih =>
    intro ι _ a o ha ho
    have add := linear_combination_witness w (ι := bool_vec T × (ι ⊕ Fin w)) (a := fun x k => x (0, .inr k))
      (b := fun x k => x (Pi.single i 1, .inr k)) (c := fun x => o fun j => x (0, .inl j))
      (fun _ => depends_on_single_coord.G_base_variable _) (fun _ => depends_on_single_coord.G_base_variable _) (fun k => (ho k).multi_poly_index_map fun j => ((0 : bool_vec T), Sum.inl j)) (depends_on_single_coord.const 0)
    refine complexity_monotone_extension (cardinality_extension_lemma (conj_two_properties (ih (a := fun x => a fun j => x (.inl j)) (o := fun x k => x (.inr k))
      (fun k => (ha k).multi_poly_index_map Sum.inl) fun _ => depends_on_single_coord.G_base_variable _) (subset_sum_shift_equiv add))
      (fun x g => inv_fun_decode w (subset_sum_eval (fun g => fin_function_fin_equiv_combinatorics (a (x g))) S g)) fun x b => ?_) ?_ fun _ => rfl
    · simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ZMod.val_zero, subset_sum_eval_insert _ hi]
      refine ⟨fun h => ⟨funext fun g => encode_injective_circuit_complexity_encoding_2 (h.1 g), fun g => by rw [h.2, h.1, h.1]⟩, fun h => ?_⟩
      have hb : ∀ g, fin_function_fin_equiv_combinatorics (b g) = subset_sum_eval (fun g => fin_function_fin_equiv_combinatorics (a (x g))) S g := fun g => by
        have := encode_lt_two_pow (o (x g))
        rw [h.1]; exact encode_decode_roundtrip_combinatorics (by rw [h.2] at this; omega)
      exact ⟨hb, fun g => by rw [h.2, ← hb, ← hb]⟩
    · rw [card_insert_of_notMem hi, Fintype.card_fin]; linarith

lemma subset_sum_full_identity [Nonempty ι] {w : ℕ} {a o : (ι → F) → Fin w → F} (ha : ∀ i, depends_on_single_coord (a · i)) (ho : ∀ i, depends_on_single_coord (o · i)) :
    expressible_by_small_shifted_circuit (T * (7 * w + 1) + w) fun x : bool_vec T → ι → F => is_unit_of_is_unit_submodule (∀ g, fin_function_fin_equiv_combinatorics (o (x g)) = ∑ g', fin_function_fin_equiv_combinatorics (a (x g'))) :=
  complexity_monotone_extension (subset_sum_polynomial_identity univ ha ho) (by simp) fun x => by simp only [subset_sum_eval_univ]

variable {C : Type} [Fintype C] {r v w : ℕ}

omit [Val] in
lemma fibonacci_index_reindex (vr : C → Fin r) (n : C → ℕ) (j : Fin r) :
    ∑ k : {k // k ≤ j}, ∑ c : {c // vr c = k.1}, n c = ∑ c with vr c ≤ j, n c := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter (· ≤ j)) (g := vr) (by simp),
    sum_subtype (p := (· ≤ j)) _ (by simp)]
  refine sum_congr rfl fun k _ => (sum_subtype _ (fun c => ?_) _).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ k.2, h⟩⟩

lemma fiber_sum_polynomial_identity [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, depends_on_single_coord (y · c i)) (ho : ∀ k i, depends_on_single_coord (o · k i)) : is_pi_partial_homeomorph (1000 * (card C * (v + 1) + r * (w + 1))) fun x =>
      is_unit_of_is_unit_submodule (∀ k, fin_function_fin_equiv_combinatorics (o x k) = ∑ c : {c // vr c = k}, fin_function_fin_equiv_combinatorics (y x c)) := by
  refine (is_pi_partial_homeomorph.finite_product_polynomials fun k => poly_sum_check (J := {c // vr c = k}) (fun c => hy c.1) (ho k)).mono (le_of_eq ?_)
    fun x => prod_ite_eq_ite_all _
  have : ∑ k, card {c // vr c = k} = card C := by
    rw [← Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv vr)
  simp only [add_assoc, ← mul_sum, sum_add_distrib, ← sum_mul, this]
  simp [mul_add]

lemma prefix_sum_polynomial_identity [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, depends_on_single_coord (y · c i)) (ho : ∀ k i, depends_on_single_coord (o · k i)) :
    is_pi_partial_homeomorph (1000 * (card C * (v + 1) + r * (r + 3) * (w + 1))) fun x =>
      is_unit_of_is_unit_submodule (∀ j, fin_function_fin_equiv_combinatorics (o x j) = ∑ c with vr c ≤ j, fin_function_fin_equiv_combinatorics (y x c)) := by
  have tree := fun j : Fin r => degree_monotone_circuit_complexity_encoding (s' := 1000 * (r * (w + 1) + w + 1))
    (poly_sum_check (ι := ι ⊕ Fin r × Fin w) (J := {k // k ≤ j}) (a := fun x k i => x (.inr (k.1, i)))
      (fun _ _ => depends_on_single_coord.G_base_variable _) fun i => (ho j i).multi_poly_index_map Sum.inl) (by
        gcongr; exact (Fintype.card_subtype_le _).trans (by simp))
  refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and (fiber_sum_polynomial_identity vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
    (fun c i => (hy c i).multi_poly_index_map Sum.inl) fun _ _ => depends_on_single_coord.G_base_variable _) (measurable_forall tree))
    (fun x p => inv_fun_decode w (∑ c : {c // vr c = p.1}, fin_function_fin_equiv_combinatorics (y x c)) p.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← fibonacci_index_reindex]
    refine ⟨fun h => ⟨funext fun p => congrFun (encode_injective_circuit_complexity_encoding_2 (h.1 p.1)) p.2, fun j => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ k, fin_function_fin_equiv_combinatorics (fun i => b (k, i)) = ∑ c : {c // vr c = k}, fin_function_fin_equiv_combinatorics (y x c) := fun k => by
      rw [h.1]
      refine encode_decode_roundtrip_combinatorics (k := ∑ c : {c // vr c = k}, fin_function_fin_equiv_combinatorics (y x c)) (lt_of_le_of_lt ?_ (encode_lt_two_pow (o x k)))
      rw [h.2]
      exact single_le_sum (f := fun k' : {k' // k' ≤ k} => ∑ c : {c // vr c = k'.1}, fin_function_fin_equiv_combinatorics (y x c))
        (fun _ _ => Nat.zero_le _) (mem_univ ⟨k, le_rfl⟩)
    exact ⟨hb, fun j => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w)]

lemma prefix_sum_shifted_polynomial_identity [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, depends_on_single_coord (y · c i)) (ho : ∀ k i, depends_on_single_coord (o · k i)) :
    expressible_by_small_shifted_circuit (1000 * (card C * (v + 1) + r * (T + r + 4) * (w + 1))) fun x : bool_vec T → ι → F =>
      is_unit_of_is_unit_submodule (∀ j g, fin_function_fin_equiv_combinatorics (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, fin_function_fin_equiv_combinatorics (y (x g') c)) := by
  refine complexity_monotone_extension (cardinality_extension_lemma (conj_two_properties
    (card_forall_pointwise_prop (prefix_sum_polynomial_identity vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
      (fun c i => (hy c i).multi_poly_index_map Sum.inl) fun _ _ => depends_on_single_coord.G_base_variable _))
    (conj_finite_family fun j : Fin r => subset_sum_full_identity (ι := ι ⊕ Fin r × Fin w) (a := fun x i => x (.inr (j, i)))
      (fun _ => depends_on_single_coord.G_base_variable _) fun i => (ho j i).multi_poly_index_map Sum.inl))
    (fun x g p => inv_fun_decode w (∑ c with vr c ≤ p.1, fin_function_fin_equiv_combinatorics (y (x g) c)) p.2) fun x b => ?_) ?_ fun _ => rfl
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun h => ⟨funext₂ fun g p => congrFun (encode_injective_circuit_complexity_encoding_2 (h.1 g p.1)) p.2, fun j g => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ g j, fin_function_fin_equiv_combinatorics (fun i => b g (j, i)) = ∑ c with vr c ≤ j, fin_function_fin_equiv_combinatorics (y (x g) c) := fun g j => by
      rw [h.1]
      refine encode_decode_roundtrip_combinatorics (k := ∑ c with vr c ≤ j, fin_function_fin_equiv_combinatorics (y (x g) c)) (lt_of_le_of_lt ?_ (encode_lt_two_pow (o (x g) j)))
      rw [h.2]
      exact single_le_sum (f := fun g' => ∑ c with vr c ≤ j, fin_function_fin_equiv_combinatorics (y (x g') c)) (fun _ _ => Nat.zero_le _)
        (mem_univ g)
    exact ⟨hb, fun j g => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * T), Nat.zero_le (r * T * w)]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_zero_count
