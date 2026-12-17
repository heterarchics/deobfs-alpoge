module

public import Proofs.box_factorization_property

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.permutation_extension
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.valuation_trivial

variable {ι ι' κ κ' μ : Type} {s s' a a' : ℕ}

def bounded_decomposition (s a : ℕ) (f : (ι → F) → main_structure_valuation_derivation_bounds_2) (g : (κ → F) → main_structure_valuation_derivation_bounds_2) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (ι ⊕ A → F) → main_structure_valuation_derivation_bounds_2) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧ expressible_by_small_circuit_val s L ∧
    (∀ x, is_sign_type_value (L x)) ∧ (∀ k, depends_on_single_coord (r · k)) ∧ ∀ x, f x = ∑ u : A → F, L (Sum.elim x u) * g (r (Sum.elim x u))

def bounded_decomposition_with_constraint (s a : ℕ) (φ : (ι → F) → μ → F) (g : (κ → F) → main_structure_valuation_derivation_bounds_2) : Prop :=
  bounded_decomposition s a (fun x : ι ⊕ μ → F => ite_one_zero ((fun k => x (.inr k)) = φ fun i => x (.inl i))) g

def shifted_pair (f : (ι → F) → main_structure_valuation_derivation_bounds_2) (g : (κ → F) → main_structure_valuation_derivation_bounds_2) (x : ι ⊕ κ → F) : main_structure_valuation_derivation_bounds_2 :=
  f (fun i => x (.inl i)) * g fun i => x (.inr i)

def finite_product_over_index (Q : Type) [Fintype Q] (f : (ι → F) → main_structure_valuation_derivation_bounds_2) (x : Q × ι → F) : main_structure_valuation_derivation_bounds_2 := ∏ q, f fun i => x (q, i)

lemma linear_map_composition_preserves_property {f : (κ → F) → F} (hf : depends_on_single_coord f) {r : (ι → F) → κ → F} (hr : ∀ k, depends_on_single_coord (r · k)) :
    depends_on_single_coord fun x => f (r x) := by
  obtain ⟨k, φ, e⟩ := hf
  simpa only [e] using (hr k).map φ

namespace bounded_decomposition
variable {f f' : (ι → F) → main_structure_valuation_derivation_bounds_2} {g : (κ → F) → main_structure_valuation_derivation_bounds_2} {g' : (κ' → F) → main_structure_valuation_derivation_bounds_2}

lemma mono (H : bounded_decomposition s a f g) (h1 : s ≤ s') (h2 : a ≤ a') : bounded_decomposition s' a' f g :=
  let ⟨A, i, L, r, c, p, o⟩ := H
  ⟨A, i, L, r, c.trans h2, degree_monotone_circuit_complexity_encoding p h1, o⟩

lemma congr (H : bounded_decomposition s a f g) (e : ∀ x, f' x = f x) : bounded_decomposition s a f' g := by rwa [funext e]

lemma of_fintype_sum [IsEmpty κ] (H : expressible_by_small_circuit_val s f) (hf : ∀ x, is_sign_type_value (f x)) (hg : ∀ y, g y = 1) : bounded_decomposition s 0 f g := by
  refine ⟨Empty, inferInstance, _, fun _ => isEmptyElim, by simp, measurable_precompose H .inl, fun _ => hf _, isEmptyElim,
    fun x => ?_⟩
  simp [hg]

lemma comp (H : bounded_decomposition s a f g) (ρ : (ι' → F) → ι → F) (hρ : ∀ i, depends_on_single_coord (ρ · i)) :
    bounded_decomposition s a (fun x => f (ρ x)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  have hl : ∀ i, depends_on_single_coord fun x : ι' ⊕ A → F => Sum.elim (ρ fun j => x (.inl j)) (fun j => x (.inr j)) i := by
    rintro (i | i)
    exacts [(hρ i).multi_poly_index_map Sum.inl, .block_to_move _]
  exact ⟨A, _, _, _, c, p.comp hl, fun _ => sg _, fun k => linear_map_composition_preserves_property (l k) hl, fun x => e _⟩

lemma target (H : bounded_decomposition s a f g) (ρ : (κ → F) → κ' → F) (hρ : ∀ k, depends_on_single_coord (ρ · k)) (e' : ∀ y, g y = g' (ρ y)) :
    bounded_decomposition s a f g' := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  exact ⟨A, _, L, fun x => ρ (r x), c, p, sg, fun k => linear_map_composition_preserves_property (hρ k) l, fun x => by simp only [e, e']⟩

lemma mul (H : bounded_decomposition s a f g) (H' : bounded_decomposition s' a' f' g') :
    bounded_decomposition (s + s') (a + a') (fun x => f x * f' x) (shifted_pair g g') := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  obtain ⟨A', _, L', r', c', p', h_witness_42, l', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, _, fun x => Sum.elim (r fun i => x (i.map id .inl)) (r' fun i => x (i.map id .inr)),
    by rw [Fintype.card_sum]; omega, (measurable_precompose p (Sum.map id .inl)).mul (measurable_precompose p' (Sum.map id .inr)),
    fun _ => (sg _).mul (h_witness_42 _), ?_, fun x => ?_⟩
  · rintro (k | k)
    exacts [(l k).multi_poly_index_map _, (l' k).multi_poly_index_map _]
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inl i : ι ⊕ A ⊕ A')) = Sum.elim x u :=
    fun u v => by ext (_ | _) <;> rfl
  have e2 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inr i : ι ⊕ A ⊕ A')) = Sum.elim x v :=
    fun u v => by ext (_ | _) <;> rfl
  rw [sum_split_sum_type_circuit_complexity_encoding_2]
  simp only [e x, e' x, sum_mul_sum, e1, e2, shifted_pair, Sum.elim_inl, Sum.elim_inr]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => mul_mul_mul_comm ..

lemma growth_bound_finset_sum [Fintype μ] {f : (ι ⊕ μ → F) → main_structure_valuation_derivation_bounds_2} (H : bounded_decomposition s a f g) :
    bounded_decomposition s (card μ + a) (fun x => ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨μ ⊕ A, inferInstance, _, fun x => r fun i => x (Equiv.sumAssoc _ _ _ i), by rw [Fintype.card_sum]; omega,
    measurable_precompose p (Equiv.sumAssoc _ _ _), fun _ => sg _, fun k => (l k).multi_poly_index_map _, fun x => ?_⟩
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Equiv.sumAssoc ι μ A i)) = Sum.elim (Sum.elim x u) v :=
    fun u v => by ext ((_ | _) | _) <;> rfl
  rw [sum_split_sum_type_circuit_complexity_encoding_2]
  simp only [e1, e]

lemma finset_prod_x (Q : Type) [Fintype Q] (H : bounded_decomposition s a f g) : bounded_decomposition (card Q * s) (card Q * a) (finite_product_over_index Q f) (finite_product_over_index Q g) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨Q × A, inferInstance, _, fun x k => r (fun i => x (i.map (k.1, ·) (k.1, ·))) k.2,
    by rw [Fintype.card_prod]; gcongr, measurable_finprod fun q : Q => measurable_precompose p (Sum.map (q, ·) (q, ·)),
    fun _ => is_sign_type_value.finset_prod_x fun _ => sg _, fun k => (l k.2).multi_poly_index_map _, fun x => ?_⟩
  have e1 : ∀ (u : Q × A → F) q, (fun i => Sum.elim x u (Sum.map (q, ·) (q, ·) i)) =
      Sum.elim (fun i => x (q, i)) fun i => u (q, i) := fun u q => by ext (_ | _) <;> rfl
  simp only [finite_product_over_index, e, e1, ← prod_mul_distrib, ← sum_prod_distrib_finite, ← sum_curry_pair_type]

lemma product_over_index_bounded_decomposition (T : ℕ) (H : bounded_decomposition s a f g) :
    factorization_property_circuit_complexity_encoding s 0 a (fun x : bool_vec T → ι → F => ∏ c, f (x c)) fun y => ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨A, _, _, r, c, uniformly_expressible_family.implies_loc p, fun _ => is_sign_type_value.finset_prod_x fun _ => sg _, l, fun x => ?_⟩
  simp only [e, ← prod_mul_distrib, ← sum_prod_distrib_finite]

lemma unit_coer (H : bounded_decomposition s a f g) (ρ : (ι' ⊕ Unit → F) → ι → F) (hρ : ∀ i, depends_on_single_coord (ρ · i)) :
    bounded_decomposition (1 + s) (1 + a) (fun x => f (ρ (Sum.elim x 0))) g := by
  have v : depends_on_single_coord fun x : ι' ⊕ Unit → F => x (.inr ()) := .block_to_move _
  have Z : bounded_decomposition 1 0 (fun x : ι' ⊕ Unit → F => ite_one_zero (x (.inr ()) = 0)) fun _ : Empty → F => 1 :=
    of_fintype_sum (measurable_ternary_op v v v fun a _ _ => a = 0) (fun _ => is_sign_type_value.ite_one_zero _) fun _ => rfl
  refine (((Z.mul (H.comp ρ hρ)).growth_bound_finset_sum.target (fun y k => y (.inr k)) (fun _ => .block_to_move _) fun y => one_mul _).mono
    le_rfl (by simp)).congr fun x => ?_
  have e : ∀ b : Unit → F, b () = 0 ↔ b = 0 := fun b => ⟨fun h => funext fun _ => h, fun h => h ▸ rfl⟩
  simp only [Sum.elim_inr, e, sum_ite_eq_right]

lemma shift_assoc {type_var : Type} {g'' : (type_var → F) → main_structure_valuation_derivation_bounds_2} (H : bounded_decomposition s a f (shifted_pair g (shifted_pair g' g''))) :
    bounded_decomposition s a f (shifted_pair (shifted_pair g g') g'') :=
  H.target (fun y k => y (Equiv.sumAssoc _ _ _ k)) (fun _ => .block_to_move _) fun _ => (mul_assoc ..).symm

lemma cons_nat {r : ℕ} (H : bounded_decomposition s a f (shifted_pair g (finite_product_over_index (Fin r) g))) : bounded_decomposition s a f (finite_product_over_index (Fin (r + 1)) g) :=
  H.target (fun y k => y (Fin.cases (.inl k.2) (fun q => .inr (q, k.2)) k.1)) (fun _ => .block_to_move _) fun y => by
    simp only [shifted_pair, finite_product_over_index, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ]
end bounded_decomposition

lemma bounded_decomposition_with_constraint.use [Fintype μ] {φ : (ι → F) → μ → F} {f : (μ → F) → main_structure_valuation_derivation_bounds_2} {g : (κ → F) → main_structure_valuation_derivation_bounds_2} {g' : (κ' → F) → main_structure_valuation_derivation_bounds_2}
    (H : bounded_decomposition_with_constraint s a φ g) (H' : bounded_decomposition s' a' f g') :
    bounded_decomposition (s + s') (card μ + (a + a')) (fun x => f (φ x)) (shifted_pair g g') :=
  (bounded_decomposition.mul H (H'.comp (fun (x : ι ⊕ μ → F) k => x (.inr k)) fun _ => .block_to_move _)).growth_bound_finset_sum.congr
    fun x => (sum_ite_eq_right (φ x) f).symm

end
end entropy_decomposition_determinant.circuit_complexity_encoding.permutation_extension
