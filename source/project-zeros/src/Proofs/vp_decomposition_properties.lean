module

public import Proofs.box_parameter_encoding

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.permutation_extension
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.sub_base_case

variable {ι ι' κ κ' μ : Type} {s s' a a' : ℕ}

def vp_decomposition (s a : ℕ) (f : (ι → F) → valuation_and_derivative_properties) (g : (κ → F) → valuation_and_derivative_properties) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (ι ⊕ A → F) → valuation_and_derivative_properties) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧
    expressible_by_small_circuit_val s L ∧ (∀ x, is_sign_type_value (L x)) ∧ (∀ k, depends_on_single_coord (r · k)) ∧
    ∀ x, f x = ∑ u : A → F, L (Sum.elim x u) * g (r (Sum.elim x u))

def bounded_decomposition_with_constraint (s a : ℕ) (φ : (ι → F) → μ → F) (g : (κ → F) → valuation_and_derivative_properties) : Prop :=
  vp_decomposition s a (fun x : ι ⊕ μ → F => of_submodule ((fun k => x (.inr k)) = φ fun i => x (.inl i))) g

def shifted_pair (f : (ι → F) → valuation_and_derivative_properties) (g : (κ → F) → valuation_and_derivative_properties) (x : ι ⊕ κ → F) : valuation_and_derivative_properties :=
  f (fun i => x (.inl i)) * g fun i => x (.inr i)

def finite_product_over_index (Q : Type) [Fintype Q] (f : (ι → F) → valuation_and_derivative_properties) (x : Q × ι → F) : valuation_and_derivative_properties := ∏ q, f fun i => x (q, i)

lemma vp_comp_preserves_property {f : (κ → F) → F} (hf : depends_on_single_coord f) {r : (ι → F) → κ → F} (hr : ∀ k, depends_on_single_coord (r · k)) :
    depends_on_single_coord fun x => f (r x) :=
  let ⟨k, φ, e⟩ := hf; let ⟨i, ψ, e'⟩ := (hr k).map φ; ⟨i, ψ, fun x => (e _).trans (e' x)⟩

namespace vp_decomposition
variable {f f' : (ι → F) → valuation_and_derivative_properties} {g : (κ → F) → valuation_and_derivative_properties} {g' : (κ' → F) → valuation_and_derivative_properties}

lemma mono (H : vp_decomposition s a f g) (h1 : s ≤ s') (h2 : a ≤ a') : vp_decomposition s' a' f g :=
  let ⟨A, i, L, r, hA, hL, R⟩ := H; ⟨A, i, L, r, hA.trans h2, degree_monotone_circuit_complexity_encoding hL h1, R⟩

lemma congr (H : vp_decomposition s a f g) (e : ∀ x, f' x = f x) : vp_decomposition s a f' g :=
  let ⟨A, i, L, r, hA, hL, hs, hr, h⟩ := H; ⟨A, i, L, r, hA, hL, hs, hr, fun x => (e x).trans (h x)⟩

lemma intro_2 [IsEmpty κ] (H : expressible_by_small_circuit_val s f) (hf : ∀ x, is_sign_type_value (f x)) (hg : ∀ y, g y = 1) : vp_decomposition s 0 f g := by
  refine ⟨Empty, inferInstance, fun x => f fun i => x (.inl i), fun _ => isEmptyElim, by simp,
    reindex_preserves_measure H Sum.inl, fun _ => hf _, isEmptyElim, fun x => ?_⟩
  simp [hg]

lemma comp (H : vp_decomposition s a f g) (ρ : (ι' → F) → ι → F) (hρ : ∀ i, depends_on_single_coord (ρ · i)) :
    vp_decomposition s a (fun x => f (ρ x)) g :=
  let ⟨A, i, L, r, hA, hL, hs, hr, e⟩ := H
  have hσ : ∀ j, depends_on_single_coord fun y : ι' ⊕ A → F => Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr) j := by
    rintro (i | b)
    exacts [(hρ i).reindex_2 _, .block_to_move _]
  ⟨A, _, fun y => L (Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr)),
    fun y => r (Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr)), hA, expressible_by_small_circuit.comp hL hσ,
    fun _ => hs _, fun k => vp_comp_preserves_property (hr k) hσ, fun x => e (ρ x)⟩

lemma target (H : vp_decomposition s a f g) (ρ : (κ → F) → κ' → F) (hρ : ∀ k, depends_on_single_coord (ρ · k))
    (e' : ∀ y, g y = g' (ρ y)) :
    vp_decomposition s a f g' :=
  let ⟨A, i, L, r, hA, hL, hs, hr, e⟩ := H
  ⟨A, i, L, fun x => ρ (r x), hA, hL, hs, fun k => vp_comp_preserves_property (hρ k) hr,
    fun x => by simp [e, e']⟩

lemma mul (H : vp_decomposition s a f g) (H' : vp_decomposition s' a' f' g') :
    vp_decomposition (s + s') (a + a') (fun x => f x * f' x) (shifted_pair g g') := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, fun y => L (y ∘ Sum.map id .inl) * L' (y ∘ Sum.map id .inr),
    fun y => Sum.elim (r (y ∘ Sum.map id .inl)) (r' (y ∘ Sum.map id .inr)),
    by simp; omega, expressible_by_small_circuit.mul (reindex_preserves_measure hL _) (reindex_preserves_measure hL' _),
    fun y => (hs _).mul (hs' _), ?_, fun x => ?_⟩
  · rintro (k | k)
    exacts [(hr k).reindex_2 _, (hr' k).reindex_2 _]
  · dsimp only
    rw [e, e', sum_mul_sum, sum_split_sum_type_circuit_complexity_encoding_2]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp [Sum.elim_comp_map, shifted_pair]
    ring

lemma marginalize [Fintype μ] {f : (ι ⊕ μ → F) → valuation_and_derivative_properties} (H : vp_decomposition s a f g) :
    vp_decomposition s (card μ + a) (fun x => ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  have h (x : ι → F) b u : (fun j => Sum.elim x (Sum.elim b u) (Equiv.sumAssoc ι μ A j))
      = Sum.elim (Sum.elim x b) u := by
    funext j; rcases j with (_ | _) | _ <;> rfl
  refine ⟨μ ⊕ A, inferInstance, fun y => L fun j => y (Equiv.sumAssoc ι μ A j),
    fun y => r fun j => y (Equiv.sumAssoc ι μ A j), by simp; omega,
    reindex_preserves_measure hL (Equiv.sumAssoc ι μ A), fun _ => hs _, fun k => (hr k).reindex_2 (Equiv.sumAssoc ι μ A),
    fun x => ?_⟩
  simp only [e, sum_split_sum_type_circuit_complexity_encoding_2, h]

lemma prod_finite (Q : Type) [Fintype Q] (H : vp_decomposition s a f g) :
    vp_decomposition (card Q * s) (card Q * a) (finite_product_over_index Q f) (finite_product_over_index Q g) := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨Q × A, inferInstance, fun y => ∏ q, L (y ∘ Sum.map (q, ·) (q, ·)),
    fun y p => r (y ∘ Sum.map (p.1, ·) (p.1, ·)) p.2,
    by simpa using Nat.mul_le_mul_left _ hA,
    product_measure_bound fun q => reindex_preserves_measure hL (Sum.map (q, ·) (q, ·)), fun _ => is_sign_type_value.prod_finite fun _ => hs _,
    fun p => (hr p.2).reindex_2 (Sum.map (p.1, ·) (p.1, ·)), fun x => ?_⟩
  simp only [finite_product_over_index, e, Sum.elim_comp_map, ← prod_mul_distrib]
  rw [← sum_prod_distrib_finite, ← sum_curry_pair_type]
  rfl

lemma vp_decomposition_product_over_fintype (T : ℕ) (H : vp_decomposition s a f g) :
    decomposition_property_circuit_complexity_encoding_4 s 0 a (fun x : bool_vec T → ι → F => ∏ c, f (x c)) fun y => ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨A, _, fun x => ∏ c, L (x c), r, hA, uniformly_expressible_family.depends_on hL, fun _ => is_sign_type_value.prod_finite fun _ => hs _, hr,
    fun x => ?_⟩
  simp only [e, ← sum_prod_distrib_finite, prod_mul_distrib]

lemma vp_decomposition_add_unit (H : vp_decomposition s a f g) (ρ : (ι' ⊕ Unit → F) → ι → F) (hρ : ∀ i, depends_on_single_coord (ρ · i)) :
    vp_decomposition (1 + s) (1 + a) (fun x => f (ρ (Sum.elim x 0))) g := by
  have v : depends_on_single_coord fun y : ι' ⊕ Unit → F => y (.inr ()) := .block_to_move _
  have Z : vp_decomposition 1 0 (fun y : ι' ⊕ Unit → F => of_submodule (y (.inr ()) = 0))
      fun _ : Empty → F => (1 : valuation_and_derivative_properties) :=
    intro_2 (measurable_ternary_op v v v fun b _ _ => b = 0) (fun _ => is_sign_type_value.of_submodule _) fun _ => rfl
  refine ((((Z.mul (H.comp ρ hρ)).marginalize).target (fun y k => y (.inr k)) (fun k => .block_to_move _)
    fun y => by simp [shifted_pair]).mono le_rfl (by simp)).congr fun x => (indicator_delta_right (0 : Unit → F)
    fun b => f (ρ (Sum.elim x b))).symm.trans
    (sum_congr rfl fun b _ => ?_)
  rw [funext_iff, Unique.forall_iff]
  rfl

lemma associativity_x {type_var_2 : Type} {g'' : (type_var_2 → F) → valuation_and_derivative_properties} (H : vp_decomposition s a f (shifted_pair g (shifted_pair g' g''))) :
    vp_decomposition s a f (shifted_pair (shifted_pair g g') g'') :=
  H.target (fun y j => y (Equiv.sumAssoc κ κ' type_var_2 j)) (fun _ => depends_on_single_coord.block_to_move _) fun y => by
    simp [shifted_pair, mul_assoc]

lemma sub_inductive_step {r : ℕ} (H : vp_decomposition s a f (shifted_pair g (finite_product_over_index (Fin r) g))) :
    vp_decomposition s a f (finite_product_over_index (Fin (r + 1)) g) :=
  H.target (fun y p => y (if h : p.1 = 0 then .inl p.2 else .inr (p.1.pred h, p.2)))
    (fun _ => .block_to_move _) fun y => by simp [shifted_pair, finite_product_over_index, Fin.prod_univ_succ]
end vp_decomposition

lemma bounded_decomposition_with_constraint.use [Fintype μ] {φ : (ι → F) → μ → F} {f : (μ → F) → valuation_and_derivative_properties} {g : (κ → F) → valuation_and_derivative_properties}
    {g' : (κ' → F) → valuation_and_derivative_properties} (H : bounded_decomposition_with_constraint s a φ g) (H' : vp_decomposition s' a' f g') :
    vp_decomposition (s + s') (card μ + (a + a')) (fun x => f (φ x)) (shifted_pair g g') :=
  (vp_decomposition.marginalize (vp_decomposition.mul H (H'.comp (fun x k => x (Sum.inr k)) fun k => .block_to_move _))).congr
    fun x => (indicator_delta_right (φ x) f).symm

end
end entropy_decomposition_determinant.circuit_complexity_encoding.permutation_extension
