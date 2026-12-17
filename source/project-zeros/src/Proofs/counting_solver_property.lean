module
public import Proofs.option_lookup_selection

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.theory_with_continuous_lub
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.sub_base_case

variable {J J' P Q C Kv ι : Type} {s s' T : ℕ}

lemma eliminate_auxiliary_type {B : Type} [Fintype B] {p : (bool_vec T → ι ⊕ B → F) → Prop} {q : (bool_vec T → ι → F) → Prop}
    (h : expressible_by_small_shifted_circuit s fun x => of_submodule (p x)) (f : (bool_vec T → ι → F) → bool_vec T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : expressible_by_small_shifted_circuit (card B + s) fun x => of_submodule (q x) :=
  approx_monotone_increasing (approx_sum_type_extend h) le_rfl fun x => (h_sum_indicator_eq.indicator_delta_left (f x) fun b => e x b).symm

lemma counting_conjunction {p q : (bool_vec T → ι → F) → Prop} (h : expressible_by_small_shifted_circuit s fun x => of_submodule (p x)) (h' : expressible_by_small_shifted_circuit s' fun x => of_submodule (q x)) :
    expressible_by_small_shifted_circuit (s + s') fun x => of_submodule (p x ∧ q x) :=
  approx_monotone_increasing (approx_mul_circuit_complexity_encoding_3 h h') le_rfl fun x => truth_value_conjunction_multiplicative _ _

lemma finite_conjunction_bound {I : Type} [Fintype I] {p : I → (bool_vec T → ι → F) → Prop} (h : ∀ i, expressible_by_small_shifted_circuit s fun x => of_submodule (p i x)) :
    expressible_by_small_shifted_circuit (card I * s) fun x => of_submodule (∀ i, p i x) := by
  have key (S : Finset I) : expressible_by_small_shifted_circuit (S.card * s) fun x => of_submodule (∀ i ∈ S, p i x) := by
    induction S using Finset.induction_on with
    | empty => exact approx_monotone_increasing (complexity_class_axioms_instance.loc (T := T) (constant_one_complexity (s := 0) (ι := ι))) (by simp) fun x => by simp [of_submodule]
    | insert a S ha ih =>
      exact approx_monotone_increasing (counting_conjunction (h a) ih) (by rw [Finset.card_insert_of_notMem ha]; exact le_of_eq (by ring))
        fun x => by simp [forall_eq_or_imp]
  exact approx_monotone_increasing (key univ) (by simp) fun x => by simp

variable [Fintype J] [Fintype J']

def single_solver_property (Kv : Type) (s : ℕ) (good_function_structure_probabilistic_independence_bounds : (J → C → F) → Prop) (φ : (J → C → F) → J → Option P) : Prop :=
  expressible_by_small_circuit s fun x : (J ⊕ P) × (C ⊕ Kv) → F => of_submodule (good_function_structure_probabilistic_independence_bounds (fun a t => x (.inl a, .inl t)) ∧
    ∀ p r, x (.inr p, r) = cyclic_permutation (φ fun a t => x (.inl a, .inl t)) (fun a => x (.inl a, r)) p)

def parametric_solver_property (Kv : Type) (s : ℕ) (good_function_structure_probabilistic_independence_bounds : (bool_vec T × J → C → F) → Prop)
    (Ψ : (bool_vec T × J → C → F) → bool_vec T × J → Option (bool_vec T × P)) : Prop :=
  expressible_by_small_shifted_circuit s fun x : bool_vec T → (J ⊕ P) × (C ⊕ Kv) → F => of_submodule (good_function_structure_probabilistic_independence_bounds (fun o t => x o.1 (.inl o.2, .inl t)) ∧
    ∀ g p r, x g (.inr p, r) = cyclic_permutation (Ψ fun o t => x o.1 (.inl o.2, .inl t)) (fun o => x o.1 (.inl o.2, r)) (g, p))

lemma parametric_solver_property.mono {good_function_structure_probabilistic_independence_bounds : (bool_vec T × J → C → F) → Prop} {Ψ : (bool_vec T × J → C → F) → bool_vec T × J → Option (bool_vec T × P)}
    (h : parametric_solver_property Kv s good_function_structure_probabilistic_independence_bounds Ψ) (hs : s ≤ s') : parametric_solver_property Kv s' good_function_structure_probabilistic_independence_bounds Ψ :=
  approx_monotone_increasing h hs fun _ => rfl

lemma single_solver_property.advance_and_pair {good_function_structure_probabilistic_independence_bounds : (J → C → F) → Prop} {φ : (J → C → F) → J → Option P} (h : single_solver_property Kv s good_function_structure_probabilistic_independence_bounds φ) (d : P → bool_vec T) :
    parametric_solver_property Kv s (fun c => ∀ g, good_function_structure_probabilistic_independence_bounds fun a => c (g, a)) fun c => advance_and_pair d fun g => φ fun a => c (g, a) := by
  refine approx_monotone_increasing (approx_product_shift (T := T) (reindex_preserves_measure h fun y => ((Sum.elim 0 d y.1 : bool_vec T), y))) le_rfl fun x => ?_
  rw [← truth_value_universal_product]; congr 1
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, eq_iff_iff]
  constructor
  · rintro ⟨hG, hm⟩ g
    refine ⟨hG g, fun p r => ?_⟩
    rw [hm (g + d p) p r, fiber_sum_decomposition_solver_encoding_properties]
  · intro H
    refine ⟨fun g => (H g).1, fun g p r => ?_⟩
    have e := (H (g - d p)).2 p r; rw [sub_add_cancel] at e
    have e2 := fiber_sum_decomposition_solver_encoding_properties (d := d) (φ := fun g => φ fun a t => x g (.inl a, .inl t))
      (fun o => x o.1 (.inl o.2, r)) (g - d p) p
    rw [sub_add_cancel] at e2; rw [e, e2]

def compose_choice {O G : Type} [Fintype O] (Ψ : O → Option (G × (J' ⊕ P))) (c : O → C → F) (o : G × J') (t : C) : F :=
  cyclic_permutation (preserves_injective_solver_encoding_properties_2 Ψ) (c · t) o

lemma parametric_solver_property.swap_sum_components [Fintype C] [Fintype Kv] {good_function_structure_probabilistic_independence_bounds : (bool_vec T × J → C → F) → Prop} {h_prop_j_prime : (bool_vec T × J' → C → F) → Prop}
    {Ψ : (bool_vec T × J → C → F) → bool_vec T × J → Option (bool_vec T × (J' ⊕ P))}
    {ker_cod_restrict : (bool_vec T × J' → C → F) → bool_vec T × J' → Option (bool_vec T × Q)} (h : parametric_solver_property Kv s good_function_structure_probabilistic_independence_bounds Ψ) (h' : parametric_solver_property Kv s' h_prop_j_prime ker_cod_restrict) :
    parametric_solver_property Kv (card J' * (card C + card Kv) + (s + s')) (fun c => good_function_structure_probabilistic_independence_bounds c ∧ h_prop_j_prime (compose_choice (Ψ c) c))
      fun c => swap_sum_components (Ψ c) (ker_cod_restrict (compose_choice (Ψ c) c)) := by
  let r1 : (J ⊕ (J' ⊕ P)) × (C ⊕ Kv) → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) := fun i =>
    i.1.elim (fun a => .inl (.inl a, i.2)) fun k => k.elim (fun j => .inr (j, i.2)) fun p => .inl (.inr (.inr p), i.2)
  let r2 : (J' ⊕ Q) × (C ⊕ Kv) → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) := fun i =>
    i.1.elim (fun j => .inr (j, i.2)) fun q => .inl (.inr (.inl q), i.2)
  have H := counting_conjunction (approx_compose (f := fun z i => z (r1 i)) h fun i => ⟨r1 i, id, fun _ => rfl⟩)
    (approx_compose (f := fun z i => z (r2 i)) h' fun i => ⟨r2 i, id, fun _ => rfl⟩)
  let c : (bool_vec T → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) → F) → bool_vec T × J → C → F := fun x o t => x o.1 (.inl o.2, .inl t)
  have H2 := eliminate_auxiliary_type (q := fun x => (good_function_structure_probabilistic_independence_bounds (c x) ∧ h_prop_j_prime (compose_choice (Ψ (c x)) (c x))) ∧ ∀ g p r,
      x g (.inr p, r) = cyclic_permutation (theory_with_continuous_lub.swap_sum_components (Ψ (c x)) (ker_cod_restrict (compose_choice (Ψ (c x)) (c x)))) (fun o => x o.1 (.inl o.2, r)) (g, p)) H
    (fun x g iterated_ratio_product => cyclic_permutation (preserves_injective_solver_encoding_properties_2 (Ψ (c x))) (fun o => x o.1 (.inl o.2, iterated_ratio_product.2)) (g, iterated_ratio_product.1)) ?_
  · rw [show card J' * (card C + card Kv) = card (J' × (C ⊕ Kv)) by simp]
    exact H2
  intro x b
  constructor
  · rintro ⟨⟨hG, h1⟩, hG', h2⟩
    have hb : b = fun g iterated_ratio_product => cyclic_permutation (preserves_injective_solver_encoding_properties_2 (Ψ (c x))) (fun o => x o.1 (.inl o.2, iterated_ratio_product.2)) (g, iterated_ratio_product.1) := by
      funext g iterated_ratio_product
      rw [lookup_eq_inl]; exact h1 g (.inl iterated_ratio_product.1) iterated_ratio_product.2
    subst hb
    refine ⟨rfl, ⟨hG, hG'⟩, fun g p r => ?_⟩
    cases p with
    | inl q => rw [lookup_inl]; exact h2 g q r
    | inr p => rw [lookup_inr]; exact h1 g (.inr p) r
  · rintro ⟨rfl, ⟨hG, hG'⟩, hq⟩
    refine ⟨⟨hG, fun g p r => ?_⟩, hG', fun g q r => ?_⟩
    · cases p with
      | inl j => exact lookup_eq_inl (Ψ := Ψ (c x)) _ (g, j)
      | inr p => have e := hq g (.inr p) r; rw [lookup_inr] at e; exact e
    · have e := hq g (.inl q) r; rw [lookup_inl] at e; exact e

end
end entropy_decomposition_determinant.circuit_complexity_encoding.theory_with_continuous_lub
