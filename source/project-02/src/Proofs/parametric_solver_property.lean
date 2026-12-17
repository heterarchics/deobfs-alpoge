module

public import Proofs.option_valued_counting

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.valuation_subring_data_reduced_basis_valuation
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.valuation_trivial

variable {J J' P Q C Kv ι : Type} {s s' T : ℕ}

lemma cardinality_extension_lemma {B : Type} [Fintype B] {p : (bool_vec T → ι ⊕ B → F) → Prop} {q : (bool_vec T → ι → F) → Prop}
    (h : expressible_by_small_shifted_circuit s fun x => is_unit_of_is_unit_submodule (p x)) (f : (bool_vec T → ι → F) → bool_vec T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : expressible_by_small_shifted_circuit (card B + s) fun x => is_unit_of_is_unit_submodule (q x) :=
  complexity_monotone_extension (sum_over_auxiliary_low_complexity h) le_rfl fun x => (h_sum_indicator_eq.sum_ite_eq_left _ (e x)).symm

lemma conj_two_properties {p q : (bool_vec T → ι → F) → Prop} (h : expressible_by_small_shifted_circuit s fun x => is_unit_of_is_unit_submodule (p x)) (h' : expressible_by_small_shifted_circuit s' fun x => is_unit_of_is_unit_submodule (q x)) :
    expressible_by_small_shifted_circuit (s + s') fun x => is_unit_of_is_unit_submodule (p x ∧ q x) := complexity_monotone_extension (product_complexity_additive h h') le_rfl fun _ => card_conj _ _

lemma conj_finite_family {I : Type} [Fintype I] {p : I → (bool_vec T → ι → F) → Prop} (h : ∀ i, expressible_by_small_shifted_circuit s fun x => is_unit_of_is_unit_submodule (p i x)) :
    expressible_by_small_shifted_circuit (card I * s) fun x => is_unit_of_is_unit_submodule (∀ i, p i x) := by
  have key : ∀ S : Finset I, expressible_by_small_shifted_circuit (#S * s) fun x => is_unit_of_is_unit_submodule (∀ i ∈ S, p i x) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact complexity_monotone_extension (frobenius_power_apply.loc (constant_one_is_low_complexity (s := 0))) (by simp) fun x => by simp
    | insert i S hi ih => exact complexity_monotone_extension (conj_two_properties (h i) ih) (by simp [hi, add_mul, add_comm]) fun x => by simp
  simpa using key univ

variable [Fintype J] [Fintype J']

def single_solver_property (Kv : Type) (s : ℕ) (good_function_structure_probabilistic_independence_bounds : (J → C → F) → Prop) (φ : (J → C → F) → J → Option P) : Prop :=
  expressible_by_small_circuit s fun x : (J ⊕ P) × (C ⊕ Kv) → F => is_unit_of_is_unit_submodule (good_function_structure_probabilistic_independence_bounds (fun a t => x (.inl a, .inl t)) ∧
    ∀ p r, x (.inr p, r) = map_4 (φ fun a t => x (.inl a, .inl t)) (fun a => x (.inl a, r)) p)

def parametric_solver_property (Kv : Type) (s : ℕ) (good_function_structure_probabilistic_independence_bounds : (bool_vec T × J → C → F) → Prop)
    (Ψ : (bool_vec T × J → C → F) → bool_vec T × J → Option (bool_vec T × P)) : Prop :=
  expressible_by_small_shifted_circuit s fun x : bool_vec T → (J ⊕ P) × (C ⊕ Kv) → F => is_unit_of_is_unit_submodule (good_function_structure_probabilistic_independence_bounds (fun o t => x o.1 (.inl o.2, .inl t)) ∧
    ∀ g p r, x g (.inr p, r) = map_4 (Ψ fun o t => x o.1 (.inl o.2, .inl t)) (fun o => x o.1 (.inl o.2, r)) (g, p))

lemma parametric_solver_property.mono {good_function_structure_probabilistic_independence_bounds : (bool_vec T × J → C → F) → Prop} {Ψ : (bool_vec T × J → C → F) → bool_vec T × J → Option (bool_vec T × P)}
    (h : parametric_solver_property Kv s good_function_structure_probabilistic_independence_bounds Ψ) (hs : s ≤ s') : parametric_solver_property Kv s' good_function_structure_probabilistic_independence_bounds Ψ := frobenius_power_apply.mono h hs

lemma single_solver_property.advance_and_pair {good_function_structure_probabilistic_independence_bounds : (J → C → F) → Prop} {φ : (J → C → F) → J → Option P} (h : single_solver_property Kv s good_function_structure_probabilistic_independence_bounds φ) (d : P → bool_vec T) :
    parametric_solver_property Kv s (fun c => ∀ g, good_function_structure_probabilistic_independence_bounds fun a => c (g, a)) fun c => advance_and_pair d fun g => φ fun a => c (g, a) := by
  refine complexity_monotone_extension (product_shift_low_complexity (measurable_precompose h fun y => (y.1.elim 0 d, y))) le_rfl fun x => ?_
  simp only [prod_ite_eq_ite_all, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, forall_and]
  refine prop_to_field_indicator_iff (and_congr_right' ⟨fun H g p r => by rw [H, step_fun_sum_commutes], fun H g p r => ?_⟩)
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + d p := ⟨g - d p, by simp⟩
  rw [H, step_fun_sum_commutes]

def compose_choice {O G : Type} [Fintype O] (Ψ : O → Option (G × (J' ⊕ P))) (c : O → C → F) (o : G × J') (t : C) : F :=
  map_4 (extract_left_preserves_total Ψ) (c · t) o

lemma parametric_solver_property.swap_sum_components [Fintype C] [Fintype Kv] {good_function_structure_probabilistic_independence_bounds : (bool_vec T × J → C → F) → Prop} {h_prop_j_prime : (bool_vec T × J' → C → F) → Prop}
    {Ψ : (bool_vec T × J → C → F) → bool_vec T × J → Option (bool_vec T × (J' ⊕ P))}
    {ker_cod_restrict : (bool_vec T × J' → C → F) → bool_vec T × J' → Option (bool_vec T × Q)} (h : parametric_solver_property Kv s good_function_structure_probabilistic_independence_bounds Ψ) (h' : parametric_solver_property Kv s' h_prop_j_prime ker_cod_restrict) :
    parametric_solver_property Kv (card J' * (card C + card Kv) + (s + s')) (fun c => good_function_structure_probabilistic_independence_bounds c ∧ h_prop_j_prime (compose_choice (Ψ c) c))
      fun c => swap_sum_components (Ψ c) (ker_cod_restrict (compose_choice (Ψ c) c)) := by
  have h1 := compose_lift_function (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J ⊕ J' ⊕ P) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inl (.inl a, i.2)) (Sum.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inr p), i.2))))
    h fun _ => depends_on_single_coord.block_to_move _
  have h2 := compose_lift_function (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J' ⊕ Q) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inl p), i.2))) h' fun _ => depends_on_single_coord.block_to_move _
  refine complexity_monotone_extension (cardinality_extension_lemma (conj_two_properties h1 h2) (fun x g i => map_4 (extract_left_preserves_total (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
    (fun o => x o.1 (.inl o.2, i.2)) (g, i.1)) fun x b => ?_) (by simp) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall (α := J'), Sum.forall (α := Q), swap_sum_count_inl, swap_sum_count_inr]
  constructor
  · rintro ⟨⟨g1, e1⟩, g2, e2⟩
    obtain rfl : b = fun g i => map_4 (extract_left_preserves_total (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
        (fun o => x o.1 (.inl o.2, i.2)) (g, i.1) :=
      funext₂ fun g i => ((e1 g).1 i.1 i.2).trans (extract_left_count_eq _ (g, i.1)).symm
    exact ⟨rfl, ⟨g1, g2⟩, fun g => ⟨e2 g, (e1 g).2⟩⟩
  · rintro ⟨rfl, ⟨g1, g2⟩, e⟩
    exact ⟨⟨g1, fun g => ⟨fun _ _ => extract_left_count_eq .., (e g).2⟩⟩, g2, fun g => (e g).1⟩

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.valuation_subring_data_reduced_basis_valuation
