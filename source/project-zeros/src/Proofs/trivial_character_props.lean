module

public import Proofs.fiber_extension_refinement
import Proofs.adherence_kernel_valuation

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.character_equivalence_chain
variable {A B : Type}

structure delta_function_structure (e : weighted_family A) (φ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (φ ω) = 1
  zero : ∀ ω z, z ≠ φ ω → e.T ω z = 0
  wt : ∀ l x, e.wt l x = 0

namespace delta_function_structure
variable {e e' : weighted_family A} {f : weighted_family B} {φ : A → ∀ l, e.X l} {φ' : A → ∀ l, e'.X l}
  {ψ : B → ∀ l, f.X l}

private theorem taylor_coeff_xi_pow_j (h : delta_function_structure e φ) : delta_kernel_encoding.delta_function_structure e φ := ⟨h.one, h.zero, h.wt⟩

theorem eval_ne_zero (h : delta_function_structure e φ) {ω x} (hx : e.T ω x ≠ 0) : x = φ ω :=
  by_contra fun H => hx (h.zero ω x H)

theorem g_S_bound (h : delta_function_structure e φ) (h' : delta_function_structure e' φ') (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (hw : e.kronecker_delta_index ≤ e'.kronecker_delta_index)
    (hφ : ∀ l ω ω', (∀ l', e'.d l' = e.d l → φ' ω l' = φ' ω' l') → φ ω l = φ ω' l) :
    e.structure_dominance_transitive_closure e' :=
  delta_kernel_encoding.relation_from_weight_and_data h.taylor_coeff_xi_pow_j h'.taylor_coeff_xi_pow_j hd hφ hw

theorem preimage_2 (h : delta_function_structure e φ) (g : B → A) : delta_function_structure (e.preimage_2 g) fun b => φ (g b) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩

theorem mul (h : delta_function_structure e φ) (h' : delta_function_structure f ψ) :
    delta_function_structure (e.mul f) fun ω => Sum.rec (φ ω.1) (ψ ω.2) :=
  let H := h.taylor_coeff_xi_pow_j.mul h'.taylor_coeff_xi_pow_j
  ⟨H.one, H.zero, H.wt⟩

theorem pi_map_x [Fintype A] (h : delta_function_structure e φ) {Q : Type} [Fintype Q] (M : Q → Type)
    [∀ p, Fintype (M p)] (approximation_step_frobenius_approximation_convergence : ∀ p, A → M p) (q : Q → euclidean_plane) :
    delta_function_structure (e.pi_map_x M approximation_step_frobenius_approximation_convergence q) fun ω => Sum.rec (φ ω) fun p => approximation_step_frobenius_approximation_convergence p ω where
  one ω := (ite_eq_left fun _ => rfl).trans (h.one ω)
  zero ω z hz := by
    by_cases hp : ∀ p, z (.inr p) = approximation_step_frobenius_approximation_convergence p ω
    · exact (ite_eq_left hp).trans <| h.zero ω _ fun H =>
        hz <| funext fun | .inl l => congrFun H l | .inr p => hp p
    · exact ite_eq_right hp
  wt | .inl l, x => h.wt l x | .inr _, _ => rfl

end delta_function_structure

theorem option_rec (I : Finset Nat_index_type) (j : ℕ) (x : path_x Nat_index_type) (E : Finset ℝ) :
    delta_function_structure (extended_state_with_energy_construction I j x E) fun ω => Option.rec ω fun e => ω.approximation_step_frobenius_approximation_convergence (x e) :=
  let H := delta_kernel_encoding.option_rec I j x E
  ⟨H.one, H.zero, H.wt⟩

theorem fin_seq {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) :
    delta_function_structure (multi_index_state_construction n j ξ) fun ω => Option.rec ω ω where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero _ _ hz := by
    classical exact ite_eq_right fun H => hz <| funext fun | none => H.1 | some i => H.2 i
  wt _ _ := rfl

def equivalent_characters [Fintype A] (e e' : weighted_family A) : Prop := e.is_fiber_refinement e' ∧ e'.is_fiber_refinement e

theorem equivalent_characters.up [Fintype A] {e e' : weighted_family A} (h : equivalent_characters e e') (c : ℝ) :
    equivalent_characters (e.up c) (e'.up c) :=
  ⟨h.1.up c, h.2.up c⟩

theorem equivalent_characters.mul [Fintype A] [Fintype B] {e e' : weighted_family A} {f f' : weighted_family B} (h : equivalent_characters e e')
    (h' : equivalent_characters f f') : equivalent_characters (e.mul f) (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem matrix_ex_invariant [Fintype A] {ι κ : Type} [Fintype ι] [Fintype κ] (F : Flat) {s G : ℝ}
    (hG : 0 < G) {b b' : κ → weighted_family A} {a a' : ι → weighted_family A} (hb : ∀ k, equivalent_characters (b k) (b' k))
    (ha : ∀ i, equivalent_characters (a i) (a' i)) (m : Matrix κ ι ℚ) :
    (onepoint_action s b a m).ex F G = (onepoint_action s b' a' m).ex F G :=
  le_antisymm (matrix_entropy_monotone_indexed_norm_entropy_fiber_3 F hG (fun k => (hb k).1) (fun i => (ha i).1) m)
    (matrix_entropy_monotone_indexed_norm_entropy_fiber_3 F hG (fun k => (hb k).2) (fun i => (ha i).2) m)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.character_equivalence_chain
