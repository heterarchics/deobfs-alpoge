module

public import Proofs.empty_module_placeholder_3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace SubmoduleExpression
variable {R : Type} [CommRing R] {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem exists_simultaneous_evaluation {J : Type} (s : Finset J) (w : J → SubmoduleExpression R A ι) :
    ∃ w' : SubmoduleExpression R A ι, ∀ (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨(SubmoduleExpression.bot ι).comap 0, fun M U => by simp [eval]⟩
  | cons j s _ ih =>
    obtain ⟨v, e⟩ := ih
    exact ⟨(w j).inf v, fun M U => by simp only [eval, e, Finset.inf_cons]⟩

theorem exists_eval_replicate_over_finite_index (w : SubmoduleExpression R A ι) (κ : Type) [Fintype κ] : ∃ w' : SubmoduleExpression R A (ι × κ),
    ∀ (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (U : A → M.Sub Unit), w'.eval U = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : κ => w.eval U := by
  obtain ⟨v, e⟩ := exists_simultaneous_evaluation.{u} Finset.univ fun j : κ => w.comap (if_then_pick R fun i => (i, j))
  exact ⟨v, fun M U => by rw [e, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_iinf_eq_inf_map]; rfl⟩

theorem exists_submodule_span_smul (w : SubmoduleExpression R A ι) (w' : SubmoduleExpression R A κ) : ∃ v : SubmoduleExpression R A (ι × κ),
    ∀ (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (U : A → M.Sub Unit), v.eval U = (w.eval U).rel_prod_x (w'.eval U) := by
  obtain ⟨p, e⟩ := w.exists_eval_replicate_over_finite_index.{u} κ
  obtain ⟨p', e'⟩ := w'.exists_eval_replicate_over_finite_index.{u} ι
  classical
  exact ⟨p.inf (p'.comap fun (a : κ × ι) (b : ι × κ) => if a = b.swap then 1 else 0), fun M U => by
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.rel_prod_x, ← e, ← e']
    rfl⟩
end SubmoduleExpression

variable {N : Type} [class_with_size_at_least_two N] {K : Type} [Field K] {Q : path_x N → Prop}

theorem exists_polynomial_realizing_submodule {M : finite_strict_complete_distance.{u} K} {F : path_x N → M.F} {A : Finset N} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set Q F A) ι S) : ∃ w : SubmoduleExpression K ({x // Q x} × ℝ) ι, w.eval (step_of_pair Q F) = S ∧
      ∀ (M' : finite_strict_complete_distance.{u} K) (F' : path_x N → M'.F) (𝒰 : Set (M'.Sub Unit)),
        (∀ x a, Q x → x.is_valid_path A → (F' x).step a ∈ 𝒰) → matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι (w.eval (step_of_pair Q F')) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, on, rfl⟩ := hU
    exact ⟨.gen (⟨x, hx⟩, a), rfl, fun _ _ _ h => .gen (h x a hx on)⟩
  | bot ι => exact ⟨.bot ι, rfl, fun _ _ _ _ => .bot ι⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.inf w', rfl, fun _ _ _ h => (e _ _ _ h).inf (e' _ _ _ h)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.sup w', rfl, fun _ _ _ h => (e _ _ _ h).sup (e' _ _ _ h)⟩
  | map t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.map t, rfl, fun _ _ _ h => (e _ _ _ h).map t⟩
  | comap t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.comap t, rfl, fun _ _ _ h => (e _ _ _ h).comap t⟩

end entropy_decomposition_determinant
