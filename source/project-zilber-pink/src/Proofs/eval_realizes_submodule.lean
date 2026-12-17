module
public import Proofs.empty_module_placeholder_2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace SubmoduleExpression
variable {R : Type} [CommRing R] {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem exists_eval_eq_finset_inf {J : Type} (s : Finset J) (w : J → SubmoduleExpression R A ι) :
    ∃ w' : SubmoduleExpression R A ι, ∀ (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨.comap 0 (.bot ι), fun M U => by simp [SubmoduleExpression.eval]⟩
  | cons j s hj ih =>
    obtain ⟨v, boolean_component_weight⟩ := ih
    exact ⟨.inf (w j) v, fun M U => by simp [SubmoduleExpression.eval, boolean_component_weight]⟩

theorem exists_eval_eq_repeated (w : SubmoduleExpression R A ι) (κ : Type) [Fintype κ] : ∃ w' : SubmoduleExpression R A (ι × κ),
    ∀ (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (U : A → M.Sub Unit), w'.eval U = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : κ => w.eval U := by
  obtain ⟨v, boolean_component_weight⟩ :=
    exists_eval_eq_finset_inf Finset.univ fun j : κ => SubmoduleExpression.comap (ite_choice R fun i : ι => (i, j)) w
  exact ⟨v, fun M U => by rw [boolean_component_weight, matroid_structure_entropy_decomposition_determinant_4.Sub.of_special_T]; rfl⟩

theorem exists_eval_eq_product (w : SubmoduleExpression R A ι) (w' : SubmoduleExpression R A κ) : ∃ v : SubmoduleExpression R A (ι × κ),
    ∀ (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (U : A → M.Sub Unit), v.eval U = (w.eval U).pair_map_from_product (w'.eval U) := by
  obtain ⟨v₁, h₁⟩ := exists_eval_eq_repeated.{u} w κ
  obtain ⟨v₂, h₂⟩ := exists_eval_eq_repeated.{u} w' ι
  classical
  exact ⟨.inf v₁ (.comap (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0) v₂),
    fun M U => by
      simp only [SubmoduleExpression.eval, matroid_structure_entropy_decomposition_determinant_4.Sub.pair_map_from_product]
      rw [h₁, h₂]⟩
end SubmoduleExpression

variable {N : Type} [class_with_size_at_least_two N] {K : Type} [Field K] {Q : path_x N → Prop}

theorem exists_eval_realizes_sub {M : finite_strict_complete_distance.{u} K} {F : path_x N → M.F} {A : Finset N} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set Q F A) ι S) : ∃ w : SubmoduleExpression K ({x // Q x} × ℝ) ι, w.eval (step_of_pair Q F) = S ∧
      ∀ (M' : finite_strict_complete_distance.{u} K) (F' : path_x N → M'.F) (𝒰 : Set (M'.Sub Unit)),
        (∀ x a, Q x → x.is_valid_path A → (F' x).step a ∈ 𝒰) → matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι (w.eval (step_of_pair Q F')) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, hA, rfl⟩ := hU
    exact ⟨.gen (⟨x, hx⟩, a), rfl, fun _ _ _ h => .gen (h x a hx hA)⟩
  | bot ι => exact ⟨.bot ι, rfl, fun _ _ _ _ => .bot ι⟩
  | inf _ _ ih ih' =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨w', rfl, hw'⟩ := ih'
    exact ⟨.inf w w', rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).inf (hw' M' F' 𝒰 h)⟩
  | sup _ _ ih ih' =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨w', rfl, hw'⟩ := ih'
    exact ⟨.sup w w', rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).sup (hw' M' F' 𝒰 h)⟩
  | map t _ ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    exact ⟨.map t w, rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).map t⟩
  | comap t _ ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    exact ⟨.comap t w, rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).comap t⟩

end entropy_decomposition_determinant
