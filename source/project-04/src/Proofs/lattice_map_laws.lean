import Proofs.bound_growth_evaluation

noncomputable section
namespace bounded_height_framework.E.local_field_graph_evaluation
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula ultrafilter_limit_structure_reduction_valuation_roth)

section evaluation_continuity_factorization
variable {α β : Type}

theorem map_inf_2 (g : α → β) (x y : boolean_formula α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl

theorem map_sup_3 (g : α → β) (x y : boolean_formula α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl

theorem map_atom_x (g : α → β) (a : α) : (boolean_formula.atom a).map g = boolean_formula.atom (g a) := rfl

theorem map_cons_2 (g : α → β) (x₀ : boolean_formula α) (l : List (boolean_formula α)) :
    (boolean_formula.infList x₀ l).map g = boolean_formula.infList (x₀.map g) (l.map (boolean_formula.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (boolean_formula.inf (y.map g)) ih

theorem map_append_or_concat (g : α → β) (x₀ : boolean_formula α) (l : List (boolean_formula α)) :
    (boolean_formula.supList x₀ l).map g = boolean_formula.supList (x₀.map g) (l.map (boolean_formula.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (boolean_formula.sup (y.map g)) ih

theorem map_bind_map {γ : Type} (g : α → boolean_formula β) (h : β → γ) (x : boolean_formula α) :
    (x.bind_2 g).map h = x.bind_2 fun a => (g a).map h :=
  boolean_formula.bind_bind_x _ _ _
end evaluation_continuity_factorization

section ultrafilter_limit_structure_reduction_valuation_roth
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (s : ultrafilter_limit_structure_reduction_valuation_roth) {V V' : Type} [Zero V] [Zero V']
  (f : V → V') (hf : f 0 = 0)
include hf

theorem map_zero_component (a : G.step_data_transference_main dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.step_data_transference_main dep V') := by
  unfold G.step_data_transference_main.map
  rw [ha, hf]

theorem map_M_equals_M_target : (G.ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := V)).map (G.step_data_transference_main.map f) = G.ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := V') := by
  have h_free_lattice_eval : ∀ b, (G.ultrafilter_limit_structure_reduction_valuation_roth.atom_beta_pair dep s b : boolean_formula (G.step_data_transference_main dep V)).map (G.step_data_transference_main.map f) = G.ultrafilter_limit_structure_reduction_valuation_roth.atom_beta_pair dep s b := fun b =>
    congrArg₂ boolean_formula.inf (congrArg boolean_formula.atom (map_zero_component f hf _ rfl))
      (congrArg boolean_formula.atom (map_zero_component f hf _ rfl))
  unfold G.ultrafilter_limit_structure_reduction_valuation_roth.M
  generalize (Finset.univ : Finset (G.partition_block dep)).toList = L
  cases L with
  | nil => exact congrArg boolean_formula.atom (map_zero_component f hf _ rfl)
  | cons b l =>
    rw [map_cons_2, h_free_lattice_eval, List.map_map, show (boolean_formula.map (G.step_data_transference_main.map f) ∘ G.ultrafilter_limit_structure_reduction_valuation_roth.atom_beta_pair dep s) = G.ultrafilter_limit_structure_reduction_valuation_roth.atom_beta_pair dep s from
      funext h_free_lattice_eval]

theorem map_equals_target : (G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s (V := V)).map (G.step_data_transference_main.map f) = G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s (V := V') := by
  unfold G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound
  rw [map_inf_2, map_M_equals_M_target s f hf, map_append_or_concat, List.map_map, map_atom_x, map_zero_component f hf _ rfl]
  congr 2
  refine List.map_congr_left fun b _ => ?_
  exact congrArg boolean_formula.atom (map_zero_component f hf _ rfl)

theorem map_S_composition {W : Type} (g : W → V) (a : bounded_height_framework.move_type ι W) :
    (G.ultrafilter_limit_structure_reduction_valuation_roth.S dep s (G.map_3 g a)).map (G.step_data_transference_main.map f) = G.ultrafilter_limit_structure_reduction_valuation_roth.S dep s (G.map_3 (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.map_3, G.ultrafilter_limit_structure_reduction_valuation_roth.S]
    rw [map_sup_3, map_inf_2, map_M_equals_M_target s f hf, map_equals_target s f hf, map_atom_x]
    rfl
  | c ω γ =>
    simp only [G.map_3, G.ultrafilter_limit_structure_reduction_valuation_roth.S]
    rw [map_sup_3, map_inf_2, map_M_equals_M_target s f hf, map_equals_target s f hf, map_atom_x, map_zero_component f hf _ rfl]
    rfl
end ultrafilter_limit_structure_reduction_valuation_roth

theorem eval_agrees_mod_pn_local_field_graph_evaluation_3 : eval_agrees_mod_pn_local_field_graph_evaluation_2 := by
  intro T s p _ _ W ζ σ E y' h0 b x
  have hf : (fun v : valuation_ring_structure T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) 0 = 0 := funext h0
  unfold G.eval_mod_p up
  rw [map_bind_map]
  refine congrArg (boolean_formula.eval _) (congrArg (fun F => boolean_formula.bind_2 F x) (funext fun a => ?_))
  exact (map_S_composition s (fun v : valuation_ring_structure T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) hf
    (fun v => ((v, b) : valuation_ring_structure T)) a).symm

theorem lift_preserves_vanishing_mod_pn : lift_preserves_vanishing := by
  intro T Q J q y e p y' h_w_le_truncation hV hR l
  have hy : y T.o l = 0 := by rw [hV.zero]; rfl
  have he : e T.o l = 0 := by rw [hV.small T.o h_w_le_truncation.zero]; rfl
  have h := hR T.o l
  rw [hy, he, pow_zero, one_mul] at h
  have h' : ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = ((0 : ℤ) : ZMod (p ^ T.n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by rw [Nat.cast_pow]; exact h)
  rw [h', Int.cast_zero]

end bounded_height_framework.E.local_field_graph_evaluation
