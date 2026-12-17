module
public import Proofs.sieve_truncation_construction
import Proofs.independent_family_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

namespace modular_data_structure
variable (L : modular_data_structure)

theorem truncation_validity (j : ℕ) (hj : j < L.N) :
    proper_analytic_action_data fun ω => ((fun k : Fin L.n => L.X k ω), L.Z ω, L.right_divisibility j ω, fun i : Fin 0 => (L.right_divisibility i ω, L.polynomial_closure i ω)) := by
  have h := L.equiv_extension_preserves_injectivity
  let f := AddMonoidHom.mk' (fun x : ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) ×
      ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
      (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀)) =>
      ((x.1, x.2.1, (x.2.2.2 ⟨j, hj⟩).1, fun i : Fin 0 => i.elim0) :
        ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) ×
        ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
        (Fin 0 → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))
    (fun x y => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => i.elim0))))
  have hf : Function.Surjective f := by
    intro y
    refine ⟨(y.1, y.2.1, 0, Function.update 0 ⟨j, hj⟩ (y.2.2.1, 0)), ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Subsingleton.elim _ _)))
    simp [f]
  have h2 := h.comp (surjective_add_hom_is_measurable f hf)
  convert h2 using 1
  funext ω
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))

def truncated_structure (j : ℕ) (hj : j < L.N) : modular_data_structure where
  q₀ := L.q₀
  b := L.b
  b₀ := L.b₀
  b₁ := L.b₁
  n := L.n
  N := 0
  b_at_least_one := L.b_at_least_one
  b_bound := L.b_bound
  sieve_width_bound := L.sieve_width_bound
  h_size_bound_3 := L.h_size_bound_3
  X := L.X
  Z := L.Z
  R := L.right_divisibility j
  right_divisibility := L.right_divisibility
  polynomial_closure := L.polynomial_closure
  equiv_extension_preserves_injectivity := L.truncation_validity j hj

theorem parameter_constraints_modular_lift_approximations.truncated_structure {L : modular_data_structure} {c : ℕ} {sc : sieve_parameter_context} {g : Parameters} {Lp : ℕ} {t : flat_sequence g Lp} {G₀ e₀ ε₀ : ℝ}
    (h : L.parameter_constraints_modular_lift_approximations c sc g t G₀ e₀ ε₀) (j : ℕ) (hj : j < L.N) : (L.truncated_structure j hj).parameter_constraints_modular_lift_approximations c sc g t G₀ e₀ ε₀ :=
  ⟨h.jacobian_u_bound_exp, h.q_le_two_x, h.n_eq, h.discriminant_n_bound, h.card_le, h.weight_formula_mid_range, h.tendsto_bound, h.cubic_bound_inequality_2, h.exists_good_approximation, h.cubic_bound_inequality_3, h.size_le, h.e_positive,
    h.share, h.cubic_bound_7, h.g0_lower_bound, h.log_ratio_bound, h.cubic_bound_2⟩

theorem component_validity {k : ℕ} (hk : k < L.n) : proper_analytic_action_data (L.X k) := by
  have h := L.equiv_extension_preserves_injectivity
  let f := (Pi.evalAddMonoidHom (fun k : Fin L.n => ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))
    ⟨k, hk⟩).comp (AddMonoidHom.fst _ (ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
      (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))
  have hf : Function.Surjective f := fun y => ⟨(Pi.single ⟨k, hk⟩ y, 0), by simp [f]⟩
  exact h.comp (surjective_add_hom_is_measurable f hf)

end modular_data_structure
end additive_combinatorics_sieve
