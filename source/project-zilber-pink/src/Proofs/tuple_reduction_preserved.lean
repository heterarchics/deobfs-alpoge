module
public import Proofs.field_element_construction
import Proofs.independent_family_props
import Proofs.digit_representation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section

namespace additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.tuple_condition_drop
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem pairwise_indep_symm {Γ₁ Γ₂ symplectic_preserves_det h_cutoff_contra : Type} [Fintype Γ₁] [Fintype Γ₂] [Fintype symplectic_preserves_det] [Fintype h_cutoff_contra]
    [AddCommGroup Γ₁] [AddCommGroup Γ₂] [AddCommGroup symplectic_preserves_det] [AddCommGroup h_cutoff_contra] {N : ℕ}
    (A : saturation_set → Γ₁) (B : saturation_set → Γ₂) (C : saturation_set → symplectic_preserves_det) (right_divisibility : ℕ → saturation_set → symplectic_preserves_det) (polynomial_closure : ℕ → saturation_set → h_cutoff_contra)
    (h : proper_analytic_action_data fun ω => (A ω, B ω, C ω, fun i : Fin N => (right_divisibility i ω, polynomial_closure i ω))) (j : ℕ) (hj : j < N) :
    proper_analytic_action_data fun ω => (A ω, B ω, right_divisibility j ω, fun i : Fin 0 => (right_divisibility i ω, polynomial_closure i ω)) := by
  let f := AddMonoidHom.mk' (fun x : Γ₁ × Γ₂ × symplectic_preserves_det × (Fin N → symplectic_preserves_det × h_cutoff_contra) =>
      ((x.1, x.2.1, (x.2.2.2 ⟨j, hj⟩).1, fun i : Fin 0 => i.elim0) : Γ₁ × Γ₂ × symplectic_preserves_det × (Fin 0 → symplectic_preserves_det × h_cutoff_contra)))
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

end additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.tuple_condition_drop

namespace additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

theorem with_zero_aux (j : ℕ) (hj : j < G.N) :
    proper_analytic_action_data fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.right_divisibility j ω, fun i : Fin 0 => (G.right_divisibility i ω, G.polynomial_closure i ω)) :=
  tuple_condition_drop.pairwise_indep_symm _ G.Z G.R G.right_divisibility G.polynomial_closure G.equiv_extension_preserves_injectivity j hj

def reduce_N_to_zero (j : ℕ) (hj : j < G.N) : field_data_structure_field_valuation_galois b c where
  q₀ := G.q₀
  e := G.e
  n := G.n
  N := 0
  B₀ := G.B₀
  R' := G.R'
  ne_zero_b0 := G.ne_zero_b0
  ne_zero_ring := G.ne_zero_ring
  π := G.π
  field_val := G.field_val
  law := G.law
  e_at_least_one := G.e_at_least_one
  h_valuation_bound_20 := G.h_valuation_bound_20
  abs_le_mul_height_one := G.abs_le_mul_height_one
  le_u := G.le_u
  h_bound_ineq_2 := G.h_bound_ineq_2
  q0_pow_e_dvd_b0 := G.q0_pow_e_dvd_b0
  X := G.X
  Z := G.Z
  R := G.right_divisibility j
  right_divisibility := G.right_divisibility
  polynomial_closure := G.polynomial_closure
  equiv_extension_preserves_injectivity := G.with_zero_aux j hj

theorem X_k_satisfies_recursive_approximation {k : ℕ} (hk : k < G.n) : proper_analytic_action_data (G.X k) :=
  digit_representation.X_k_measurable G hk

end additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois

namespace additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem parameter_constraints_modular_lift_approximations.reduce_N_to_zero {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {G : field_data_structure_field_valuation_galois (w.ext_galois_basis 1) w.supported_by_K_only} {c : ℕ} {sc : sieve_parameter_context} {g : Parameters}
    {p₀ : transcendental_witness L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (h : G.parameter_constraints_modular_lift_approximations w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (j : ℕ) (hj : j < G.N) :
    (G.reduce_N_to_zero j hj).parameter_constraints_modular_lift_approximations w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ :=
  ⟨h.jacobian_u_bound_exp, h.p_eq_q, h.h_vanish_2, h.q_le_two_x, h.discriminant_n_bound, h.card_le, h.tendsto_bound, h.cubic_bound_inequality_2, h.exists_good_approximation, h.cubic_bound_inequality_3, h.size_le, h.e_positive,
    h.share, h.cubic_bound_7, h.g0_lower_bound, h.log_ratio_bound, h.cubic_bound_2, h.cubic_bound_5, h.h_cubic_bound_4⟩

end additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
