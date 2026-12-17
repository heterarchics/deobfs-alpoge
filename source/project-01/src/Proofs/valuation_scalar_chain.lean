import Proofs.diophantine_implication_chains
import Proofs.residue_field_galois_scalar
set_option autoImplicit false

namespace ideal_saturation_main_theorems.D
open MvPolynomial derivation_frame_existence.galois_matrix_integrality Matrix
attribute [local irreducible] column_degree_d_exponent_finset matrix_substitution_polynomial reconstruct_from_coefficients_ideal_saturation_main_theorems

theorem implication_chain_main_implication_chain_4_2 : base_hypotheses_bundle → valuation_matrix_scalar_condition → valuation_galois_twist_scalar_condition := by
  intro o s_component_2 s N n d a b K Ω _ _ _ _ _ T F F' g O σ e a0 f f' eg hT I pointwise_eq_of_family_eq ord
  have := IsAlgClosure.isAlgClosed (R := K) (K := Ω)
  have := saturation_subalgebra.epsilon_closure O
  have up : ∀ G : approximate_eigen_valuation s N K, valuation_scaled_gl_equivalence n d a b T G → ∃ (u : Kˣ) (p : GL (Fin N) Ω), map_subst_x σ p = p ∧ support_bounded_by_degree_ideal_saturation_main_theorems d (C (algebraMap K Ω u) * matrix_substitution_polynomial p.val (map (algebraMap K Ω) G)) ∧
      normalized_and_determined n d a b O (C (algebraMap K Ω u) * matrix_substitution_polynomial p.val (map (algebraMap K Ω) G)) := fun G k => by
    obtain ⟨u, γ, q⟩ := k.2 (O.comap (algebraMap K Ω)) hT
    have m := (((o.h_invariance_props s N n d a b K _).1 (((o.h_invariance_props s N n d a b K G).1 k.1).1 γ).1).2.1 u).1.additive_map_vanishes_on_closure
    have e1 : map (algebraMap K Ω) (C (u : K) * matrix_substitution_polynomial γ.val G) = C (algebraMap K Ω u) * matrix_substitution_polynomial (GeneralLinearGroup.map (algebraMap K Ω) γ).val (map (algebraMap K Ω) G) := by
      rw [map_mul, map_C, ((o.matrix_substitution_polynomial s N K G).2.2.2.2.2.1 Ω (algebraMap K Ω)).1]
      rfl
    refine ⟨u, GeneralLinearGroup.map (algebraMap K Ω) γ, Units.ext (Matrix.ext fun i j => σ.commutes _), ?_⟩
    rw [← e1]
    exact ⟨((o.matrix_substitution_polynomial s N K _).2.2.2.2.2.1 Ω (algebraMap K Ω)).2.2.2.2 d m, ((o.stable_form_prop s N n d a b K _ _ m).2.2 q).2.2 Ω O rfl⟩
  obtain ⟨u, p, sp, m, q⟩ := up F f
  obtain ⟨u', p', derivation_expansion, m', q'⟩ := up F' f'
  have norm_quotient_bound : 0 < (s + 1) * d := Nat.mul_pos s.succ_pos f.1.pos
  obtain ⟨l, discr_log_bound_height_bound_monomial_system⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (u' / u)) norm_quotient_bound
  have integral_operator_analytic : l ≠ 0 := ne_zero_pow norm_quotient_bound.ne' (discr_log_bound_height_bound_monomial_system.trans_ne ((_root_.map_ne_zero _).2 (div_ne_zero u'.ne_zero u.ne_zero)))
  obtain ⟨h, h1, h2⟩ := saturation_subalgebra.sum_is_type_fn (p⁻¹ * g * p') integral_operator_analytic
  refine saturation_subalgebra.index_type_constructor (fun A c => s_component_2 N e Ω O A c pointwise_eq_of_family_eq) I integral_operator_analytic norm_quotient_bound.ne' discr_log_bound_height_bound_monomial_system sp derivation_expansion h1 h2 ((o.unit_gl_preservation s N n d a b Ω O _ 1 h a0 f.1.pos m q ?_).2 rfl) ord
  rw [Units.val_one, map_one, one_mul, h1, ((o.matrix_substitution_polynomial s N Ω _).2.2.2.1 d m).2.1, (o.matrix_substitution_polynomial s N Ω _).2.2.1, (o.matrix_substitution_polynomial s N Ω _).2.1, ← Units.val_mul, mul_assoc p⁻¹, mul_inv_cancel_left,
    Units.val_mul, ← (o.matrix_substitution_polynomial s N Ω _).2.1, ← eg, ← mul_assoc, ← map_mul, discr_log_bound_height_bound_monomial_system, ← map_mul, div_mul_cancel₀ _ u.ne_zero]
  exact ((o.stable_form_prop s N n d a b Ω O _ m').2.2 q').1

end ideal_saturation_main_theorems.D
