import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

theorem height_pairing_squared_identity {k L : Type} [Field k] [Field L] [Algebra k L] (σ : k →+* ℂ)
    (m : ℕ) (hm : 0 < m) (s t : L) : lindelof_integral σ (m * 2) (s ^ 2) t = lindelof_integral σ m s t := by
  unfold lindelof_integral
  congr 1
  funext T
  congr 1
  funext χ
  rw [map_pow, enorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

theorem algebraic_element_in_adjoin_range {L : Type} [Field L] [Algebra dual_algebraic_closure_Q L] (x : L)
    (hx : IsAlgebraic dual_algebraic_closure_Q x) :
    x ∈ (algebraMap dual_algebraic_closure_Q L).range := by
  rw [← minpoly.natDegree_eq_one_iff]
  have hi := minpoly.irreducible hx.isIntegral
  have := IsAlgClosed.degree_eq_one_of_irreducible dual_algebraic_closure_Q hi
  exact Polynomial.natDegree_eq_of_degree_eq_some this

theorem scheme_chain_to_evaluation_criterion : prop_scheme_chain_to_diophantine_approximation_main_8_2 := by
  intro h_intro_var_38 hSK h_intro_var_34 h_mul_in_ideal h_one_le_max E K _ _ _ _ _ _ C j h_p_bound_3 F _ _ n P X σ m h_intro_var_49 hX φ hφ top_val_eq
  obtain ⟨t, ht⟩ := h_intro_var_49 _ hX
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra E K := ((algebraMap dual_algebraic_closure_Q K).comp (algebraMap E dual_algebraic_closure_Q)).toAlgebra
  have : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (h_p_bound_3.1 a).symm
  have : IsScalarTower E dual_algebraic_closure_Q K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_finite_int_field := (hSK.feasible_set_def E C).1
  have pred_trace : Transcendental E t := by
    intro h
    have h1 : IsAlgebraic E (algebraMap C.field K t) := h.algebraMap
    have h2 : IsAlgebraic dual_algebraic_closure_Q X.x := by
      rw [← ht]
      exact h1.extendScalars (algebraMap E dual_algebraic_closure_Q).injective
    obtain ⟨c, hc⟩ := algebraic_element_in_adjoin_range X.x h2
    have h3 := X.hD
    rw [← hc, Derivation.map_algebraMap] at h3
    exact zero_ne_one h3
  obtain ⟨d, -, h_finrank_pos, -⟩ := h_intro_var_34 E C t pred_trace
  have hXD : ∀ a, X.D (algebraMap C.field K a) = algebraMap C.field K (d a) := by
    intro a
    let δ : Derivation E C.field K := (X.D.restrictScalars E).compAlgebraMap C.field
    have hδ : ∀ u, δ u = X.D (algebraMap C.field K u) := fun u => rfl
    have key := congrArg δ.liftKaehlerDifferential (h_finrank_pos a)
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, hδ, hδ] at key
    rw [key, Algebra.smul_def]
    have ht' : algebraMap C.field K t = X.x := ht
    rw [ht', X.hD, mul_one]
  have main : ∀ m', 2 ≤ m' → ∀ ψ : C.field, lindelof_integral σ m' (j ψ) X.x ≤ 1 →
      trace_integral_bound P X σ m' (j ψ) := by
    intro m' hm' ψ hψ
    have hadj : adjoin dual_algebraic_closure_Q (Set.range (algebraMap C.field K)) = ⊤ := h_p_bound_3.2
    have x_le_shift : X.x ∈ Set.range (algebraMap C.field K) := ⟨t, ht⟩
    have tau_eval_bound : lindelof_integral (σ.comp (algebraMap E dual_algebraic_closure_Q)) m' ψ t ≤ 1 := by
      rw [← h_one_le_max E K C j h_p_bound_3 σ m' ψ t, ht]
      exact hψ
    exact h_mul_in_ideal E C.field h_finite_int_field K X d hadj x_le_shift hXD F n P σ m' ψ t hm' ht h_intro_var_49 tau_eval_bound
  obtain ⟨φ₀, rfl⟩ := hφ
  refine ⟨fun hm => main m hm φ₀ top_val_eq, fun hm => ?_⟩
  rw [← map_pow]
  refine main (m * 2) (by omega) (φ₀ ^ 2) ?_
  rw [map_pow, height_pairing_squared_identity σ m hm]
  exact top_val_eq

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
