import Mathlib
import Proofs.modular_form_representation
import Proofs.hilbert_irreducibility_height_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds.sl2z_congruence_cusp_polynomials

open UpperHalfPlane ModularForm abc_analytic_foundation.J.modular_form_polynomial_j_invariant
open scoped MatrixGroups Pointwise

noncomputable section

def vec_single_of_vanishing (N : ℕ) (γ : SL(2, ℤ)) : ZMod N × ZMod N :=
  (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ZMod N), ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ZMod N))

theorem sl2z_real_embedding_entries (g : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j => (((g : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ) := by
  ext i j
  rfl

theorem sl2z_congruence_subgroup_membership (n : ℕ) (δ : SL(2, ℤ))
    (h : ((n + 1 : ℕ) : ℤ) ∣ (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) :
    Matrix.SpecialLinearGroup.mapGL ℝ δ ∈ TransferData n := by
  obtain ⟨c, hc⟩ := h
  have differentiability_of_matrix_determinant : (δ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := δ.2
  rw [Matrix.det_fin_two, hc] at differentiability_of_matrix_determinant
  let δ' : SL(2, ℤ) := ⟨!![(δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0,
      ((n + 1 : ℕ) : ℤ) * (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1; c, (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1],
    by rw [Matrix.det_fin_two_of]; linear_combination differentiability_of_matrix_determinant⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.toConjAct_smul]
  refine ⟨δ', ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, sl2z_real_embedding_entries, sl2z_real_embedding_entries, upper_triangular_matrix_real_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [δ', Matrix.mul_apply, Fin.sum_univ_two, hc] <;> ring

theorem first_column_determines_congruence_class (n : ℕ) (γ γ' : SL(2, ℤ)) (h : vec_single_of_vanishing (n + 1) γ = vec_single_of_vanishing (n + 1) γ') :
    cusp_from_sl2z n γ = cusp_from_sl2z n γ' := by
  unfold cusp_from_sl2z
  refine QuotientGroup.eq.mpr ?_
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, ← map_inv, ← map_mul]
  apply sl2z_congruence_subgroup_membership
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [vec_single_of_vanishing, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  rw [← h1, ← h2]
  ring

theorem quotient_group_cardinality_bound (n : ℕ) : Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n) ≤ (n + 1) ^ 2 := by
  have hinj : Function.Injective
      (fun q : good_bound_structure_approximation_hypotheses_valuation_definitions n => vec_single_of_vanishing (n + 1) (Classical.choose (rep n q))) := by
    intro q q' hq
    calc q = cusp_from_sl2z n (Classical.choose (rep n q)) := Classical.choose_spec (rep n q)
      _ = cusp_from_sl2z n (Classical.choose (rep n q')) := first_column_determines_congruence_class n _ _ hq
      _ = q' := (Classical.choose_spec (rep n q')).symm
  have h := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_zmod] at h
  rw [sq]
  exact h

theorem linear_poly_degree_and_leading_coeff (a b : ℂ) (hb : b ≠ 0) :
    (Polynomial.C a - Polynomial.C b * Polynomial.X).natDegree = 1 ∧
      (Polynomial.C a - Polynomial.C b * Polynomial.X).leadingCoeff = -b := by
  have e : Polynomial.C a - Polynomial.C b * Polynomial.X =
      Polynomial.C (-b) * Polynomial.X + Polynomial.C a := by
    rw [Polynomial.C_neg]; ring
  rw [e]
  exact ⟨Polynomial.natDegree_linear (neg_ne_zero.mpr hb),
    Polynomial.leadingCoeff_linear (neg_ne_zero.mpr hb)⟩

theorem discriminant_modular_form_jacobian_nonvanishing (n : ℕ) (q : good_bound_structure_approximation_hypotheses_valuation_definitions n) (τ : ℍ) : neg_j_times_tau discriminant_modular_form_modular_form_polynomial_j_invariant n q τ ≠ 0 := by
  obtain ⟨γ, rfl⟩ := rep n q
  rw [quotient_func_sl2z_action, discriminant_modular_form_eval]
  exact mul_ne_zero (slash_factor_nonzero n γ τ) (discriminant_ne_zero _)

theorem top_coeff_nonzero (n : ℕ) (τ : ℍ) : (cusp_polynomial n τ).coeff (Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n)) ≠ 0 := by
  let _ := Fintype.ofFinite (good_bound_structure_approximation_hypotheses_valuation_definitions n)
  have hd : ∀ q : good_bound_structure_approximation_hypotheses_valuation_definitions n, (Polynomial.C (neg_j_times_tau lie_adjugation_intertwining n q τ) - Polynomial.C (neg_j_times_tau discriminant_modular_form_modular_form_polynomial_j_invariant n q τ) *
      Polynomial.X).natDegree = 1 ∧ (Polynomial.C (neg_j_times_tau lie_adjugation_intertwining n q τ) - Polynomial.C (neg_j_times_tau discriminant_modular_form_modular_form_polynomial_j_invariant n q τ) *
      Polynomial.X).leadingCoeff = -neg_j_times_tau discriminant_modular_form_modular_form_polynomial_j_invariant n q τ := fun q => linear_poly_degree_and_leading_coeff _ _ (discriminant_modular_form_jacobian_nonvanishing n q τ)
  have kernel_nonzero : ∀ q ∈ (Finset.univ : Finset (good_bound_structure_approximation_hypotheses_valuation_definitions n)), (Polynomial.C (neg_j_times_tau lie_adjugation_intertwining n q τ) -
      Polynomial.C (neg_j_times_tau discriminant_modular_form_modular_form_polynomial_j_invariant n q τ) * Polynomial.X) ≠ 0 := by
    intro q _ h0
    have := (hd q).1
    rw [h0, Polynomial.natDegree_zero] at this
    exact zero_ne_one this
  have total_coeff_degree : (cusp_polynomial n τ).natDegree = Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n) := by
    rw [cusp_polynomial, Polynomial.natDegree_prod _ _ kernel_nonzero, Nat.card_eq_fintype_card]
    simp [fun q => (hd q).1]
  rw [← total_coeff_degree, Polynomial.coeff_natDegree, cusp_polynomial, Polynomial.leadingCoeff_prod,
    Finset.prod_ne_zero_iff]
  intro q _
  rw [(hd q).2]
  exact neg_ne_zero.mpr (discriminant_modular_form_jacobian_nonvanishing n q τ)

theorem coeff_eval_discriminant_relation (n : ℕ) (τ : ℍ) (i : ℕ) :
    ((epsilon_lift n).coeff i).eval (abc_analytic_foundation.j_invariant_abc_analytic_foundation τ) =
      (cusp_polynomial n τ).coeff i * (discriminant τ ^ Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n))⁻¹ := by
  have e : (epsilon_lift n).map (Polynomial.evalRingHom (abc_analytic_foundation.j_invariant_abc_analytic_foundation τ)) =
      cusp_polynomial n τ * Polynomial.C (discriminant τ ^ Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n))⁻¹ := by
    apply Polynomial.funext
    intro y
    rw [Polynomial.map_evalRingHom_eval, eval_ratio_discriminant_card, Polynomial.eval_mul, Polynomial.eval_C,
      div_eq_mul_inv]
  have := congrArg (fun p => Polynomial.coeff p i) e
  simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_mul_C] at this
  exact this

theorem j_invariant_surjective_sl2z_congruence_cusp_polynomials (x : ℂ) : ∃ τ : ℍ, abc_analytic_foundation.j_invariant_abc_analytic_foundation τ = x := abc_analytic_foundation.J.j_hecke_relation_j_invariant_3 x

theorem top_coeff_is_nonzero_constant (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ (epsilon_lift n).coeff (Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n)) = Polynomial.C c := by
  set p := (epsilon_lift n).coeff (Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n))
  have bounded_integral_power_and_root : ∀ x : ℂ, p.eval x ≠ 0 := by
    intro x
    obtain ⟨τ, rfl⟩ := j_invariant_surjective_sl2z_congruence_cusp_polynomials x
    rw [coeff_eval_discriminant_relation]
    exact mul_ne_zero (top_coeff_nonzero n τ) (inv_ne_zero (pow_ne_zero _ (discriminant_ne_zero τ)))
  have h0 : p.natDegree = 0 := by
    by_contra h
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree (fun h' => by rw [h'] at h; exact h rfl)]
      exact_mod_cast h)
    exact bounded_integral_power_and_root z (by rw [Polynomial.IsRoot.def] at hz; exact hz)
  refine ⟨p.coeff 0, ?_, Polynomial.eq_C_of_natDegree_eq_zero h0⟩
  intro hc
  apply bounded_integral_power_and_root 0
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, Polynomial.eval_C]

theorem poly_degree_bound_sl2z_congruence_cusp_polynomials (n : ℕ) : (epsilon_lift n).natDegree ≤ Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n) := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  apply Polynomial.funext
  intro x
  obtain ⟨τ, rfl⟩ := j_invariant_surjective_sl2z_congruence_cusp_polynomials x
  rw [coeff_eval_discriminant_relation, Polynomial.eval_zero,
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (cusp_poly_degree_bound n τ) (by exact_mod_cast hi)),
    zero_mul]

theorem coeff_poly_degree_bound (n i : ℕ) : ((epsilon_lift n).coeff i).natDegree ≤ Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n) := by
  rw [epsilon_lift, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
  exact (Classical.choose_spec (modular_form_polynomial_representation_modular_form_polynomial_j_invariant _ (height_bound_monomial_system n k))).1

theorem product_over_j_eval_zero_iff_hecke_condition (n : ℕ) (x y : ℂ) :
    Polynomial.evalEval x y (epsilon_lift n) = 0 ↔ abc_analytic_foundation.j_related_by_hecke (n + 1) x y := by
  have hΔ : ∀ τ : ℍ, discriminant τ ^ Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n) ≠ 0 :=
    fun τ => pow_ne_zero _ (discriminant_ne_zero τ)
  constructor
  · intro h
    obtain ⟨τ, rfl⟩ := abc_analytic_foundation.J.j_hecke_relation_j_invariant_3 x
    rw [eval_ratio_discriminant_card, div_eq_zero_iff, or_iff_left (hΔ τ), cusp_poly_roots_characterization] at h
    obtain ⟨γ, hγ⟩ := h
    refine ⟨γ⁻¹ • τ, seq_E6_toM n • (γ⁻¹ • τ), ?_, ?_, hγ.symm⟩
    · exact central_matrix_upper_half_plane_action n _
    · exact ((abc_analytic_foundation.J.cusp_form_discriminant_decay.discriminant_sl2_transformation_cusp_form_discriminant_decay γ⁻¹ τ).1).symm
  · rintro ⟨σ, σ', hσ', rfl, rfl⟩
    rw [eval_ratio_discriminant_card, div_eq_zero_iff, or_iff_left (hΔ σ), cusp_poly_roots_characterization]
    refine ⟨1, ?_⟩
    have h1 : seq_E6_toM n • ((1 : SL(2, ℤ))⁻¹ • σ) = σ' := by
      apply UpperHalfPlane.ext
      rw [inv_one, one_smul, central_matrix_upper_half_plane_action, hσ']
    rw [h1]

theorem exists_bounded_monic_defining_polynomial_holds : ideal_geometry_conjectures.height_diophantine_ideal_bounds.main_conjugation_result := by
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨c, hc0, hc⟩ := top_coeff_is_nonzero_constant n
  have total_coeff_degree : (epsilon_lift n).natDegree = Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n) := by
    refine le_antisymm (poly_degree_bound_sl2z_congruence_cusp_polynomials n) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hc]
    exact Polynomial.C_ne_zero.mpr hc0
  refine ⟨Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n), epsilon_lift n * Polynomial.C (Polynomial.C c⁻¹), ?_, ?_, ?_, ?_, ?_⟩
  · calc Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n) ≤ (n + 1) ^ 2 := quotient_group_cardinality_bound n
      _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff, total_coeff_degree, hc, ← Polynomial.C_mul, mul_inv_cancel₀ hc0, Polynomial.C_1]
  · exact (Polynomial.natDegree_mul_C_le _ _).trans (poly_degree_bound_sl2z_congruence_cusp_polynomials n)
  · intro i
    rw [Polynomial.coeff_mul_C]
    exact (Polynomial.natDegree_mul_C_le _ _).trans (coeff_poly_degree_bound n i)
  · intro x y
    rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_C,
      mul_eq_zero, or_iff_left (inv_ne_zero hc0)]
    exact product_over_j_eval_zero_iff_hecke_condition n x y

end

end ideal_geometry_conjectures.height_diophantine_ideal_bounds.sl2z_congruence_cusp_polynomials
