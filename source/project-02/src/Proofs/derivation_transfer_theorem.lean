module
public import Proofs.regulator_embedding_matrix
public import Proofs.valuation_ring_hom_properties_3
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Proofs.mv_polynomial_l1_norm_2
import Proofs.poly_representation_theta

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

namespace algebraic_independence_bounding
open bounded_height_framework.V.algebraic_independence_bounding

variable {r : ℕ} {B : Finset (Fin (r + 1))}

private lemma derivation_aeval_chain_rule_extension_existence_and_growth_bounds {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    (x : ι → K) (d : Derivation ℚ K K) (q : MvPolynomial ι ℤ) :
    d (aeval x q) = ∑ i, d (x i) * aeval x (pderiv i q) := by
  simpa only [aeval_map_algebraMap, pderiv_map] using
    derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations (k := ℚ) x d (map (algebraMap ℤ ℚ) q)

open Matrix in
theorem main_transfer_theorem_extension_existence_and_growth_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : gluing_data ρ) (h_condition_5 : bounded_complexity_condition_derivation_height_main g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ}
    {e : ℕ} {F : Type} [Field F] [Algebra k F] {z : Fin (r + 1) → F} {o : Fin (r + 1)}
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (group_action_orbit_separation : approximation_data_structure_extension_existence_and_growth_bounds G θ ρ μ qs e z o B m₀) :
    ∃ (σ ν : Type) (_ : Fintype σ) (_ : DecidableEq σ) (_ : Fintype ν) (_ : DecidableEq ν)
      (ρ' : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → F) (v' : σ → σ ⊕ ν → F)
      (eq : variable_index_type_extension_existence_and_growth_bounds r B ≃ σ ⊕ ν) (τ : Fin group_action_orbit_separation.Z.n ≃ σ),
      Fintype.card (σ ⊕ ν) ≤ group_action_orbit_separation.m ∧ (∀ i, bounded_height_number_field_structure group_action_orbit_separation.m (ρ' i)) ∧ trivial_square_zero_spec ρ' x' v' ∧
      (∀ i, x' (eq i) = eval_scaled_polynomial_at_ratios θ qs e z o i) ∧ ¬ bounded_algebraic_dependence (iterate_sixteen G group_action_orbit_separation.m) (x' ∘ Sum.inl) ∧
      ∀ φ : bounded_height_framework.V.pointed_stalk_hom group_action_orbit_separation.Z.K F, (∀ i, group_action_orbit_separation.w i ∈ φ.A ∧ φ.val (group_action_orbit_separation.w i) = eval_scaled_polynomial_at_ratios θ qs e z o i) →
        (∀ j i, group_action_orbit_separation.Z.D j (group_action_orbit_separation.w i) ∈ φ.A) → ∀ I : Fin group_action_orbit_separation.Z.n → variable_index_type_extension_existence_and_growth_bounds r B,
          regulator_determinant group_action_orbit_separation.Z group_action_orbit_separation.w φ I = cauchy_determinant x' v' (fun s => eq (I (τ.symm s))) := by
  set ζ : variable_index_type_extension_existence_and_growth_bounds r B → F := eval_scaled_polynomial_at_ratios θ qs e z o
  let σ := {c // c ∈ group_action_orbit_separation.T}
  let ν := {c // c ∉ group_action_orbit_separation.T}
  let eq : variable_index_type_extension_existence_and_growth_bounds r B ≃ σ ⊕ ν := (Equiv.sumCompl (· ∈ group_action_orbit_separation.T)).symm
  let ρ' : ν → MvPolynomial (σ ⊕ ν) ℤ := fun i => rename eq (group_action_orbit_separation.poly_ring i.1)
  let x' : σ ⊕ ν → F := fun l => ζ (eq.symm l)
  have hx' : ∀ c, x' (eq c) = ζ c := fun c => by simp [x']
  have h_continuous_6 : x' ∘ eq = ζ := funext hx'
  have hA : ∀ i c, aeval x' (pderiv (eq c) (ρ' i)) = aeval ζ (pderiv c (group_action_orbit_separation.poly_ring i.1)) := by
    intro i c
    simp only [ρ']
    rw [pderiv_rename eq.injective, aeval_rename, h_continuous_6]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, aeval x' (ρ' i) = 0 := by
    intro i
    simp only [ρ']
    rw [aeval_rename, h_continuous_6]
    exact group_action_orbit_separation.etale.1 i.1 i.2
  have huniq : ∀ y : σ ⊕ ν → F, (∀ t, y (.inl t) = 0) →
      (∀ i, ∑ l, y l * aeval x' (pderiv l (ρ' i)) = 0) → y = 0 := by
    intro y hy hsum
    have hY := group_action_orbit_separation.etale.2 (y ∘ eq) (fun l hl => by
        simp only [Function.comp_apply, eq, Equiv.sumCompl_symm_apply_of_pos hl]
        exact hy _) (fun i hi => by
        have h := hsum ⟨i, hi⟩
        rw [← eq.sum_comp] at h
        simpa only [Function.comp_apply, hA] using h)
    funext l
    simpa using congrFun hY (eq.symm l)
  let M : Matrix ν ν F := Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ' i))
  have det_bound_divisibility : M.det ≠ 0 := by
    intro h
    obtain ⟨v, cons_le_sum_pairs, h_eval_property⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    refine cons_le_sum_pairs (funext fun j => ?_)
    have h0 := huniq (Sum.elim 0 v) (fun t => rfl) (fun i => by
      rw [Fintype.sum_sum_type]
      have := congrFun h_eval_property i
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at this
      simpa [mul_comm] using this)
    simpa using congrFun h0 (.inr j)
  let v' : σ → σ ⊕ ν → F := fun s =>
    Sum.elim (fun t => if s = t then 1 else 0)
      (M.det⁻¹ • M.cramer fun i => -aeval x' (pderiv (.inl s) (ρ' i)))
  have htan : trivial_square_zero_spec ρ' x' v' := by
    refine ⟨house_zero_eq_zero_house_function_and_theta_polynomials, det_bound_divisibility, fun s t => rfl, fun s i => ?_⟩
    have h_aeval_eq_zero : M *ᵥ (M.det⁻¹ • M.cramer fun i => -aeval x' (pderiv (.inl s) (ρ' i))) =
        fun i => -aeval x' (pderiv (.inl s) (ρ' i)) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ det_bound_divisibility]
    have h_solution_exists := congrFun h_aeval_eq_zero i
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at h_solution_exists
    rw [Fintype.sum_sum_type]
    simp only [v', Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have hcomm : ∀ a b : ν → F, ∑ j, a j * b j = ∑ j, b j * a j := fun a b =>
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, h_solution_exists]
    ring
  refine ⟨σ, ν, inferInstance, inferInstance, inferInstance, inferInstance, ρ', x', v', eq,
    group_action_orbit_separation.free, ?_, ?_, htan, hx', ?_, ?_⟩
  · rw [← Fintype.card_congr eq]
    exact (card_variable_index_type_bounded hG h_condition_5.r_plus_one_le_g).trans (hm₀.trans group_action_orbit_separation.main_hypothesis_basic_bounds)
  · exact fun i => (group_action_orbit_separation.bounded i.1 i.2).rename _
  · exact group_action_orbit_separation.not_bounded_dependence
  intro φ hφ hD I
  have h_zeta_eq : ζ = fun c => φ.val (group_action_orbit_separation.w c) := funext fun c => (hφ c).2.symm
  have hy : ∀ j, (fun l => φ.val (group_action_orbit_separation.Z.D j (group_action_orbit_separation.w (eq.symm l)))) = v' (group_action_orbit_separation.free j) := by
    intro j
    refine sub_eq_zero.mp (huniq _ (fun t => ?_) (fun i => ?_))
    · have hd := group_action_orbit_separation.dual j (group_action_orbit_separation.free.symm t)
      rw [Equiv.apply_symm_apply] at hd
      change φ.val (group_action_orbit_separation.Z.D j (group_action_orbit_separation.w t.1)) - (if group_action_orbit_separation.free j = t then 1 else 0) = 0
      rw [hd]
      by_cases hj : j = group_action_orbit_separation.free.symm t
      · subst hj
        simp [φ.ring_hom_preserves_one_discriminant_height_main]
      · have hj' : group_action_orbit_separation.free j ≠ t := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
        simp [hj, hj', φ.valuation_zero_at_zero_valuation_residue_field_approximation]
    · have hw : ∀ c, group_action_orbit_separation.w c ∈ φ.A := fun c => (hφ c).1
      have hmem : ∀ c, aeval group_action_orbit_separation.w (pderiv c (group_action_orbit_separation.poly_ring i.1)) ∈ φ.A := fun c =>
        (main_bad_set_prop_height_bound_main_4.valuation_commutes_with_aeval_algebraic_independence_derivations_2 φ group_action_orbit_separation.w hw _).1
      have log_height_bound : ∀ c, φ.val (group_action_orbit_separation.Z.D j (group_action_orbit_separation.w c)) *
          aeval (fun c => φ.val (group_action_orbit_separation.w c)) (pderiv c (group_action_orbit_separation.poly_ring i.1)) =
          φ.val (group_action_orbit_separation.Z.D j (group_action_orbit_separation.w c) * aeval group_action_orbit_separation.w (pderiv c (group_action_orbit_separation.poly_ring i.1))) := fun c => by
        rw [φ.valuation_val_mul (hD j c) (hmem c), (main_bad_set_prop_height_bound_main_4.valuation_commutes_with_aeval_algebraic_independence_derivations_2 φ group_action_orbit_separation.w hw _).2]
      have hfst : ∑ l, φ.val (group_action_orbit_separation.Z.D j (group_action_orbit_separation.w (eq.symm l))) * aeval x' (pderiv l (ρ' i)) = 0 := by
        rw [← eq.sum_comp]
        simp only [Equiv.symm_apply_apply, hA, h_zeta_eq, log_height_bound]
        rw [← (main_bad_set_prop_height_bound_main_4.val_sum_on_A φ Finset.univ _ fun c => mul_mem (hD j c) (hmem c)).2,
          ← derivation_aeval_chain_rule_extension_existence_and_growth_bounds, group_action_orbit_separation.rel i.1 i.2, map_zero, φ.valuation_zero_at_zero_valuation_residue_field_approximation]
      rw [← htan.2.2.2 (group_action_orbit_separation.free j) i] at hfst
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hfst, htan.2.2.2 (group_action_orbit_separation.free j) i,
        sub_self]
  rw [regulator_determinant, cauchy_determinant, ← Matrix.det_submatrix_equiv_self group_action_orbit_separation.free.symm]
  congr 1
  ext s t
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  have frame_derivative_formula := congrFun (hy (group_action_orbit_separation.free.symm s)) (eq (I (group_action_orbit_separation.free.symm t)))
  rw [Equiv.apply_symm_apply] at frame_derivative_formula
  rw [← frame_derivative_formula, hx', h_zeta_eq, Equiv.symm_apply_apply]

end algebraic_independence_bounding

end valuation_height_bounds_3.derivations_and_power_series_independence
