module
public import Proofs.torsion_bound_weierstrass
public import Proofs.nine_hypothesis_result
import all Proofs.sl2z_orbit_decomposition

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : mat2_zmod_p p → mat2_zmod_p p → ℍ → ℂ} {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p}
  {m : mat2_zmod_p p → Fin r → Fin r → cyclotomic_subring p} {R : mat2_zmod_p p → ℍ → ℍ → ℂ}

theorem c_independent_of_det_choice (H : p_adjointness_conjecture_data t N₀ m₀ c F) (ht : t ≠ 0) {ψ ψ' : mat2_zmod_p p} (hψ : ψ.det = t)
    (hψ' : ψ'.det = t) (k : ℤ) : c ψ' k 0 = c ψ k 0 := by
  have hu : IsUnit ψ.det := (hψ ▸ ht).isUnit
  have hg : (ψ' * ψ⁻¹).det = 1 := by
    rw [det_mul, hψ', ← hψ, mul_comm, det_nonsing_inv_mul_det _ hu]
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1 ⟨ψ' * ψ⁻¹, hg⟩ 1 k 0
  simpa [Matrix.mul_assoc, nonsing_inv_mul _ hu] using h

theorem main_congruence_result_j_invariant_torsion (hF : fourier_analytic_identities) (left_kernel_of_one_minus_eps : j_invariant_surjective_equiv) (hO : j_invariant_ramification_order_valuation_height_bounds_5_2) (hS : stabilizer_cardinality_formula)
    (H : p_adjointness_conjecture_data t N₀ m₀ c F) (ht : t ≠ 0) (h : poincare_series_data c m₀ N₀ t A r b β n m R) :
    analytic_order_comparison t R := by
  intro ψ ψ' τ₁ τ₂ hψ hψ' hX
  obtain ⟨s, hs, hsum⟩ := double_sum_equality left_kernel_of_one_minus_eps hS H τ₁ τ₂
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have H_product_rule := analytic_order_product (Finset.univ.filter fun ψ : mat2_zmod_p p => ψ.det = t)
    (fun ψ (z : ℂ) => R ψ τ₁ (ofComplex z)) τ₂
    fun ψ hψ => h.analytic_at_R_psi (Finset.mem_filter.mp hψ).2 τ₁ τ₂
  simp only [h.prod_eq left_kernel_of_one_minus_eps H ht τ₁] at H_product_rule
  rw [analytic_order_product_j_differences hO τ₁ τ₂ (pow_ne_zero _ hp0), hsum] at H_product_rule
  have hle := fun (φ : mat2_zmod_p p) (hφ : φ.det = t) =>
    bounded_order_implies_individual_bound _ _ (fun ψ => (24 * ∑ X ∈ s, modified_coefficient c ψ X).toNat)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, hφ⟩)
      (fun ψ' hψ' => h.analytic_order_lower_bound_valuation_height_bounds_5_5 hF H (Finset.mem_filter.mp hψ').2 τ₁ τ₂ s hs) H_product_rule.ge
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hle ψ' hψ'), (hle ψ hψ).trans
    (le_trans ?_ (h.analytic_order_lower_bound_valuation_height_bounds_5_5 hF H hψ' τ₁ τ₂ s hs))⟩
  refine Nat.cast_le.2 (Int.toNat_le_toNat (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun X hXs => ?_) (by norm_num)))
  by_cases hM : ideal_supported_on_set ψ X
  · unfold modified_coefficient
    rw [hX X (hs X hXs).1 hM, c_independent_of_det_choice H ht hψ hψ']
  · rw [(nonneg_and_vanishing H hψ (hs X hXs).1.1).2 hM]
    exact (nonneg_and_vanishing H hψ' (hs X hXs).1.1).1

theorem main_theorem_conclusion_j_invariant_torsion (hE : reduction_step_mod_p) (hF : fourier_analytic_identities) (left_kernel_of_one_minus_eps : j_invariant_surjective_equiv) (hO : j_invariant_ramification_order_valuation_height_bounds_5_2)
    (hSt : stabilizer_cardinality_formula) (hI : liu_zhang_bound_statement) (hL : lift_count_lower_bound_statement) (hH : orbit_height_sum_bound_valuation_height_bounds_5_2)
    (hD : sigma_log_exp_sum_bound_valuation_height_bounds_5_3) (hS : j_invariant_growth_bound_valuation_height_bounds_5_3) : existence_modular_data := by
  intro p _ t hp ht
  obtain ⟨N₀, m₀, c, F, H⟩ := hE p t hp ht
  obtain ⟨A, r, b, β, n, m, R, h⟩ := H.exists_data_valuation_height_bounds_5 hF hp ht
  exact ⟨N₀ / 50, A, r, b, β, n, m, R,
    { pos := h.pos
      pole := h.pole
      expansion := h.expansion
      equiv_index := h.equiv_index
      level := h.level
      tensor := h.tensor
      twist := h.twist
      isometry_equivariance_of_bilinear_form := h.isometry_equivariance_of_bilinear_form
      construct_lattice_data := h.construct_lattice_data
      order := fun ψ τ₁ τ₂ s hψ hs => h.order ψ τ₁ τ₂ s hψ hs
      ne_zero := fun ψ τ₁ τ₂ hψ hX => h.ne_zero_of_equiv hF left_kernel_of_one_minus_eps hO hSt H ht ψ τ₁ τ₂ hψ hX
      size := fun ψ τ₁ τ₂ hψ => h.size left_kernel_of_one_minus_eps hI hL hH hD hS H hp ht ψ τ₁ τ₂ hψ },
    main_congruence_result_j_invariant_torsion hF left_kernel_of_one_minus_eps hO hSt H ht h⟩

end valuation_height_bounds_4.entropy_structure
