import Mathlib
import Proofs.quadratic_form_bounds_8
import Proofs.matrix_linear_map_lift
import Proofs.lie_algebra_pos_def
import Proofs.tau_matrix_decomposition
import Proofs.psd_quadratic_form_bounds
import Proofs.hermitian_pos_semidefinite
import Proofs.quadratic_form_bounds_7
import Proofs.kronecker_span_surjectivity
import Proofs.matrix_quadratic_form_bounds_2

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma lie_element_zero_by_trace (pade_approx_main : pade_approximation_main) (gram_det : gram_matrix_determinant) {𝔩 : Lie g} {τ : valuation_ring_structure g}
    (hN : compatible_tau_lie 𝔩 τ) {W : real_matrix g ℚ} (hW : W ∈ 𝔩) (hWY : ∀ Y ∈ 𝔩, (W * Y).trace = 0) : W = 0 := by
  have hR : toR W ∈ real_span_lie 𝔩 := Submodule.subset_span ⟨W, hW, rfl⟩
  have h_trace_zero : ∀ Z ∈ real_span_lie 𝔩, (toR W * Z).trace = 0 := by
    intro Z morphism_evaluation_at_points
    have hZ' : Z ∈ real_span_of_rational_set {A : real_matrix g ℚ | ∀ B ∈ ({W} : Set (real_matrix g ℚ)), (B * A).trace = 0} :=
      Submodule.span_mono (Set.image_mono fun Y hY B hB => by
        rw [Set.mem_singleton_iff.mp hB]; exact hWY Y hY) morphism_evaluation_at_points
    exact ((pade_approx_main g).2.1 {W} Z).1 hZ' W rfl
  have h0 : toR W = 0 := (gram_det g 𝔩 τ hN).2.1 _ hR h_trace_zero
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa [toR] using this

private lemma rational_to_integer_scaling (X : real_matrix g ℚ) : ∃ (B : real_matrix g ℤ) (k : ℤ), k ≠ 0 ∧ int_to_rat_matrix B = (k : ℚ) • X := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ)
    (Finset.univ : Finset (fin_g_coproduct g × fin_g_coproduct g)) (fun p => X p.1 p.2)
  choose z hz using fun p : fin_g_coproduct g × fin_g_coproduct g => hb p (Finset.mem_univ p)
  refine ⟨Matrix.of fun i j => z (i, j), b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  ext i j
  have := hz (i, j)
  simp only [algebraMap_int_eq, eq_intCast] at this
  simp [int_to_rat_matrix, this, zsmul_eq_mul]

private def bounded_integer_preimage_set (N : ℕ) (v : indexed_function g ℤ) : Set (real_matrix g ℚ) :=
  {X | ∃ (B : real_matrix g ℤ) (k : ℤ), k ≠ 0 ∧ int_to_rat_matrix B = (k : ℚ) • X ∧ (N : ℚ) • int_to_rat_matrix B = int_to_rat_matrix (primrec_fst_of_tuple v B)}

private lemma lie_algebra_set_characterization (pade_approx_main : pade_approximation_main) (gram_det : gram_matrix_determinant) {𝔩 : Lie g} {τ : valuation_ring_structure g} (hN : compatible_tau_lie 𝔩 τ)
    {N : ℕ} (valuation_bound_submodule : 0 < N) {v : indexed_function g ℤ}
    (ratio_le_sum_cross : ∀ A : real_matrix g ℤ, int_to_rat_matrix (primrec_fst_of_tuple v A) ∈ 𝔩 ∧
      ∀ Y ∈ 𝔩, (((N : ℚ) • int_to_rat_matrix A - int_to_rat_matrix (primrec_fst_of_tuple v A)) * Y).trace = 0) (X : real_matrix g ℚ) :
    X ∈ 𝔩 ↔ X ∈ bounded_integer_preimage_set N v := by
  constructor
  · intro hX
    obtain ⟨B, k, hk, hB⟩ := rational_to_integer_scaling X
    refine ⟨B, k, hk, hB, ?_⟩
    have b_le_approximation : int_to_rat_matrix B ∈ 𝔩 := hB ▸ 𝔩.smul_mem (k : ℚ) hX
    have hW : (N : ℚ) • int_to_rat_matrix B - int_to_rat_matrix (primrec_fst_of_tuple v B) ∈ 𝔩 :=
      𝔩.sub_mem (𝔩.smul_mem _ b_le_approximation) (ratio_le_sum_cross B).1
    exact sub_eq_zero.mp (lie_element_zero_by_trace pade_approx_main gram_det hN hW (ratio_le_sum_cross B).2)
  · rintro ⟨B, k, hk, hB, hNB⟩
    have hm : ((N : ℚ) * k) • X ∈ 𝔩 := by
      rw [mul_smul, ← hB, hNB]; exact (ratio_le_sum_cross B).1
    have kernel_nonzero : ((N : ℚ) * k) ≠ 0 := mul_ne_zero (by exact_mod_cast valuation_bound_submodule.ne') (by exact_mod_cast hk)
    have h := 𝔩.smul_mem ((N : ℚ) * k)⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ kernel_nonzero, one_smul] at h

private lemma finite_set_satisfying (K : ℝ) : {v : indexed_function g ℤ | ∀ a b, |(v a b : ℝ)| ≤ K}.Finite := by
  set M : ℤ := ⌈K⌉
  refine ((Set.finite_Icc (fun _ : (fin_g_coproduct g × fin_g_coproduct g) × (fin_g_coproduct g × fin_g_coproduct g) => -M) fun _ => M).image
    fun f => Matrix.of fun a b => f (a, b)).subset ?_
  intro v ratio_le_sum_cross
  refine ⟨fun p => v p.1 p.2, ⟨fun p => ?_, fun p => ?_⟩, rfl⟩
  · have h := (abs_le.mp ((ratio_le_sum_cross p.1 p.2).trans (Int.le_ceil K))).1
    have : ((-M : ℤ) : ℝ) ≤ (v p.1 p.2 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have h := (abs_le.mp ((ratio_le_sum_cross p.1 p.2).trans (Int.le_ceil K))).2
    exact_mod_cast h

private lemma lie_algebras_with_property_finite (pade_approx_main : pade_approximation_main) (gram_det : gram_matrix_determinant) (hS : def_integral_approximation_bound) (g : ℕ) (c : ℝ) (N : ℕ) (hc : 0 < c) :
    {𝔩 : Lie g | is_dense_orbit_condition (𝔩 : Set (real_matrix g ℚ)) N ∧ ∃ τ, hermite_reduction_conditions c τ ∧ compatible_tau_lie 𝔩 τ}.Finite := by
  obtain ⟨C, hC⟩ := hS g c hc
  refine ((finite_set_satisfying (C * N ^ 2)).biUnion fun v _ => Set.Subsingleton.finite
    (s := {𝔩 : Lie g | 0 < N ∧ ∃ τ, compatible_tau_lie 𝔩 τ ∧ ∀ A : real_matrix g ℤ, int_to_rat_matrix (primrec_fst_of_tuple v A) ∈ 𝔩 ∧
      ∀ Y ∈ 𝔩, (((N : ℚ) • int_to_rat_matrix A - int_to_rat_matrix (primrec_fst_of_tuple v A)) * Y).trace = 0}) ?_).subset ?_
  · rintro 𝔩 ⟨valuation_bound_submodule, τ, hN, ratio_le_sum_cross⟩ coset_elem ⟨-, τ', hN', hv'⟩
    ext X
    rw [lie_algebra_set_characterization pade_approx_main gram_det hN valuation_bound_submodule ratio_le_sum_cross, lie_algebra_set_characterization pade_approx_main gram_det hN' valuation_bound_submodule hv']
  · rintro 𝔩 ⟨hD, τ, hτ, hN⟩
    obtain ⟨v, hvb, ratio_le_sum_cross⟩ := hC 𝔩 τ N hτ hN hD
    exact Set.mem_biUnion hvb ⟨hD.1, τ, hN, ratio_le_sum_cross⟩

theorem finite_centers_finite_main_result : axiom_finite_centers_finite := by
  intro g c N hc
  exact lie_algebras_with_property_finite real_lie_algebra_axiom_main lie_algebra_invariant_properties_main (main_theorem_hypotheses_conclusion period_domain_axiom_holds_matrix_quadratic_form_bounds real_lie_algebra_axiom_main lie_algebra_invariant_properties_main tau_plus_U_at_least_one_assertion condition_implies_tau_property_matrix_quadratic_form_bounds root_counting_bound_unconditional span_surjectivity_main_result) g c N hc

end matrix_quadratic_form_bounds
