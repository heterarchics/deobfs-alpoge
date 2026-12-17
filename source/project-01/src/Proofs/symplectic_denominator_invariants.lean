import Mathlib
import Proofs.theta_series_modular_2
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix

variable {g : ℕ}

private lemma rational_as_integer_over_denominator (q : ℚ) (D : ℕ) (hD0 : 0 < D) (hD : q.den ∣ D) :
    ∃ z : ℤ, (q : ℂ) = z / D := by
  obtain ⟨m, rfl⟩ := hD
  have hm : (m : ℂ) ≠ 0 := by
    have : m ≠ 0 := by
      rintro rfl
      simp at hD0
    exact_mod_cast this
  refine ⟨q.num * m, ?_⟩
  rw [Rat.cast_def]
  push_cast
  rw [mul_div_mul_right _ _ hm]

private lemma symplectic_lattice_shift (L : ℕ) (hL : 0 < L) (γ : multiplicative_submultiplicative g) (hγ : approx_mod_integer (4 * L ^ 2) γ.1 1)
    (y : dimension_type g → ℤ) : ∃ k : dimension_type g → ℤ,
      gamma_matrix_over_ring ℂ γ *ᵥ (fun i => (y i : ℂ) / L) = fun i => (y i : ℂ) / L + 2 * L * k i := by
  choose E hE using hγ
  refine ⟨fun i => 2 * ∑ j, E i j * y j, ?_⟩
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  funext i
  have gamma_entry_decomp : ∀ j, ((γ.1 i j : ℤ) : ℂ) = (1 : real_matrix g ℂ) i j + 4 * (L : ℂ) ^ 2 * E i j := by
    intro j
    have h := hE i j
    rw [Matrix.sub_apply, sub_eq_iff_eq_add] at h
    rw [h, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> push_cast <;> ring
  simp only [gamma_matrix_over_ring, Matrix.mulVec, dotProduct, Matrix.map_apply, gamma_entry_decomp, add_mul, Finset.sum_add_distrib,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

private lemma symplectic_preserves_denominator_invariants (commutator_e_d : commutator_relation_e_d) (τ : valuation_ring_structure g) (L : ℕ) (hL : 0 < L) (γ : multiplicative_submultiplicative g)
    (hγ : approx_mod_integer (4 * L ^ 2) γ.1 1) (y : dimension_type g → ℂ) (hy : ∀ i, ∃ z : ℤ, y i = z / L) :
    base_scale_factor τ (gamma_matrix_over_ring ℂ γ *ᵥ y) = base_scale_factor τ y ∧ tau_shifted_sum τ (gamma_matrix_over_ring ℂ γ *ᵥ y) = tau_shifted_sum τ y := by
  choose z hz using hy
  have hy' : y = fun i => (z i : ℂ) / L := funext hz
  obtain ⟨k, hk⟩ := symplectic_lattice_shift L hL γ hγ z
  rw [hy', hk]
  exact commutator_e_d g L τ z k hL

private def neg_symplectic_matrix (γ : multiplicative_submultiplicative g) : multiplicative_submultiplicative g :=
  ⟨-γ.1, by
    rw [SymplecticGroup.mem_iff]
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact SymplecticGroup.mem_iff.mp γ.2⟩

private lemma inverse_of_neg_symplectic (Y : valuation_ring_structure g) : (-Y)⁻¹ = -Y⁻¹ := by
  by_cases h : IsUnit Y.det
  · apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, Matrix.nonsing_inv_mul Y h]
  · have h' : ¬IsUnit (-Y).det := by
      rw [Matrix.det_neg]
      intro hu
      exact h (isUnit_of_mul_isUnit_right hu)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h', Matrix.nonsing_inv_apply_not_isUnit _ h, neg_zero]

private lemma den_neg_symplectic (γ : multiplicative_submultiplicative g) (τ : valuation_ring_structure g) : den (neg_symplectic_matrix γ).1 τ = -den γ.1 τ := by
  simp only [den, neg_symplectic_matrix]
  ext i j
  simp [Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Finset.sum_neg_distrib]
  ring

private lemma invariant_under_neg_symplectic (γ : multiplicative_submultiplicative g) (v : upper_triangle_function g) : extend_action (neg_symplectic_matrix γ) v = extend_action γ v := by
  have hnum : ((neg_symplectic_matrix γ).1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v +
      ((neg_symplectic_matrix γ).1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ =
      -((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v + (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) := by
    simp only [neg_symplectic_matrix]
    ext i j
    simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.mul_apply, Finset.sum_neg_distrib]
    ring
  simp only [extend_action, H_det_one]
  rw [hnum, den_neg_symplectic, inverse_of_neg_symplectic, neg_mul_neg]

theorem equivariant_matrix_construction_holds : equivariant_matrix_from_hypotheses := by
  intro implies_theta_analyticity_2 rational_modular_growth commutator_e_d proportional_forms nondeg_matrix g y₀ v1 hv1 h_log_height_bound_5
  obtain ⟨Y_sum_component, unique_derivation_implies_homogeneous_irreducibility⟩ := nondeg_matrix g v1 hv1 ⟨y₀, h_log_height_bound_5⟩
  set L₀ : ℕ := (∏ i, (y₀ i).den) * ∏ a, ∏ i, (Y_sum_component a i).den with l_nonneg
  have h_pos_9 : 0 < L₀ := Nat.mul_pos (Finset.prod_pos fun i _ => (y₀ i).den_pos)
    (Finset.prod_pos fun a _ => Finset.prod_pos fun i _ => (Y_sum_component a i).den_pos)
  have hy₀ : ∀ i, ∃ z : ℤ, ((y₀ i : ℚ) : ℂ) = z / L₀ := fun i =>
    rational_as_integer_over_denominator _ _ h_pos_9
      (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i => (y₀ i).den) (Finset.mem_univ i)) _)
  have h_sum_component_rat : ∀ a i, ∃ z : ℤ, ((Y_sum_component a i : ℚ) : ℂ) = z / L₀ := fun a i =>
    rational_as_integer_over_denominator _ _ h_pos_9 (dvd_mul_of_dvd_right
      ((Finset.dvd_prod_of_mem (fun i => (Y_sum_component a i).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun a => ∏ i, (Y_sum_component a i).den) (Finset.mem_univ a))) _)
  let W : upper_triangle_function g → valuation_ring_structure g := fun v => of fun j a => tau_shifted_sum (sym v) (fun i => (Y_sum_component a i : ℂ)) j
  have core : ∀ γ : multiplicative_submultiplicative g, approx_mod_integer (4 * L₀ ^ 2) γ.1 1 → ∀ v ∈ transcendence_flatness_framework g,
      coefficient_true_branch (sym v) y₀ • W (extend_action γ v) = coefficient_true_branch (sym (extend_action γ v)) y₀ • (den γ.1 (sym v) * W v) := by
    intro γ hγ v ratio_le_sum_cross
    have h4 : approx_mod_integer 4 γ.1 1 := fun i j =>
      (Int.natCast_dvd_natCast.mpr (Dvd.intro (L₀ ^ 2) rfl)).trans (hγ i j)
    obtain ⟨κ, -, hκ⟩ := proportional_forms g γ h4 v ratio_le_sum_cross
    have hθ : coefficient_true_branch (sym v) y₀ = κ * coefficient_true_branch (sym (extend_action γ v)) y₀ := by
      rw [(implies_theta_analyticity_2 g).1, (implies_theta_analyticity_2 g).1, (hκ _).1, (symplectic_preserves_denominator_invariants commutator_e_d _ L₀ h_pos_9 γ hγ _ hy₀).1]
    have hW : den γ.1 (sym v) * W v = κ • W (extend_action γ v) := by
      ext j a
      have h := congrFun (hκ fun i => (Y_sum_component a i : ℂ)).2 j
      rw [(symplectic_preserves_denominator_invariants commutator_e_d _ L₀ h_pos_9 γ hγ _ (h_sum_component_rat a)).2] at h
      simpa [W, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    rw [hW, hθ, smul_smul, mul_comm]
  refine ⟨2 * L₀ ^ 2, W, by positivity, fun i j => (rational_modular_growth g (Y_sum_component j)).2 i, unique_derivation_implies_homogeneous_irreducibility, ?_⟩
  intro γ hγ
  have h2 : 2 * (2 * L₀ ^ 2) = 4 * L₀ ^ 2 := by ring
  rw [h2] at hγ
  rcases hγ with hγ | hγ
  · exact ⟨1, one_pow 2, fun v ratio_le_sum_cross => by rw [one_mul]; exact core γ hγ v ratio_le_sum_cross⟩
  · refine ⟨-1, by norm_num, fun v ratio_le_sum_cross => ?_⟩
    have hneg : approx_mod_integer (4 * L₀ ^ 2) (neg_symplectic_matrix γ).1 1 := fun i j => by
      have h := dvd_neg.mpr (hγ i j)
      convert h using 1
      simp only [neg_symplectic_matrix, Matrix.sub_apply, Matrix.neg_apply]
      ring
    have h := core (neg_symplectic_matrix γ) hneg v ratio_le_sum_cross
    rw [invariant_under_neg_symplectic, den_neg_symplectic] at h
    rw [h, Matrix.neg_mul, smul_neg, neg_one_mul, neg_smul]

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
