import Proofs.lattice_matrix_transfer
import Proofs.hermitian_pos_semidefinite

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.structure_sigma_decomposition_and_lattice
open Matrix
open matrix_quadratic_form_bounds (weight_data)
open approximation_growth_bounds (growth_param_conditions)
open Fintype (card)

variable {Γ ι κ μ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

theorem mem_2 {L : graded_system Γ ι} {L' : graded_system Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ integer_matrix_cocycle ℝ a * L.j = L'.j * integer_matrix_cocycle ℝ a ∧ ∀ s ∈ Δ, integer_matrix_cocycle modular_family_torsion a * L.ρ s = L'.ρ s * integer_matrix_cocycle modular_family_torsion a := Iff.rfl

theorem comp {L₁ : graded_system Γ ι} {L₂ : graded_system Γ κ} {L₃ : graded_system Γ μ} {Δ Δ₁ Δ₂ : Subgroup Γ} {a : Matrix κ ι ℤ}
    {b : Matrix μ κ ℤ} (ha : a ∈ Hom L₁ L₂ Δ₁) (hb : b ∈ Hom L₂ L₃ Δ₂) (h₁ : Δ ≤ Δ₁) (h₂ : Δ ≤ Δ₂) :
    b * a ∈ Hom L₁ L₃ Δ := by
  rw [mem_2] at ha hb ⊢
  refine ⟨?_, fun s hs => ?_⟩
  · rw [int_matrix_cast_mul, Matrix.mul_assoc, ha.1, ← Matrix.mul_assoc, hb.1, Matrix.mul_assoc]
  · rw [int_matrix_cast_mul, Matrix.mul_assoc, ha.2 s (h₁ hs), ← Matrix.mul_assoc, hb.2 s (h₂ hs), Matrix.mul_assoc]

theorem inj {a : Matrix κ ι ℤ} {δ : ℕ} (u : GL κ ℤ) (v : GL ι ℤ) (h : vanishing_degree_property a δ) : vanishing_degree_property (u.1 * (a * v.1)) δ := by
  unfold complex_torus_lattice.vanishing_degree_property at h ⊢
  obtain ⟨hδ, a', ha'⟩ := h
  refine ⟨hδ, v⁻¹.1 * (a' * u⁻¹.1), ?_⟩
  calc v⁻¹.1 * (a' * u⁻¹.1) * (u.1 * (a * v.1)) = v⁻¹.1 * (a' * (u⁻¹.1 * u.1) * a * v.1) := by
        simp only [Matrix.mul_assoc]
    _ = δ • 1 := by
        rw [Units.inv_mul, Matrix.mul_one, ha', Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Units.inv_mul]

theorem gl_element_in_hom {L₁ L : graded_system Γ ι} (γ : GL ι ℤ) (h : γ.1 ∈ Hom L₁ L ⊤) : isometry_condition_complex_torus_lattice L₁ L := by
  have hi : vanishing_degree_property γ.1 1 := by
    unfold complex_torus_lattice.vanishing_degree_property
    exact ⟨one_pos, γ⁻¹.1, by rw [one_smul, Units.inv_mul]⟩
  unfold complex_torus_lattice.isometry_condition_complex_torus_lattice
  exact ⟨rfl, γ.1, h, 1, hi⟩

theorem wt_le_pow {n : ℕ} {Q : Matrix ι ι ℝ} {w : ι → ℝ} (hn : card ι ≤ n)
    (h : weight_data (1 / (card ι + 1).factorial) Q w) : weight_data (1 / (n + 1).factorial) Q w :=
  (matrix_quadratic_form_bounds.condition_implies_tau_property_matrix_quadratic_form_bounds ι ι _ Q w (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))) h).1 _
    (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _)))
    (one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.factorial_pos _)) (Nat.cast_le.2 (Nat.factorial_le (by omega))))

end complex_torus_lattice.P.structure_sigma_decomposition_and_lattice

open complex_torus_lattice complex_torus_lattice.P.structure_sigma_decomposition_and_lattice in
theorem complex_torus_lattice.P.main_assembly (h1 : complex_torus_lattice.elliptic_torsion_conjecture) (h2 : complex_torus_lattice.torus_shift_covering) (h3 : complex_torus_lattice.pairwise_projection_bound) (h4 : complex_torus_lattice.property_extension) (h5 : complex_torus_lattice.ackermann_growth_bounds_3) : complex_torus_lattice.lattice_pair_bound := by
  intro Γ ι κ _ _ _ _ _ L L' R X χ Δ hR hn hP hP' hF
  unfold complex_torus_lattice.structure_sigma_decomposition_and_lattice
  rintro ⟨a0, ha0, δ0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩
  obtain ⟨γ, L₁, E, w, hγ, h_lt_self, hE, hw⟩ := h2 Γ ι L χ hP
  obtain ⟨γ', L₁', E', w', hγ', h_gamma, h_k_exists_2, hw'⟩ := h2 Γ κ L' χ hP'
  have hS := (h1 Γ ι κ L L').2.2.2.1 L₁ L₁' (gl_element_in_hom γ hγ) (gl_element_in_hom γ' hγ')
  obtain ⟨N, hNX, hN⟩ := hF _ hS
  have hB : approximation_growth_bounds.growth_param_conditions (approximation_growth_bounds.E 1 R) := hR.E 1
  have hn' : Fintype.card ι + Fintype.card κ ≤ approximation_growth_bounds.E 1 R := approximation_growth_bounds.T_lower_bound_via_x 1 hn
  have hf : (Fintype.card ι + Fintype.card κ + 1).factorial ≤ approximation_growth_bounds.E 1 R :=
    approximation_growth_bounds.le_one_of_le_enum hR (approximation_growth_bounds.Le.le_factorial (approximation_growth_bounds.Le.add (j := 0) (approximation_growth_bounds.Le.le_of_le_R hn) approximation_growth_bounds.Le.le_of_le_default)).mono
  have eval_homogeneous_scaling_integral_nullstellensatz := h3 Γ ι κ L₁ L₁' (approximation_growth_bounds.E 1 R) N (1 / (Fintype.card ι + Fintype.card κ + 1).factorial) χ E E' w w' Δ hB hn'
    (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))) (by rw [one_div, inv_inv]; exact_mod_cast hf)
    hE h_k_exists_2 (wt_le_pow (by omega) hw) (wt_le_pow (by omega) hw') hN
  obtain ⟨b, hb, δ, hδ, b', h_delta_nonneg_2, hb', -⟩ := h4 ι κ (approximation_growth_bounds.E 1 R) _ (Hom L₁ L₁' Δ) hB hn' eval_homogeneous_scaling_integral_nullstellensatz
    ⟨_, comp (comp hγ ha0 le_top le_rfl) h_gamma le_rfl le_top, δ0, inj _ _ kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩
  refine ⟨γ'.1 * (b * γ⁻¹.1), comp (comp h_lt_self hb le_top le_rfl) hγ' le_rfl le_top, δ, ?_, inj _ _ ?_⟩
  · rw [(h5.2.1 12 R N hR).2.1, (h5.2.1 1 R _ hR).2.1] at hδ
    exact hδ.trans (h5.1 _ (12 + 1) 16 R _ X hR (by norm_num) (by norm_num)
      (by unfold complex_torus_lattice.power_sum_product_bound; exact Nat.pow_le_pow_left (by omega) _))
  · unfold complex_torus_lattice.vanishing_degree_property
    exact ⟨h_delta_nonneg_2, b', hb'⟩
