import Proofs.empty_module_placeholder_2
import Proofs.symplectic_complex_fundamentals

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K MvPolynomial NumberField Height Module Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def evaluate_quadratic_form (M : ℕ) (Ω : Matrix ν ν ℂ) (b : connected_decomposition_group_action ν M) : ℂ := gaussian_lattice_product Ω (scaled_base_point b)

noncomputable def truncation_submodule (Ω : Matrix ν ν ℂ) (a : V ν) (j : Option ν) : ℂ :=
  ∑' l : ν → ℤ, j.elim 1 (fun i => (l i : ℂ) + a.1 i) *
    ex ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) + (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals a.2)

noncomputable def build_frame (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) : Matrix (connected_decomposition_group_action ν N) (Option ν) ℂ :=
  of fun b j => ex (sym (scaled_base_point b) a) * truncation_submodule Ω (a + scaled_base_point b) j

noncomputable def lift_to_away_den (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) (b : connected_decomposition_group_action ν N) : ℂ := build_frame N Ω a b none

noncomputable def base_to_add_hom (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) (I : Option ν → connected_decomposition_group_action ν N) : ℂ :=
  ((build_frame N Ω a).submatrix I id).det

noncomputable def scaled_lattice_vector_matrix_quadratic_forms_2 (M : ℕ) (l : (ν → ℤ) × (ν → ℤ)) : V ν := (M : ℝ)⁻¹ • energy_vector l

end

def residue_pair_def {L ι : Type} [Field L] (i : L →+* ℂ) (y : ι → L) (v : ι → ℂ) : Prop := ∃ κ : ℂ, κ ≠ 0 ∧ v = κ • (i ∘ y)

structure theta_data_structure (g M : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  i : L →+* ℂ
  y : connected_decomposition_group_action (Fin g) M → L
  symm_implies : symmetric_positive_definite_imaginary Ω
  root : ∃ ζ, i ζ = ex (1 / M ^ 2)
  polarization_condition_dual_rational_subgroup : residue_pair_def i y (evaluate_quadratic_form M Ω)

def height_bound_property_matrix_quadratic_forms_2 (g M : ℕ) (C : ℕ → ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (z : theta_data_structure g M L),
  logHeight z.y ≤ C (finrank ℚ L) * (1 + Real.log |(discr L : ℝ)|)

def height_bound_family (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop := ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ height_bound_property_matrix_quadratic_forms_2 g (M g) (C g)

def theta_determinant_nonvanishing (g N : ℕ) : Prop := ∀ Ω : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_imaginary Ω → ∀ a, base_to_add_hom N Ω a ≠ 0

def height_comparison_bound_matrix_quadratic_forms_2 (g N M c : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (z : theta_data_structure g M L) l w,
  residue_pair_def z.i w (base_to_add_hom N z.Ω (scaled_lattice_vector_matrix_quadratic_forms_2 M l)) → (g + 2) * logHeight z.y ≤ logHeight w + c * finrank ℚ L

def existence_of_good_parameters_matrix_quadratic_forms : Prop := ∀ g, ∃ N ≠ 0, 8 ∣ N ∧ theta_determinant_nonvanishing g N ∧ ∀ M ≠ 0, N ∣ M → ∃ c, height_comparison_bound_matrix_quadratic_forms_2 g N M c

def computable_good_parameters : Prop := ∃ (N : ℕ → ℕ) (c : ℕ → ℕ → ℕ), Computable N ∧ Computable₂ c ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ theta_determinant_nonvanishing g (N g) ∧ ∀ M ≠ 0, N g ∣ M → height_comparison_bound_matrix_quadratic_forms_2 g (N g) M (c g M)

def homogeneous_derivative_vanishing : Prop := ∀ (g N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (Q : MvPolynomial (connected_decomposition_group_action (Fin g) N) ℂ), symmetric_positive_definite_imaginary Ω →
  Q.IsHomogeneous k → (∀ a, eval (lift_to_away_den N Ω a) Q = 0) →
    ∀ a j, ∑ b, eval (lift_to_away_den N Ω a) (pderiv b Q) * build_frame N Ω a b j = 0

def height_bounded_proportional_point : Prop := ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : theta_data_structure g M L), M ≠ 0 → N ∣ M →
  ∀ l, ∃ x, residue_pair_def z.i x (lift_to_away_den N z.Ω (scaled_lattice_vector_matrix_quadratic_forms_2 M l)) ∧ logHeight x ≤ logHeight z.y

def weighted_homogeneous_nonvanishing_matrix_quadratic_forms_2 : Prop := ∀ (g N M k r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (S : Finset (MvPolynomial (Fin r × connected_decomposition_group_action (Fin g) N) ℂ)), symmetric_positive_definite_imaginary Ω → Even N → M ≠ 0 → N * k.factorial ∣ M →
  ∑ H ∈ S, H.totalDegree ≤ k →
  (∀ H ∈ S, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
    ∃ a : Fin r → V (Fin g), eval (fun v => lift_to_away_den N Ω (a v.1) v.2) H ≠ 0) →
  ∃ l : Fin r → _, ∀ H ∈ S, eval (fun v => lift_to_away_den N Ω (scaled_lattice_vector_matrix_quadratic_forms_2 M (l v.1)) v.2) H ≠ 0

def spec_map_vanishing (k : ℕ → ℕ → ℕ) : Prop := ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : theta_data_structure g M L),
  Even N → theta_determinant_nonvanishing g N → M ≠ 0 → N * (k g N).factorial ∣ M →
  ∃ (f : Option (Fin g) → connected_decomposition_group_action (Fin g) N) (d : ℕ) (ρ : connected_decomposition_group_action (Fin g) N → (Fin d → Option (Option (Fin g))) → L), d ≤ k g N ∧
    (∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n → (∀ a, eval (lift_to_away_den N z.Ω a ∘ f) Q = 0) → Q = 0) ∧
    logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ k g N * (logHeight z.y + finrank ℚ L) ∧
    ∀ b ∉ Set.range f, let Q : MvPolynomial _ ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b f)
      (∀ a, eval (lift_to_away_den N z.Ω a) Q = 0) ∧ ∃ a, eval (lift_to_away_den N z.Ω a) (pderiv b Q) ≠ 0

def dual_extension_main_theorem : Prop := ∀ (e : ℕ → ℕ) (k : ℕ → ℕ → ℕ), ∃ m r : ℕ → ℕ → ℕ,
  (Computable e → Computable₂ k → Computable₂ m ∧ Computable₂ r) ∧ ∀ C, elimination_height_bounds.growth_valuation_discriminant_bounds e C → homogeneous_derivative_vanishing →
    height_bounded_proportional_point → weighted_homogeneous_nonvanishing_matrix_quadratic_forms_2 → spec_map_vanishing k → ∀ g N c, N ≠ 0 → Even N → theta_determinant_nonvanishing g N →
      height_comparison_bound_matrix_quadratic_forms_2 g N (N * (m g N + 1)) c →
        height_bound_property_matrix_quadratic_forms_2 g (N * (m g N + 1)) fun d => r g N * (c + 1) * d + ∑ n ∈ Finset.range (r g N), C n d

def main_theorem : Prop := ∀ e C, elimination_height_bounds.growth_valuation_discriminant_bounds e C →
  (∃ M C', height_bound_family M C' ∧ (Computable₂ C → ∀ g, Computable (C' g))) ∧
    (Computable e → Computable₂ C → ∃ M C', Computable M ∧ Computable₂ C' ∧ height_bound_family M C')

end matrix_quadratic_forms
