import Proofs.complex_rotation_symmetric_forms
import Proofs.lattice_eigenvalue_theta

namespace matrix_quadratic_forms_2.height_approximation_main.symplectic_form_nondegeneracy

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {e : V (Fin g) →ₗ[ℝ] V (Fin g)}

theorem sym_decomposition_symplectic_form_nondegeneracy (he : spectral_projection_structure Ω e) (a b : V (Fin g)) :
    sym (a - e a) (b - e b) + sym (e a) (e b) = sym a b := by
  have h₁ : sym (e a) (e b) = sym a (e b) := by rw [he.adjoint, he.idempotent]
  have h₂ : sym (e a) b = sym a (e b) := he.adjoint a b
  simp only [sym, Prod.fst_sub, Prod.snd_sub, sub_dotProduct, dotProduct_sub] at h₁ h₂ ⊢
  linarith

theorem holds_for_sq (sym_implies : symmetric_positive_definite_imaginary Ω) (he : spectral_projection_structure Ω e) {L : AddSubgroup (pair_of_rational_vectors (Fin g))}
    {F₁ F₂ : V (Fin g) → ℂ} (c : ℕ) (h₁ : is_periodic_function_matrix_quadratic_forms Ω (growth_condition_transcendence_degree_bounds_6 (Fin g)) (2 ^ 2) F₁)
    (h₂ : is_periodic_function_matrix_quadratic_forms Ω (growth_condition_transcendence_degree_bounds_6 (Fin g)) (2 ^ 2) F₂)
    (int : ∀ l ∈ L, (∃ m, (c : ℝ) • (replace_form l - e (replace_form l)) = lattice_span m) ∧ ∃ m, (c : ℝ) • e (replace_form l) = lattice_span m) :
    is_periodic_function_matrix_quadratic_forms Ω L ((2 * c) ^ 2) fun x => F₁ ((c : ℝ) • (x - e x)) * F₂ ((c : ℝ) • e x) := by
  obtain ⟨N, hN⟩ := he.linear
  obtain ⟨N', hN'⟩ := he.complement_of_idempotent_is_idempotent.linear
  have scale (a b : V (Fin g)) : ((2 ^ 2 : ℕ) : ℝ) * sym ((c : ℝ) • (a - e a)) ((c : ℝ) • (b - e b)) +
      ((2 ^ 2 : ℕ) : ℝ) * sym ((c : ℝ) • e a) ((c : ℝ) • e b) = (((2 * c) ^ 2 : ℕ) : ℝ) * sym a b := by
    rw [approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry, ← sym_decomposition_symplectic_form_nondegeneracy he a b]
    push_cast
    ring
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · have := structure_differentiable_at_zero.prod_2 sym_implies (α := Fin 2) (W := fun _ => Ω) (fun _ => sym_implies) (l := fun _ => (c : ℝ) ^ 2 * ((2 ^ 2 : ℕ) : ℝ))
      (G := ![fun y => F₁ ((c : ℝ) • y), fun y => F₂ ((c : ℝ) • y)])
      (Fin.forall_fin_two.2 ⟨growth_bound_scaling h₁.1 _, growth_bound_scaling h₂.1 _⟩) ![LinearMap.id - e, e] ![N', N]
      (Fin.forall_fin_two.2 ⟨hN', hN⟩) (k := (((2 * c) ^ 2 : ℕ) : ℝ)) (fun a b => by
        rw [Fin.sum_univ_two, ← scale]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.sub_apply, LinearMap.id_apply,
          approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry]
        ring)
    convert this using 1
    funext x
    simp [Fin.prod_univ_two]
  · obtain ⟨⟨m₁, hm₁⟩, m₂, hm₂⟩ := int l hl
    have e₁ := congrFun (h₁.2 _ (pair_maps_into_lattice m₁)) ((c : ℝ) • (x - e x))
    have e₂ := congrFun (h₂.2 _ (pair_maps_into_lattice m₂)) ((c : ℝ) • e x)
    simp only [sqrt_eight_lambda_eta, eval_pair_to_element] at e₁ e₂ ⊢
    have s₁ : (c : ℝ) • (x + replace_form l - e (x + replace_form l)) = (c : ℝ) • (x - e x) + lattice_span m₁ := by
      rw [← hm₁, map_add, ← smul_add]
      congr 1
      abel
    have s₂ : (c : ℝ) • e (x + replace_form l) = (c : ℝ) • e x + lattice_span m₂ := by rw [← hm₂, map_add, smul_add]
    have hex : ex (((((2 * c) ^ 2 : ℕ) : ℝ) : ℂ) * (sym (replace_form l) x : ℂ)) =
        ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (sym (lattice_span m₁) ((c : ℝ) • (x - e x)) : ℂ)) *
          ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (sym (lattice_span m₂) ((c : ℝ) • e x) : ℂ)) := by
      rw [← approximation_hypotheses_valuation_definitions.ex_additive_law, ← hm₁, ← hm₂]
      congr 1
      exact_mod_cast (scale (replace_form l) x).symm
    rw [s₁, s₂, ← e₁, ← e₂, hex]
    ring

end matrix_quadratic_forms_2.height_approximation_main.symplectic_form_nondegeneracy
