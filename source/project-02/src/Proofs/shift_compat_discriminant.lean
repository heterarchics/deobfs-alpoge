import Proofs.hahn_series_algebra

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {g k d : ℕ}

def shift_compatibility_discriminant_fiber_algebra (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ) (u : integral_data k d) : Prop :=
  ∀ φ f : C.ring, φ.1 = shift C k a → f.1 = shift C (k + 1) a' → quadratic_extension_data φ f u

theorem shift_zero_is_id {R : Type} [CommRing R] (C : step_function_structure_matrix_step_filtration_foundations R g) (k : ℕ) : shift C k 0 = C.f k := by
  simp [shift]

theorem separable_iff_discriminant_nonzero (b : Fin d → ℂ) : (pad_with_N b).Separable ↔ (pad_with_N b).discr ≠ 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h : pad_with_N b = C 1 := by simp [pad_with_N]
    rw [h, discr_C]
    simp [separable_one]
  · have hm := coeff_vec_monic b
    have hpos : 0 < (pad_with_N b).degree := natDegree_pos_iff_degree_pos.1 (by rw [interp_poly_degree]; exact hd)
    rw [separable_def, ← isUnit_resultant_iff_isCoprime hm, isUnit_iff_ne_zero, natDegree_derivative,
      resultant_deriv hpos, hm.leadingCoeff]
    simp

theorem conjecture_bundle_reduced_basis_valuation.existence_shifted_curve (cl : conjecture_bundle_reduced_basis_valuation) {R : Type} [CommRing R] {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (hk : 2 * g ≤ k)
    (a : Fin k → R) : ∃ φ : C.ring, φ.1 = shift C k a ∧ leading_term_at_k k φ.1 := by
  obtain ⟨h₁, h₂⟩ := ((cl g R C hC).2.2.2.1 k hk (shift C k a)).2 ⟨a, rfl⟩
  exact ⟨⟨_, h₁⟩, rfl, h₂⟩

theorem uniform_discriminant_family.implies_exists (pf : uniform_discriminant_family) {P : Type} {O : Set P} (hO : O.Nonempty) (S : Subalgebra ℂ (P → ℂ))
    (hS : ∀ F ∈ S, ∀ F', EqOn F F' O → F' ∈ S) {G : Finset ℕ} {C : P → step_function_structure_matrix_step_filtration_foundations ℂ g} {a : P → Fin k → ℂ}
    {a' : P → Fin (k + 1) → ℂ} (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    (hC : ∀ p ∈ O, (C p).good_hypotheses ∧ (C p).cardinality_delta_norm_bounds = G) (hc : ∀ j w, (fun p => (C p).c j w) ∈ S)
    (ha : ∀ j, (fun p => a p j) ∈ S) (ha' : ∀ j, (fun p => a' p j) ∈ S) :
    ∃ u : P → integral_data k d, (∀ i, (fun p => (u p).1 i) ∈ S) ∧ (∀ i, (fun p => (u p).2 i) ∈ S) ∧
      (fun p => (pad_with_N (u p).2).discr) ∈ S ∧ ∀ p ∈ O, shift_compatibility_discriminant_fiber_algebra (C p) (a p) (a' p) (u p) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hO
  obtain ⟨u, h₁, h₂, h₃, h₄⟩ := pf g k d P S G (fun p => if p ∈ O then C p else C p₀) a a' hk hg hd
    (fun p => by
      by_cases hp : p ∈ O
      · simpa [hp] using hC p hp
      · simpa [hp] using hC p₀ hp₀)
    (fun j w => hS _ (hc j w) _ fun p hp => by simp [hp]) ha ha'
  refine ⟨u, h₁, h₂, h₃, fun p hp => ?_⟩
  have h : shift_compatibility_discriminant_fiber_algebra (if p ∈ O then C p else C p₀) (a p) (a' p) (u p) := fun φ f hφ hf => (h₄ p φ f hφ hf _).2 rfl
  simpa only [hp, ↓reduceIte] using h

theorem shift_compatibility_discriminant_fiber_algebra.unique_2 (cl : conjecture_bundle_reduced_basis_valuation) (pf : uniform_discriminant_family) {C : step_function_structure_matrix_step_filtration_foundations ℂ g} (hC : C.good_hypotheses) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u v : integral_data k d}
    (hu : shift_compatibility_discriminant_fiber_algebra C a a' u) (frame_derivative_formula : shift_compatibility_discriminant_fiber_algebra C a a' v) : u = v := by
  obtain ⟨φ, hφ, -⟩ := cl.existence_shifted_curve hC hg a
  obtain ⟨f, hf, -⟩ := cl.existence_shifted_curve hC (hg.trans k.le_succ) a'
  obtain ⟨w, -, -, -, hw⟩ := pf g k d Unit ⊤ C.cardinality_delta_norm_bounds (fun _ => C) (fun _ => a) (fun _ => a') hk hg hd
    (fun _ => ⟨hC, rfl⟩) (fun _ _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  rw [(hw () φ f hφ hf u).1 (hu φ f hφ hf), (hw () φ f hφ hf v).1 (frame_derivative_formula φ f hφ hf)]

def eval_alg_hom_discriminant_fiber_algebra (k : ℕ) : MvPolynomial (Fin k) ℂ →ₐ[ℂ] (Fin k → ℂ) → ℂ :=
  AlgHom.pi fun a => MvPolynomial.aeval a

theorem shift_compatibility_discriminant_fiber_algebra.shift_compatibility_second_component_unique (cl : conjecture_bundle_reduced_basis_valuation) (pf : uniform_discriminant_family) {C : step_function_structure_matrix_step_filtration_foundations ℂ g} (hC : C.good_hypotheses) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' a'' : Fin (k + 1) → ℂ} {u v : integral_data k d}
    (hu : shift_compatibility_discriminant_fiber_algebra C a a' u) (frame_derivative_formula : shift_compatibility_discriminant_fiber_algebra C a a'' v) : u.2 = v.2 := by
  obtain ⟨f, hf, -⟩ := cl.existence_shifted_curve hC (hg.trans k.le_succ) a'
  have h : shift_compatibility_discriminant_fiber_algebra C a a'' (v.1, u.2) := fun φ f' hφ hf' =>
    have h := frame_derivative_formula φ f' hφ hf'
    ⟨h.1, h.2.1, h.2.2.1, (hu φ f hφ hf).2.2.2⟩
  exact (Prod.ext_iff.1 (h.unique_2 cl pf hC hk hg hd frame_derivative_formula)).2

theorem separability_polynomial_criterion (cl : conjecture_bundle_reduced_basis_valuation) (pf : uniform_discriminant_family) {C : step_function_structure_matrix_step_filtration_foundations ℂ g} (hC : C.good_hypotheses) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) : ∃ Q : MvPolynomial (Fin k) ℂ, ∀ (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ)
      (u : integral_data k d), shift_compatibility_discriminant_fiber_algebra C a a' u → ((pad_with_N u.2).Separable ↔ MvPolynomial.eval a Q ≠ 0) := by
  have hconst : ∀ c : ℂ, (fun _ => c) ∈ (eval_alg_hom_discriminant_fiber_algebra k).range := fun c =>
    (eval_alg_hom_discriminant_fiber_algebra k).range.algebraMap_mem c
  have hX : ∀ j, (fun p : Fin k → ℂ => p j) ∈ (eval_alg_hom_discriminant_fiber_algebra k).range := fun j =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.X j, funext fun p => MvPolynomial.aeval_X p j⟩
  obtain ⟨w, -, -, hQ, hw⟩ := pf.implies_exists (O := univ) ⟨0, trivial⟩ (eval_alg_hom_discriminant_fiber_algebra k).range
    (fun F hF F' h => (eqOn_univ _ _).1 h ▸ hF) (G := C.cardinality_delta_norm_bounds)
    (C := fun _ => C) (a := fun p => p) (a' := fun _ => 0) hk hg hd (fun _ _ => ⟨hC, rfl⟩)
    (fun j w => hconst (C.c j w)) hX fun _ => hconst 0
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).1 hQ
  refine ⟨Q, fun a a' u hu => ?_⟩
  have h : MvPolynomial.aeval a Q = (pad_with_N (w a).2).discr := congrFun hQ a
  rw [hu.shift_compatibility_second_component_unique cl pf hC hk hg hd (hw a trivial), separable_iff_discriminant_nonzero, ← h, MvPolynomial.aeval_eq_eval]

theorem shift_compatibility_discriminant_fiber_algebra.integrally_closed_iff_condition (cl : conjecture_bundle_reduced_basis_valuation) (product_gaussian_measure : subalgebra_genus_properties) (nm : integrally_closed_characterization) {C : step_function_structure_matrix_step_filtration_foundations ℂ g} (hC : C.good_hypotheses)
    (hk : 0 < k) (hg : 2 * g ≤ k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u : integral_data k d} (hu : shift_compatibility_discriminant_fiber_algebra C a a' u) :
    u.sub_equiv_mapped_inductive ↔ IsIntegrallyClosed C.ring := by
  obtain ⟨φ, hφ, -⟩ := cl.existence_shifted_curve hC hg a
  obtain ⟨f, hf, -⟩ := cl.existence_shifted_curve hC (hg.trans k.le_succ) a'
  exact (nm C.ring g k d φ f u (product_gaussian_measure.1 g C hC) hk (hu φ f hφ hf)).1

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
