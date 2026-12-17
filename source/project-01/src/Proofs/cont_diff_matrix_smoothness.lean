import Proofs.manifold_chart_structure
set_option autoImplicit false
noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace ring_hom_valuation_descend
section
variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} {y : B}
theorem contDiffAt_fderiv_of_contDiffAt_cont_diff_smoothness_results {φ : B → B} (h : ContDiffAt ℝ ∞ φ y) : ContDiffAt ℝ ∞ (fderiv ℝ φ) y := h.fderiv_right (le_of_eq rfl)
theorem main_result_148 {Γ : (B →L[ℝ] B) → V →L[ℂ] V} (hΓ : ContDiff ℝ ∞ Γ) {φ ψ : B → B} {R : B → V →L[ℂ] V} (h1 : ContDiffAt ℝ ∞ φ y) (h2 : ContDiffAt ℝ ∞ ψ (φ y))
    (h3 : ContDiffAt ℝ ∞ R (φ y)) : ContDiffAt ℝ ∞ (fun y => Γ (fderiv ℝ φ y) * R (φ y) * Γ (fderiv ℝ ψ (φ y))) y :=
  ((hΓ.contDiffAt.comp y (contDiffAt_fderiv_of_contDiffAt_cont_diff_smoothness_results h1)).mul (h3.comp y h1)).mul (hΓ.contDiffAt.comp y ((contDiffAt_fderiv_of_contDiffAt_cont_diff_smoothness_results h2).comp y h1))
variable {g : B → Matrix (Fin n) (Fin n) ℂ}
theorem sum_poly_definable {A : B → (Fin n → ℂ) →L[ℝ] Fin n → ℂ} (hA : ContDiffAt ℝ ∞ A y) (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) (j k : Fin n) :
    ContDiffAt ℝ ∞ (fun z => ((Matrix.of fun i j => A z (Pi.single j 1) i)ᵀ * g z * (Matrix.of fun i j => A z (Pi.single j 1) i).map (starRingEnd ℂ)) j k) y := by
  have e : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z (Pi.single j 1) i) y := fun i j => contDiffAt_pi.1 (hA.clm_apply contDiffAt_const) i
  simp only [Matrix.mul_apply, transpose_apply, Matrix.map_apply, of_apply]
  exact ContDiffAt.sum fun l _ => (ContDiffAt.sum fun i _ => (e i j).mul (hg i l)).mul (conjCLE.contDiff.contDiffAt.comp y (e l k))
theorem contDiffAt_det_of_entries (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) : ContDiffAt ℝ ∞ (fun z => (g z).det) y := by
  simp only [det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hg _ _)
theorem bounded_sum_transfer (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) (p : (g y).PosDef) (j k : Fin n) : ContDiffAt ℝ ∞ (fun z => (g z)⁻¹ j k) y := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((contDiffAt_det_of_entries hg).inv p.det_pos.ne').mul (contDiffAt_det_of_entries fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact hg a b
theorem contDiffAt_smul_operator (c : ℂ) {X : B → V →L[ℂ] V} (h : ContDiffAt ℝ ∞ X y) : ContDiffAt ℝ ∞ (fun z => c • X z) y := h.const_smul c
theorem contDiffAt_sum_smul_operator {f : B → Fin n → Fin n → ℂ} (hf : ∀ j k, ContDiffAt ℝ ∞ (fun z => f z j k) y) (c : ℂ) (X : Fin n → Fin n → V →L[ℂ] V) :
    ContDiffAt ℝ ∞ (fun z => c • ∑ j, ∑ k, f z j k • X j k) y :=
  contDiffAt_smul_operator c (ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => (hf j k).smul contDiffAt_const)
theorem contDiffAt_aeval_polynomial {T : B → V →L[ℂ] V} (h : ContDiffAt ℝ ∞ T y) (s : Finset ℕ) (c : ℕ → ℂ) (p : ℕ → Polynomial ℂ) :
    ContDiffAt ℝ ∞ (fun z => ∑ k ∈ s, c k • Polynomial.aeval (T z) (p k)) y := by
  simp only [Polynomial.aeval_eq_sum_range]
  exact ContDiffAt.sum fun k _ => contDiffAt_smul_operator _ (ContDiffAt.sum fun i _ => contDiffAt_smul_operator _ (h.pow i))
theorem homogeneous_independent_count_bound {σ : Matrix (Fin n) (Fin n) ℂ → V →L[ℂ] V} (h : ∀ y : Fin n → Fin n → ℂ, (∀ j k, ContDiffAt ℝ ∞ (fun z : Fin n → Fin n → ℂ => Matrix.of z j k) y) →
    (Matrix.of y).PosDef → ContDiffAt ℝ ∞ (fun z => σ (Matrix.of z)) y) : ContinuousOn σ {g | g.PosDef} := fun g p =>
  (h g (fun j k => contDiffAt_pi.1 (contDiffAt_pi.1 contDiffAt_id j) k) p).continuousAt.continuousWithinAt
theorem eventually_of_chart_property {M : Type} [TopologicalSpace M] (c c' : OpenPartialHomeomorph M B) {x : M} (h : x ∈ c.source) (h' : x ∈ c'.source) {P : B → Prop}
    (p : ∀ x ∈ c.source ∩ c'.source, P (c x)) : ∀ᶠ y in 𝓝 (c x), P y := by
  filter_upwards [(c.isOpen_inter_preimage_symm c'.open_source).mem_nhds ⟨c.map_source h, by simpa [c.left_inv h] using h'⟩] with y m
  exact c.right_inv m.1 ▸ p _ ⟨c.map_target m.1, m.2⟩
theorem mul_cancel_right_of_inv {R : Type} [Monoid R] {a b X Y : R} (i : a * b = 1) (h : a * X = Y * a) : a * X * b = Y := by rw [h, mul_assoc, i, mul_one]
end

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} (G : clifford_module_structure n V) {g : B → sq_matrix n} {y : B}
theorem contDiffAt_L_Lambda_sigma (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) (p : (g y).PosDef) :
    ContDiffAt ℝ ∞ (fun z => G.L (g z)) y ∧ ContDiffAt ℝ ∞ (fun z => G.Λ (g z)) y ∧ ContDiffAt ℝ ∞ (fun z => G.σ (g z)) y := by
  have h1 : ContDiffAt ℝ ∞ (fun z => G.L (g z)) y := contDiffAt_sum_smul_operator (f := fun z j k => g z j k) hg I fun j k => G.a j * G.b k
  have h2 : ContDiffAt ℝ ∞ (fun z => G.Λ (g z)) y := contDiffAt_sum_smul_operator (f := fun z j k => (g z)⁻¹ k j) (fun j k => bounded_sum_transfer hg p k j) (-I) fun j k => G.b' k * G.a' j
  have h3 : ContDiffAt ℝ ∞ (fun z => G.T (g z)) y := contDiffAt_const.add (contDiffAt_smul_operator I (h1.sub h2))
  exact ⟨h1, h2, contDiffAt_aeval_polynomial h3 (Finset.range (n + 1)) (fun k => (-1) ^ k) fun k => Lagrange.basis (Finset.range (n + 1)) (pair_index_to_nat n) k⟩
end ring_hom_valuation_descend
open ring_hom_valuation_descend

theorem main_composition_theorem_3 : base_hypotheses_spectral_sl2_analytic_3 → smooth_and_lifting_property → chart_transition_consistency → endomorphism_bundle_conditions := by
  intro l d1 d3 n V _ _ _ G Z
  obtain ⟨c1, -, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, -⟩ := d1 n Z
  obtain ⟨g1, g2, eta2_over_eta3_cubed, -, -, auxiliary_lie_divisor_coefficient_bound⟩ := l.G2 n V G
  obtain ⟨-, -, -, pair_four_eq_neg, pair_four_eq_neg_2, uniform_zero_bound_2, -⟩ := l.field_torsion_bound n V G
  have choice_I2_lower_bound : ∀ c : refined_local_solution_data n Z.M, smooth_chart_with_positive_determinant c → ∀ y ∈ c.target, G.Γ (toP c y) * G.Γ (continuous_linear_map c y) = 1 := fun c s y m => by rw [← g2, (matrix_divisibility_implies_subspace_preservation c s y m).2.1, g1]
  have choice_alpha_exponential_bound : ∀ c : refined_local_solution_data n Z.M, smooth_chart_with_positive_determinant c → ∀ y ∈ c.target, G.Γ (continuous_linear_map c y) * G.Γ (toP c y) = 1 := fun c s y m => by rw [← g2, (matrix_divisibility_implies_subspace_preservation c s y m).1, g1]
  have non_degeneracy_transfer_matrix_transcendence : ∀ (a : Z.M → V →L[ℂ] V) (c : refined_local_solution_data n Z.M), smooth_chart_with_positive_determinant c → ∀ y ∈ c.target, (∃ c', smooth_chart_with_positive_determinant c' ∧ c.symm y ∈ c'.source ∧ ContDiffAt ℝ ∞ (G.bundle_endomorphism_rep a c') (c' (c.symm y))) →
      ContDiffAt ℝ ∞ (G.bundle_endomorphism_rep a c) y := by
    rintro a c s y m ⟨c', s', m', h⟩
    have h1 := (four_element_fin_vector c c' s s' _ ⟨c.map_target m, m'⟩).1
    have e := eventually_of_chart_property c c' (c.map_target m) m' (P := fun y => G.bundle_endomorphism_rep a c y =
        G.Γ (fderiv ℝ (c' ∘ c.symm) y) * G.bundle_endomorphism_rep a c' ((c' ∘ c.symm) y) * G.Γ (fderiv ℝ (c ∘ c'.symm) ((c' ∘ c.symm) y))) fun x k => by
      simp only [Function.comp_apply, clifford_module_structure.bundle_endomorphism_rep, c.left_inv k.1, c'.left_inv k.2, (four_element_fin_vector c c' s s' x k).2.2.1, (four_element_fin_vector c' c s' s x k.symm).2.2.2.1, g2, mul_assoc, sqrt_eight_lambda_eta]
    rw [c.right_inv m] at h1 e
    exact (main_result_148 eta2_over_eta3_cubed h1 (four_element_fin_vector c' c s' s _ ⟨m', c.map_target m⟩).1 h).congr_of_eventuallyEq e
  have loc : ∀ a : Z.M → V →L[ℂ] V, (∀ c : refined_local_solution_data n Z.M, complex_differentiable_chart c → ∀ y ∈ c.target, ContDiffAt ℝ ∞ (G.bundle_endomorphism_rep a c) y) → locally_smooth_on_charts (G.bundle_endomorphism_rep a) := fun a h x =>
    ⟨_, Z.c_prime_is_valid x, mem_chart_source _ x, eventually_of_mem (chart_target_mem_nhds _ x) (h _ (Z.c_prime_is_valid x))⟩
  have chart_transition_eventually_equal : ∀ (a : Z.M → V →L[ℂ] V) (F : refined_local_solution_data n Z.M → E n → V →L[ℂ] V), (∀ c, complex_differentiable_chart c → ∀ y ∈ c.target, G.bundle_endomorphism_rep a c y = F c y ∧ ContDiffAt ℝ ∞ (F c) y) →
      locally_smooth_on_charts (G.bundle_endomorphism_rep a) := fun a F h => loc a fun c s y m => (h c s y m).2.congr_of_eventuallyEq (eventually_of_mem (c.open_target.mem_nhds m) fun z k => (h c s z k).1)
  have residue_ring_hom_residue_ring_homomorphism : ∀ c : refined_local_solution_data n Z.M, smooth_chart_with_positive_determinant c → ∀ y ∈ c.target, G.bundle_endomorphism_rep (fun _ => G.h) c y = G.h := fun c s y m => mul_cancel_right_of_inv (choice_I2_lower_bound c s y m) (by
    rw [uniform_zero_bound_2, mul_sub, sub_mul, (pair_four_eq_neg (toP c y) (.id ℝ _) (.id ℝ _) rfl).1, mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
  have rank_bound_height_bound_monomial_system : ∀ c : refined_local_solution_data n Z.M, complex_differentiable_chart c → ∀ y ∈ c.target, G.bundle_endomorphism_rep (fun _ => G.N) c y = G.N := fun c s y m => mul_cancel_right_of_inv (choice_I2_lower_bound c (c1 c s).1 y m) (by
    rw [pair_four_eq_neg_2, mul_smul_comm, smul_mul_assoc, (pair_four_eq_neg (toP c y) (complex_structure_I n) (complex_structure_I n) (ContinuousLinearMap.ext fun w => (((c1 c s).2 y m).1 w).symm)).1])
  have satisfaction_independent_of_alg_closed_field := fun (c : refined_local_solution_data n Z.M) (s : complex_differentiable_chart c) y (m : y ∈ c.target) =>
    (l.form_preservation_diophantine n V G _ (Z.pos (c.symm y))).2.2.2.2.2.2.2 (toP c y) ((c1 c s).2 y m).1 (matrix_divisibility_implies_subspace_preservation c (c1 c s).1 y m).2.2.ne'
  have sc_from_growth : ∀ c : refined_local_solution_data n Z.M, complex_differentiable_chart c → ∀ y ∈ c.target, ∀ j k, ContDiffAt ℝ ∞ (fun z => pull_map Z.g c z j k) y := fun c s y m j k => by
    obtain ⟨c', θ, s', m', p⟩ := Z.energy_functional (c.symm y)
    have h1 := (four_element_fin_vector c c' (c1 c s).1 (c1 c' s').1 _ ⟨c.map_target m, m'⟩).1
    have e := eventually_of_chart_property c c' (c.map_target m) m' (P := fun y => pull_map Z.g c y j k = pull (fderiv ℝ (c' ∘ c.symm) y) (pull_map Z.g c' ((c' ∘ c.symm) y)) j k) fun x q => by
      rw [Function.comp_apply, c.left_inv q.1, (d3 n Z c c' x s s' q.1 q.2).2.2.2]
      rfl
    rw [c.right_inv m] at h1 e
    have h2 := ((l.E8 n V G).1 _ θ _ p).self_of_nhds.1
    exact (sum_poly_definable (g := fun z => pull_map Z.g c' ((c' ∘ c.symm) z)) (contDiffAt_fderiv_of_contDiffAt_cont_diff_smoothness_results h1) (fun a b => ContDiffAt.comp (g := fun z => pull_map Z.g c' z a b) y (h2 a b) h1) j k).congr_of_eventuallyEq e
  have continuous_linear_map_pi_proj : ∀ c : refined_local_solution_data n Z.M, complex_differentiable_chart c → ∀ y ∈ c.target, G.bundle_endomorphism_rep (fun x => G.L (Z.g x)) c y = G.L (pull_map Z.g c y) ∧ G.bundle_endomorphism_rep (fun x => G.Λ (Z.g x)) c y = G.Λ (pull_map Z.g c y) ∧
      G.bundle_endomorphism_rep (fun x => G.σ (Z.g x)) c y = G.σ (pull_map Z.g c y) := fun c s y m =>
    ⟨mul_cancel_right_of_inv (choice_I2_lower_bound c (c1 c s).1 y m) (satisfaction_independent_of_alg_closed_field c s y m).2.2.1, mul_cancel_right_of_inv (choice_I2_lower_bound c (c1 c s).1 y m) (satisfaction_independent_of_alg_closed_field c s y m).2.2.2.1, mul_cancel_right_of_inv (choice_I2_lower_bound c (c1 c s).1 y m) (satisfaction_independent_of_alg_closed_field c s y m).2.2.2.2⟩
  have subspace_family_trivial := fun (c : refined_local_solution_data n Z.M) (s : complex_differentiable_chart c) y (m : y ∈ c.target) => contDiffAt_L_Lambda_sigma G (g := pull_map Z.g c) (sc_from_growth c s y m) (satisfaction_independent_of_alg_closed_field c s y m).1
  refine ⟨fun a h => loc a fun c s y m => non_degeneracy_transfer_matrix_transcendence a c (c1 c s).1 y m (h _), fun c s y m => ⟨fun a => ⟨fun h => non_degeneracy_transfer_matrix_transcendence a c s y m ?_, fun u => ?_, fun a' => ?_⟩,
    mul_cancel_right_of_inv (choice_I2_lower_bound c s y m) ((mul_one _).trans (one_mul _).symm), residue_ring_hom_residue_ring_homomorphism c s y m, fun η => mul_cancel_right_of_inv (choice_I2_lower_bound c s y m) (G.h_gamma_equivariant _ _)⟩, fun c s y m => ?_, ?_, homogeneous_independent_count_bound fun y h p => (contDiffAt_L_Lambda_sigma G h p).2.2⟩
  · obtain ⟨c', s', m', h'⟩ := h (c.symm y)
    exact ⟨c', (c1 c' s').1, m', h'.self_of_nhds⟩
  · have e : G.Γ (continuous_linear_map c y) (G.Γ (toP c y) (u (c.symm y))) = u (c.symm y) := DFunLike.congr_fun (choice_alpha_exponential_bound c s y m) _
    change G.Γ (toP c y) (a (c.symm y) (u (c.symm y))) = G.Γ (toP c y) (a (c.symm y) (G.Γ (continuous_linear_map c y) (G.Γ (toP c y) (u (c.symm y)))))
    rw [e]
  · simp only [clifford_module_structure.bundle_endomorphism_rep, Pi.mul_apply, mul_assoc]
    rw [← mul_assoc (G.Γ (continuous_linear_map c y)), choice_alpha_exponential_bound c s y m, one_mul]
  · have i := choice_I2_lower_bound c (c1 c s).1 y m
    have lin := ((c1 c s).2 y m).1
    have t := (matrix_divisibility_implies_subspace_preservation c (c1 c s).1 y m).1
    refine ⟨(satisfaction_independent_of_alg_closed_field c s y m).1, sc_from_growth c s y m, rank_bound_height_bound_monomial_system c s y m, (continuous_linear_map_pi_proj c s y m).1, (continuous_linear_map_pi_proj c s y m).2.1, (continuous_linear_map_pi_proj c s y m).2.2, fun μ => ?_, fun w => mul_cancel_right_of_inv i ?_, fun Ω => ?_⟩
    · have := (pair_four_eq_neg (toP c y) (μ (c.symm y)) (pullback_endomorphism μ c y) (by rw [pullback_endomorphism, ← ContinuousLinearMap.comp_assoc, t, ContinuousLinearMap.id_comp])).2 lin
      exact ⟨mul_cancel_right_of_inv i this.1, mul_cancel_right_of_inv i this.2⟩
    · have e : toP c y (pullback_vector_field w c y) = w (c.symm y) := DFunLike.congr_fun t _
      have := (auxiliary_lie_divisor_coefficient_bound _ lin).2.2.1 (pullback_vector_field w c y)
      rwa [e] at this
    · change G.Γ (toP c y) (Ω (c.symm y) • G.top) = _
      rw [map_smul, (auxiliary_lie_divisor_coefficient_bound _ lin).1, smul_smul, mul_comm]
      rfl
  · simp only [List.forall_mem_cons]
    exact ⟨chart_transition_eventually_equal _ (fun _ _ => G.N) fun c s y m => ⟨rank_bound_height_bound_monomial_system c s y m, contDiffAt_const⟩, chart_transition_eventually_equal _ (fun _ _ => G.h) fun c s y m => ⟨residue_ring_hom_residue_ring_homomorphism c (c1 c s).1 y m, contDiffAt_const⟩,
      chart_transition_eventually_equal _ (fun c y => G.L (pull_map Z.g c y)) fun c s y m => ⟨(continuous_linear_map_pi_proj c s y m).1, (subspace_family_trivial c s y m).1⟩, chart_transition_eventually_equal _ (fun c y => G.Λ (pull_map Z.g c y)) fun c s y m => ⟨(continuous_linear_map_pi_proj c s y m).2.1, (subspace_family_trivial c s y m).2.1⟩,
      chart_transition_eventually_equal _ (fun c y => G.σ (pull_map Z.g c y)) fun c s y m => ⟨(continuous_linear_map_pi_proj c s y m).2.2, (subspace_family_trivial c s y m).2.2⟩, fun _ h => absurd h List.not_mem_nil⟩
end ideal_saturation_main_theorems.spectral_sl2_analytic
