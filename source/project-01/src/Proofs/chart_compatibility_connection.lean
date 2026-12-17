import Proofs.manifold_chart_structure

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

variable {n : ℕ} {Z X : compact_riemannian_manifold_data n}

def implies_loc (ψ : Z.M → X.M) (c : refined_local_solution_data n Z.M) (c' : refined_local_solution_data n X.M) : E n → E n := c' ∘ ψ ∘ c.symm
def ring_hom_prod_det_eq (ψ : Z.M → X.M) (z : Z.M) : E n →L[ℝ] E n :=
  fderiv ℝ (implies_loc ψ (chartAt (E n) z) (chartAt (E n) (ψ z))) (chartAt (E n) z z)

def Pair (ψ : Z.M → X.M) (c : refined_local_solution_data n Z.M) (c' : refined_local_solution_data n X.M) (z : Z.M) : Prop :=
  complex_differentiable_chart c ∧ complex_differentiable_chart c' ∧ z ∈ c.source ∧ ψ z ∈ c'.source

def homogeneous_system_with_derivations (ψ : Z.M → X.M) (F : Z.M → ℂ) : Prop := Continuous ψ ∧ ∀ z, ∃ c c', Pair ψ c c' z ∧ eventually_differentiable (implies_loc ψ c c') (c z) ∧
  eventually_differentiable (fun y => (to_matrix (toP c' (implies_loc ψ c c' y))).det * F (c.symm y)) (c z)

def simultaneous_vanishing_simultaneous_vanishing_lift (ψ : Z.M → X.M) (μ : Z.M → E n →L[ℝ] E n) (ν : X.M → E n →L[ℝ] E n) : Prop := connection_exists_locally ν ∧ ∃ w : Z.M → E n, ∀ z,
  ∃ c c' W W', schanuel_constants μ c W z ∧ schanuel_constants ν c' W' (ψ z) ∧
    eventually_differentiable (fun y => continuous_linear_map c' (implies_loc ψ c c' y) (w (c.symm y)) - fderiv ℝ (implies_loc ψ c c') y (W y) + W' (implies_loc ψ c c' y)) (c z)

def clifford_module_structure.over {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V) (ψ : Z.M → X.M) (F : Z.M → ℂ)
    (a : Z.M → V →L[ℂ] V) (z : Z.M) : V := F z • G.Γ (ring_hom_prod_det_eq ψ z) (a z G.top)

def clifford_module_structure.prod_connection_maps {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V) (l : List (X.M → E n →L[ℝ] E n))
    (x : X.M) : V →L[ℂ] V := (l.map fun ν => G.a_component (ν x)).prod

def g_property : Prop := universal_property_spectral_sl2_analytic_3 fun n V _ _ _ G =>
  (∃ C, ∀ (g g' : sq_matrix n) (A : E n →L[ℝ] E n) (u : V), g.PosDef → g'.PosDef → commutes_with_I A → (∀ w, quadratic_form_re g' (A w) ≤ quadratic_form_re g w) →
    (G.q (G.Γ A u) (G.σ g (G.Γ A u)) / g.det).re ≤ C * (G.q u (G.σ g' u) / g'.det).re) ∧
  ∀ (τ W w W' : E n → E n) (φ : E n → ℂ) (u : E n → V) (y : E n), eventually_differentiable τ y → eventually_differentiable φ y → ContDiffAt ℝ ∞ u (τ y) →
    G.b_evaluation u (τ y) = 0 → G.b_evaluation (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 ∧
      (ContDiffAt ℝ ∞ W y → ContDiffAt ℝ ∞ W' (τ y) → eventually_differentiable (fun z => w z - fderiv ℝ τ z (W z) + W' (τ z)) y →
        ContDiffAt ℝ ∞ (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.term_inv (w z) (u (τ z)))) y ∧
        G.b_evaluation (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.term_inv (w z) (u (τ z)))) y =
          G.a_component (fderiv ℝ W y) (φ y • G.Γ (fderiv ℝ τ y) (u (τ y))) -
            φ y • G.Γ (fderiv ℝ τ y) (G.a_component (fderiv ℝ W' (τ y)) (u (τ y))))

def transfer_property_spectral_sl2_analytic : Prop := universal_quantification_over_structures_spectral_sl2_analytic fun n V _ _ _ G Z => ∀ (X : compact_riemannian_manifold_data n) (ψ : Z.M → X.M) (F : Z.M → ℂ), homogeneous_system_with_derivations ψ F →
  good_configuration_coupling_entropy_bounds (n := n) (fun z => F z * (to_matrix (ring_hom_prod_det_eq ψ z)).det) ∧ (∀ z, commutes_with_I (ring_hom_prod_det_eq ψ z)) ∧
  Continuous (fun z => ‖F z‖ ^ 2 / (X.g (ψ z)).det.re) ∧ ∀ c c' z, Pair ψ c c' z → eventually_differentiable (implies_loc ψ c c') (c z) ∧
    eventually_differentiable (fun y => (to_matrix (toP c' (implies_loc ψ c c' y))).det * F (c.symm y)) (c z) ∧
    (∀ a : Z.M → V →L[ℂ] V, G.rep (G.over ψ F a) c (c z) = ((to_matrix (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (implies_loc ψ c c') (c z)) ((G.Γ (toP c' (c' (ψ z))) * a z * G.Γ (continuous_linear_map c' (c' (ψ z)))) G.top)) ∧
    ∀ l : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ l, connection_exists_locally ν) → ∀ᶠ y in 𝓝 (c' (ψ z)),
      ContDiffAt ℝ ∞ (fun y => G.bundle_endomorphism_rep (G.prod_connection_maps l) c' y G.top) y ∧ G.b_evaluation (fun y => G.bundle_endomorphism_rep (G.prod_connection_maps l) c' y G.top) y = 0

def arithmetic_property : Prop := forall_family_prop fun n _ _ _ _ G Z K => ∀ (X : compact_riemannian_manifold_data n) (ψ : Z.M → X.M) (F : Z.M → ℂ), homogeneous_system_with_derivations ψ F →
  ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.matrix_submodule_retraction b →
    ∀ l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n)), (∀ q ∈ l, simultaneous_vanishing_simultaneous_vanishing_lift ψ q.1 q.2) →
      ∃ s : K.S, K.ι s = G.over ψ F (fun z => G.prod_connection_maps (l.map Prod.snd) (ψ z)) ∧ K.P.d_minus s = 0 ∧
        co b s = (l.map fun q => self_matrix_representation b (K.a_component q.1)).prod *ᵥ co b (K.top fun z => F z * (to_matrix (ring_hom_prod_det_eq ψ z)).det)

def bounded_transfer_property_spectral_sl2_analytic : Prop := universal_property_spectral_sl2_analytic_3 fun n _ _ _ _ G => ∃ C : ℝ, ∀ (Z X : compact_riemannian_manifold_data n) (K : cone_data_transcendence_cone_existence G Z) (ψ : Z.M → X.M) (F : Z.M → ℂ),
  homogeneous_system_with_derivations ψ F → (∀ z w, quadratic_form_re (X.g (ψ z)) (ring_hom_prod_det_eq ψ z w) ≤ quadratic_form_re (Z.g z) w) →
  ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.matrix_submodule_retraction b →
    ∀ (l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n))) (c : ℝ), (∀ q ∈ l, simultaneous_vanishing_simultaneous_vanishing_lift ψ q.1 q.2 ∧
      ∀ x w, quadratic_form_re (X.g x) (P_monotone_decreasing (q.2 x) w) ≤ c ^ 2 * quadratic_form_re (X.g x) w) →
      squared_norm_vector ((l.map fun q => self_matrix_representation b (K.a_component q.1)).prod *ᵥ co b (K.top fun z => F z * (to_matrix (ring_hom_prod_det_eq ψ z)).det)) ≤
        C * ((n * c) ^ 2) ^ l.length * ∫ z, ‖F z‖ ^ 2 / (X.g (ψ z)).det.re ∂K.μ

def measure_normalization : Prop := homeomorphism_transfer_quantifier fun _ _ _ _ _ _ _ _ K₀ K Φ => congruent_mod_M_over_N Φ → K₀.μ.real Set.univ = K.μ.real Set.univ

structure abstract_five_field_proposition : Prop where
  L1 : base_hypotheses_spectral_sl2_analytic_3 → g_property
  L2 : extended_hypotheses_spectral_sl2_analytic_3 → transfer_property_spectral_sl2_analytic
  pade_approximation_main : full_hypotheses → g_property → transfer_property_spectral_sl2_analytic → arithmetic_property
  analytic_coordinate_subalgebra : full_hypotheses → g_property → transfer_property_spectral_sl2_analytic → arithmetic_property → bounded_transfer_property_spectral_sl2_analytic
  gram_matrix_determinant : full_hypotheses → measure_normalization

theorem abstract_five_field_proposition.preimage_2 (R : abstract_five_field_proposition) (h : full_hypotheses) : bounded_transfer_property_spectral_sl2_analytic ∧ measure_normalization :=
  have l1 := R.L1 h.toextended_hypotheses_spectral_sl2_analytic_3.tobase_hypotheses_spectral_sl2_analytic_3
  have sum_type_cardinality_bound := R.L2 h.toextended_hypotheses_spectral_sl2_analytic_3
  ⟨R.analytic_coordinate_subalgebra h l1 sum_type_cardinality_bound (R.pade_approximation_main h l1 sum_type_cardinality_bound), R.gram_matrix_determinant h⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
