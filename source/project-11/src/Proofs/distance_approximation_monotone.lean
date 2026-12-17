import Proofs.approximation_property_lattice
import Proofs.lift_construction_approximation
import Proofs.orthogonal_pair_projection
import Proofs.normed_cone_structure_laws
import Proofs.permutation_action_renaming
import Proofs.approximation_threshold
import Proofs.probabilistic_congruence
import Proofs.modular_encoding_invariance

noncomputable section

namespace multivariate_polynomial_homogeneous.lattice_approximation

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

def monotone_in_error_params : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (w : compatible_family_lattice_approximation A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ),
      bounded_approximation_property_step_approximation_galois S Z w y e p m → e ≤ e' → p' ≤ p → m ≤ m' → bounded_approximation_property_step_approximation_galois S Z w y e' p' m'

theorem monotone_in_error_params_proof : monotone_in_error_params := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP theta_in_nonunits E hE => (h P hP theta_in_nonunits E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

def projection_preserves_predicate : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (w : compatible_family_lattice_approximation A n σ) (y : A.M.F) (e p m : ℝ), bounded_approximation_property_step_approximation_galois S Z w y e p m →
      bounded_approximation_property_step_approximation_galois S Z (fun P E => (w P E).shift_by_neg_mean) y.shift_by_neg_mean e p m

theorem projection_preserves_predicate_proof : projection_preserves_predicate := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  rw [probabilistic_independence_bounds.Lift.commutes_with_map_lift_construction_approximation_2]
  exact (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (show entropy_decomposition_determinant.top_val ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans
    (h P hP theta_in_nonunits E hE)

def parameter_shift_decreases_p : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (w : compatible_family_lattice_approximation A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → integer_field_index) (π :
          ℝ),
      bounded_approximation_property_step_approximation_galois S Z w y e p m → disagreement_probability_le Z Z' π → bounded_approximation_property_step_approximation_galois S Z' w y e (p - π) m

theorem parameter_shift_decreases_p_proof : parameter_shift_decreases_p := by
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => h P hP theta_in_nonunits E ?_⟩
  simpa using height_shift_under_equivalence_holds _ Z' Z E (p - π) π hE (approx_congruence_symmetric_main Z Z' π hoff)

def perturbation_point_error_additivity : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (w : compatible_family_lattice_approximation A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ),
      bounded_approximation_property_step_approximation_galois S Z w y e p m → dist y' y ≤ e' → bounded_approximation_property_step_approximation_galois S Z w y' (e + e') p m

theorem perturbation_point_error_additivity_proof : perturbation_point_error_additivity := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  have h_main_bound_2 : dist (A.res_functorial_map P y') (A.res_functorial_map P y) ≤ dist y' y := by
    simpa using (adelic_structure.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul y' y
  linarith [dist_triangle (A.res_functorial_map P y') (A.res_functorial_map P y) (w P E), h P hP theta_in_nonunits E hE]

def perturbation_weight_error_additivity : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (w : compatible_family_lattice_approximation A n σ) (y : A.M.F) (e p m : ℝ) (w' : compatible_family_lattice_approximation A n σ) (e' :
          ℝ),
      bounded_approximation_property_step_approximation_galois S Z w y e p m →
    (∀ P ∈ S.prime_count_in_range, ∀ E, uniform_random_variable (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') →
        bounded_approximation_property_step_approximation_galois S Z w' y (e + e') p m

theorem perturbation_weight_error_additivity_proof : perturbation_weight_error_additivity := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  linarith [dist_triangle (A.res_functorial_map P y) (w P E) (w' P E), h P hP theta_in_nonunits E hE, hw P hP E hE.1]

def group_action_preserves_approximation : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (w : compatible_family_lattice_approximation A n σ) (y : A.M.F) (e p m : ℝ), bounded_approximation_property_step_approximation_galois S Z w y e p m →
      galois_action_compat S w → (∀ α, Loc (Z α)) →
    S.def_finite_exception_set m fun P => ∀ (g : exists_renaming_subgroup) E, approximation_by_modular_encoding ((P : ℕ) ^ n) (apply_function_to_family g Z) E p →
        dist (A.res_functorial_map P (g • y)) (w P E) ≤ e

theorem group_action_preserves_approximation_proof : group_action_preserves_approximation := by
  intro A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits g E hE => ?_⟩
  have morphism_evaluation_at_points : apply_function_to_family g⁻¹ (apply_function_to_family g Z) = Z := funext
      fun α => probabilistic_independence_bounds.kernel_distance_bounds.action_inv_cancel g (Z α)
  have h_k_exists : approximation_by_modular_encoding ((P : ℕ) ^ n) Z (fun α => loc_rename g⁻¹ (E α)) p := by
    simpa [morphism_evaluation_at_points] using proof_group_action_invariance _ (apply_function_to_family g Z) E p hE (fun α => (hL α).loc_rename g) g⁻¹
  have h_idempotent : (fun α => loc_rename g (loc_rename g⁻¹ (E α))) = E := funext fun α => by
    simpa using probabilistic_independence_bounds.kernel_distance_bounds.action_inv_cancel g⁻¹ (E α)
  have key := hw P hP (fun α => loc_rename g⁻¹ (E α)) g h_k_exists.1
  rw [h_idempotent] at key
  have h_main_bound_2 : A.res_functorial_map P (g • y) = g • A.res_functorial_map P y := adelic_structure.equivariant_under_to P g y
  rw [← key, h_main_bound_2, _root_.dist_smul]
  exact h P hP theta_in_nonunits _ h_k_exists

def group_action_transforms_system : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (w : compatible_family_lattice_approximation A n σ) (y : A.M.F) (e p m : ℝ) (g : exists_renaming_subgroup), bounded_approximation_property_step_approximation_galois S Z w y e
          p m →
      galois_action_compat S w → (∀ α, Loc (Z α)) → bounded_approximation_property_step_approximation_galois S (apply_function_to_family g Z) w (g • y) e p m

theorem group_action_transforms_system_proof : group_action_transforms_system := by
  intro A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h⟩ := group_action_preserves_approximation_proof S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP theta_in_nonunits E hE => h P hP theta_in_nonunits g E hE⟩

def surjective_map_pullback_approximation : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → integer_field_index) (Y : τ → integer_field_index) (v :
          compatible_family_lattice_approximation A n τ)
      (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    bounded_approximation_property_step_approximation_galois S Y v y e p m →
    S.def_finite_exception_set m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    bounded_approximation_property_step_approximation_galois S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')

theorem surjective_map_pullback_approximation_proof : surjective_map_pullback_approximation := by
  intro A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ h hΦ
  refine approx_monotone_in_threshold_proof S _ _ _ _ (approx_additive_proof S _ _ _ _ h hΦ) le_rfl fun P _ hP E hE => ?_
  exact hP.1 _ (proof_surjective_homomorphism_invariance _ Z E p Y (Φ P) hE hP.2.1 hP.2.2)

def lipschitz_map_preserves_approximation : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (w : compatible_family_lattice_approximation A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F)
      (polynomial_expression_quadratic_form_packing_bounds : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.prime_count_in_range, LipschitzWith 1 (polynomial_expression_quadratic_form_packing_bounds P)) → (∀ P ∈ S.prime_count_in_range, ∀ x, A.res_functorial_map P (f x) = polynomial_expression_quadratic_form_packing_bounds P (A.res_functorial_map P
        x)) →
    bounded_approximation_property_step_approximation_galois S Z w y e p m → bounded_approximation_property_step_approximation_galois S Z (fun P E => polynomial_expression_quadratic_form_packing_bounds P (w P E)) (f y) e p m

theorem lipschitz_map_preserves_approximation_proof : lipschitz_map_preserves_approximation := by
  intro A d n S σ _ _ Z w y e p m f polynomial_expression_quadratic_form_packing_bounds hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP theta_in_nonunits E hE)

def sum_of_approximations_lattice_approximation : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (w : compatible_family_lattice_approximation A n σ) (y : A.M.F) (e p m : ℝ) (w' : compatible_family_lattice_approximation A n σ) (y' :
          A.M.F)
      (e' m' : ℝ),
    bounded_approximation_property_step_approximation_galois S Z w y e p m → bounded_approximation_property_step_approximation_galois S Z w' y' e' p m' → S.is_meet_generated y → S.is_meet_generated y' →
    bounded_approximation_property_step_approximation_galois S Z
        (fun P E => w P E ⊞₂ w' P E) (y ⊞₂ y') (e + e' + S.beta_real_definition) p (m + m' + S.alpha_real_definition)

theorem sum_of_approximations_proof : sum_of_approximations_lattice_approximation := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
  refine approx_monotone_in_threshold_proof S _ _ _ _ (approx_additive_proof S _ _ _ _ (approx_additive_proof S _ _ _ _ h h')
    (approximation_property_proof S y y' hy hy')) le_rfl fun P _ ⟨⟨hw, hw'⟩, ht⟩ E hE => ?_
  linarith [hw E hE, hw' E hE, ht.2.1, shift_isometry (A.res_functorial_map P y) (A.res_functorial_map P y') (w P E) (w' P E),
    dist_triangle (A.res_functorial_map P (y ⊞₂ y')) (A.res_functorial_map P y ⊞₂ A.res_functorial_map P y') (w P E ⊞₂ w' P E)]

def distance_lower_bound_via_prime : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (w : compatible_family_lattice_approximation A n σ) (y : A.M.F) (e p m : ℝ) (w' : compatible_family_lattice_approximation A n σ) (y' :
          A.M.F)
      (e' m' m'' : ℝ),
    bounded_approximation_property_step_approximation_galois S Z w y e p m → bounded_approximation_property_step_approximation_galois S Z w' y' e' p m' → S.is_meet_generated y → S.is_meet_generated y' → siegel_lemma_approximation_property S Z p m'' →
    m + m' + m'' + S.alpha_real_definition < S.prime_count_in_range.card →
    ∃ P ∈ S.prime_count_in_range, ∃ E, uniform_random_variable
        (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.beta_real_definition

theorem distance_lower_bound_via_prime_proof : distance_lower_bound_via_prime := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' morphism_evaluation_at_points hlt
  obtain ⟨P, hP, ⟨⟨hw, hw'⟩, ⟨E, hE⟩⟩, ht⟩ := approx_nonempty_below_card_multivariate_polynomial_homogeneous_3 S _ _
    (approx_additive_proof S _ _ _ _ (approx_additive_proof S _ _ _ _ (approx_additive_proof S _ _ _ _ h h') morphism_evaluation_at_points)
      (approximation_property_proof S y y' hy hy')) hlt
  have h_main_bound_2 : dist (A.res_functorial_map P y) (A.res_functorial_map P y') ≤ dist y y' := by
    simpa using (adelic_structure.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul y y'
  refine ⟨P, hP, E, hE.1, abs_le.2 ⟨?_, ?_⟩⟩ <;>
  linarith [hw E hE, hw' E hE, ht.2.2.1,
    dist_triangle4 (w P E) (A.res_functorial_map P y) (A.res_functorial_map P y') (w' P E),
    dist_triangle4 (A.res_functorial_map P y) (w P E) (w' P E) (A.res_functorial_map P y'), dist_comm (w P E) (A.res_functorial_map P y),
    dist_comm (w' P E) (A.res_functorial_map P y')]

end multivariate_polynomial_homogeneous.lattice_approximation
