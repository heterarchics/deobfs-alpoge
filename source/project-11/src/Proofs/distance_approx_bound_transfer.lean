import Proofs.distance_approximation_monotone
import Proofs.perturbation_isometry_bounds
import Proofs.approximation_exponent_algebra

open scoped NNReal BigOperators

noncomputable section

namespace multivariate_polynomial_homogeneous.lattice_approximation

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

def bound_preserved_under_map : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    divisibility_pair S Z a y e p m → divisibility_pair S Z a y.shift_by_neg_mean e p m

theorem bound_preserved_under_shift_by_neg_mean : bound_preserved_under_map := by
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := projection_preserves_predicate_proof S Z _ y e p m h
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  have hc : (S.construct_jacket_instance P E a).shift_by_neg_mean = S.construct_jacket_instance P E a := by
    simp [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, (S.minkowski_axiom P hP).mean E a hE.1]
  simpa only [hc] using hq P hP theta_in_nonunits E hE

def bound_restriction_to_embedding : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → integer_field_index) (a : σ × Fin n → ℝ≥0)
      (y : A.M.F) (e p m : ℝ),
    divisibility_pair S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m →
        (∀ x, x.1 ∉ Set.range i → a x = 0) → divisibility_pair S Z a y e p m

theorem bound_restriction_to_embedding_proof : bound_restriction_to_embedding := by
  intro A d n S σ _ _ τ _ _ i Z a y e p m ⟨B, hB, hq⟩ ha
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  dsimp only
  rw [(S.minkowski_axiom P hP).sub E i a hE.1 ha]
  exact hq P hP theta_in_nonunits (E ∘ i) (proof_embedding_invariance _ Z E p hE i)

def bound_scaling_property : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    divisibility_pair S Z a y e p m → divisibility_pair S Z (ξ • a) (ξ • y) (ξ * e) p m

theorem bound_scaling_property_proof : bound_scaling_property := by
  intro A d n S σ _ _ Z a y e p m ξ ⟨B, hB, hq⟩
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  dsimp only
  rw [adelic_structure.proj_smul_x, (S.minkowski_axiom P hP).smul E ξ a hE.1, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
  exact mul_le_mul_of_nonneg_left (hq P hP theta_in_nonunits E hE) ξ.coe_nonneg

def bound_additive_error_property : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    divisibility_pair S Z a y e p m →
        bounded_approximation_property_step_approximation_galois S Z (fun P E => S.greedy_basis_prop P E a) y (e + S.expr_c_sqrt_scale_product * ∑ x, (a x : ℝ)) p m

theorem bound_additive_error_property_proof : bound_additive_error_property := by
  intro A d n S σ _ _ Z a y e p m ⟨B, hB, hq⟩
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  calc dist (A.res_functorial_map P y) (S.greedy_basis_prop P E a)
      ≤ dist (A.res_functorial_map P y) (S.construct_jacket_instance P E a) + dist (S.construct_jacket_instance P E a) (S.greedy_basis_prop P E a) := dist_triangle
          _ _ _
    _ ≤ e + S.expr_c_sqrt_scale_product * ∑ x, (a x : ℝ) := add_le_add (hq P hP theta_in_nonunits E hE)
        ((dist_comm _ _).le.trans (S.prime_factor_property P hP E a hE.1))

def bound_swap_property : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T :
          ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        (∀ l, tag_of (fun j => a (α, j)) l ≤ tag_of (fun j => a (γ, j)) l) →
    (divisibility_pair S Z a y e p m → divisibility_pair S (linear_combination_update_multivariate_polynomial_homogeneous Z α γ β χ) a y e p (m + 2 *
        T)) ∧
      (divisibility_pair S (linear_combination_update_multivariate_polynomial_homogeneous Z α γ β χ) a y e p m → divisibility_pair S Z a y e p (m + 2 *
          T))

theorem bound_swap_property_proof : bound_swap_property := by
  intro A d n S σ _ _ Z a y e p m α γ β χ T kernel_nonzero hβ hT h_pos_zero_two
  have hunit := approx_from_integer_bound_trivial S β T hβ (by simpa [Int.cast_abs] using hT)
  refine ⟨fun h => approx_monotone_in_threshold_proof S _ _ _ _ (approx_additive_proof S _ _ _ _ h hunit) le_rfl ?_,
    fun h => approx_monotone_in_threshold_proof S _ _ _ _ (approx_additive_proof S _ _ _ _ h hunit) le_rfl ?_⟩
  · rintro P hP ⟨h, -, hu⟩ E' h_k_exists
    obtain ⟨E, hE, rfl⟩ := proof_row_operation_inverse _ Z E' p α γ β χ kernel_nonzero hu h_k_exists
    dsimp only
    rw [(S.minkowski_axiom P hP).upper_unipotent_3x3 E a α γ _ _ kernel_nonzero hu hE.1 h_pos_zero_two]
    exact h E hE
  · rintro P hP ⟨h, -, hu⟩ E hE
    dsimp only
    rw [← (S.minkowski_axiom P hP).upper_unipotent_3x3 E a α γ _ _ kernel_nonzero hu hE.1 h_pos_zero_two]
    exact h _ (proof_row_operation_forward _ Z E p α γ β χ hE kernel_nonzero hu)

def bound_product_scaling_property : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    divisibility_pair S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T →
    divisibility_pair S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)

theorem bound_product_scaling_property_proof : bound_product_scaling_property := by
  intro A d n S σ _ _ Z a y e p m β T h hβ hT
  have hunit := approx_from_integer_bound_trivial S (∏ α, β α) T hβ (by simpa [Int.cast_abs] using hT)
  refine approx_monotone_in_threshold_proof S _ _ _ _ (approx_additive_proof S _ _ _ _ h hunit) le_rfl ?_
  rintro P hP ⟨h, -, hu⟩ E' h_k_exists
  have hu' (α : σ) : IsUnit ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) :=
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom _) (Finset.dvd_prod_of_mem β
      (Finset.mem_univ α))) hu
  let u (α : σ) : (ZMod ((P : ℕ) ^ n))ˣ := (hu' α).unit
  let Φ : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun v α => ((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) * v α
      map_zero' := funext fun _ => mul_zero _
      map_add' := fun v w => by funext α; simp [mul_add] }
  have hE := proof_surjective_homomorphism_invariance _ (fun α ω => β α * Z α ω) E' p Z Φ h_k_exists
    (fun w => ⟨fun α => u α * w α, funext fun α => (u α).inv_mul_cancel_left (w α)⟩)
    (fun ω => funext fun α => by
      simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_mul]
      rw [← (hu' α).unit_spec]
      exact (u α).inv_mul_cancel_left _)
  have q_exists : (fun α ω => (u α : ZMod ((P : ℕ) ^ n)) * Φ (fun α' => E' α' ω) α) = E' :=
    funext fun α => funext fun ω => (u α).mul_inv_cancel_left (E' α ω)
  dsimp only
  rw [← q_exists, S.prime_factor_prop P hP _ a u hE.1]
  exact h _ hE

end multivariate_polynomial_homogeneous.lattice_approximation
