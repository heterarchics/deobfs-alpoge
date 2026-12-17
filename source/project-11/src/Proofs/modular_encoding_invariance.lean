import Proofs.gaussian_measure_approximation_2
import Proofs.local_approximation
import Proofs.entropy_subadditivity
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory
noncomputable section
namespace multivariate_polynomial_homogeneous
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

def height_bound_with_exponent_adjustment : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → integer_field_index) (z : σ → ℝ)
  (π : ℝ), gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z z π → ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) →
  modular_reduction_error_le Z Q (π + ∑ α, if Q α = 1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))

def constant_exponent_existence : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → integer_field_index) (π : ℝ), (∀ α, Loc (Z α)) → modular_reduction_error_le Z (fun _ => q) π →
  ∃ E, approximation_by_modular_encoding q Z E π

def dependent_exponent_extension : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → integer_field_index) (I K : Finset pair_index_type_entropy_decomposition_determinant) (π : ℝ), (∀ α, DependsOn (Z α) (I : Set pair_index_type_entropy_decomposition_determinant)) →
  modular_reduction_error_le Z (fun _ => q) π →
  ∃ (E : σ → product_finite_type → ZMod q) (I' : Finset pair_index_type_entropy_decomposition_determinant), Disjoint K I' ∧
    (∀ α, DependsOn (E α) ((I : Set pair_index_type_entropy_decomposition_determinant) ∪ I')) ∧ approximation_by_modular_encoding q Z E π

def height_shift_under_equivalence : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z Z' : σ → integer_field_index) (E : σ → product_finite_type → ZMod q) (p π : ℝ), approximation_by_modular_encoding q Z E p → disagreement_probability_le Z Z' π →
  approximation_by_modular_encoding q Z' E (p + π)

def group_action_invariance_multivariate_polynomial_homogeneous : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → integer_field_index) (E : σ → product_finite_type → ZMod q) (p : ℝ), approximation_by_modular_encoding q Z E p → (∀ α, Loc (Z α)) →
  ∀ g : exists_renaming_subgroup, approximation_by_modular_encoding q (apply_function_to_family g Z) (fun α => loc_rename g (E α)) p

def surjective_homomorphism_invariance : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] (q : ℕ) [NeZero q] (Z : σ → integer_field_index) (E : σ → product_finite_type → ZMod q) (p : ℝ)
  (Y : τ → integer_field_index) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  approximation_by_modular_encoding q Z E p → Function.Surjective Φ →
  (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  approximation_by_modular_encoding q Y (fun β ω => Φ (fun α => E α ω) β) p

def row_operation_forward : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → integer_field_index) (E : σ → product_finite_type → ZMod q) (p : ℝ) (α γ : σ) (β χ : ℤ),
  approximation_by_modular_encoding q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  approximation_by_modular_encoding q (linear_combination_update_multivariate_polynomial_homogeneous Z α γ β χ)
    (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p

def row_operation_inverse : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → integer_field_index) (E' : σ → product_finite_type → ZMod q) (p : ℝ) (α γ : σ) (β χ : ℤ), α ≠ γ →
  IsUnit (β : ZMod q) → approximation_by_modular_encoding q (linear_combination_update_multivariate_polynomial_homogeneous Z α γ β χ) E' p →
  ∃ E, approximation_by_modular_encoding q Z E p ∧
    E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω

def embedding_invariance_multivariate_polynomial_homogeneous : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (q : ℕ) [NeZero q] (Z : σ → integer_field_index) (E : σ → product_finite_type → ZMod q) (p : ℝ), approximation_by_modular_encoding q Z E p →
  ∀ e : τ ↪ σ, approximation_by_modular_encoding q (Z ∘ e) (E ∘ e) p

def entropy_bound_two_systems : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → integer_field_index) (E E' : σ → product_finite_type → ZMod q) (p p' : ℝ), approximation_by_modular_encoding q Z E p → approximation_by_modular_encoding q Z E' p' →
  p + p' ≤ 1 / 2 → ∀ α,
  probabilistic_independence_bounds.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q

theorem height_bound_with_exponent_adjustment_main : height_bound_with_exponent_adjustment := by
  intro σ _ Z z π ⟨hl, ht⟩ Q hQ
  refine (entropy_asymptotic_bounds.entropy_modular_decomposition hl (fun α => (Q α : ℤ)) (fun α => by exact_mod_cast hQ α)
    (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α))).trans (add_le_add ht ?_)
  refine (kl_pi_modular_bound z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_)
  split_ifs with h1
  · simp only [h1, Nat.cast_one, mod_one_is_trivial, total_variation_self_zero, le_refl]
  · exact kl_remainder_projection_bound (z α) (hQ α)

theorem constant_exponent_existence_main : constant_exponent_existence := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := entropy_asymptotic_bounds.exists_mod_mismatch_lower_bound (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩

theorem dependent_exponent_extension_holds : dependent_exponent_extension := by
  intro σ _ _ q _ Z I K π morphism_evaluation_at_points hR
  obtain ⟨E₀, J, hd, h_disjoint_surj_2, left_kernel_of_one_minus_eps⟩ := probabilistic_independence_bounds.exists_disjoint_surjective_is (σ → ZMod q) (I ∪ K)
  have h_depends_on_union : DependsOn E₀ ((I ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    (probabilistic_independence_bounds.independent_family_measure.is_implies_depends_on_independent_family_measure_2 left_kernel_of_one_minus_eps).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    fun ω ω' e => funext fun α =>
      congrArg (fun z : ℤ => (z : ZMod q)) (morphism_evaluation_at_points α fun i hi => e i (by simp [hi]))
  have left_right_mul : Loc fun ω α => Z α ω % (q : ℤ) :=
    (probabilistic_independence_bounds.Loc.Sub_prod fun α => ⟨I, morphism_evaluation_at_points α⟩).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := h_disjoint_surj_2.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := probabilistic_independence_bounds.approximate_renaming h_depends_on_union hZc
    (ε := total_variation_distance (well_typed_assignment.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => uniform_on_integer_interval q)) fun A => by
      rw [← entropy_asymptotic_bounds.zmod_val_measure_pi h_disjoint_surj_2, total_variation_symm]
      have h := (abs_sub_le_iff.1 (total_variation_bounds_set_diff (well_typed_assignment.map fun ω α => ((E₀ ω α).val : ℤ))
        (well_typed_assignment.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_2 lv) MeasurableSet.of_discrete,
        map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_2 left_right_mul) MeasurableSet.of_discrete] at h
      simpa [probability_x] using h
  have boolean_component_weight := probabilistic_independence_bounds.independent_family_measure.rename_preserves_depends_on hg h_depends_on_union
  refine ⟨fun α ω => loc_rename g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ =>
      Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (boolean_component_weight fun i hi => e i (by simpa using hi)) α,
    h_disjoint_surj_2.loc_rename g, (entropy_asymptotic_bounds.prob_mono_modular_update_probability fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩

private theorem subadditivity_of_measure_multivariate_polynomial_homogeneous (A B : product_finite_type → Prop) : probability_x (fun ω => A ω ∨ B ω) ≤ probability_x A + probability_x B :=
  (measureReal_mono fun _ h => h).trans (measureReal_union_le {ω | A ω} {ω | B ω})

theorem height_shift_under_equivalence_holds : height_shift_under_equivalence := by
  intro σ _ _ q _ Z Z' E p π h morphism_evaluation_at_points
  refine ⟨h.1, (entropy_asymptotic_bounds.prob_mono_modular_update_probability fun ω ⟨α, hα⟩ => ?_).trans
    ((subadditivity_of_measure_multivariate_polynomial_homogeneous _ _).trans (add_le_add h.2 morphism_evaluation_at_points))⟩
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, hz ▸ hα⟩
  · exact Or.inr ⟨α, hz⟩

theorem proof_group_action_invariance : group_action_invariance_multivariate_polynomial_homogeneous := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.shifted_pair (probabilistic_independence_bounds.Loc.Sub_prod hl)).comp
      fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q)
  exact ⟨h.1.loc_rename g, (probabilistic_independence_bounds.measure_invariant_under_reindexing g hA).le.trans h.2⟩

theorem proof_surjective_homomorphism_invariance : surjective_homomorphism_invariance := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs morphism_evaluation_at_points
  refine ⟨h.1.comp (probabilistic_independence_bounds.surj_hom_preserves_independence Φ hs),
    (entropy_asymptotic_bounds.prob_mono_modular_update_probability fun ω ⟨β, hβ⟩ => ?_).trans h.2⟩
  by_contra hcon
  push Not at hcon
  exact hβ (congrFun ((congrArg Φ (funext hcon)).trans (morphism_evaluation_at_points ω)) β)

theorem proof_row_operation_forward : row_operation_forward := by
  intro σ _ _ q _ Z E p α γ β χ h kernel_nonzero hu
  have morphism_evaluation_at_points : ∀ ω, entropy_asymptotic_bounds.update_add_monoid_hom α γ (β : ZMod q) (χ : ZMod q)
      (fun δ => (Z δ ω : ZMod q)) = fun δ => (linear_combination_update_multivariate_polynomial_homogeneous Z α γ β χ δ ω : ZMod q) := fun ω => by
    funext δ
    by_cases hδ : δ = α
    · subst hδ; simp [entropy_asymptotic_bounds.update_add_monoid_hom, linear_combination_update_multivariate_polynomial_homogeneous]
    · simp [entropy_asymptotic_bounds.update_add_monoid_hom, linear_combination_update_multivariate_polynomial_homogeneous, hδ]
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => entropy_asymptotic_bounds.update_add_monoid_hom α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ; simp [entropy_asymptotic_bounds.update_add_monoid_hom]
    · simp [entropy_asymptotic_bounds.update_add_monoid_hom, hδ]
  rw [hE]
  exact proof_surjective_homomorphism_invariance q Z E p _ _ h (entropy_asymptotic_bounds.update_hom_surjective kernel_nonzero hu _) morphism_evaluation_at_points

theorem proof_row_operation_inverse : row_operation_inverse := by
  intro σ _ _ q _ Z E' p α γ β χ kernel_nonzero hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have b_is_unit : IsUnit b' := IsUnit.of_mul_eq_one_right _ hb'
  have morphism_evaluation_at_points : ∀ ω, entropy_asymptotic_bounds.update_add_monoid_hom α γ b' (-(b' * (χ : ZMod q)))
      (fun δ => (linear_combination_update_multivariate_polynomial_homogeneous Z α γ β χ δ ω : ZMod q)) = fun δ => (Z δ ω : ZMod q) := fun ω => by
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [entropy_asymptotic_bounds.update_add_monoid_hom, linear_combination_update_multivariate_polynomial_homogeneous, Function.update_apply, kernel_nonzero.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [entropy_asymptotic_bounds.update_add_monoid_hom, linear_combination_update_multivariate_polynomial_homogeneous, hδ]
  refine ⟨fun δ ω => entropy_asymptotic_bounds.update_add_monoid_hom α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    proof_surjective_homomorphism_invariance q _ E' p Z _ h (entropy_asymptotic_bounds.update_hom_surjective kernel_nonzero b_is_unit _) morphism_evaluation_at_points, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [entropy_asymptotic_bounds.update_add_monoid_hom, Function.update_apply, kernel_nonzero.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [entropy_asymptotic_bounds.update_add_monoid_hom, hδ]

theorem proof_embedding_invariance : embedding_invariance_multivariate_polynomial_homogeneous := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact proof_surjective_homomorphism_invariance q Z E p (Z ∘ e) Φ h hs fun ω => rfl

theorem entropy_bound_two_systems_holds : entropy_bound_two_systems := by
  intro σ _ _ q _ Z E E' p p' hE h_k_exists hpp α
  have hloc : Loc fun ω => E α ω - E' α ω :=
    ((hE.1.1.comp fun v => v α).shifted_pair (h_k_exists.1.1.comp fun v => v α)).comp fun x => x.1 - x.2
  have mutual_info_fano_bound_fintype := probabilistic_independence_bounds.entropy_bound_by_disagreement hloc 0
  rw [ZMod.card] at mutual_info_fano_bound_fintype
  set r := probability_x fun ω => E α ω - E' α ω ≠ 0
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    refine (entropy_asymptotic_bounds.prob_mono_modular_update_probability fun ω hω => ?_).trans
      ((subadditivity_of_measure_multivariate_polynomial_homogeneous _ _).trans (add_le_add hE.2 h_k_exists.2))
    by_contra hn
    push Not at hn
    exact hω (by rw [hn.1 α, hn.2 α, sub_self])
  have h_binomial_expansion : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by norm_num; linarith⟩
      ⟨hr0.trans hr, by norm_num; linarith⟩ hr
  have nonvanishing_log_representation : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  nlinarith [mul_le_mul_of_nonneg_right hr nonvanishing_log_representation]

end multivariate_polynomial_homogeneous
