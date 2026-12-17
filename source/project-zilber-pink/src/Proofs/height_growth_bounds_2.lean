import Proofs.good_triples_height
import Proofs.davenport_germ_derivatives
import Proofs.normalized_height_bounds
import Proofs.transcendence_height_approximation
set_option autoImplicit false
noncomputable section
namespace good_triples_height.H
open Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra Filter Topology
open MvPolynomial (aeval pderiv X rename)
open approximation_growth_bounds (growth_param_conditions E iterated_power_tower_bounded_height_finiteness)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions ht normalized_log_discriminant_height_bounds_and_theta_series_approximation p_adic_condition scaling_factor_existence family_of_points seminorm_structure local_section_membership_in_twisted toroidal_decomposition_data poly_size_bound coercion_difference two_pow_d_le_D)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K (shifted_lattice_map sum_preserves_S twisted_discriminant triple_y_one_one_y_inv)

def sqrt_trace_subharmonic {σ : Type} (N : ℕ) (f : MvPolynomial σ ℚ) : Prop :=
  ∃ P : MvPolynomial σ ℤ, MvPolynomial.map (Int.castRingHom ℚ) P = 2 ^ N * f ∧ linear_recurrence_and_polynomial_bounds.integer_matrix_properties P N (4 ^ N)
section
variable {ι K : Type} [Fintype ι] [Field K] [CharZero K]
def respects_quadratic_scaling (N : ℕ) (x : ι → K) : Set (MvPolynomial ι ℚ) := {f | sqrt_trace_subharmonic N f ∧ aeval x f = 0}
def dvd_map (y v : ι → K) (f : MvPolynomial ι ℚ) : K := ∑ l, v l * aeval y (pderiv l f)
def hypotheses_structure_linearization_hypotheses (𝓡 : Set (MvPolynomial ι ℚ)) (c : Finset ι) (y : ι → K) : Submodule K (ι → K) where
  carrier := {v | (∀ i ∈ c, v i = 0) ∧ ∀ f ∈ 𝓡, dvd_map y v f = 0}
  add_mem' a b := ⟨fun i h => by rw [Pi.add_apply, a.1 i h, b.1 i h, add_zero], fun f h => by
    rw [← add_zero (0 : K)]
    refine Eq.trans ?_ (congrArg₂ (· + ·) (a.2 f h) (b.2 f h))
    simp only [dvd_map, Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun f _ => by simp [dvd_map]⟩
  smul_mem' r v a := ⟨fun i h => by rw [Pi.smul_apply, a.1 i h, smul_zero], fun f h => by
    rw [← mul_zero r, ← a.2 f h]
    simp only [dvd_map, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]⟩
abbrev growth_bounds_and_global_properties (N : ℕ) (x : ι → K) (c : Finset ι) : Submodule K (ι → K) := hypotheses_structure_linearization_hypotheses (respects_quadratic_scaling N x) c x
structure main_structure_graded_algebra_evaluation_complex (x : ι → K) (c b : Finset ι) (σ Z : ℕ) (I : Finset ι) (p : ι → MvPolynomial (Option I) ℤ) : Prop where
  ind : linear_recurrence_and_polynomial_bounds.Indep (fun i : I => x i) Z
  sz : ∀ j, linear_recurrence_and_polynomial_bounds.integer_matrix_properties (p j) σ (2 ^ σ)
  root : ∀ j, aeval (fun o : Option I => o.elim (x j) fun i => x i) (p j) = 0 ∧
    aeval (fun o : Option I => o.elim (x j) fun i => x i) (pderiv none (p j)) ≠ 0
  bas : ∀ i : I, p i = X none - X (some i)
  flag : ∀ j (i : I), (j ∈ c ∧ i.1 ∉ c) ∨ (j ∈ b ∧ i.1 ∉ b) → pderiv (some i) (p j) = 0
end
section
variable {ι : Type} [Fintype ι] {k : vector_field_and_frame_conditions}
def unit_conjugate (x : ι → k) : ι → ℂ := fun i => x i
def analytic_deformation_property (N : ℕ) (x : ι → k) (c : Finset ι) (v : ι → k) : Prop := ∃ y : ℂ → ι → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = unit_conjugate x ∧
  HasDerivAt y (unit_conjugate v) 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i ∈ c, y s i = x i) ∧ ∀ f ∈ respects_quadratic_scaling N x, aeval (y s) f = 0
def analytic_local_parametrization (N : ℕ) (x : ι → k) (c : Finset ι) : Prop := (∀ v ∈ growth_bounds_and_global_properties N x c, analytic_deformation_property N x c v) ∧ ∃ 𝓕 : Filter (ι → ℂ),
  pure (unit_conjugate x) ≤ 𝓕 ∧ 𝓕 ≤ 𝓝 (unit_conjugate x) ∧ (∀ᶠ y in 𝓕, (∀ f ∈ respects_quadratic_scaling N x, aeval y f = 0) ∧
    Module.finrank k (growth_bounds_and_global_properties N x c) ≤ Module.finrank ℂ (hypotheses_structure_linearization_hypotheses (respects_quadratic_scaling N x) c y)) ∧
  ∀ f : MvPolynomial ι ℚ, (∀ᶠ y in 𝓕, aeval y f = 0) → ∀ᶠ y in 𝓕, ∀ v ∈ hypotheses_structure_linearization_hypotheses (respects_quadratic_scaling N x) c y, dvd_map y v f = 0
variable [NumberField k]
def has_transition (x : ι → k) (c : Finset ι) : ℝ := ∑ i ∈ c, recursive_sequence_def (x i)
def valuation_bound_condition_height_growth_bounds_2 (N : ℕ) (x : ι → k) (c : Finset ι) (option_condition : ValuationSubring ℂ → Prop) (Y : ℝ) : Prop :=
  ∀ (ν τ : Type) [Fintype ν] [Fintype τ] (ρ a n : ℕ) (m : ν → ι) (d : Fin ρ → ι → k) (theta_log_map : ν → Bool) (t : τ → k) (y y' : k),
    0 < a → ρ = Module.finrank k (growth_bounds_and_global_properties N x c) → (∀ i, d i ∈ growth_bounds_and_global_properties N x c) → y' ≠ 0 →
    (∀ v : AbsoluteValue k ℝ, ∃ Q : Set ν, (∀ j ∈ Q, theta_log_map j = true → x (m j) ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
        (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ option_condition O → v (x (m j)) = 1) ∧ ∀ E R, ultrametric_bounded_ultrametric_germ_davenport v E → (∀ z, v (t z) ≤ E) → 0 ≤ R →
        decision_tree_structure v (scaled_matrix_entry theta_log_map (x ∘ m) fun i j => d i (m j)) (conditional_weight_sq v theta_log_map (x ∘ m)) Q R → v y ≤ E ^ n * R ^ a ∧ v y' ≤ E ^ n * R ^ a) →
      recursive_sequence_def (y / y') ≤ a * Y + n * (ht t + 1)
structure hypothesis_structure_nonzero_weights (N : ℕ) (x : ι → k) (c : Finset ι) (option_condition : ValuationSubring ℂ → Prop) (Y : ℝ) : Prop where
  congruence_lifting_main_result : analytic_local_parametrization N x c
  fr : valuation_bound_condition_height_growth_bounds_2 N x c option_condition Y
  zero : growth_bounds_and_global_properties N x c = ⊥ → ht x ≤ iterated_power_tower_bounded_height_finiteness 5 N * Y
end
structure is_doubling_weight (G : ℕ → ℕ) : Prop where
  mono : Monotone G
  iterated_power_tower_bounded_height_finiteness : ∀ X, iterated_power_tower_bounded_height_finiteness 9 X ≤ G X
def number_field_height_bound_height_growth_bounds_2 (G : ℕ → ℕ) : Prop := ∀ (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (Z : ℕ), growth_param_conditions Z → Fintype.card (σ ⊕ ν) ≤ Z → (∀ i, linear_recurrence_and_polynomial_bounds.integer_matrix_properties (ρ i) Z (2 ^ Z)) →
  ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), shifted_lattice_map ρ x v → linear_recurrence_and_polynomial_bounds.Indep (x ∘ .inl) (G Z) →
    ∀ (a : NumberField.InfinitePlace F → σ → (σ ⊕ ν) × Fin 3) (b : NumberField.FinitePlace F → σ → (σ ⊕ ν) × Fin 3),
      (∀ w, twisted_discriminant x v (a w) ≠ 0) → (∀ w, twisted_discriminant x v (b w) ≠ 0) →
      sum_preserves_S (twisted_discriminant x v) (fun I s => triple_y_one_one_y_inv (x (I s).1) (I s).2) a b ≤ (∑ l, Height.logHeight₁ (x l)) / Z + Module.finrank ℚ F *
        (G Z * (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F + Module.finrank ℚ F))

def bounded_degree_algebraic_closure : Prop := ∀ (σ : Type) (a b : ℕ) (f f' : MvPolynomial σ ℚ), (sqrt_trace_subharmonic a f → a ≤ b → sqrt_trace_subharmonic b f) ∧
  (sqrt_trace_subharmonic a f → sqrt_trace_subharmonic b f' → sqrt_trace_subharmonic (a + b) (f * f')) ∧ (sqrt_trace_subharmonic a f → sqrt_trace_subharmonic a f' → sqrt_trace_subharmonic (a + 1) (f + f') ∧ sqrt_trace_subharmonic (a + 1) (f - f')) ∧
  (∀ i, sqrt_trace_subharmonic 1 (X i : MvPolynomial σ ℚ) ∧ (sqrt_trace_subharmonic a f → sqrt_trace_subharmonic (2 * a) (pderiv i f))) ∧
  (∀ n : ℤ, n.natAbs ≤ a → sqrt_trace_subharmonic a (n : MvPolynomial σ ℚ)) ∧ sqrt_trace_subharmonic 1 (MvPolynomial.C 2⁻¹ : MvPolynomial σ ℚ) ∧
  (∀ (τ : Type) (e : σ → τ), sqrt_trace_subharmonic a f → sqrt_trace_subharmonic a (rename e f)) ∧
  (∀ (κ : Type) (t : Finset κ) (F : κ → MvPolynomial σ ℚ), (∀ i ∈ t, sqrt_trace_subharmonic a (F i)) → sqrt_trace_subharmonic (a + t.card) (∑ i ∈ t, F i) ∧
    sqrt_trace_subharmonic (a * t.card) (∏ i ∈ t, F i)) ∧
  ∀ P : MvPolynomial σ ℤ, linear_recurrence_and_polynomial_bounds.integer_matrix_properties P a (2 ^ a) → sqrt_trace_subharmonic a (MvPolynomial.map (Int.castRingHom ℚ) P)
def submodule_transfer_property : Prop := ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (k : vector_field_and_frame_conditions) (x : ι → k) (x' : ι' → k) (c : Finset ι) (c' : Finset ι')
  (N N' : ℕ), (∀ v, analytic_deformation_property N x c v → v ∈ growth_bounds_and_global_properties N x c) ∧
  (∀ (κ : Type) [Fintype κ] (m : κ → ι) (n : κ → ℤ), ∑ i, (n i).natAbs < N → (∀ i, x (m i) ≠ 0) → ∏ i, x (m i) ^ n i = 1 →
    ∀ v ∈ growth_bounds_and_global_properties N x c, ∑ i, n i * ((x (m i))⁻¹ * v (m i)) = 0) ∧
  ∀ e : ι → ι', x' ∘ e = x → (∀ i ∈ c, e i ∈ c') → N ≤ N' → (∀ v ∈ growth_bounds_and_global_properties N' x' c', v ∘ e ∈ growth_bounds_and_global_properties N x c) ∧
    (∀ v, analytic_deformation_property N' x' c' v → analytic_deformation_property N x c (v ∘ e)) ∧ ∀ e' : ι → ι', x' ∘ e' ∈ growth_bounds_and_global_properties N x c → 2 * N + 1 + Fintype.card ι ≤ N' →
      ∀ v ∈ growth_bounds_and_global_properties N' x' c', v ∘ e = 0 → v ∘ e' ∈ growth_bounds_and_global_properties N x c
def iterative_auxiliary_existence : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (x : ι → K) (c b : Finset ι) (f : ℕ → ℕ) (s : ℕ),
  growth_param_conditions s → c ⊆ b → (∀ n, iterated_power_tower_bounded_height_finiteness 3 n ≤ f n) → ∃ i ≤ 2 ^ Fintype.card ι, ∃ I p, main_structure_graded_algebra_evaluation_complex x c b (iterated_power_tower_bounded_height_finiteness 1 (f^[i] s)) (f^[i + 1] s) I p
def transcendence_existence_prop : Prop := ∀ (ι : Type) [Fintype ι] (k : vector_field_and_frame_conditions) (x : ι → k) c b (σ Z : ℕ) I p, growth_param_conditions σ → Fintype.card ι ≤ σ →
  iterated_power_tower_bounded_height_finiteness 6 σ ≤ Z → main_structure_graded_algebra_evaluation_complex x c b σ Z I p → ∃ η : (I → ℂ) → ι → ℂ, AnalyticAt ℂ η (fun i => x i) ∧ η (fun i => x i) = unit_conjugate x ∧
    ∀ᶠ t in 𝓝 fun i : I => (x i : ℂ), (∀ i : I, η t i = t i) ∧ ∀ f ∈ respects_quadratic_scaling σ x, aeval (η t) f = 0
def congruence_lifting_property : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (k : vector_field_and_frame_conditions) (x : ι → k) c b (σ Z : ℕ) I p, growth_param_conditions σ →
  Fintype.card ι ≤ σ → iterated_power_tower_bounded_height_finiteness 6 σ ≤ Z → main_structure_graded_algebra_evaluation_complex x c b σ Z I p → analytic_local_parametrization σ x c ∧ Module.finrank k (growth_bounds_and_global_properties σ x c) = (I \ c).card ∧
    (∀ v ∈ growth_bounds_and_global_properties σ x ∅, (∀ i ∈ I, v i = 0) → v = 0) ∧ ∀ a ∈ I, ∃ v ∈ growth_bounds_and_global_properties σ x ∅, (∀ i ∈ I, v i = if i = a then 1 else 0) ∧
      (a ∉ c → ∀ i ∈ c, v i = 0) ∧ (a ∉ b → ∀ i ∈ b, v i = 0)
def height_bound_from_auxiliary_height_growth_bounds_2 : Prop := ∀ (ι : Type) [Fintype ι] (k : vector_field_and_frame_conditions) [NumberField k] (x : ι → k) c b (σ Z : ℕ) I p, growth_param_conditions σ →
  Fintype.card ι ≤ σ → main_structure_graded_algebra_evaluation_complex x c b σ Z I p → ht x ≤ iterated_power_tower_bounded_height_finiteness 4 σ * (has_transition x I + 1)
def height_bound_with_growth_function_height_growth_bounds_2 : Prop := ∀ G, is_doubling_weight G → number_field_height_bound_height_growth_bounds_2 G → ∀ (ι : Type) [Fintype ι] (k : vector_field_and_frame_conditions) [NumberField k] (x : ι → k) c b (σ Z : ℕ) I p option_condition
  (t : ℝ), growth_param_conditions σ → 2 * Fintype.card ι ≤ σ → σ ≤ Z → main_structure_graded_algebra_evaluation_complex x c b σ (G Z) I p → p_adic_condition k option_condition t →
    valuation_bound_condition_height_growth_bounds_2 σ x c option_condition (2 * ht x / Z + G Z * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + Module.finrank ℚ k) + t + 2 * has_transition x c + σ)
def iterated_growth_height_bound : Prop := ∀ G, is_doubling_weight G → number_field_height_bound_height_growth_bounds_2 G → ∀ (ι : Type) [Fintype ι] (k : vector_field_and_frame_conditions) [NumberField k] (x : ι → k) (c b : Finset ι)
  (s n K : ℕ) option_condition (t h : ℝ), growth_param_conditions s → Fintype.card ι ≤ n → n ≤ s → c ⊆ b → p_adic_condition k option_condition t → has_transition x b ≤ h + has_transition x c →
  (∀ v ∈ growth_bounds_and_global_properties s x c, (∀ i ∈ b, v i = 0) → v = 0) →
  (∀ σ (Y : ℝ), s ≤ σ → has_transition x c + (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + Module.finrank ℚ k) ≤ Y → hypothesis_structure_nonzero_weights σ x c option_condition Y → h ≤ G^[K] σ * Y) →
    h ≤ G^[(K + 7) * (2 ^ n + 1)] s * (has_transition x c + (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + Module.finrank ℚ k))
def bounded_set_finiteness : Prop := ∀ (ι ι' ν : Type) [Fintype ι] [Fintype ι'] [Fintype ν] (k : vector_field_and_frame_conditions) (x : ι → k) (x' : ι' → k) (c : Finset ι)
  (c' : Finset ι') (N N' : ℕ) (e e' : ι → ι') (m : ν → ι') (𝒟 : ν → MvPolynomial ν ℚ), analytic_local_parametrization N' x' c' → x' ∘ e = x →
  (∀ i ∈ c, e i ∈ c') → x' ∘ e' ∈ growth_bounds_and_global_properties N x c → 2 * N + 2 + Fintype.card ι ≤ N' → (∀ v ∈ growth_bounds_and_global_properties N' x' c', v ∘ e = 0 → v = 0) →
  Module.finrank k (growth_bounds_and_global_properties N x c) ≤ Module.finrank k (growth_bounds_and_global_properties N' x' c') →
  (∀ j, (m j ∈ c' ∧ 𝒟 j = 0) ∨ ∃ i, m j = e i ∧ sqrt_trace_subharmonic N (𝒟 j) ∧ x' (e' i) = aeval (x' ∘ m) (𝒟 j)) →
  ∀ z : ℂ → ν → ℂ, z 0 = unit_conjugate (x' ∘ m) → (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt z (fun j => aeval (z s) (𝒟 j)) s) →
    ∀ f ∈ respects_quadratic_scaling N (x' ∘ m), ∀ᶠ s in 𝓝 (0 : ℂ), aeval (z s) f = 0
def absolute_value_polynomial_bound : Prop := ∀ (σ k : Type) [Fintype σ] [Field k] [CharZero k] (v : AbsoluteValue k ℝ) (E : ℝ) (N : ℕ) (x : σ → k) f,
  growth_param_conditions N → Fintype.card σ ≤ N → sqrt_trace_subharmonic N f → ultrametric_bounded_ultrametric_germ_davenport v E → v 2⁻¹ ≤ E → (∀ i, v (x i) ≤ E) → v (aeval x f) ≤ E ^ iterated_power_tower_bounded_height_finiteness 3 N
def p_henselian_polynomial_root_lifting : Prop := ∀ (F : Type) [Field F] (S : Set F) (ρ a : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (Ω : α → Fin ρ → F) (l : β → Fin ρ → F), (Matrix.of Ω).rank = a → (Matrix.of (Sum.elim Ω l)).rank = ρ → 0 < ρ →
  (∀ I I' : Fin ρ → α ⊕ β, (∀ j, ((I j).isLeft = true ↔ (j : ℕ) < a) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < a)) →
    (Matrix.of fun j => Sum.elim Ω l (I j)).det / (Matrix.of fun j => Sum.elim Ω l (I' j)).det ∈ S) →
  (∃ x : Fin ρ → F, x ≠ 0 ∧ (∀ b, Ω b ⬝ᵥ x = 0) ∧ ∀ b, l b ⬝ᵥ x ∈ S) ∨ ∃ (Y : Matrix (Fin ρ) (Fin ρ) F) (I : Fin ρ → α),
    Matrix.of (fun j => Ω (I j)) * Y = 1 ∧ ∀ b j, (Matrix.of Ω * Y) b j ∈ S

def derivative_ideal_existence : Prop := ∀ g M R, 4 ∣ M → 0 < M → growth_param_conditions R → g ≤ R → M ≤ R → ∀ (Z : Set (separating_model_data g M)) (c₀ : separating_model_data g M),
  ∃ (𝒟 : separating_model_data g M → separating_model_data g M → separating_model_data g M → bounded_by_power_of_scheme g M) (W : separating_model_data g M → bounded_by_power_of_scheme g M), (∀ c, sqrt_trace_subharmonic (iterated_power_tower_bounded_height_finiteness 5 R) (W c) ∧ ∀ a b, sqrt_trace_subharmonic (iterated_power_tower_bounded_height_finiteness 5 R) (𝒟 c a b)) ∧
    ∀ τ ∈ symm_implies g, {c | rational_theta_series M τ c = 0} = Z → c₀ ∉ Z → valuation_order_structure τ c₀ 𝒟 W
def coefficient_matrix_bound : Prop := ∀ g M R, 4 ∣ M → 0 < M → growth_param_conditions R → g ≤ R → M ≤ R → ∀ τ ∈ symm_implies g, ∀ (k : vector_field_and_frame_conditions) (c₀ c₁ : separating_model_data g M)
  (z : Fin g → ℂ) (u x : separating_model_data g M → k) (v : AbsoluteValue k ℝ) (E : ℝ), height_bounds_and_theta_series_approximation.epsilon_M M ∈ k → rational_theta_series M τ c₀ ≠ 0 → poly_size_bound M τ c₁ z ≠ 0 →
  ultrametric_bounded_ultrametric_germ_davenport v E → v 2⁻¹ ≤ E → (∀ c, (u c : ℂ) = growth_factor_growth_sequence_moments M c₀ τ c ∧ (x c : ℂ) = poly_size_bound M τ c z / poly_size_bound M τ c₁ z ∧ v (x c) ≤ 1 ∧
    v (u c) ≤ E ∧ v (u c)⁻¹ ≤ E) → ∃ A : separating_model_data g M → separating_model_data g M → k, (∀ b c, v (A b c) ≤ E ^ iterated_power_tower_bounded_height_finiteness 5 R) ∧
      ∀ w b, coercion_difference M τ c₀ 0 w b = ∑ c, (A b c : ℂ) * coercion_difference M τ c₁ z w c
def symmetric_determinant_vanishing : Prop := ∀ g M, OpSubgroupStructure 7 g M → ∀ r R, size_bound_condition_good_triples_height g r M R → ∀ T ∈ extended_siegel_domain g r, ∀ (c₀ : optional_ordered_pair r → separating_model_data g M) (k : vector_field_and_frame_conditions)
  (x v : Option (coefficient_sum_type g r M) → k) (c : Finset (Option (coefficient_sum_type g r M))), (∀ o, theta_series_lie_algebra.co M T (o, c₀ o) ≠ 0) → (x none : ℂ) = height_bounds_and_theta_series_approximation.epsilon_M M →
  (∀ p, (x (some p) : ℂ) = theta_series_lie_algebra.co M T p / theta_series_lie_algebra.co M T (p.1, c₀ p.1)) → none ∈ c → (∀ a, some (none, a) ∈ c) →
  analytic_deformation_property (E 10 R) x c v → ∃ Δ : triplet_structure (g + r), Δ.IsSymm ∧ delta_i Δ = 0 ∧
    ∀ p, (v (some p) : ℂ) = coercion_difference M (delta_i T) (c₀ p.1) (cross_block_apply T p.1) (cross_block_apply Δ p.1) p.2
def integer_vector_existence_bijection : Prop := ∀ r R (𝔲 : theta_series_lie_algebra.Sub r) (s : Finset (height_bounds_and_theta_series_approximation.algebraic_structure_data_centralizer_adjoin_approximation r)), growth_param_conditions R → r ≤ R → bounded_rational_submodule 𝔲 R →
  Function.Bijective (fun (S : 𝔲) (m : s) => height_bounds_and_theta_series_approximation.mod_p_map S.1 m.1) → ∃ (n : ℤ) (e : height_bounds_and_theta_series_approximation.algebraic_structure_data_centralizer_adjoin_approximation r → optional_ordered_pair r → ℤ), n ≠ 0 ∧ n.natAbs ≤ iterated_power_tower_bounded_height_finiteness 5 R ∧
    (∀ μ, eigenvector_equation 𝔲 (e μ) ∧ (∀ o, (e μ o).natAbs ≤ iterated_power_tower_bounded_height_finiteness 5 R) ∧ ∀ μ' ∉ s, e μ (some μ') = if μ' = μ then n else 0) ∧
    ∀ χ, eigenvector_equation 𝔲 χ → (∀ μ ∉ s, χ (some μ) = 0) → χ = 0
def polynomial_substitution_consistency : Prop := ∀ g r M (𝔲 : theta_series_lie_algebra.Sub r) (D : cell_lifting_data g r M 𝔲) R, growth_param_conditions R → parameter_size_constraints_complexity_degree_bounds D R → ∀ μ (𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ))
  (c₀ : optional_ordered_pair r → separating_model_data g M), valuation_matrix_data R 𝒢 → ∃ e : Fin D.n → optional_ordered_pair r → ℤ, (∀ i, eigenvector_equation 𝔲 (e i) ∧ ∀ o, (e i o).natAbs ≤ R) ∧
    ∀ a : Fin μ → ℂ, ∀ T ∈ approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a, (∀ o, theta_series_lie_algebra.co M T (o, c₀ o) ≠ 0) → ∀ (Δ : triplet_structure (g + r)) (S : triplet_structure r),
      Δ.IsSymm → delta_i Δ = 0 → S.IsSymm → local_section_membership_in_twisted 𝔲 (approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a) T →
      (∀ f ∈ respects_quadratic_scaling (iterated_power_tower_bounded_height_finiteness 2 R) (Sum.elim a (combined_gauge_map c₀ e T)), ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim a (combined_gauge_map c₀ e (perturbed_matrix T Δ S s))) f = 0) →
      ∀ (X : Type) (e' : X → optional_ordered_pair r → ℤ), (∀ χ, eigenvector_equation 𝔲 (e' χ)) → ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), combined_gauge_map c₀ e' (perturbed_matrix T Δ S s) j = combined_gauge_map c₀ e' T j
def height_bound_algebraic_values : Prop := ∀ g M, OpSubgroupStructure 7 g M → ∀ R, size_bound_condition_good_triples_height g 0 M R → ∀ τ ∈ symm_implies g, ∀ (k : vector_field_and_frame_conditions) [NumberField k] (y : separating_model_data g M × separating_model_data g M → k),
  height_bounds_and_theta_series_approximation.epsilon_M M ∈ k → (∀ c, (y c : ℂ) = scaling_factor_existence (rational_theta_series M τ) c) → ht y ≤ E 20 R * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + Module.finrank ℚ k)
def product_in_number_field : Prop := universal_property_scheme_good_triples_height 7 fun g r M 𝔲 D _ => ∀ T ∈ extended_siegel_domain g r, ∀ (k : vector_field_and_frame_conditions) (e : coefficient_sum_type g r M → ℤ), height_bounds_and_theta_series_approximation.epsilon_M M ∈ k →
  (∀ i, scaling_factor_existence (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (height_bounds_and_theta_series_approximation.mod_p_map S) = 0) → ∏ j, theta_series_lie_algebra.co M T j ^ e j ∈ k

end good_triples_height.H
