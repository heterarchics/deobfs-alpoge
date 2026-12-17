import Proofs.ackermann_dual_conjecture
import Proofs.abelian_variety_equiv
import Proofs.ackermann_bound_prop

namespace abelian_variety_computability

open NumberField Module proper_integral_group_scheme bounded_height_framework_2.gaussian_theta_transformations.Dual bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds CategoryTheory AlgebraicGeometry

def proper_integral_group_scheme.integral_structure_to {K : Type} [Field K] (A : proper_integral_group_scheme K) : bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme K :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

def density_property_definition (c : ℕ → ℕ → ℕ) (p : ∀ (K : Type) [Field K] [NumberField K] (A : bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme K),
    bounded_height_framework_2.gaussian_theta_transformations.transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin A.dim → ℝ → Prop) : Prop :=
  universal_quantifier_over_fields c fun {K _ A} P q C => A.topological_krull_dim_nat_ramification_uniformization ≠ 0 → IsDense (rational_submodule_of_morphism P) →
    ∀ m : bounded_height_framework_2.gaussian_theta_transformations.transcendence_basis_data_gaussian_theta_transformations K A.integral_structure_to.function_field_adjoin A.integral_structure_to.dim, m.analytic_extension_into_cone →
      ∃ H ≤ C * (1 + Real.log |(discr K : ℝ)|) * q, p K A.integral_structure_to m H

theorem proper_integral_group_scheme.ramification_condition_ramification_uniformization.integral_structure_to {K : intermediate_field_Q_abelian_variety_classification} [NumberField K] {A : proper_integral_group_scheme K} {w} (h : A.ramification_condition_ramification_uniformization w) :
    A.integral_structure_to.galois_triviality_on_torsion w := fun γ hγ ⟨p, _, e, a, b⟩ n P hn o =>
  Additive.toMul.injective (Over.OverMorphism.ext
    ((((feasible_set_def.1 K).2 A).2.1 w).1 h p e { γ with commutes' := hγ } n P.toMul a b hn o))

theorem density_property_modified_c {c : ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ} {p} (option_condition : dense_orbit_prime_bound c) (h : dual_height_bound_scheme C p)
    {c' : ℕ → ℕ → ℕ} (e : ∀ g d, c' g d = (g + 1 + C g 0 d) * c g d) : density_property_definition c' p := by
  obtain rfl : c' = _ := funext₂ e
  intro K _ A m X P q hq g₀ dense f hf
  obtain ⟨S, good, sum⟩ := option_condition K A m X P q hq g₀ dense
  refine ⟨_, ?_, h 0 K A.integral_structure_to S (fun w hw => (good w hw).integral_structure_to) f hf⟩
  change (A.topological_krull_dim_nat_ramification_uniformization / 2 + _ : ℝ) * _ + C A.topological_krull_dim_nat_ramification_uniformization 0 _ ≤ _
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have le := div_le_self (add_nonneg s₀ D₀) d₁
  have low := div_nonneg (add_nonneg s₀ D₀) (zero_le_one.trans d₁)
  push_cast
  generalize (_ + Real.log _) / (finrank ℚ K : ℝ) = t at le low
  generalize ∑ w ∈ S, Real.log _ = s at s₀ sum le
  generalize Real.log _ = D at D₀ le
  have g₁ := Nat.cast_nonneg (α := ℝ) A.topological_krull_dim_nat_ramification_uniformization
  have C₀ := Nat.cast_nonneg (α := ℝ) (C A.topological_krull_dim_nat_ramification_uniformization 0 (finrank ℚ K))
  have key : 1 + t ≤ (1 + D) * (c A.topological_krull_dim_nat_ramification_uniformization (finrank ℚ K) * q) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key (add_nonneg (add_nonneg g₁ zero_le_one) C₀)]

def bounding_function_g_d (g d : ℕ) : ℕ := (g + 1 + _root_.ack 28 (g + d + 5)) * _root_.ack 9 (g + d + 5)

def conjecture_ring_integers_statement : Prop := density_property_definition bounding_function_g_d fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme L') [Algebra A.function_field_adjoin A'.function_field_adjoin],
    bounded_height_framework_2.gaussian_theta_transformations.commuting_square_compatible (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.function_field_adjoin A'.function_field_adjoin) →
      ∀ 𝒩 : smooth_model_structure A' (𝓞 L'), 𝒩.unique_extension_property_neron_model_extension_sets ∨ IsProper 𝒩.hom →
        height_bound_condition_smooth_frame_approximation_height_bounds m (𝒩.annihilator_set (m.canonical_kahler_generator L' A'.function_field_adjoin)) H

def conjecture_degree_bound_statement : Prop :=
  density_property_definition bounding_function_g_d fun K _ _ _ m H => m.adjusted_height ≤ ((finrank ℚ K * H : ℝ) : EReal)

theorem ackermann9_bound_prop.E_element_sum_zero (h : ackermann9_bound_prop) : conjecture_ring_integers_statement ∧ conjecture_degree_bound_statement :=
  ⟨density_property_modified_c h.2.2.1 bounded_height_framework_2.recursive_bound_theorems.dual_height_bound_instances.ackermann_bound_via_extension_instance fun _ _ => by rw [bounding_function_g_d, add_zero],
    density_property_modified_c h.2.2.1 bounded_height_framework_2.recursive_bound_theorems.dual_height_bound_instances.ackermann_bound_linear_in_height_instance fun _ _ => by rw [bounding_function_g_d, add_zero]⟩

end abelian_variety_computability
