import Proofs.equivariant_height_growth
import Proofs.torsor_height_asymptotics
import Proofs.fast_growth_height_bounds

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField Height Module CategoryTheory AlgebraicGeometry shimura_data_matrix_quadratic_forms IsDedekindDomain

abbrev forall_object_satisfies (p : ∀ {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}, shimura_data_matrix_quadratic_forms g k Γ → Prop) : Prop :=
  ∀ g k Γ (X : shimura_data_matrix_quadratic_forms g k Γ), p X

def has_finite_rank_span_condition : Prop := forall_object_satisfies fun {g _ _} X => ∃ (m : ℕ) (ψ : Fin m → V (Fin g) → ℂ) (f : _ → Fin m → ℂ) (Λ : _),
  Submodule.span ℂ (Set.range ψ) = eigenvalue_eigenspace_submodule X.Ω X.lattice (16 ^ 2) ∧ theta_structure_matrix_quadratic_forms f Λ ∧
    (∀ a, affine_transform X.Ω a ∈ Λ ↔ a ∈ X.lattice_from_period_matrix_abelian_variety_classification) ∧ ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (affine_transform X.Ω a)

def action_total_on_pairs : Prop := forall_object_satisfies fun X => ∀ σ a, ∃ a', X.equivariant_ratio_condition σ a a'

def lattice_action_equivariance : Prop := forall_object_satisfies fun {g _ _} X => ∀ σ,
  (∀ a a' b b', X.equivariant_ratio_condition σ a a' → b - a ∈ X.lattice_from_period_matrix_abelian_variety_classification → (X.equivariant_ratio_condition σ b b' ↔ b' - a' ∈ X.lattice_from_period_matrix_abelian_variety_classification)) ∧
    (∀ a a' : pair_of_rational_vectors (Fin g), X.action σ a = a' → X.equivariant_ratio_condition σ (replace_form a) (replace_form a')) ∧ ∀ a a', X.equivariant_ratio_condition σ a a' → X.equivariant_ratio_condition σ⁻¹ a' a

def theta_product_factorization_2 : Prop := forall_object_satisfies fun X => ∀ σ a a' b b', X.equivariant_ratio_condition σ a a' → X.equivariant_ratio_condition σ b b' → X.equivariant_ratio_condition σ (a - b) (a' - b')

def lattice_torsion_normal_core : Prop := forall_object_satisfies fun {g k Γ} X => ∀ N ≠ 0, Even N → X.form_even_nonvanishing_structure N (cone_eval_at_scaled_point N X.Ω) ∧
  (∀ a, ∃ b, cone_eval_at_scaled_point N X.Ω b a ≠ 0) ∧ ∀ d, Γ.index ≠ 0 → Γ.index ≤ d →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ), finrank ℚ L ≤ (d * factorial_bound_gkn g k N).factorial ∧
      ∀ a, X.is_g_invariant_measurable a → ∃ y, residue_pair_def i y (cone_eval_at_scaled_point N X.Ω · a)

def field_range_compositum : Prop := ∀ (ι L L' : Type) [Fintype ι] [Field L] [NumberField L] [Field L'] [NumberField L']
  (i : L →+* ℂ) (i' : L' →+* ℂ) (v : ι → ℂ) y y', residue_pair_def i y v → residue_pair_def i' y' v →
    logHeight y / finrank ℚ L = logHeight y' / finrank ℚ L'

def dual_height_comparison : Prop := forall_object_satisfies fun {g _ Γ} X => ∀ (r s : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ]
  (F : ι → V (Fin g) → ℂ) (G : κ → V (Fin g) → ℂ), Γ.index ≠ 0 → X.form_even_nonvanishing_structure r F → X.form_even_nonvanishing_structure s G →
    (∀ a, ∃ l, F l a ≠ 0) → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (c : ℝ), ∀ a, X.is_g_invariant_measurable a →
      ∃ x y, residue_pair_def i x (F · a) ∧ residue_pair_def i y (G · a) ∧ r ^ 2 * logHeight y ≤ s ^ 2 * logHeight x + c

def lattice_scaling_hermitian_bounds : Prop := forall_object_satisfies fun {g _ Γ} X => ∀ a (η : ℝ), X.is_g_invariant_measurable a →
  (∀ (r : ℕ) (ι : Type) [Fintype ι] (F : ι → V (Fin g) → ℂ), Γ.index ≠ 0 → X.form_even_nonvanishing_structure r F → (∀ x, ∃ l, F l x ≠ 0) →
    log_height_growth_bound F a (r ^ 2 * η) → X.subquadratic_height_growth a η) ∧ ∀ (ν : ℕ) a', ν ≠ 0 → ν • a - a' ∈ X.lattice_from_period_matrix_abelian_variety_classification →
      X.is_g_invariant_measurable a' ∧ (X.subquadratic_height_growth a η → X.subquadratic_height_growth a' (ν ^ 2 * η))

def log_integral_estimates : Prop := forall_object_satisfies fun {_ _ Γ} X => ∀ g' k' (Y : shimura_data_matrix_quadratic_forms g' k' Γ) (φ : Hom Y X) b, φ.isometry_reflects_lattice →
  (X.is_g_invariant_measurable (φ.real b) ↔ Y.is_g_invariant_measurable b) ∧ (Γ.index ≠ 0 → Y.is_g_invariant_measurable b → ∀ η, X.subquadratic_height_growth (φ.real b) η ↔ Y.subquadratic_height_growth b η)

def lattice_quotient_lifting : Prop := forall_object_satisfies fun {g _ Γ} X => ∃ (W : shimura_data_matrix_quadratic_forms (8 * g) 1 Γ) (ψ : Hom X W) (χ : Hom W X),
  ψ.isometry_reflects_lattice ∧ ∀ a, χ.real (ψ.real a) = a

def cyclic_subgroup_proportionality : Prop := forall_object_satisfies fun {g k _} X => ∀ r t a, g + k + r ≤ t → r ≠ 0 → Even r → X.is_g_invariant_measurable a →
  ¬ X.vanishing_on_multiples_implies_zero r a → ∃ (p : _) (q : V (Fin g) →ₗ[ℝ] V (Fin g)), X.proper_idempotent_structure p (auxiliary_nat_function_t_def t).factorial ∧
    (∀ x, replace_form (p x) = q (replace_form x)) ∧ ∃ x, (auxiliary_nat_function_t_def t).factorial • a - q x ∈ X.lattice_from_period_matrix_abelian_variety_classification

def basis_extension_real_linear : Prop := forall_object_satisfies fun {g k Γ} X => ∀ c p (q : V (Fin g) →ₗ[ℝ] V (Fin g)), c ≠ 0 →
  X.proper_idempotent_structure p c → (∀ x, replace_form (p x) = q (replace_form x)) →
    ∃ g' < g, ∃ (Y : shimura_data_matrix_quadratic_forms g' (k * k * c) Γ) (φ : Hom Y X), φ.isometry_reflects_lattice ∧ ∀ x, ∃ b, φ.real b = q x

abbrev adelic_transcendence_setup (e C : ℕ → ℕ → ℕ) : Prop := ∀ t, elimination_height_bounds.height_bound_condition_elimination_height_bounds t (e t) (C t)

def height_growth_bound_for_sequences : Prop := ∀ e C (g N d : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (L : Type) [Field L]
  [NumberField L] (i : L →+* ℂ) (y : ℕ → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → L) (η : ℝ), adelic_transcendence_setup e C → g ≠ 0 → 2 * def_factorial_power_bound g ≤ N →
  4 ∣ N → symmetric_positive_definite_imaginary Ω → finrank ℚ L ≤ d → (∀ j, residue_pair_def i (y j) (evaluation_2 N Ω (j • a))) → quadratic_log_height_bound y η →
  dense_evaluation_property N (sum_bound_gNd e C g N d) Ω (fun j : ℕ => j • a) → 1 + logHeight (y 0) ≤ final_bound_matrix_quadratic_forms e C g N d * η ∧
    ∀ j : ℕ, logHeight (y j) ≤ η * j ^ 2 + logHeight (y 0) + 4 ^ g * d

def galois_action_on_theta_functions : Prop := forall_object_satisfies fun {g k _} X => ∀ r N n a, N ≠ 0 → Even N → r ≠ 0 →
  ((n + 2) * N ^ 2).factorial ∣ r → X.vanishing_on_multiples_implies_zero r a → dense_evaluation_property N n X.Ω (fun j : ℕ => j • (N : ℝ) • a) ∧ ∀ σ, X.is_g_invariant_measurable a →
    (∀ j < (16 * (N * k) ^ 2) ^ g, ∃ κ : ℂ, σ.1 ∘ (cone_eval_at_scaled_point N X.Ω · (j • a)) = κ • (cone_eval_at_scaled_point N X.Ω · (j • a))) →
      X.good_matrix_predicate σ (cone_eval_at_scaled_point N X.Ω)

def uniform_p_adic_norm_on_family {L ι : Type} [Field L] {p : ℕ} [Fact p.Prime] (f : L →+* PadicAlgCl p) (y : ι → L) : Prop :=
  ∀ b b', y b ≠ 0 → y b' ≠ 0 → ‖f (y b)‖ = ‖f (y b')‖

def abelian_main_congruence_statement : Prop := ∀ (g p : ℕ) [Fact p.Prime] (Ω : Matrix (Fin g) (Fin g) ℂ) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ)
  (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8 → algebraic_closure_Q_galois_stabilizer_arithmetic) (σ : RingAut ℂ) (γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) (a a' : pair_of_rational_vectors (Fin g)) (n : ℕ) (κ : ℂ),
  symmetric_positive_definite_imaginary Ω → p ≠ 2 → residue_pair_def e y (evaluate_quadratic_form 8 Ω) → uniform_p_adic_norm_on_family ι y → (∀ z, σ (e z) = e (γ z)) → p_adic_power_condition ι 1 γ → ¬ p ∣ n →
  n • (a - a') ∈ growth_condition_transcendence_degree_bounds_6 _ → σ ∘ (cone_eval_at_scaled_point 4 Ω · (replace_form a)) = κ • (cone_eval_at_scaled_point 4 Ω · (replace_form a')) → a - a' ∈ growth_condition_transcendence_degree_bounds_6 _

def padic_norm_height_bounds : Prop := ∀ (L : Type) [Field L] [NumberField L],
  (∀ (ι : Type) [Fintype ι] (y : ι → L), ∃ S : Finset ℕ, ∑ p ∈ S, Real.log p ≤ 2 * Fintype.card ι * logHeight y ∧
    ∀ (p : ℕ) [Fact p.Prime] (f : L →+* PadicAlgCl p), p ∉ S → uniform_p_adic_norm_on_family f y) ∧
  (∃ S : Finset ℕ, ∑ p ∈ S, Real.log p ≤ Real.log |(discr L : ℝ)| ∧ ∀ (p : ℕ) [Fact p.Prime] (f : L →+* algebraic_closure_Q_galois_stabilizer_arithmetic)
    (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic), p ∉ S → p_adic_power_condition ι 1 γ → ∀ z, γ (f z) = f z) ∧
  ∀ S : Finset ℕ, ∃ T : Finset (HeightOneSpectrum (𝓞 L)), ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal) ≤
    finrank ℚ L * ∑ p ∈ S, Real.log p ∧ ∀ w ∉ T, ∀ p ∈ S, p.Prime → (p : 𝓞 L) ∉ w.asIdeal

def period_domain_height_bound : Prop := ∀ e C, adelic_transcendence_setup e C → forall_object_satisfies fun {g k Γ} X => ∀ d t a (η : ℝ), g ≠ 0 → g + k ≤ t →
  Γ.index ≠ 0 → Γ.index ≤ d → X.is_g_invariant_measurable a → X.subquadratic_height_growth a η → X.vanishing_on_multiples_implies_zero (double_sum_factorial_bound e C d t) a →
    X.bounded_height_and_action_data (auxiliary_double_sum_bound e C d t) (auxiliary_double_sum_bound e C d t * η)

def period_domain_height_bound_variant : Prop := ∀ e C, adelic_transcendence_setup e C → ∀ G Γ (X : shimura_data_matrix_quadratic_forms G 1 Γ) d a (η : ℝ), Γ.index ≠ 0 → Γ.index ≤ d →
  X.is_g_invariant_measurable a → X.subquadratic_height_growth a η → X.punctured_disk_root_topology a (iterate_triple_third_component e C G d) η

def imaginary_multiplication_submodule_closed {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (U : Submodule ℚ (pair_of_rational_vectors (Fin g))) : Prop :=
  ∀ v ∈ Submodule.span ℝ (replace_form '' U), ∀ w, affine_transform Ω w = Complex.I • affine_transform Ω v → w ∈ Submodule.span ℝ (replace_form '' U)

def symplectic_form_nondegeneracy : Prop := forall_object_satisfies fun {g _ _} X => ∀ (U : Submodule ℚ (pair_of_rational_vectors (Fin g))) (ν : ℕ), U ≠ ⊤ → ν ≠ 0 →
  imaginary_multiplication_submodule_closed X.Ω U → ∃ r ≠ 0, Even r ∧ ∃ F ≠ 0, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F ∧
    ∀ x, ∀ v ∈ Submodule.span ℝ (replace_form '' U), ν • x - v ∈ X.lattice_from_period_matrix_abelian_variety_classification → F x = 0

def set_determines_modular_form {g k Γ} (X : shimura_data_matrix_quadratic_forms g k Γ) (S : Set (V (Fin g))) : Prop :=
  ∀ r ≠ 0, Even r → ∀ F, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F → (∀ x ∈ S, F x = 0) → F = 0

def ultraproduct_transfer_framework : Prop := forall_object_satisfies fun {g _ Γ} X => ∀ a (ν : ℕ), g ≠ 0 → ν ≠ 0 →
  set_determines_modular_form X (.range fun ρ : Hom X X => ρ.real a) → ν • a ∉ X.lattice_from_period_matrix_abelian_variety_classification ∧ ∀ g' k' (Y : shimura_data_matrix_quadratic_forms g' k' Γ)
    (φ : Hom Y X) b, ν • a - φ.real b ∈ X.lattice_from_period_matrix_abelian_variety_classification → ∀ S, Y.action_condition_for_primes_outside_S S → X.action_condition_for_primes_outside_S S

def theta_map_rational_linear : Prop := forall_object_satisfies fun {g _ Γ} X => ∀ G (W : shimura_data_matrix_quadratic_forms G 1 Γ) (ψ : Hom X W) (χ : Hom W X) g' k'
  (Y : shimura_data_matrix_quadratic_forms g' k' Γ) (φ : Hom Y W) a b (ν : ℕ), ψ.isometry_reflects_lattice → (∀ x, χ.real (ψ.real x) = x) → φ.isometry_reflects_lattice →
  ν ≠ 0 → set_determines_modular_form X (.range fun j : ℤ => j • a) → ν • ψ.real a - φ.real b ∈ W.lattice_from_period_matrix_abelian_variety_classification →
    ∃ (N : Matrix (Fin g') (Fin g) ℂ) (Q : Matrix (Fin g) (Fin g') ℂ), Q * N = k' • 1 ∧
      (∀ x ∈ X.lattice_from_period_matrix_abelian_variety_classification, ∃ l, N *ᵥ affine_transform X.Ω x = affine_transform Y.Ω (lattice_span l)) ∧
        ∀ l, ∃ x ∈ X.lattice_from_period_matrix_abelian_variety_classification, Q *ᵥ affine_transform Y.Ω (lattice_span l) = affine_transform X.Ω x

abbrev uniform_over_number_field_data (p : ∀ {K : field_structure_def} [NumberField K] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {m : ℕ}, affine_cover_data_matrix_quadratic_forms A.X (Fin m) →
    ((Fin (dim A) → ℂ) →+ valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) → Prop) : Prop :=
  ∀ (K : field_structure_def) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) m (c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)) U (t : Fin (dim A) → _) u,
    schematization_data (U := U) t u → p (e := e) c u

def hermitian_kernel_lattice_decomposition : Prop := uniform_over_number_field_data fun c u => ∃ k, Nonempty (abelian_cover_data c u k)

def surjectivity_of_witness_map : Prop := uniform_over_number_field_data fun c u => ∀ k (Z : abelian_cover_data c u k), ∃ X, Z.quotient_structure_theta_galois_modular_2 X

def witness_structure_properties : Prop := uniform_over_number_field_data fun c u => ∀ k (Z : abelian_cover_data c u k) X, Z.quotient_structure_theta_galois_modular_2 X →
  X.form_even_nonvanishing_structure 2 Z.quartic_form_product ∧ (∀ a, ∃ i, Z.quartic_form_product i a ≠ 0) ∧ ∀ σ a a', X.equivariant_ratio_condition σ a a' ↔ Z.row_op_closed_property σ.1 a a'

def polynomial_evaluation_injectivity : Prop := uniform_over_number_field_data fun {K _ A e m} c u => ∀ k (Z : abelian_cover_data c u k) X (P : valuation_ring_structure A (RingHom.id K)),
  Z.quotient_structure_theta_galois_modular_2 X → ∃ a, X.is_g_invariant_measurable a ∧ ∀ j : ℤ, Z.cover_factors_through_P (j • P) (j • a) ∧ (j • a ∈ X.lattice_from_period_matrix_abelian_variety_classification ↔ j • P = 0) ∧
    ∀ y y' : Fin m → K, c.lifts_to (j • P).additive_spec_hom_left_component y → c.lifts_to (-(j • P)).additive_spec_hom_left_component y' → ∃ w,
      residue_pair_def (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) w (Z.quartic_form_product · (j • a)) ∧ logHeight w = 2 * (logHeight y + logHeight y')

def periodic_function_vanishing : Prop := uniform_over_number_field_data fun {K _ A _ _} c u => ∀ k (Z : abelian_cover_data c u k) X (α : Type)
  (P : α → valuation_ring_structure A (RingHom.id K)) (a : α → _), Z.quotient_structure_theta_galois_modular_2 X → (∀ j, Z.cover_factors_through_P (P j) (a j)) →
    (∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j, ⊤ ≤ (P j).additive_spec_hom_left_component ⁻¹ᵁ O) → set_determines_modular_form X (.range a)

def monoid_hom_additive_extension : Prop := uniform_over_number_field_data fun {_ _ A _ _} c u => ∀ k (Z : abelian_cover_data c u k) X
  (f : Grp.mk A.X ⟶ Grp.mk A.X), Z.quotient_structure_theta_galois_modular_2 X →
    ∃ ρ : Hom X X, ∀ a, (Z.cover (ρ.real a)).hom = (Z.cover a).hom ≫ f.hom.hom

def spectral_map_injectivity : Prop := uniform_over_number_field_data fun {K _ A _ _} c u => ∀ k (Z : abelian_cover_data c u k) X S (w : rule_entry K), Z.quotient_structure_theta_galois_modular_2 X →
  X.action_condition_for_primes_outside_S S → (∀ p ∈ S, p.Prime → (p : 𝓞 K) ∉ w.asIdeal) → ramification_condition_ramification_uniformization A w

def root_of_unity_height_bounds : Prop := ∀ g (Ω : abelian_variety_computability.symmetric_positive_definite_complex_matrix g) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) y,
  residue_pair_def i y (evaluate_quadratic_form 8 Ω.1) → abelian_variety_computability.theta_value_is_algebraic_multiple Ω (128 * finrank ℚ L) (128 * logHeight y)

def scaled_weighted_decomposition : Prop := ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : ℕ → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → L), symmetric_positive_definite_imaginary Ω → N ≠ 0 → 4 ∣ N → (∀ j, residue_pair_def i (y j) (evaluation_2 N Ω (j • a))) →
    ∃ η : ℝ, Filter.Tendsto (fun j : ℕ => logHeight (y j) / j ^ 2) Filter.atTop (nhds η)

open abelian_variety_computability in
def uniform_filtration_lift_structure : Prop := ∀ e C, adelic_transcendence_setup e C → torsion_or_size_bound (scaled_iterated_value e C) ∧ dense_orbit_prime_bound (scaled_iterated_value e C) ∧
  dense_orbit_intertwined_cover (scaled_iterated_value e C) ∧
    ∀ c, abelian_variety_computability.theta_algebraicity_bound_property c → dense_orbit_lattice_cover fun g d => scaled_iterated_value e C g d * (c (g, d, 1) + 1)

def approximation_condition_weighted_triple_approximation : Prop := ∀ e C : ℕ → ℕ → ℕ, (Computable₂ e → Computable₂ C → Computable₂ (scaled_iterated_value e C)) ∧
  ∀ G, ring_like_structure_on_relation.good_basis_data G → (∀ t n, e t n ≤ G (t + n)) → (∀ t n, C t n ≤ G (t + n)) →
    ∀ g d, scaled_iterated_value e C g d ≤ ring_like_structure_on_relation.iterated_99_composition^[3] G (g + d)

open abelian_variety_computability in
def monotonicity_of_properties : Prop := ∀ c c' : ℕ → ℕ → ℕ, (∀ g d, c g d ≤ c' g d) → (torsion_or_size_bound c → torsion_or_size_bound c') ∧
  (dense_orbit_prime_bound c → dense_orbit_prime_bound c') ∧ (dense_orbit_intertwined_cover c → dense_orbit_intertwined_cover c') ∧
    (dense_orbit_lattice_cover c → dense_orbit_lattice_cover c')

def main_conjunction_statement : Prop := abelian_variety_computability.local_solutions_and_height_equality ∧ uniform_filtration_lift_structure ∧ approximation_condition_weighted_triple_approximation ∧ monotonicity_of_properties

end matrix_quadratic_forms_2.height_approximation_main
