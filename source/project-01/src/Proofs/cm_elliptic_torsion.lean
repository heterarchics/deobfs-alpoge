import Mathlib
import Proofs.analytic_foundation_beta
import Proofs.analytic_germ_valuation
import Proofs.matrix_content_modular_forms
import Proofs.hecke_zero_set_factorization
import Proofs.normalized_log_height_2
import Proofs.elliptic_torsion_bound_3
import Proofs.weierstrass_curve_points
import Proofs.weierstrass_period_bounds
import Proofs.weierstrass_curve_parametrization_2
import Proofs.lattice_height_bound
import Proofs.period_pair_lattice_2
import Proofs.division_algebra_height_chain
import Proofs.division_algebra_elliptic
import Proofs.elliptic_height_bound
import Proofs.weierstrass_p_sigma_lattice
import Proofs.elliptic_curve_tangent_ratio
import Proofs.eisenstein_series_lattice
import Proofs.weierstrass_p_analytic
import Proofs.namespace_membership
import Proofs.elliptic_torsion_bound_2
import Proofs.dimension_height_bounds
import Proofs.elliptic_torsion_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.G

open WeierstrassCurve.Affine

noncomputable section

def eval_map_C_id (σ : ℂ →+* ℂ) (l : ℂ) :
    (elliptic_torsion_conjecture.augmented_label l).toAffine.Point →+ (elliptic_torsion_conjecture.augmented_label (σ l)).toAffine.Point :=
  Classical.choose (elliptic_torsion_conjecture.C.trivial_namespace_membership ℂ ℂ σ l)

theorem ring_hom_point_map_injective (σ : ℂ →+* ℂ) (l : ℂ) : Function.Injective (eval_map_C_id σ l) :=
  (Classical.choose_spec (elliptic_torsion_conjecture.C.trivial_namespace_membership ℂ ℂ σ l)).1

theorem ring_hom_preserves_nonsingular_cm_elliptic_curves_and_torsion_bounds (σ : ℂ →+* ℂ) (l x y : ℂ) (h : (elliptic_torsion_conjecture.augmented_label l).toAffine.Nonsingular x y) :
    ∃ h' : (elliptic_torsion_conjecture.augmented_label (σ l)).toAffine.Nonsingular (σ x) (σ y),
      eval_map_C_id σ l (.some x y h) = .some (σ x) (σ y) h' :=
  (Classical.choose_spec (elliptic_torsion_conjecture.C.trivial_namespace_membership ℂ ℂ σ l)).2 x y h

def ring_hom_fixed_point_map (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (P : (elliptic_torsion_conjecture.augmented_label l).toAffine.Point) :
    (elliptic_torsion_conjecture.augmented_label l).toAffine.Point :=
  cast (congrArg (fun m : ℂ => (elliptic_torsion_conjecture.augmented_label m).toAffine.Point) h) (eval_map_C_id σ l P)

def period_pair_point (L : PeriodPair) (l z : ℂ) : (elliptic_torsion_conjecture.augmented_label l).toAffine.Point :=
  elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) (elliptic_torsion_conjecture.augmented_label l) z

def lattice_congruence_mod (L L' : PeriodPair) (w : ℂ) : Prop :=
  ∀ z : ℂ, z ∈ L'.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice

def cm_lattice_endomorphism_integer {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) : Prop :=
  ∀ l' : AlgebraicClosure K, elliptic_torsion_conjecture.weierstrass_period_bounds.isomorphic_over_algebraic_closure W l' →
    ∀ (ι : AlgebraicClosure K →+* ℂ) (L : PeriodPair),
      elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one (ι l')) = elliptic_torsion_conjecture.f (ι l') →
        ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n

def torsion_bound_explicit (A : ℝ) (B d : ℕ) : ℝ :=
  6 * elliptic_torsion_conjecture.ten_to_1800 ^ 2 * (2 * elliptic_torsion_conjecture.one_hundred_eighty * (elliptic_torsion_conjecture.power_bound_property A B (6 * d) : ℝ) ^ (elliptic_torsion_conjecture.nat_index_eq + 2)) ^ (2 * elliptic_torsion_conjecture.one_hundred_eighty)

def valuation_shifted_count (A : ℝ) (B d : ℕ) (C : ℝ) : ℝ :=
  (8 * (72 * (d : ℝ)) * (elliptic_torsion_conjecture.power_bound_property A B (72 * d) : ℝ) ^ elliptic_torsion_conjecture.nat_index_eq + C) ^ 4

def galois_equivariance_g2_g3 : Prop :=
  ∀ (σ : ℂ →+* ℂ) (l : ℂ) (L primrec_family_exists : PeriodPair),
    elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l → elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial primrec_family_exists (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one (σ l)) = elliptic_torsion_conjecture.f (σ l) →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice →
    ∀ L' : PeriodPair, lattice_congruence_mod L L' w →
    ∀ w'' : ℂ, period_pair_point primrec_family_exists (σ l) w'' = eval_map_C_id σ l (period_pair_point L l w) →
    ∀ L'' : PeriodPair, lattice_congruence_mod primrec_family_exists L'' w'' →
      L''.g₂ = σ L'.g₂ ∧ L''.g₃ = σ L'.g₃

def refinement_with_imaginary_split : Prop :=
  ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), j_related_by_hecke N x y → j_related_by_hecke N (σ x) (σ y)

def cm_invariants_algebraic : Prop :=
  ∀ (l : ℂ) (L : PeriodPair), IsAlgebraic ℚ l → elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice → ∀ L' : PeriodPair, lattice_congruence_mod L L' w →
      IsAlgebraic ℚ L'.g₂ ∧ IsAlgebraic ℚ L'.g₃

def ideal_dimension_formula : Prop := galois_equivariance_g2_g3 ∧ refinement_with_imaginary_split ∧ cm_invariants_algebraic

def scaled_convexity_bound : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ l : F, (l : ℂ) ≠ 0 → (l : ℂ) ≠ 1 →
    ∀ (T : (elliptic_torsion_conjecture.augmented_label (l : ℂ)).toAffine.Point) (N : ℕ), 1 ≤ N → addOrderOf T = N →
      (∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
          ring_hom_fixed_point_map σ (l : ℂ) (hF (l : ℂ) l.2) T ∈ AddSubgroup.zmultiples T) →
        elliptic_torsion_conjecture.has_galois_stable_order (elliptic_torsion_conjecture.augmented_label l) N

def j_invariant_field_extension : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x ∈ F,
    ∃ l : ℂ, l ≠ 0 ∧ l ≠ 1 ∧ (elliptic_torsion_conjecture.augmented_label l).c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label l).Δ = x ∧
      ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ l ∈ F' ∧ FiniteDimensional ℚ F' ∧
        Module.finrank ℚ F' ≤ 6 * Module.finrank ℚ F

def galois_torsion_lattice_condition : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) (l : ℂ) (hl : l ∈ F) (L : PeriodPair),
    elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l →
    (∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n) →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice → ∀ L' : PeriodPair, lattice_congruence_mod L L' w →
      abc_analytic_foundation.P.j_invariant_from_period_pair L' ∈ F →
        ∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
          ring_hom_fixed_point_map σ l (hF l hl) (period_pair_point L l w) ∈ AddSubgroup.zmultiples (period_pair_point L l w)

def j_invariant_c4_cubed_over_delta : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l' : AlgebraicClosure K), elliptic_torsion_conjecture.weierstrass_period_bounds.isomorphic_over_algebraic_closure W l' →
      (elliptic_torsion_conjecture.augmented_label l').c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label l').Δ = algebraMap K (AlgebraicClosure K) W.j

def non_cm_implies_lattice_integer : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ l : F,
    ¬ is_algebraic_conjugate ((elliptic_torsion_conjecture.augmented_label (l : ℂ)).c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label (l : ℂ)).Δ) → cm_lattice_endomorphism_integer (elliptic_torsion_conjecture.augmented_label l)

def torsion_degree_bound_cm_elliptic_curves_and_torsion_bounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), elliptic_torsion_conjecture.weierstrass_period_bounds.isomorphic_over_algebraic_closure W l → cm_lattice_endomorphism_integer W → elliptic_torsion_conjecture.has_galois_stable_order W N →
      N ≤ elliptic_torsion_conjecture.weierstrass_period_bounds.height_bound_formula_weierstrass_period_bounds (Module.finrank ℚ K) (elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation l) N ^ 90

def torsion_explicit_bound : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      cm_lattice_endomorphism_integer W → elliptic_torsion_conjecture.has_galois_stable_order W N →
        (N : ℝ) ≤ 6 * elliptic_torsion_conjecture.ten_to_1800 ^ 2 *
          (2 * elliptic_torsion_conjecture.one_hundred_eighty * (elliptic_torsion_conjecture.power_bound_property A B (Module.finrank ℚ K) : ℝ) ^ (elliptic_torsion_conjecture.nat_index_eq + 2)) ^ (2 * elliptic_torsion_conjecture.one_hundred_eighty)

def field_torsion_bound : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B →
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
      ∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ is_algebraic_conjugate x → j_related_by_hecke N x y →
        (N : ℝ) ≤ torsion_bound_explicit A B (Module.finrank ℚ F)

def quadratic_period_field_extension : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ (τ : ℂ) (a b c : ℤ), τ ∈ upper_half_plane_abc_analytic_foundation → 0 < a →
    (∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e) →
    (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 → upper_half_part τ ∈ F →
      ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ FiniteDimensional ℚ F' ∧
        Module.finrank ℚ F' ≤ 12 * Module.finrank ℚ F ∧ upper_half_part ((a : ℂ) * τ) ∈ F' ∧
          ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ)

def galois_lattice_scalar_compat : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) (l β : ℂ) (hl : l ∈ F), β ∈ F → β ≠ 0 →
    ∀ L : PeriodPair, elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l →
    (∀ z ∈ L.lattice, β * z ∈ L.lattice) →
    ∀ w : ℂ, (∀ z : ℂ, β * z ∈ L.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice) →
      ∀ (σ : ℂ →+* ℂ) (hF : ∀ z ∈ F, σ z = z),
        ring_hom_fixed_point_map σ l (hF l hl) (period_pair_point L l w) ∈ AddSubgroup.zmultiples (period_pair_point L l w)

def quadratic_discriminant_bound_cm_elliptic_curves_and_torsion_bounds : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B →
    ∀ ackermann_13 : IntermediateField ℚ ℂ, FiniteDimensional ℚ ackermann_13 → ∀ (h_intro_68 : ℂ) (b c : ℤ), h_intro_68 ∈ upper_half_plane_abc_analytic_foundation →
      h_intro_68 ^ 2 + (b : ℂ) * h_intro_68 + (c : ℂ) = 0 → upper_half_part h_intro_68 ∈ ackermann_13 →
      (∃ r ∈ ackermann_13, r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) →
        ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤
          (8 * (6 * (Module.finrank ℚ ackermann_13 : ℝ)) *
            (elliptic_torsion_conjecture.power_bound_property A B (6 * Module.finrank ℚ ackermann_13) : ℝ) ^ elliptic_torsion_conjecture.nat_index_eq + C) ^ 4

def form_preservation_diophantine : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B →
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x : ℂ, x ∈ F → is_algebraic_conjugate x →
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ valuation_shifted_count A B (Module.finrank ℚ F) C ∧ j_related_by_hecke N x x

def main_implication_chain_cm_elliptic_curves_and_torsion_bounds : Prop := field_torsion_bound → form_preservation_diophantine → abc_analytic_foundation.bounded_height_exponent_conjecture

def all_hypotheses_conjunction_cm_elliptic_curves_and_torsion_bounds : Prop :=
  ideal_dimension_formula ∧ scaled_convexity_bound ∧ j_invariant_field_extension ∧ galois_torsion_lattice_condition ∧ j_invariant_c4_cubed_over_delta ∧ non_cm_implies_lattice_integer ∧ torsion_degree_bound_cm_elliptic_curves_and_torsion_bounds ∧ torsion_explicit_bound ∧ field_torsion_bound ∧
    quadratic_period_field_extension ∧ galois_lattice_scalar_compat ∧ quadratic_discriminant_bound_cm_elliptic_curves_and_torsion_bounds ∧ form_preservation_diophantine ∧ main_implication_chain_cm_elliptic_curves_and_torsion_bounds

def main_theorem_implication_cm_elliptic_curves_and_torsion_bounds : Prop := abc_analytic_foundation.C.germ_at_zero → abc_analytic_foundation.P.galois_sum_bound → abc_analytic_foundation.P.strip_domain_existence → abc_analytic_foundation.J.j_extended_combined_conditions → all_hypotheses_conjunction_cm_elliptic_curves_and_torsion_bounds

theorem period_pair_self_congruence_mod_zero (L : PeriodPair) : lattice_congruence_mod L L 0 := fun z =>
  ⟨fun h => ⟨0, by simpa using h⟩, fun ⟨k, hk⟩ => by simpa using hk⟩

theorem approximation_invariant_under_id (N : ℕ) (x y : ℂ) (h : j_related_by_hecke N x y) :
    j_related_by_hecke N ((RingHom.id ℂ) x) ((RingHom.id ℂ) y) := h

theorem galois_cocycle_at_zero_is_zero (σ : ℂ →+* ℂ) (l : ℂ) : eval_map_C_id σ l 0 = 0 := map_zero _

theorem bound_function_nonneg (A : ℝ) (B d : ℕ) (C : ℝ) : 0 ≤ valuation_shifted_count A B d C := by
  unfold valuation_shifted_count
  positivity

end

end abc_analytic_foundation.G
