import Proofs.uniform_height_bound_property
import Proofs.system_encoding_descent

noncomputable section

open MvPolynomial Metric bounded_height_framework.V.algebraic_independence_bounding
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system
open Cone integral_covering_and_lifting

section
variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

def gen_element_of_index_schanuel_main_existence (p : ℕ → R) (y : R⸨X⸩) : R := ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * p l

def is_cone_point (C : step_function_structure_matrix_step_filtration_foundations R g) (p : ℕ → R) : Prop :=
  p 0 = 1 ∧ (∀ j ∈ C.cardinality_delta_norm_bounds, p j = 0) ∧ ∀ a b, p a * p b = gen_element_of_index_schanuel_main_existence p (C.f a * C.f b)

structure extended_curve_data (R : Type) [CommRing R] (g n : ℕ) extends step_function_structure_matrix_step_filtration_foundations R g where
  val : Fin n → ℕ → R

abbrev index_type_resolution_approximation_system (n : ℕ) : Type := (ℕ × ℤ) ⊕ (Fin n × ℕ)

def index_type_resolution_approximation_system.masked_perturbed_ratio_flat_main_constructions : index_type_resolution_approximation_system n → ℤ := Sum.elim Prod.snd fun q => q.2

def full_index_range (g n : ℕ) : Finset (index_type_resolution_approximation_system n) := (integral_covering_and_lifting.full_index_range g).disjSum (Finset.univ ×ˢ Finset.Icc 1 (4 * g + 1))

def tail_index_range (g n : ℕ) : Finset (index_type_resolution_approximation_system n) := (integral_covering_and_lifting.tail_index_range g).disjSum (Finset.univ ×ˢ Finset.Icc (2 * g) (4 * g + 1))

namespace extended_curve_data
variable (M : extended_curve_data R g n)

def indicator_map : index_type_resolution_approximation_system n → R := Sum.elim (fun p => M.c p.1 p.2) fun q => M.val q.1 q.2

def good_hypotheses : Prop := M.tostep_function_structure_matrix_step_filtration_foundations.good_hypotheses ∧ ∀ i, is_cone_point M.tostep_function_structure_matrix_step_filtration_foundations (M.val i)

def map (ρ : R →+* R') : extended_curve_data R' g n := ⟨M.tostep_function_structure_matrix_step_filtration_foundations.map ρ, fun i => ρ ∘ M.val i⟩

def matroid_isomorphism (M' : extended_curve_data R g n) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop :=
  M.tostep_function_structure_matrix_step_filtration_foundations.matroid_isomorphism M'.tostep_function_structure_matrix_step_filtration_foundations μ Φ ∧ ∀ i j, M.val i j = gen_element_of_index_schanuel_main_existence (M'.val i) (Φ (M.f j))

def scale_constraints (μ : Rˣ) (M' : extended_curve_data R g n) : Prop := M'.cardinality_delta_norm_bounds = M.cardinality_delta_norm_bounds ∧ ∀ p, M'.indicator_map p = (μ ^ p.masked_perturbed_ratio_flat_main_constructions : Rˣ) * M.indicator_map p

def axiomatic_witness_structure : Prop := ∃ T : R⸨X⸩, leading_term_at_k 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ M.ring ∧ ∀ i, gen_element_of_index_schanuel_main_existence (M.val i) (T ^ j) = 0

def eventually_proj_converges : Prop := IsIntegrallyClosed M.ring ∧ Function.Injective M.val

def period_matrix_structure (S : Finset ℕ) : Prop := M.tostep_function_structure_matrix_step_filtration_foundations.period_matrix_structure S ∧ M.good_hypotheses

def valid_transition (S : Finset ℕ) (b : Fin (2 * g) → R) (M' : extended_curve_data R g n) : Prop := M.tostep_function_structure_matrix_step_filtration_foundations.valid_transition S b M'.tostep_function_structure_matrix_step_filtration_foundations ∧
  M'.good_hypotheses ∧ ∃ Φ, M.matroid_isomorphism M' 1 Φ ∧ Φ (M.snd_via_image b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1

def parametrizes_all {ι : Type} (M' : ι → extended_curve_data R g n) : Prop := (∀ a, ∃ b, M.valid_transition (M' a).cardinality_delta_norm_bounds b (M' a)) ∧
  ∀ (L : Type) [Field L] (ρ : R →+* L) S b (D : extended_curve_data L g n), (M.map ρ).valid_transition S b D → ∃ a, D = (M' a).map ρ

def discriminant_divisibility_discriminant_fiber_algebra {ι : Type} (δ : ι → R) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  (∃ l, ρ (δ l) ≠ 0) ↔ (M.map ρ).eventually_proj_converges

def top_val (M : extended_curve_data ℂ g n) : ℝ := ∑ p ∈ full_index_range g n with 0 < p.masked_perturbed_ratio_flat_main_constructions, ‖M.indicator_map p‖ ^ (2 * (small g / p.masked_perturbed_ratio_flat_main_constructions.toNat))

end extended_curve_data
end

def embedding_structure_sieve_bilinear_intersection_axioms : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations R g), C.good_hypotheses →
  (∀ χ : C.ring →ₐ[R] R, ∃ p, is_cone_point C p ∧ ∀ y, χ y = gen_element_of_index_schanuel_main_existence p y.1) ∧ ∀ p, is_cone_point C p →
    (∃ χ : C.ring →ₐ[R] R, ∀ y, χ y = gen_element_of_index_schanuel_main_existence p y.1) ∧ (∀ j, gen_element_of_index_schanuel_main_existence p (C.f j) = p j) ∧
    (∀ p', is_cone_point C p' → (∀ j ∈ Set.Icc 1 (4 * g + 1), p' j = p j) → p' = p) ∧
    (∀ S : Subring R, (∀ j w, C.c j w ∈ S) → (∀ j ∈ Set.Icc 1 (4 * g + 1), p j ∈ S) → ∀ j, p j ∈ S) ∧
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), is_cone_point (C.map ρ) (ρ ∘ p) ∧ ∀ y, gen_element_of_index_schanuel_main_existence (ρ ∘ p) (y.map ρ) = ρ (gen_element_of_index_schanuel_main_existence p y)) ∧
    ∀ C' μ Φ, C'.good_hypotheses → C.matroid_isomorphism C' μ Φ → (∃! p', is_cone_point C' p' ∧ ∀ j, p j = gen_element_of_index_schanuel_main_existence p' (Φ (C.f j))) ∧
      ∀ p', is_cone_point C' p' → (∀ j, p j = gen_element_of_index_schanuel_main_existence p' (Φ (C.f j))) → ∀ y ∈ C.ring, gen_element_of_index_schanuel_main_existence p y = gen_element_of_index_schanuel_main_existence p' (Φ y)

def integral_schmidt_main : Prop := (∀ (R ι : Type) [CommRing R] (g n : ℕ) (M : extended_curve_data R g n) (C' : ι → step_function_structure_matrix_step_filtration_foundations R g), 0 < g →
    IsUnit (small g : R) → M.good_hypotheses → M.tostep_function_structure_matrix_step_filtration_foundations.parametrizes_all C' →
      ∃ p : ι → Fin n → ℕ → R, M.parametrizes_all fun a => ⟨C' a, p a⟩) ∧
  ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    (g n : ℕ) (M : extended_curve_data K g n) (M' : ι → extended_curve_data K g n) (μ : Kˣ), 0 < g → IsUnit (small g : O) → M.good_hypotheses →
    M.parametrizes_all M' → (∃ a, ∀ p ∈ tail_index_range g n, (μ : K) ^ p.masked_perturbed_ratio_flat_main_constructions * (M' a).indicator_map p ∈ (algebraMap O K).range) →
    (∀ a, ∃ p ∈ tail_index_range g n, (μ : K) ^ p.masked_perturbed_ratio_flat_main_constructions * (M' a).indicator_map p ∉ algebraMap O K '' IsLocalRing.maximalIdeal O) →
      ∃ (a : ι) (D : extended_curve_data O g n), D.good_hypotheses ∧ (M' a).scale_constraints μ (D.map (algebraMap O K)) ∧
        ¬ (D.map (IsLocalRing.residue O)).axiomatic_witness_structure

variable {g n : ℕ}

def full_reduction_structure_axioms (M : ℂ → extended_curve_data ℂ g n) (N : ℕ) (e : ℤ) (M' : ℂ → extended_curve_data ℂ g n) : Prop := 0 < N ∧ ∃ r > (0 : ℝ),
  (∀ p, DifferentiableOn ℂ (fun s => (M' s).indicator_map p) (ball 0 r)) ∧
  (∀ s ∈ ball (0 : ℂ) r, (M' s).cardinality_delta_norm_bounds = (M' 0).cardinality_delta_norm_bounds ∧ (M' s).good_hypotheses) ∧ ∃ Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩,
    (∀ j l, ContinuousOn (fun s => (Φ s ((M (s ^ N)).f j)).coeff l) (ball 0 r \ {0})) ∧
    ∀ s : ℂˣ, ‖(s : ℂ)‖ < r → (M (s ^ N)).matroid_isomorphism (M' s) (s ^ e) (Φ s)

def parametrized_degeneration {X : Type} [TopologicalSpace X] {m : ℕ} (U : structure_with_polynomial_data X m) (M : X → extended_curve_data ℂ g n) (ψ θ : X → ℝ) : Prop :=
  ∀ σ, U.power_series_interpolation_condition σ → (∃ N e M', full_reduction_structure_axioms (M ∘ σ) N e M' ∧ ¬ (M' 0).axiomatic_witness_structure ∧ log_growth_condition_height_bound_conjectures_3 σ ψ (-e / N) ∧
      (e = 0 → (M' 0).eventually_proj_converges → log_growth_condition_height_bound_conjectures_3 σ θ 0)) ∧ (log_growth_condition_height_bound_conjectures_3 σ θ 0 → ∃ N M', full_reduction_structure_axioms (M ∘ σ) N 0 M' ∧ (M' 0).eventually_proj_converges)

def main_conjecture : Prop := ∀ (g n : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R]
  (M : extended_curve_data R g n), 0 < g → M.good_hypotheses → M.smooth_homogeneous → Function.Injective M.val → ∃ h ≠ (0 : R), ∀ (m : ℕ) (X : Type)
    [TopologicalSpace X] (U : structure_with_polynomial_data X m) (ρ : X → R →+* ℂ) (ψ θ : X → ℝ), (∀ a, Continuous fun x => ρ x a) →
    (∀ x, ρ x h ≠ 0) → U.connected_branch_chart → (∀ a, U.polynomial_growth_holomorphic fun x => ρ x a) → parametrized_degeneration U (fun x => M.map (ρ x)) ψ θ →
      ∃ A : dynamical_system_data X, A.meromorphic_order_bound U ψ ∧ A.trivial_order_condition U θ

structure system_compatibility (g n : ℕ) (S₀ : Finset ℕ) (Q : System) (co : Fin Q.N → index_type_resolution_approximation_system n) (cell : Fin Q.r → Finset ℕ) :
    Prop where
  box : Set.range co = full_index_range g n ∧ (∀ p, Q.wt p = (co p).masked_perturbed_ratio_flat_main_constructions) ∧ ∀ p, p ∈ Q.affine_ratio_map ↔ co p ∈ tail_index_range g n
  degree_constraints : Q.W = small g ∧ Q.E = small g * (1 + ∑ i ∈ S₀, i)
  cells : cell Q.base = S₀ ∧ Function.Injective cell ∧ Set.range cell = {S | schwarz_condition g S}
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L),
    (∀ i, aeval x (Q.eqn i) = 0) ↔ ∃ M : extended_curve_data L g n, M.period_matrix_structure S₀ ∧ M.indicator_map ∘ co = x
  triple_from_pair : ∀ (L : Type) [Field L] [CharZero L] (M : extended_curve_data L g n), M.period_matrix_structure S₀ → ∀ z,
    z ∈ Q.triple_from_pair (M.indicator_map ∘ co) ↔ ∃ b D, M.valid_transition (cell z.1) b D ∧ D.indicator_map ∘ co = z.2
  pullback_uniqueness : ∀ (L : Type) [Field L] [CharZero L] (M : extended_curve_data L g n) S b, M.period_matrix_structure S₀ → Q.valid_transition (M.indicator_map ∘ co) S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L,
      (∀ i, ∑ l, v l * aeval (Sum.elim (M.indicator_map ∘ co) b) (pderiv (Sum.inr l) (Q.constrained_kernel_image_submodule S i)) = 0) → v = 0
  discr : ∀ (R : Type) [CommRing R] (D : extended_curve_data R g n) S, IsUnit (small g : R) → D.good_hypotheses → D.sub_equiv_mapped_inductive → D.cardinality_delta_norm_bounds = cell S →
    D.discriminant_divisibility_discriminant_fiber_algebra fun l => aeval (D.indicator_map ∘ co) (Q.δ S l)

def existence_of_encoding_system : Prop := ∀ G G', level_relation 1 G G' → ∀ (g n : ℕ) (S₀ : Finset ℕ), 0 < g → schwarz_condition g S₀ →
  ∃ Q co cell, system_compatibility g n S₀ Q co cell ∧ Q.has_nat_size (G' (g + n))

def holds_for_all_encodings (P : System → Prop) : Prop := ∀ g n S₀ Q co cell, 0 < g → system_compatibility g n S₀ Q co cell → P Q

def height_bound_via_log_differences : Prop := ∀ g n S₀ Q co cell, 0 < g → system_compatibility g n S₀ Q co cell → ∀ (R : Type) [CommRing R]
  [Algebra ℚ R] [Algebra.FiniteType ℚ R] (M : extended_curve_data R g n) (len m k : ℕ) (w : Fin 5 → Fin len → R) (X : Type)
  [TopologicalSpace X] (U : structure_with_polynomial_data X k) (ρ : X → R →+* ℂ), M.period_matrix_structure S₀ → 0 < m → Val_valid_encoding_pair Q (M.indicator_map ∘ co) w m →
  U.valid_branch_chart → (∀ a, U.polynomial_growth_holomorphic fun x => ρ x a) → parametrized_degeneration U (fun x => M.map (ρ x))
    ((m : ℝ)⁻¹ • (masked_perturbed_ratio_flat_main_constructions ρ (w 0) - masked_perturbed_ratio_flat_main_constructions ρ (w 1))) (masked_perturbed_ratio_flat_main_constructions ρ (w 2) - masked_perturbed_ratio_flat_main_constructions ρ (w 3))

def logarithmic_growth_bound_resolution_approximation_system : Prop := ∀ (g n k : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X k)
  (M : X → extended_curve_data ℂ g n) (ψ : X → ℝ), 0 < g → U.connected_branch_chart → U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ → (∀ p, U.polynomial_growth_holomorphic fun x => (M x).indicator_map p) →
  (∀ x ∈ U.Ω, (M x).period_matrix_structure S₀ ∧ IsIntegrallyClosed (M x).ring) →
  (∀ σ, U.power_series_interpolation_condition σ → ∃ N e M', full_reduction_structure_axioms (M ∘ σ) N e M' ∧ log_growth_condition_height_bound_conjectures_3 σ ψ (-e / N)) →
    (∀ ε > (0 : ℝ), U.algebraic_independence_bounding ((small g * (1 + ∑ i ∈ S₀, i) : ℕ) • ψ - (fun x => Real.log (M x).top_val) + ε • U.α)) ∧
    (k = 1 → U.Le ψ 0 → U.Le 0 ψ → ∃ D, ∀ x ∈ U.Ω, M x = D)

def epsilon_bound_propagation : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g →
  (∀ S₀, schwarz_condition g S₀ → ∃ Q co cell, system_compatibility g n S₀ Q co cell ∧ Q.cone_system_height_sum_bound r ε B) →
    uniform_height_bound_statement_height_bound_conjectures_3_3 g n r ε (B + r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g))

def system_property_transfer_prop : Prop := holds_for_all_encodings System.entropy_admissibility → descent_to_finitely_generated_subalgebra_integral_covering_and_lifting → height_bound_via_log_differences → main_conjecture → logarithmic_growth_bound_resolution_approximation_system →
  holds_for_all_encodings System.system_cone_property

def global_bound_from_system : Prop := ∀ G, good_function_structure_probabilistic_independence_bounds G → cone_system_growth_condition G → ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  uniform_height_bound_statement_height_bound_conjectures_3_3 g n s (1 / (s + 1)) (iterated_99_composition (iterated_99_composition G) s)

def main_implication_chain_resolution_approximation_system : Prop := existence_of_encoding_system → holds_for_all_encodings System.entropy_admissibility → holds_for_all_encodings System.differential_operator_structure → epsilon_bound_propagation → global_bound_from_system

def zero_shift_bound : Prop := ∀ (g r : ℕ) (ε B : ℝ), uniform_height_bound_statement_height_bound_conjectures_3_3 g 0 r ε B → uniform_height_bound_statement_height_bound_conjectures_3_2 g r ε B

theorem final_conclusion_resolution_approximation_system (galois_invariant_subfield : existence_of_encoding_system) (f_is_additive : holds_for_all_encodings System.entropy_admissibility) (pullback_finite : descent_to_finitely_generated_subalgebra_integral_covering_and_lifting) (valuation_scaling_existence_valuation_ring_core : height_bound_via_log_differences)
    (sub_fin_succ : main_conjecture) (logarithmic_growth_bound_instance : logarithmic_growth_bound_resolution_approximation_system) (weights : system_property_transfer_prop) (triple_from_pair : cone_implies_main)
    (encoding_height_bound : epsilon_bound_propagation) (last : main_implication_chain_resolution_approximation_system) : global_bound_from_system :=
  last galois_invariant_subfield f_is_additive (fun g n S Q co cell hg h => triple_from_pair Q (f_is_additive g n S Q co cell hg h)
    (weights f_is_additive pullback_finite valuation_scaling_existence_valuation_ring_core sub_fin_succ logarithmic_growth_bound_instance g n S Q co cell hg h)) encoding_height_bound

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system
