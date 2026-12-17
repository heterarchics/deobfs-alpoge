import Proofs.graded_trace_commutator
import Proofs.twisted_derivation_dual_basis

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open Module
open scoped NNReal Classical

set_option linter.unusedVariables false

def has_valuation_axioms : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (P : valuation_subring_data_reduced_basis_valuation k F) (z : F), P.to_fin_conversion z = 1 →
  (∀ i f g, P.basis_enum z i (f + g) = P.basis_enum z i f + P.basis_enum z i g) ∧
  (∀ i (c : k) f, P.basis_enum z i (c • f) = c * P.basis_enum z i f) ∧
  (∀ (i j : ℤ) f, P.basis_enum z i (z ^ j * f) = P.basis_enum z (i - j) f) ∧
  (∀ i c, P.basis_enum z i (algebraMap k F c) = if i = 0 then c else 0) ∧
  (∀ i f, P.upper_tail_sup i f ↔ ∀ l < i, P.basis_enum z l f = 0) ∧
  (∀ i f, P.basis_enum z i (X.D f / X.D z) = ((i + 1 : ℤ) : k) * P.basis_enum z (i + 1) f) ∧
  (∀ f, P.upper_tail_sup 0 f → P.val f = P.basis_enum z 0 f) ∧
  (∀ i j f g, P.upper_tail_sup i f → P.upper_tail_sup j g → P.basis_enum z (i + j) (f * g) = P.basis_enum z i f * P.basis_enum z j g) ∧
  (∀ (n i : ℤ) q, P.upper_tail_sup (i - n * X.K P) q ↔ P.upper_tail_sup i (q / X.D z ^ n)) ∧
  ∀ f, X.residue_map_abbrev P f = P.basis_enum z (-1) (f / X.D z)

def has_derivative_axioms : Prop := valuation_transcendence_main fun k F _ _ _ _ X =>
  (∀ (d : Derivation ℤ k k) (f : F), ∃! a : Derivation ℤ F F, good_element_condition_growth_sequence_moments d a ∧ a X.x = f) ∧
  (∀ f, good_element_condition_growth_sequence_moments (0 : Derivation ℤ k k) (node_image X f) ∧ ∀ h, node_image X f h = f * X.D h) ∧
  (∀ n f g q, twisted_derivation_apply_lattice_reduction_core X n (node_image X f) (twisted_derivation_apply_lattice_reduction_core X n (node_image X g) q) - twisted_derivation_apply_lattice_reduction_core X n (node_image X g) (twisted_derivation_apply_lattice_reduction_core X n (node_image X f) q) =
    twisted_derivation_apply_lattice_reduction_core X n (node_image X (f * X.D g - g * X.D f)) q) ∧
  ∀ (d : Derivation ℤ k k) a, good_element_condition_growth_sequence_moments d a → (∀ a', good_element_condition_growth_sequence_moments d a' → a' = a + node_image X (a' X.x - a X.x)) ∧
    ∀ (n : ℤ) z q, X.D z ≠ 0 →
      twisted_derivation_apply_lattice_reduction_core X n a q / X.D z ^ n = a (q / X.D z ^ n) + n * (X.D (a z) / X.D z) * (q / X.D z ^ n)

def has_compatible_deriv_val_axioms : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F), good_element_condition_growth_sequence_moments d a →
  (∃ D N, valuation_height_bounds_2 a D (fun P : valuation_subring_data_reduced_basis_valuation k F => P.frame_K_of_other_place) N) ∧ ∀ (P : valuation_subring_data_reduced_basis_valuation k F) z, P.to_fin_conversion z = 1 →
    (∀ N : ℕ, P.upper_tail_sup (1 - N) (a z) → ∀ i h, P.upper_tail_sup i h → P.upper_tail_sup (i - N) (a h) ∧ ∀ n, P.upper_tail_sup (i - N) (twisted_derivation_apply_lattice_reduction_core X n a h)) ∧
    (P.upper_tail_sup 0 (a z) → ∀ h, (P.upper_tail_sup 0 h → P.upper_tail_sup 0 (a h)) ∧
      ∀ n, P.upper_tail_sup (-(n * X.K P)) h → P.upper_tail_sup (-(n * X.K P)) (twisted_derivation_apply_lattice_reduction_core X n a h)) ∧
    (∀ z', P.to_fin_conversion z' = 1 → P.upper_tail_sup (X.K P) (a z' / X.D z' - a z / X.D z)) ∧
    ∀ n j l : ℤ, dual_coefficient_map X n z P j (twisted_derivation_apply_lattice_reduction_core X n a (z ^ l * X.D z ^ n)) =
      P.basis_enum z (j - l + 1) (a z) * ((l + n * (j - l + 1) : ℤ) : k)

def has_tangent_space_axioms : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (n : ℤ) (z : valuation_subring_data_reduced_basis_valuation k F → F),
  (∀ P : valuation_subring_data_reduced_basis_valuation k F, P.to_fin_conversion (z P) = 1) → ∃ Y : zeta_function_structure k F (valuation_subring_data_reduced_basis_valuation k F), (∀ P i q, Y.c P i q = dual_coefficient_map X n (z P) P i q) ∧
    (∀ P i q, Y.G P i q ↔ P.upper_tail_sup (i - n * X.K P) q) ∧
    (∀ (Q : valuation_subring_data_reduced_basis_valuation k F) (v : valuation_subring_data_reduced_basis_valuation k F × ℕ →₀ k), ∃ q, ∀ y : valuation_subring_data_reduced_basis_valuation k F × ℕ, y.1 ≠ Q → Y.q_cross_term q y = v y) ∧
    ∀ f, ∃ T : End k F, (∀ q, T q = twisted_derivation_apply_lattice_reduction_core X n (node_image X f) q) ∧ Y.branch_data n T fun P i => P.basis_enum (z P) i (f * X.D (z P))

def has_uniqueness_axioms : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ f (D : Finset (valuation_subring_data_reduced_basis_valuation k F)) z N, D.Nonempty →
  valuation_height_bounds_2 (node_image X f) D z N → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ, is_basis_of k q (X.R n 0) →
    compatibility_condition_extension_data_boundedness X n (node_image X f) D z N q τ → τ = (quadratic_integer_function n : k) * σ

def has_existence_axioms : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ n : ℤ,
  (2 ≤ genus_2 k F → 2 ≤ n → ∀ (P : valuation_subring_data_reduced_basis_valuation k F) z, P.to_fin_conversion z = 1 → ∃ e, divisor_chart_data X n P z e) ∧
  ∀ (d : Derivation ℤ k k) a (D : Finset (valuation_subring_data_reduced_basis_valuation k F)) z N (e : valuation_subring_data_reduced_basis_valuation k F → ℕ → F) (r : ℕ) (q : Fin r → F),
    good_element_condition_growth_sequence_moments d a → valuation_height_bounds_2 a D z N → (∀ P ∈ D, divisor_chart_data X n P (z P) (e P)) → Submodule.span k (Set.range q) = X.R n 0 →
      ∃ τ, main_system_property_lattice_reduction_core X n a D z N e q τ

def has_extension_axioms : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D D' : Finset (valuation_subring_data_reduced_basis_valuation k F)) z z'
  (N N' : ℕ), good_element_condition_growth_sequence_moments d a → valuation_height_bounds_2 a D z N → D ⊆ D' → N < N' → (∀ P ∈ D, z' P = z P) → (∀ P ∈ D', P.to_fin_conversion (z' P) = 1) →
    valuation_height_bounds_2 a D' z' N' ∧ ∀ n (e e' : valuation_subring_data_reduced_basis_valuation k F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ P ∈ D, e' P = e P) →
      (∀ P ∈ D', divisor_chart_data X n P (z' P) (e' P)) → (∀ i, q i ∈ X.R n 0) → main_system_property_lattice_reduction_core X n a D z N e q τ →
        main_system_property_lattice_reduction_core X n a D' z' N' e' q τ

def has_disjoint_union_axioms : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (u : k) a a'
  (D D' : Finset (valuation_subring_data_reduced_basis_valuation k F)) z z' N N', good_element_condition_growth_sequence_moments d a → good_element_condition_growth_sequence_moments (u • d) a' → valuation_height_bounds_2 a D z N → valuation_height_bounds_2 a' D' z' N' →
    Disjoint D D' → D'.Nonempty → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ τ', is_basis_of k q (X.R n 0) →
      compatibility_condition_extension_data_boundedness X n a D z N q τ → compatibility_condition_extension_data_boundedness X n a' D' z' N' q τ' → τ' = u * τ + (quadratic_integer_function n : k) * σ

def matroid_extension : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (valuation_subring_data_reduced_basis_valuation k F)) z N n
  (r : ℕ) (q : Fin r → F) (g : Matrix (Fin r) (Fin r) k) τ, good_element_condition_growth_sequence_moments d a → (∀ P ∈ D, P.to_fin_conversion (z P) = 1) →
    (∀ i, q i ∈ X.R n 0) → g.det ≠ 0 → compatibility_condition_extension_data_boundedness X n a D z N q τ →
      compatibility_condition_extension_data_boundedness X n a D z N (fun i => ∑ j, g i j • q j) (τ + d g.det / g.det)

def derivation_sum_formula : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (valuation_subring_data_reduced_basis_valuation k F)) z N,
  good_element_condition_growth_sequence_moments d a → valuation_height_bounds_2 a D z N → ∀ q ∈ X.R 2 0, frame_deriv_sum X a q = ∑ P ∈ D, P.basis_enum (z P) (-1) (q / X.D (z P) ^ 2 * a (z P))

def derivation_linear_in_q : Prop := valuation_transcendence_main fun k F _ _ _ _ X =>
  ∃ θ : Derivation ℤ k k →ₗ[k] X.R 2 0 →ₗ[k] k, ∀ d a, good_element_condition_growth_sequence_moments d a → ∀ q : X.R 2 0, frame_deriv_sum X a q = θ d q

def derivation_scaling_factorization : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (y : valuation_subring_data_reduced_basis_valuation k F) (c : k),
  good_element_condition_growth_sequence_moments d a → (∀ q ∈ X.R 2 0, frame_deriv_sum X a q = c * dual_coefficient_map X 2 y.frame_K_of_other_place y 0 q) → ∃ a', good_element_condition_growth_sequence_moments d a' ∧
    y.upper_tail_sup 0 (a' y.frame_K_of_other_place - c • y.frame_K_of_other_place⁻¹) ∧ ∀ P : valuation_subring_data_reduced_basis_valuation k F, P ≠ y → P.upper_tail_sup 0 (a' P.frame_K_of_other_place)

def derivation_compatibility_with_morphism : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (j : FieldIsomorphism k F F) (d d' : Derivation ℤ k k) a,
  (∀ c, d' (j.τ c) = j.τ (d c)) → good_element_condition_growth_sequence_moments d a → ∃ a', good_element_condition_growth_sequence_moments d' a' ∧ ∀ q ∈ X.R 2 0,
    j.σ q * X.D (j.σ X.x) ^ 2 ∈ X.R 2 0 → frame_deriv_sum X a' (j.σ q * X.D (j.σ X.x) ^ 2) = j.τ (frame_deriv_sum X a q)

def existence_of_solution_object : Prop := ∀ (L : Type) [Field L] (S : galois_frame_structure L) (n : ℤ) (z : ∀ β : S.dependent_pair_type, S.K β.1),
  (∀ β : S.dependent_pair_type, β.2.to_fin_conversion (z β) = 1) → ∃ Y : zeta_function_structure L (∀ i, S.K i) S.dependent_pair_type, (∀ β i q, Y.c β i q = lifted_polynomial_evaluation S n z β i q) ∧
    (∀ β i q, Y.G β i q ↔ β.2.upper_tail_sup (i - n * (S.X β.1).K β.2) (q β.1)) ∧
    (∀ (Q : ∀ i, valuation_subring_data_reduced_basis_valuation L (S.K i)) (v : S.dependent_pair_type × ℕ →₀ L), ∃ q, ∀ y : S.dependent_pair_type × ℕ, y.1.2 ≠ Q y.1.1 → Y.q_cross_term q y = v y) ∧
    ∀ f, ∃ T : End L (∀ i, S.K i), (∀ q, T q = indexed_twisted_derivation S n f q) ∧
      Y.branch_data n T fun β i => β.2.basis_enum (z β) i (f β.1 * (S.X β.1).D (z β))

def solution_transfer_property : Prop := ∀ (L ι : Type) [Field L] (S : galois_frame_structure L) (n : ℤ) z (Y : zeta_function_structure L (∀ i, S.K i) S.dependent_pair_type) (π : ι → S.dependent_pair_type)
  (D : Finset ι) (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i), 1 ≤ n →
  (∀ β i f, Y.c β i f = lifted_polynomial_evaluation S n z β i f) → (∀ β i f, Y.G β i f ↔ β.2.upper_tail_sup (i - n * (S.X β.1).K β.2) (f β.1)) →
  (∀ (Q : ∀ i, valuation_subring_data_reduced_basis_valuation L (S.K i)) (v : S.dependent_pair_type × ℕ →₀ L), ∃ f, ∀ y : S.dependent_pair_type × ℕ, y.1.2 ≠ Q y.1.1 → Y.q_cross_term f y = v y) →
  injective_covering_map S π D → (∀ x ∈ D, structured_dual_basis_condition S n (π x) z (e x)) → is_basis_of L q (S.poly_degree_bound_structure n 0) → ∃ Γ, Y.approximation_data_dual_basis_matrix_structure n S.count_in_N Γ π D e q

def trace_formula_with_sigma : Prop := ∀ (L ι : Type) [Field L] (S : galois_frame_structure L) f (π : ι → S.dependent_pair_type) (D : Finset ι) z N, injective_covering_map S π D →
  structured_root_derivation_condition S f π D z N → ∃ σ : L, ∀ n ≥ (1 : ℤ), ∀ (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i) τ,
    is_basis_of L q (S.poly_degree_bound_structure n 0) → (∀ x ∈ D, structured_dual_basis_condition S n (π x) z (e x)) → structured_main_system S n f π D z N e q τ →
      2 * τ = (quadratic_integer_function n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.count_in_N, degree_limsup_at_epsilon S f z β

def rescale_compat_conditions : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ c, b c ≤ 1 ↔ ∃ l : L, witt_congruence_pair b c l) ∧ (∀ c (l l' : L), witt_congruence_pair b c l → witt_congruence_pair b c l' → l = l') ∧
  (∀ c c' (l l' : L), witt_congruence_pair b c l → witt_congruence_pair b c' l' → witt_congruence_pair b (c + c') (l + l') ∧ witt_congruence_pair b (c * c') (l * l')) ∧
  (∀ i c (l : L) f, witt_congruence_pair b c l → M.v i f ≤ 1 → M.v i (c • f) ≤ 1 ∧ M.red i (c • f) = l • M.red i f) ∧
  (∀ i f g (n : ℤ), M.v i f ≤ 1 → M.v i g = 1 → M.red i (f * g ^ n) = M.red i f * M.red i g ^ n) ∧
  (∀ i (κ : Type) (s : Finset κ) (f : κ → F), (∀ x ∈ s, M.v i (f x) ≤ 1) →
    M.v i (∑ x ∈ s, f x) ≤ 1 ∧ M.red i (∑ x ∈ s, f x) = ∑ x ∈ s, M.red i (f x)) ∧
  (∀ (β : S.dependent_pair_type) (n : ℤ) q, M.v β.1 (q / X.D (M.par β) ^ n) = M.minimal_bound_implies_main X n β.1 q ∧ (M.minimal_bound_implies_main X n β.1 q ≤ 1 →
    M.red β.1 (q / X.D (M.par β) ^ n) = M.scaled_reduction X n q β.1 / (S.X β.1).D (reduction_map_lattice_reduction_core M β) ^ n)) ∧
  (∀ E E', M.push (E + E') = M.push E + M.push E') ∧
  (∀ x j, M.push (Finsupp.single x j) = Pi.single (M.sp x).1 (Finsupp.single (M.sp x).2 j)) ∧
  ∀ D₀ : Finset (valuation_subring_data_reduced_basis_valuation Ω F), ∃ D, injective_covering_map S M.sp D ∧ Disjoint D₀ D

def valuation_reduction_compatibility : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => ∀ x, M.sp x ∉ S.count_in_N →
  x.to_fin_conversion (reduced_coordinate M x) = 1 ∧ X.D (reduced_coordinate M x) = X.D (M.par (M.sp x)) ∧ M.v (M.sp x).1 (reduced_coordinate M x) = 1 ∧
  M.red (M.sp x).1 (reduced_coordinate M x) = reduction_map_lattice_reduction_core M (M.sp x) ∧
  (∀ h, M.v (M.sp x).1 h ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.upper_tail_sup 0 h) →
    ∀ i, witt_congruence_pair b (x.basis_enum (reduced_coordinate M x) i h) ((M.sp x).2.basis_enum (reduction_map_lattice_reduction_core M (M.sp x)) i (M.red (M.sp x).1 h))) ∧
  ∀ (n : ℤ) q, M.minimal_bound_implies_main X n (M.sp x).1 q ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.upper_tail_sup (-(n * X.K y)) q) →
    ∀ i, witt_congruence_pair b (dual_coefficient_map X n (reduced_coordinate M x) x i q) (lifted_polynomial_evaluation S n (reduction_map_lattice_reduction_core M) (M.sp x) i (M.scaled_reduction X n q))

def derivative_reduction_identity : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => ∀ (d : Derivation ℤ Ω Ω) a i, valuation_log_bounded b d →
  Flat L b d → good_element_condition_growth_sequence_moments d a → M.v i (a (M.z i)) ≤ 1 →
    (∀ h, M.v i h ≤ 1 → M.red i (a h) = lifted_derivation_action_lattice_reduction_core_3 M a i * (S.X i).D (M.red i h)) ∧
    ∀ n q, M.minimal_bound_implies_main X n i q ≤ 1 → M.minimal_bound_implies_main X n i (twisted_derivation_apply_lattice_reduction_core X n a q) ≤ 1 ∧
      M.scaled_reduction X n (twisted_derivation_apply_lattice_reduction_core X n a q) i = indexed_twisted_derivation S n (lifted_derivation_action_lattice_reduction_core_3 M a) (M.scaled_reduction X n q) i

def integral_reduction_transfer : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  structured_root_derivation_condition S (lifted_derivation_action_lattice_reduction_core_3 M a) M.sp D (reduction_map_lattice_reduction_core M) N ∧
  (∀ x ∈ D, witt_congruence_pair b (x.basis_enum (reduced_coordinate M x) 1 (a (reduced_coordinate M x))) (degree_limsup_at_epsilon S (lifted_derivation_action_lattice_reduction_core_3 M a) (reduction_map_lattice_reduction_core M) (M.sp x))) ∧
  ∀ β ∈ S.count_in_N, ∀ c, parallelism_condition M β c →
    witt_congruence_pair b (d c / c) (degree_limsup_at_epsilon S (lifted_derivation_action_lattice_reduction_core_3 M a) (reduction_map_lattice_reduction_core M) β + degree_limsup_at_epsilon S (lifted_derivation_action_lattice_reduction_core_3 M a) (reduction_map_lattice_reduction_core M) (S.H_dominates_image β))

def integral_reduction_criterion : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => ∀ (W : Submodule Ω F) (h s : S.ι → F),
  Module.Finite Ω W → ∃ w₀ ∈ W, ∀ w ∈ W,
    (Finset.univ.sup fun i => M.v i (h i - w₀ * s i)) ≤ Finset.univ.sup fun i => M.v i (h i - w * s i)

def solution_lift_to_element : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => ∀ D, injective_covering_map S M.sp D → ∃ N₀ : ℕ, ∀ N ≥ N₀,
  ∀ f, structured_root_derivation_condition S f M.sp D (reduction_map_lattice_reduction_core M) N → (∀ β ∈ S.count_in_N, degree_limsup_at_epsilon S f (reduction_map_lattice_reduction_core M) β + degree_limsup_at_epsilon S f (reduction_map_lattice_reduction_core M) (S.H_dominates_image β) = 0) →
    ∃ w, valuation_height_bounds_2 (node_image X w) D (reduced_coordinate M) N ∧ (∀ i, M.v i (node_image X w (M.z i)) ≤ 1) ∧ lifted_derivation_action_lattice_reduction_core_3 M (node_image X w) = f

def base_lift_condition : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => ∀ d D, valuation_log_bounded b d → injective_covering_map S M.sp D →
  ∃ a N, Integral M b d a D N

def expansion_existence : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ n ≥ (2 : ℤ), ∀ x, M.sp x ∉ S.count_in_N →
  ∃ e, divisor_chart_data X n x (reduced_coordinate M x) e ∧ (∀ j i, M.minimal_bound_implies_main X n i (e j) ≤ 1) ∧
    structured_dual_basis_condition S n (M.sp x) (reduction_map_lattice_reduction_core M) fun j => M.scaled_reduction X n (e j)

def span_surjectivity_condition : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = X.R n 0 → orthogonal_basis b (frame_sup_norm_reduced_basis_valuation X n b) q → is_basis_of L (fun j => M.scaled_reduction X n (q j)) (S.poly_degree_bound_structure n 0)

def integral_flat_approximation_property : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  ∀ n ≥ (1 : ℤ), ∀ (e : valuation_subring_data_reduced_basis_valuation Ω F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ j, q j ∈ X.R n 0) →
    orthogonal_basis b (frame_sup_norm_reduced_basis_valuation X n b) q → (∀ x ∈ D, divisor_chart_data X n x (reduced_coordinate M x) (e x) ∧ ∀ j i, M.minimal_bound_implies_main X n i (e x j) ≤ 1) →
    main_system_property_lattice_reduction_core X n a D (reduced_coordinate M) N e q τ → ∃ l, witt_congruence_pair b τ l ∧
      structured_main_system S n (lifted_derivation_action_lattice_reduction_core_3 M a) M.sp D (reduction_map_lattice_reduction_core M) N (fun x j => M.scaled_reduction X n (e x j)) (fun j => M.scaled_reduction X n (q j)) l

def derivation_extension_property_lattice_reduction_core : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ d (D₀ : Finset (valuation_subring_data_reduced_basis_valuation Ω F))
  (ρ : S.dependent_pair_type → L), valuation_log_bounded b d → Flat L b d → (∀ β ∈ S.count_in_N, ∃ c, parallelism_condition M β c ∧ witt_congruence_pair b (d c / c) (ρ β)) →
    ∃ (a : Derivation ℤ F F) (D : Finset (valuation_subring_data_reduced_basis_valuation Ω F)) (N : ℕ) (σ : L), good_element_condition_growth_sequence_moments d a ∧ D.Nonempty ∧ Disjoint D₀ D ∧
      valuation_height_bounds_2 a D (reduced_coordinate M) N ∧ ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (q : Fin r → F), Submodule.span Ω (Set.range q) = X.R n 0 →
        orthogonal_basis b (frame_sup_norm_reduced_basis_valuation X n b) q → ∃ τ, compatibility_condition_extension_data_boundedness X n a D (reduced_coordinate M) N q τ ∧
          witt_congruence_pair b (4 * τ) ((quadratic_integer_function n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.count_in_N, ρ β)

def quadratic_bound_property_lattice_reduction_core : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a, valuation_log_bounded b d → good_element_condition_growth_sequence_moments d a → ∀ q ∈ X.R 2 0,
  b (frame_deriv_sum X a q) ≤ frame_sup_norm_reduced_basis_valuation X 2 b q ∧ (Flat L b d → S.count_in_N = ∅ → frame_sup_norm_reduced_basis_valuation X 2 b q ≤ 1 → b (frame_deriv_sum X a q) < 1)

def degree_two_span_property : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ b, C.good_function_structure_probabilistic_independence_bounds b → ∃ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = C.X.R 2 0 ∧ orthogonal_basis b.1 (C.ν 2 b) q ∧ ∀ γ i, C.ρ γ (q i) = q i

def unique_approximation_property_lattice_reduction_core : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (τ : Ω) (φ : ring_hom_data L t → ℚ), (∀ b, tau_rho_condition b τ (φ b)) →
    (∀ (b : ring_hom_data L t) ρ, tau_rho_condition b τ ρ → ρ = φ b) ∧ finite_dg_structure (fun b => (φ b : ℝ)) ∧ step_mean (fun b => (φ b : ℝ)) = 0

def structure_equivalence_section_bundle_quotient : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∃ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap L Ω c) = 0) ∧ ∀ b : ring_hom_data L t, ∃ u : Ω, valuation_log_bounded b.1 (u • d) ∧
    (∀ c, c ≠ 0 → ∃ ρ : ℚ, neg_log (b.1 c) = ρ ∧ b.1 (u * d c / c - ρ) < 1) ∧
    ∀ τ (ρ : ℚ), b.1 (u * τ - ρ) < 1 → tau_rho_condition b τ ρ

def short_element_data : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ n ≥ (2 : ℤ), ∀ (r r' : ℕ) (e : Fin r → F)
  (e' : Fin r' → F), is_basis_of Ω e (C.X.R n 0) → is_basis_of Ω e' (C.X.R 2 0) → ∃ τ : Ω, ∀ (b : ring_hom_data L t) (S : galois_frame_structure L)
    (M : reduction_problem_data Ω F S), full_reduction_structure_axioms C.X b.1 M → S.degree_parity_condition → ∃ ρ : ℚ, tau_rho_condition b τ ρ ∧
      (ρ : ℝ) = 13 * neg_log (atom_2 Ω (C.ν n b) e) - quadratic_integer_function n * neg_log (atom_2 Ω (C.ν 2 b) e') +
        (13 * (n * (n - 1) / 2 : ℝ) - quadratic_integer_function n) * M.sum_phi

def lattice_reduction_implies_valuation_axioms_lattice_reduction_core_3 : Prop := conjecture_bundle_reduced_basis_valuation → has_valuation_axioms
def lattice_reduction_implies_derivative_axioms_lattice_reduction_core_2 : Prop := conjecture_bundle_reduced_basis_valuation → has_derivative_axioms
def main_implication_3_lattice_reduction_core : Prop := conjecture_bundle_reduced_basis_valuation → has_valuation_axioms → has_derivative_axioms → has_compatible_deriv_val_axioms
def main_implication_4_lattice_reduction_core : Prop := conjecture_bundle_reduced_basis_valuation → has_valuation_axioms → has_derivative_axioms → has_compatible_deriv_val_axioms → has_tangent_space_axioms
def main_implication_5_lattice_reduction_core : Prop := conjecture_bundle_reduced_basis_valuation → has_valuation_axioms → has_derivative_axioms → graded_trace_decomposition → has_tangent_space_axioms → has_uniqueness_axioms
def main_implication_6_lattice_reduction_core : Prop := conjecture_bundle_reduced_basis_valuation → has_valuation_axioms → has_compatible_deriv_val_axioms → has_existence_axioms
def main_implication_7_lattice_reduction_core : Prop := conjecture_bundle_reduced_basis_valuation → has_valuation_axioms → has_compatible_deriv_val_axioms → has_extension_axioms
def statement_triple_implies_k : Prop := conjecture_bundle_reduced_basis_valuation → has_valuation_axioms → has_derivative_axioms → has_extension_axioms → has_uniqueness_axioms → has_disjoint_union_axioms
def bounded_dependence_growth : Prop := conjecture_bundle_reduced_basis_valuation → has_valuation_axioms → derivation_matrix_trace_formula → matroid_extension
def valuation_derivative_compatibility_chain : Prop := conjecture_bundle_reduced_basis_valuation → has_valuation_axioms → has_compatible_deriv_val_axioms → derivation_sum_formula
def prop_b_lattice_reduction_core : Prop := conjecture_bundle_reduced_basis_valuation → has_valuation_axioms → has_derivative_axioms → has_compatible_deriv_val_axioms → derivation_sum_formula → derivation_linear_in_q
def prop_c_lattice_reduction_core : Prop := conjecture_bundle_reduced_basis_valuation → has_valuation_axioms → has_derivative_axioms → has_compatible_deriv_val_axioms → derivation_sum_formula → derivation_scaling_factorization
def prop_d_lattice_reduction_core : Prop := conjecture_bundle_reduced_basis_valuation → has_valuation_axioms → has_compatible_deriv_val_axioms → derivation_sum_formula → derivation_compatibility_with_morphism
def prop_e_lattice_reduction_core : Prop := conjecture_bundle_reduced_basis_valuation → has_valuation_axioms → has_derivative_axioms → derivation_sum_formula → derivation_linear_in_q → derivation_scaling_factorization → derivation_compatibility_with_morphism → derivation_extension_and_trace
def tangent_space_implies_solution_existence : Prop := has_tangent_space_axioms → existence_of_solution_object
def prop_g_lattice_reduction_core : Prop := conjecture_bundle_reduced_basis_valuation → main_structure_reduced_basis_valuation → solution_transfer_property
def prop_h_lattice_reduction_core : Prop := conjecture_bundle_reduced_basis_valuation → has_valuation_axioms → has_derivative_axioms → graded_trace_decomposition → existence_of_solution_object → solution_transfer_property → trace_formula_with_sigma
def prop_i_lattice_reduction_core : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → main_structure_reduced_basis_valuation → differential_operator_structure → rescale_compat_conditions
def prop_j_lattice_reduction_core : Prop := conjecture_bundle_reduced_basis_valuation → main_structure_reduced_basis_valuation → differential_operator_structure → has_valuation_axioms → rescale_compat_conditions → valuation_reduction_compatibility
def prop_k_lattice_reduction_core : Prop := conjecture_bundle_reduced_basis_valuation → main_structure_reduced_basis_valuation → differential_operator_structure → has_derivative_axioms → rescale_compat_conditions → derivative_reduction_identity
def prop_l_lattice_reduction_core : Prop := conjecture_bundle_reduced_basis_valuation → main_structure_reduced_basis_valuation → has_valuation_axioms → has_compatible_deriv_val_axioms → rescale_compat_conditions → valuation_reduction_compatibility → derivative_reduction_identity → integral_reduction_transfer
def cond_a_b_g_i_k_m_n : Prop := combined_axioms_bundle → integral_reduction_criterion
def prop_n_lattice_reduction_core : Prop := conjecture_bundle_reduced_basis_valuation → main_structure_reduced_basis_valuation → differential_operator_structure → finite_rank_formula → has_valuation_axioms → has_derivative_axioms → has_compatible_deriv_val_axioms → rescale_compat_conditions →
  valuation_reduction_compatibility → solution_lift_to_element
def prop_o_lattice_reduction_core : Prop := conjecture_bundle_reduced_basis_valuation → has_valuation_axioms → has_derivative_axioms → has_compatible_deriv_val_axioms → rescale_compat_conditions → valuation_reduction_compatibility → integral_reduction_transfer → integral_reduction_criterion → solution_lift_to_element →
  base_lift_condition
def prop_p_lattice_reduction_core : Prop := conjecture_bundle_reduced_basis_valuation → main_structure_reduced_basis_valuation → differential_operator_structure → finite_rank_formula → has_valuation_axioms → rescale_compat_conditions → valuation_reduction_compatibility → expansion_existence
def prop_hypothesis_chain_four : Prop := main_structure_reduced_basis_valuation → differential_operator_structure → rescale_compat_conditions → span_surjectivity_condition
def prop_hypothesis_chain_nine : Prop := conjecture_bundle_reduced_basis_valuation → differential_operator_structure → has_valuation_axioms → has_compatible_deriv_val_axioms → rescale_compat_conditions → valuation_reduction_compatibility → derivative_reduction_identity → integral_reduction_transfer → integral_flat_approximation_property
def prop_hypothesis_chain_eight : Prop := has_existence_axioms → trace_formula_with_sigma → rescale_compat_conditions → integral_reduction_transfer → base_lift_condition → expansion_existence → span_surjectivity_condition → integral_flat_approximation_property →
  derivation_extension_property_lattice_reduction_core
def prop_hypothesis_chain_thirteen : Prop := conjecture_bundle_reduced_basis_valuation → main_structure_reduced_basis_valuation → differential_operator_structure → has_valuation_axioms → has_compatible_deriv_val_axioms → derivation_sum_formula → derivation_linear_in_q → rescale_compat_conditions → valuation_reduction_compatibility →
  derivative_reduction_identity → integral_reduction_transfer → base_lift_condition → quadratic_bound_property_lattice_reduction_core
def prop_hypothesis_chain_six : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → main_structure_reduced_basis_valuation → differential_operator_structure → valuation_growth_and_submultiplicativity → degree_two_span_property
def prop_hypothesis_chain_three_short : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → divisibility_condition_artin_hasse_witt_product
def pullback_weight_bundle : Prop := combined_axioms_bundle → combined_coverage_property → derivation_extension_and_trace → divisibility_condition_artin_hasse_witt_product → quadratic_bound_property_lattice_reduction_core → degree_two_span_property → sublevel_set_inclusion
def prop_hypothesis_chain_three_approximation : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → unique_approximation_property_lattice_reduction_core
def prop_def_3 : Prop := conjecture_bundle_reduced_basis_valuation → divisibility_condition_artin_hasse_witt_product → structure_equivalence_section_bundle_quotient
def configuration_from_hypotheses : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → main_structure_reduced_basis_valuation → valuation_growth_and_submultiplicativity → has_derivative_axioms → has_compatible_deriv_val_axioms → has_existence_axioms → has_disjoint_union_axioms →
  matroid_extension → derivation_extension_property_lattice_reduction_core → structure_equivalence_section_bundle_quotient → short_element_data
def six_hypothesis_implication_chain : Prop := combined_axioms_bundle → frame_existence_property_reduced_basis_valuation → valuation_growth_and_submultiplicativity → unique_approximation_property_lattice_reduction_core → short_element_data → delta_function_and_lacunary_formula

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
