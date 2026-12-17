module

public import Proofs.matrix_prime_defect

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

def entropy_bound_m (m : ℕ) : ℝ := m * Real.log (2 * m)
def product_of_denominators_entropy_decomposition_determinant {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : ℕ := ∏ p : κ × ι, (t p.1 p.2).den
def clear_denominators_matrix {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : Matrix κ ι ℤ :=
  fun k i => ((product_of_denominators_entropy_decomposition_determinant t : ℚ) * t k i).num
def matrix_bounded_by_entropy_decomposition_determinant {ι κ : Type} (t : Matrix κ ι ℚ) (N : ℝ) : Prop := ∀ k i, |(t k i : ℝ)| ≤ N
def step_function_is_staircase {L : Type} [valued_complete_lattice L] (y : step_function_structure_entropy_decomposition_determinant L) (δ R : ℝ) : Prop :=
  (∀ a, y.step a = y.step (δ * ⌈a / δ⌉)) ∧ y.step (-R) = ⊤ ∧ ∀ a > R, y.step a = ⊥
def ht (p : ℤ × ℤ) : ℝ := Real.log (max p.1.natAbs p.2.natAbs : ℕ)
def imag_det_def (p : ℤ × ℤ) : ℚ × ℚ := (p.1, p.2)

namespace matroid_structure_entropy_decomposition_determinant_3
variable (A : matroid_structure_entropy_decomposition_determinant_3)
def vec_single_of_vanishing (ℓ : Nat.Primes) (y z : A.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.conjugate_tau ℓ ((y ⊞₂ z).step c))
    (s.sup fun a => A.conjugate_tau ℓ (y.step a ⊓ z.step (c - a)))).toReal
def prime_eval_at_point (ℓ : Nat.Primes) {ι : Type} [Fintype ι] (S : A.M.Sub ι) (n : A.X ℓ) : ℝ :=
  (A.pl ℓ).T.limit_under_at_top_def (A.conjugate_tau ℓ S) n.pt.1
def local_correction_term_submodule_elimination_and_entropy (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (n : A.X ℓ) : ℝ :=
  A.local_relative_measure ℓ t S - A.prime_eval_at_point ℓ S n + A.prime_eval_at_point ℓ (equiv_extension_pointwise_iff t S) n + A.prime_eval_at_point ℓ (g_S_bound t S) n
structure geometric_data (A : matroid_structure_entropy_decomposition_determinant_3) where
  supp : Finset Nat.Primes
  n : ∀ ℓ, A.X ℓ
  atom_2 : ∀ ℓ, (A.pl ℓ).atom_2 (n ℓ) = 0
def local_log_bilinear_form (ℓ : Nat.Primes) (u : ℤ) (y z : A.M.F) : ℝ :=
  Real.log ℓ * (A.pl ℓ).b y ((A.pl ℓ).nonunit_iff_valuation_lt_one ((padicValInt ℓ u : ℝ≥0) • z))
def power_param (u : ℤ) (y z : A.M.F) : ℝ := ∑ᶠ ℓ : Nat.Primes, A.local_log_bilinear_form ℓ u y z
structure bounded_matrix_family (A : matroid_structure_entropy_decomposition_determinant_3) (k : ℕ) extends matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k where
  parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = matrix_map_int_to_ring ℚ (parameterized_level_map v)
  one : ∀ v, (parameterized_level_map v).det = 1
  fin : ∀ v, A.finite_step_range_condition (z v)
  H : ℕ
  bound : ∀ v, matrix_max_abs_entry (parameterized_level_map v) ≤ H
variable {A}
def bounded_matrix_family.u {k} (E : bounded_matrix_family A k) (v : Fin k) (p : ℤ × ℤ) : ℤ := E.parameterized_level_map v 0 0 * p.1 + E.parameterized_level_map v 0 1 * p.2
def bounded_matrix_family.matrix_family_local_compat {k} (E : bounded_matrix_family A k) (P : Nat.Primes) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.res P).M k) : Prop :=
  (∀ v, E'.g v = matrix_map_int_to_ring _ (E.parameterized_level_map v)) ∧ (∀ v, E'.z v = A.field_map P (E.z v)) ∧ E'.R = E.R
def geometric_data.triv (A : matroid_structure_entropy_decomposition_determinant_3) : geometric_data A := ⟨∅, fun ℓ => (A.pl ℓ).nonunit_iff_valuation_lt_one 0, fun ℓ => ((A.pl ℓ).g_lipschitz_and_bilinear_bound 0 0).2.1⟩
end matroid_structure_entropy_decomposition_determinant_3

namespace entropy_structure
open matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {ι κ : Type} [Fintype ι] [Fintype κ]
def D (y : A.M.F) : ℝ := -∫ a, d.deg (y.step a)
def atom_2 (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  d.deg S - d.deg (equiv_extension_pointwise_iff t S) - d.deg (matroid_structure_entropy_decomposition_determinant_3.g_S_bound t S) + A.delta_i t S
def entropy_adjusted_by_matrix (S : A.M.Sub ι) (t : Matrix κ ι ℚ) : ℝ :=
  d.atom_2 S (clear_denominators_matrix t) - finite_strict_complete_distance.theta_log_map (M := A.M) (S.map t) * Real.log (product_of_denominators_entropy_decomposition_determinant t)
def entropy_with_trivial_index (S₀ : A.M.Sub ι) (t : Matrix Unit ι ℚ) (S : A.M.Sub Unit) : ℝ := d.entropy_adjusted_by_matrix (S₀ ⊓ S.preimage_2 t) t
def _root_.entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.step_submodule_from_function (z : A.M.F) (R : ℕ) : A.M.Sub (Fin (2 * R + 1)) :=
  matrix_step_filtration_foundations.singletons_iInf fun i => z.step (((i : ℕ) : ℝ) - R)
def _root_.entropy_decomposition_determinant.power_matrix_unit_fin (x : ℚ) (R : ℕ) : Matrix Unit (Fin (2 * R + 1)) ℚ := fun _ i => x ^ (((i : ℕ) : ℤ) - R)
def cross_entropy_sum (y z : A.M.F) (R' R : ℕ) (x : ℚ) : ℝ :=
  ∑ i ∈ Finset.Ioc (-(R' : ℤ)) R', (d.entropy_with_trivial_index (step_submodule_from_function z R) (power_matrix_unit_fin x R) (y.step i) -
    finite_strict_complete_distance.theta_log_map (y.step i) * (z.step_mean * Real.log |(x : ℝ)|))
def degree_plus_weighted_log (ν : geometric_data A) (S : A.M.Sub ι) : ℝ := d.deg S + ∑ ℓ ∈ ν.supp, Real.log ℓ * A.prime_eval_at_point ℓ S (ν.n ℓ)
def corrected_integral_def (ν : geometric_data A) (y : A.M.F) : ℝ := d.D y - ∑ ℓ ∈ ν.supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)
def joint_deficiency (y z : A.M.F) : ℝ :=
  d.D y + d.D z - d.D (y ⊞₂ z) - ∑' ℓ : Nat.Primes, Real.log ℓ * A.vec_single_of_vanishing ℓ y z

variable (C : ℝ)

def bounded_approximation_property_height_and_prime_bounds : Prop := ∀ (x : path_x pair_index_type_entropy_decomposition_determinant) δ θ (h : 0 < δ) (a : ℝ≥0), x.exact_normal_structure →
  A.finite_step_range_condition (((A.F x).quantize_step δ θ h).is_rat_trunc a) ∧ d.D (((A.F x).quantize_step δ θ h).is_rat_trunc a) ≤ C * (p_adic_norm_formula (A.F x) + δ)

def triangle_and_distance_bounds : Prop := ∀ y z δ R, 0 < δ → δ ≤ R → A.finite_step_range_condition y → A.finite_step_range_condition z → step_function_is_staircase y δ R → step_function_is_staircase z δ R →
  -(C * R * Real.log (2 * R / δ)) ≤ d.joint_deficiency y z

def partitioned_height_bound : Prop :=
  ∀ (B : ℕ) (I : Fin B → Finset pair_index_type_entropy_decomposition_determinant) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (ν : geometric_data A) (c : Nat.Primes → Fin B) (a : ℝ),
    Pairwise (fun i j => Disjoint (I i) (I j)) →
    (∀ ℓ ∈ ν.supp, ∀ h ∈ lift_matrix_invariance (submodule_family_from_aux (I (c ℓ))), (g * h * g⁻¹) • ν.n ℓ = ν.n ℓ) →
    (∀ i, ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) chain_of_boxes.o * Real.log ℓ ≤ a) →
    ∀ y (R : ℕ), A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → -d.corrected_integral_def ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * p_adic_norm_formula y.is_rat_of + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)

def elliptic_height_bound : Prop := ∀ {k} (E : bounded_matrix_family A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 → E.bounded_prime_predicate (imag_det_def p) →
  d.D (E.box_sum_over_finite_set (imag_det_def p)) ≤ ∑ v, d.D (E.z v) + E.is_real_vector ^ 2 * ht p + C * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector)

def _root_.entropy_decomposition_determinant.error_term_polynomial (C : ℝ) (k R H : ℕ) : ℝ :=
  C * k ^ 3 * R ^ 2 * Real.log (2 * H) + C * (k * R) ^ 2 * Real.log (2 * k * R)

def elliptic_height_decomposition : Prop :=
  ∀ {k} (E : bounded_matrix_family A k) (R : ℕ) (p : ℤ × ℤ) (ν : geometric_data A), (∀ v, E.R v = R) → IsCoprime p.1 p.2 →
    E.bounded_prime_predicate (imag_det_def p) → (∀ ℓ ∈ ν.supp, ∀ v, ¬ ((ℓ : ℕ) : ℤ) ∣ E.u v p) →
    (ht p * p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def p)).is_rat_of ^ 2 - ∑ v, d.corrected_integral_def ν (E.z v) - error_term_polynomial C k R E.H -
        4 * k * R ^ 2 * ∑ v, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.power_param (E.u v p) (E.box_sum_over_finite_set (imag_det_def p)) (E.z v) - d.corrected_integral_def ν (E.box_sum_over_finite_set (imag_det_def p))) ∧
    (∀ v, A.power_param (E.u v p) (E.box_sum_over_finite_set (imag_det_def p)) (E.z v) ≤
      ht p * p_adic_norm_formula (E.z v).is_rat_of * p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def p)).is_rat_of + error_term_polynomial C k R E.H) ∧
    ∀ v₀, E.parameterized_level_map v₀ = 1 → p.1.natAbs < p.2.natAbs →
      ht p * p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def p)).is_rat_of ^ 2 - ∑ v, d.corrected_integral_def ν (E.z v) - error_term_polynomial C k R E.H -
        4 * k * R ^ 2 * ∑ v with v ≠ v₀, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.power_param (E.u v p) (E.box_sum_over_finite_set (imag_det_def p)) (E.z v) +
        d.cross_entropy_sum (E.box_sum_over_finite_set (imag_det_def p)) (E.z v₀) (k * R) R (p.2 / p.1) - d.corrected_integral_def ν (E.box_sum_over_finite_set (imag_det_def p))

def prime_weighted_height_increment : Prop := ∀ {k} (E : bounded_matrix_family A k), ∃ energy_minus_max_def : Nat.Primes → ℝ, (∀ P, 0 ≤ energy_minus_max_def P) ∧
  (∀ s : Finset Nat.Primes, ∑ P ∈ s, energy_minus_max_def P * Real.log P ≤
    2 * E.is_real_vector * (∑ v, d.D (E.z v) + C * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector))) ∧
  ∀ P (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.res P).M k), E.matrix_family_local_compat P E' →
    (∀ (p : ℚ × ℚ) (p' : algebraic_closure_zmod P × algebraic_closure_zmod P), p ≠ 0 → p' ≠ 0 →
      p_adic_norm_formula ((E'.h (A.res P).mass).box_sum_over_finite_set p') ^ 2 = p_adic_norm_formula ((E.h A.mass).box_sum_over_finite_set p) ^ 2 + 2 * energy_minus_max_def P) ∧
    ∀ p : ℤ × ℤ, E'.bounded_prime_predicate (p.1, p.2) →
      dist (A.field_map P (E.box_sum_over_finite_set (imag_det_def p))) (E'.box_sum_over_finite_set (p.1, p.2)) ^ 2 ≤ 4 * E.is_real_vector * energy_minus_max_def P

def local_height_error_bound {k} (E : bounded_matrix_family A k) (p : ℤ × ℤ) : ℝ :=
  C * (E.is_real_vector + 1) ^ 2 * (∑ v, d.D (E.z v) + (E.is_real_vector + 1) ^ 2 * (Real.log (2 * E.H * (E.is_real_vector + 1)) + ht p))

def node_condition : Prop := ∀ {k} (E : bounded_matrix_family A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 →
  A.finite_step_range_condition ((E.h A.mass).box_sum_over_finite_set (imag_det_def p)) ∧ d.D ((E.h A.mass).box_sum_over_finite_set (imag_det_def p)) ≤ d.local_height_error_bound C E p ∧
  ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.local_height_error_bound C E p) ∧
    ∀ P (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.res P).M k), E.matrix_family_local_compat P E' →
      dist (A.field_map P ((E.h A.mass).box_sum_over_finite_set (imag_det_def p))) ((E'.h (A.res P).mass).box_sum_over_finite_set (p.1, p.2)) ^ 2 ≤ 4 * E.is_real_vector * err P

def auxiliary_condition_height_and_prime_bounds : Prop := ∀ {k} (E : bounded_matrix_family A k), E.bounded_prime_predicate (0, 1) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
  (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
    ∑ v, d.D (E.z v) + C * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector)) ∧
  ∀ (u : ℤ) (ℓ : Nat.Primes) (z' : A.M.F) (R' : ℕ), u ≠ 0 → E.bounded_prime_predicate (u, 1) → A.finite_step_range_condition z' → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z' R' →
    padicValInt ℓ u * ((E.h A.mass).local_energy_density 1 z' R' - z'.step_mean * ∑ v, (E.z v).step_mean) - 2 * R' * τ₀ ℓ ≤
      (A.pl ℓ).b (E.box_sum_over_finite_set (u, 1)) ((A.pl ℓ).nonunit_iff_valuation_lt_one ((padicValInt ℓ u : ℝ≥0) • z'))

def descent_inequality : Prop :=
  ∀ (a b c : ℕ) (E : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M 4) (R₀ R₁ : ℕ) (ν : geometric_data A), 1 ≤ a → a ≤ b → a + b = c →
    Nat.Coprime a b → 1 ≤ R₀ → 1 ≤ R₁ → (∀ v, A.finite_step_range_condition (E.z v)) → E.R = ![R₀, R₀, R₀, R₁] →
    (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] →
    (∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
    -d.corrected_integral_def ν (E.z 3) + A.power_param a (E.z 3) (E.z 0) + A.power_param b (E.z 3) (E.z 1) + A.power_param c (E.z 3) (E.z 2) +
        d.cross_entropy_sum (E.z 3) (E.z 0) R₁ R₀ (c / a) ≤
      Real.log c * p_adic_norm_formula (E.z 3).is_rat_of * p_adic_norm_formula (E.box_sum_over_finite_set (1, -1)).is_rat_of + 9 * R₁ ^ 2 * Real.log c +
        (d.corrected_integral_def ν (E.z 0) + d.corrected_integral_def ν (E.z 1) + d.corrected_integral_def ν (E.z 2)) - d.corrected_integral_def ν (E.box_sum_over_finite_set (1, -1)) +
        C * E.is_real_vector ^ 3 * Real.log (2 * E.is_real_vector)

structure good_curve_structure : Prop where
  nonneg : 0 ≤ C
  ring_component_def : d.bounded_approximation_property_height_and_prime_bounds C
  box : d.triangle_and_distance_bounds C
  partitioned_height : d.partitioned_height_bound C
  elliptic_height : d.elliptic_height_bound C
  elliptic_height_decomp : d.elliptic_height_decomposition C
  goodReduction : d.prime_weighted_height_increment C
  node : d.node_condition C
  local_contribution : d.auxiliary_condition_height_and_prime_bounds C
  descent_inequality_2 : d.descent_inequality C

def _root_.entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.cubic_dominated_by_u_approximate_embedding_pairing (A : matroid_structure_entropy_decomposition_determinant_3) (lam : ℕ → ℕ) (c : ℕ) (y : ℕ → A.M.F) : Prop :=
  ∀ J, A.finite_step_range_condition (y J) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y J) (c * lam J)

structure ultrafilter_limit_structure_height_and_prime_bounds (𝒰 : Ultrafilter ℕ) (u lam : ℕ → ℕ) where
  𝔏 : Type
  [rk : valued_complete_lattice 𝔏]
  v : theory_with_continuous_lub 𝔏
  cls : (ℕ → A.M.F) → step_function_structure_entropy_decomposition_determinant 𝔏
  mv : (ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) →* (v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X ≃ᵢ v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X)
  matvec_mem_S : ∀ g, ∀ n ∈ v.B, mv g n ∈ v.B
  lub_invariant_under_mv : ∀ g n, v.atom_2 (mv g n) = v.atom_2 n
  map_preserves_bottom : ∀ g, mv g chain_of_boxes.o = chain_of_boxes.o
  inner_product_convergence_lattice_data_construction : ∀ c y z, A.cubic_dominated_by_u_approximate_embedding_pairing lam c y → A.cubic_dominated_by_u_approximate_embedding_pairing lam c z →
    Tendsto (fun J => fin_sum_inclusion (y J) (z J) / (lam J : ℝ) ^ 2) 𝒰 (𝓝 (fin_sum_inclusion (cls y) (cls z)))
  norm_convergence : ∀ c y, A.cubic_dominated_by_u_approximate_embedding_pairing lam c y → Tendsto (fun J => (y J).step_mean / lam J) 𝒰 (𝓝 (cls y).step_mean)
  ultralimit_additive : ∀ c y z, A.cubic_dominated_by_u_approximate_embedding_pairing lam c y → A.cubic_dominated_by_u_approximate_embedding_pairing lam c z → cls (fun J => y J ⊞₂ z J) = cls y ⊞₂ cls z
  scaled_distance_convergence : ∀ c y z (ξ : ℝ≥0), A.cubic_dominated_by_u_approximate_embedding_pairing lam c y → A.cubic_dominated_by_u_approximate_embedding_pairing lam c z →
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) 𝒰 (𝓝 (dist (ξ • cls y) (cls z)))
  equivariant_linear_map : ∀ c y (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant), A.cubic_dominated_by_u_approximate_embedding_pairing lam c y →
    v.nonunit_iff_valuation_lt_one (cls fun J => A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear (g J) (y J)) = mv g (v.nonunit_iff_valuation_lt_one (cls y))
  field_ext_b_invariant : ∀ c y (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) n, A.cubic_dominated_by_u_approximate_embedding_pairing lam c y →
    v.b (cls fun J => A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear (g J) (y J)) (mv g n) = v.b (cls y) n
  h_entropy_bound_3 : ∀ (c : ℕ) (y z : ℕ → A.M.F) (R' R : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ≥0),
    (∀ J, A.finite_step_range_condition (y J) ∧ A.finite_step_range_condition (z J) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y J) (R' J) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z J) (R J) ∧
      R' J ≤ c * lam J ∧ R J ≤ c * lam J ∧ 1 ≤ |x J|) →
    Tendsto (fun J => Real.log |(x J : ℝ)| / Real.log (u J)) 𝒰 (𝓝 ξ) →
    Tendsto (fun J => d.cross_entropy_sum (y J) (z J) (R' J) (R J) (x J) / ((lam J : ℝ) ^ 2 * Real.log (u J))) 𝒰
      (𝓝 (v.b (cls y) (v.nonunit_iff_valuation_lt_one (ξ • cls z))))
  cubic_dominated_unique : ∀ c y z (κ : ℝ), A.cubic_dominated_by_u_approximate_embedding_pairing lam c y → A.cubic_dominated_by_u_approximate_embedding_pairing lam c z →
    (∀ᶠ J in (𝒰 : Filter ℕ), d.joint_deficiency (y J) (z J) ≤ κ * ((lam J : ℝ) ^ 2 * Real.log (u J))) →
    ∀ n ∈ v.B, v.atom_2 n = 0 → v.b (cls y) n + v.b (cls z) n - κ ≤ v.b (cls y ⊞₂ cls z) n

attribute [instance] ultrafilter_limit_structure_height_and_prime_bounds.rk

end entropy_structure
end entropy_decomposition_determinant
