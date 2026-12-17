import Proofs.matrix_mixing_variance
import Proofs.collision_probability_bound
import Proofs.lattice_norm_decomposition

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space Finset

namespace pair_index_matrix_bounds

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

theorem divisor_distance_bound [Infinite K] (D D' : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (b : Fin k) (hg : ∀ a ≠ b, D.g a = D'.g a)
    (hz : ∀ a ≠ b, D.z a = D'.z a) {p : K × K} (hp : p ≠ 0) :
    dist (D.mk_step_function_data.support_pair p) (D'.mk_step_function_data.support_pair p) ≤ norm_from_origin (D.z b) + norm_from_origin (D'.z b) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := b.pos; omega⟩
  let drop : matrix_step_filtration_foundations.matrix_step_function_data_structure M (j + 1) → matrix_step_filtration_foundations.matrix_step_function_data_structure M (j + 1) := fun E =>
    { E with z := Function.update E.z b 0, R := Function.update E.R b 0,
             int := fun a => by
               by_cases h : a = b
               · subst h; simpa using lattice_element_bounds_and_evaluations.relation_zero_zero_lattice_element_bounds_and_evaluations
               · simpa [Function.update_of_ne h] using E.int a }
  let lower_step_map : matrix_step_filtration_foundations.matrix_step_function_data_structure M j :=
    { g := D.g ∘ b.succAbove, det := fun v => D.det _,
      reduced_matrix_construction := fun v w h => D.reduced_matrix_construction (b.succAbove_right_injective.ne h),
      z := D.z ∘ b.succAbove, R := D.R ∘ b.succAbove, int := fun v => D.int _ }
  have of_target : ∀ E : matrix_step_filtration_foundations.matrix_step_function_data_structure M (j + 1), dist (E.mk_step_function_data.support_pair p) ((drop E).mk_step_function_data.support_pair p) ≤ norm_from_origin (E.z b) := fun E => by
    refine (matrix_step_filtration_foundations.eval_distance_le_sum_of_distances E (drop E) rfl p hp).trans_eq ?_
    rw [Finset.sum_eq_single b (fun a _ ha => by simp [drop, Function.update_of_ne ha]) (by simp)]
    simp [drop, norm_from_origin]
  have left : ∀ E : matrix_step_filtration_foundations.matrix_step_function_data_structure M (j + 1), (∀ a ≠ b, E.g a = D.g a) → (∀ a ≠ b, E.z a = D.z a) →
      (drop E).mk_step_function_data.support_pair p = lower_step_map.mk_step_function_data.support_pair p := fun E hE h_k_exists => by
    have := matrix_step_filtration_foundations.scaling_under_embedding_shift lower_step_map (drop E) b.succAboveEmb 0
      (fun v => ⟨1, by simp [drop, lower_step_map, hE _ (b.succAbove_ne v)]⟩)
      (fun v => by simp [drop, lower_step_map, h_k_exists _ (b.succAbove_ne v)])
      (fun w hw => by
        obtain rfl : w = b := by simpa using hw
        simp [drop]) p 1 one_ne_zero
    simpa using this
  have e₁ := left D (fun _ _ => rfl) (fun _ _ => rfl)
  have e₂ := left D' (fun a ha => (hg a ha).symm) (fun a ha => (hz a ha).symm)
  have n₁ := of_target D
  have n₂ := of_target D'
  rw [e₁] at n₁
  rw [e₂] at n₂
  linarith [dist_triangle_right (D.mk_step_function_data.support_pair p) (D'.mk_step_function_data.support_pair p) (lower_step_map.mk_step_function_data.support_pair p)]


def pair_index_to_nat {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : ℕ := (finProdFinEquiv (a, σ a) : ℕ) + 1

theorem pair_index_injective {m' : ℕ} (σ : Fin k → Fin m') : Function.Injective (pair_index_to_nat σ) := fun _ _ h =>
  (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (Nat.succ_injective h)))).1

theorem pair_index_bounded {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : 1 ≤ pair_index_to_nat σ a ∧ pair_index_to_nat σ a ≤ k * m' :=
  ⟨Nat.le_add_left 1 _, (finProdFinEquiv (a, σ a)).2⟩

theorem pair_index_update_at_b {m' : ℕ} (σ : Fin k → Fin m') (b : Fin k) (i : Fin m') :
    pair_index_to_nat (Function.update σ b i) b = (finProdFinEquiv (b, i) : ℕ) + 1 := by
  simp [pair_index_to_nat]

theorem pair_index_update_away {m' : ℕ} (σ : Fin k → Fin m') {a b : Fin k} (h : a ≠ b) (i : Fin m') :
    pair_index_to_nat (Function.update σ b i) a = pair_index_to_nat σ a := by
  simp [pair_index_to_nat, Function.update_of_ne h]

variable [CharZero K]

def mk_configured_data (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z s) R) (x : Fin k → ℕ) (hx : Function.Injective x) :
    matrix_step_filtration_foundations.matrix_step_function_data_structure M k where
  g a := matrix_map_int_to_ring K !![1, -(x a : ℤ); 0, 1]
  det a := by simp [Matrix.det_fin_two]
  reduced_matrix_construction a b h := by simpa [matrix_map_int_to_ring] using (hx.ne h).symm
  z a := z (x a)
  R _ := R
  int a := hz _

theorem matrix_family_sum_bound (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z s) R) (x : Fin k → ℕ)
    (hx : Function.Injective x) :
    (mk_configured_data z hz x hx).mk_step_function_data.cofinite_limit_distance (mk_configured_data z hz x hx).mk_step_function_data ≤
      ∑ a, inner_product_form (z (x a)) ((mk_configured_data z hz x hx).mk_step_function_data.support_pair ((x a : K), 1)) := by
  rw [← matrix_step_filtration_foundations.matrix_step_function_data_structure.defect_equals_self_pairing, matrix_step_filtration_foundations.matrix_step_function_data_structure.polynomial_dominates]
  have dg := lattice_element_bounds_and_evaluations.cone_val_nonneg (mk_configured_data z hz x hx).mk_step_function_data
  have reindex_valuation : ∀ a, (mk_configured_data z hz x hx).mk_step_function_data.local_energy_density ((mk_configured_data z hz x hx).g a) ((mk_configured_data z hz x hx).z a)
      ((mk_configured_data z hz x hx).R a) ≤ inner_product_form (z (x a)) ((mk_configured_data z hz x hx).mk_step_function_data.support_pair ((x a : K), 1)) := fun a => by
    have := (matrix_step_filtration_foundations.limUnder_bounded_by ((mk_configured_data z hz x hx).det a) (mk_configured_data z hz x hx).mk_step_function_data _ _
      ((mk_configured_data z hz x hx).int a)).2
    have e : (-(mk_configured_data z hz x hx).g a 0 1, (mk_configured_data z hz x hx).g a 0 0) = ((x a : K), 1) := by
      simp [mk_configured_data, matrix_map_int_to_ring]
    rwa [e] at this
  linarith [Finset.sum_le_sum fun a (_ : a ∈ univ) => reindex_valuation a]

theorem real_inequality_with_inverse {k G E r : ℝ} (hk : 0 < k) (h : G - k * E ≤ k * (2 * r ^ 2)) :
    r ^ 2 + k⁻¹ ^ 2 * G - 2 * k⁻¹ * E ≤ r ^ 2 - k⁻¹ ^ 2 * G + 4 * r ^ 2 * k⁻¹ := by
  have indexed_family_evaluation := mul_le_mul_of_nonneg_left h (sq_nonneg k⁻¹)
  have e₁ : k⁻¹ ^ 2 * (G - k * E) = k⁻¹ ^ 2 * G - k⁻¹ * E := by field_simp
  have e₂ : k⁻¹ ^ 2 * (k * (2 * r ^ 2)) = 2 * r ^ 2 * k⁻¹ := by field_simp
  linarith

end pair_index_matrix_bounds

open pair_index_matrix_bounds in
theorem main_theorem_lattice_approximation_construction_4 : pair_index_matrix_bounds := by
  intro K _ _ M k m' R z r hk hm hz hr
  classical
  have : NeZero m' := ⟨by omega⟩
  let D : (Fin k → Fin m') → matrix_step_filtration_foundations.matrix_step_function_data_structure M k := fun σ => mk_configured_data z hz (pair_index_to_nat σ) (pair_index_injective σ)
  let h : (Fin k → Fin m') → ℕ → M.F := fun σ x => (D σ).mk_step_function_data.support_pair ((x : K), 1)
  let G : (Fin k → Fin m') → ℝ := fun σ => (D σ).mk_step_function_data.cofinite_limit_distance (D σ).mk_step_function_data
  let f : Fin k → (Fin k → Fin m') → ℝ := fun b σ => inner_product_form (z (pair_index_to_nat σ b)) (h σ (pair_index_to_nat σ b))
  let q : (Fin k → Fin m') → Fin k → Fin m' → ℝ := fun σ b i =>
    inner_product_form (z (pair_index_to_nat (Function.update σ b i) b)) (h σ (pair_index_to_nat (Function.update σ b i) b))
  have poly_f : 0 ≤ r := hr 0 ▸ dist_nonneg
  have deg : ∀ σ, G σ ≤ ∑ b, f b σ := fun σ => matrix_family_sum_bound z hz (pair_index_to_nat σ) (pair_index_injective σ)
  have move : ∀ σ b i, f b (Function.update σ b i) - q σ b i ≤ 2 * r ^ 2 := fun σ b i => by
    refine (bregman_one_sided_lipschitz _ _ _).trans ?_
    have of_target : dist (h (Function.update σ b i) (pair_index_to_nat (Function.update σ b i) b))
        (h σ (pair_index_to_nat (Function.update σ b i) b)) ≤ r + r :=
      (divisor_distance_bound (D (Function.update σ b i)) (D σ) b
        (fun a ha => by simp [D, mk_configured_data, pair_index_update_away σ ha])
        (fun a ha => by simp [D, mk_configured_data, pair_index_update_away σ ha]) (lattice_element_bounds_and_evaluations.pair_s_one_ne_zero (K := K) _)).trans_eq
        (congrArg₂ (· + ·) (hr _) (hr _))
    rw [hr]
    nlinarith
  have avg : ∀ σ, (k : ℝ) * (𝔼 s : Fin (k * m'), inner_product_form (z (s + 1)) (h σ (s + 1))) = ∑ b, 𝔼 i, q σ b i := fun σ => by
    rw [← Fintype.expect_equiv finProdFinEquiv (fun p => inner_product_form (z (finProdFinEquiv p + 1)) (h σ (finProdFinEquiv p + 1)))
      _ (fun _ => rfl), ← univ_product_univ, expect_product]
    have := Fintype.card_mul_expect fun b : Fin k => 𝔼 i, q σ b i
    rw [Fintype.card_fin] at this
    rw [← this]
    simp only [q, pair_index_update_at_b]
  have swap : 𝔼 σ, ∑ b, 𝔼 i, f b (Function.update σ b i) = 𝔼 σ, ∑ b, f b σ := by
    rw [expect_sum_comm, expect_sum_comm]
    exact sum_congr rfl fun b _ => lattice_element_bounds_and_evaluations.expectation_update_swap (f b) b
  have bound : ∀ σ, ∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i ≤ k * (2 * r ^ 2) := fun σ => by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ _b : Fin k, 2 * r ^ 2 := sum_le_sum fun b _ => by
          rw [← expect_sub_distrib]
          exact expect_le univ_nonempty fun i _ => move σ b i
      _ = k * (2 * r ^ 2) := by simp
  have mean : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), inner_product_form (z (s + 1)) (h σ (s + 1))) ≤ k * (2 * r ^ 2) := by
    have le : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), inner_product_form (z (s + 1)) (h σ (s + 1))) ≤
        𝔼 σ, ((∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) +
          (∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i)) :=
      expect_le_expect fun σ _ => by rw [avg]; linarith [deg σ]
    have e : 𝔼 σ, (∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) = 0 := by
      rw [expect_sub_distrib, swap, sub_self]
    rw [expect_add_distrib, e, zero_add] at le
    exact le.trans (expect_le univ_nonempty fun σ _ => bound σ)
  obtain ⟨σ, -, hσ⟩ := exists_le_of_expect_le univ_nonempty mean
  refine ⟨pair_index_to_nat σ, D σ, pair_index_bounded σ, fun a => rfl, fun a => rfl, fun a => rfl, ?_⟩
  have norm : ∀ x : ℕ, norm_from_origin (h σ x) ^ 2 = G σ := fun x => ((D σ).mk_step_function_data.self_cross_ratio_is_square (lattice_element_bounds_and_evaluations.pair_s_one_ne_zero _)).symm
  have term : ∀ s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 =
      r ^ 2 + (k : ℝ)⁻¹ ^ 2 * G σ - 2 * (k : ℝ)⁻¹ * inner_product_form (z (s + 1)) (h σ (s + 1)) := fun s => by
    rw [dist_sq_formula_geodesic_square_embedding, norm_smul_normed_cone_structure, bregman_smul_right, hr, mul_pow, norm]
    push_cast
    ring
  have zero : norm_from_origin ((k : ℝ≥0)⁻¹ • (D σ).mk_step_function_data.support_pair (0, 1)) ^ 2 = (k : ℝ)⁻¹ ^ 2 * G σ := by
    rw [norm_smul_normed_cone_structure, mul_pow, ← (D σ).mk_step_function_data.self_cross_ratio_is_square (lattice_element_bounds_and_evaluations.pair_s_one_ne_zero _)]
    push_cast
    rfl
  have : NeZero (k * m') := ⟨Nat.mul_ne_zero hk.ne' hm.ne'⟩
  change 𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 ≤ _
  rw [expect_congr rfl fun s _ => term s, zero, expect_sub_distrib, expect_add_distrib, ← mul_expect,
    ← mul_expect, Fintype.expect_const, Fintype.expect_const, div_eq_mul_inv]
  exact real_inequality_with_inverse (by exact_mod_cast hk) hσ

end bounded_height_framework.E.lattice_approximation_construction
