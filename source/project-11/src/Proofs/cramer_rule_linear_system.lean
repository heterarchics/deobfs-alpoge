import Proofs.height_reduction_system
import Proofs.mv_poly_l1_norm
import Proofs.rank_factorization_growth

section

noncomputable section
namespace multivariate_polynomial_homogeneous.height_bound_framework_3.recursive_height_bound_chain
open bounded_height_framework bounded_height_framework.V _root_.diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V.algebraic_independence_bounding height_bound_framework_3.derivation_height_bounds
open Fintype (card)

namespace single_point_extension

def extend_with_single_linear_algebra_extension {ι R : Type} {r : ℕ} [DecidableEq ι] [AddCommMonoid R] (e : Fin r → ι) (l₀ : ι)
    (v : Fin r → R) (d : R) :
    ι → R :=
  Function.extend e v 0 + (Pi.single l₀ d : ι → R)

theorem extend_with_single_ring_hom {ι R S : Type} {r : ℕ} [DecidableEq ι] [CommRing R] [CommRing S] (φ : R →+* S)
    (e : Fin r → ι) (l₀ : ι) (v : Fin r → R) (d : R) (l : ι) :
    φ (extend_with_single_linear_algebra_extension e l₀ v d l) = extend_with_single_linear_algebra_extension e l₀ (φ ∘ v) (φ d) l := by
  unfold extend_with_single_linear_algebra_extension
  rw [Pi.add_apply, Pi.add_apply, map_add, Function.apply_extend φ]
  congr 1
  · congr 1
    funext x
    simp
  · by_cases h : l = l₀
    · subst h
      simp
    · simp [h]

theorem inner_product_extend_single {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] {r : ℕ}
    {e : Fin r → ι}
    (he : Function.Injective e) (l₀ : ι) (v : Fin r → K) (d : K) (w : ι → K) :
    ∑ l, w l * extend_with_single_linear_algebra_extension e l₀ v d l = ∑ k, w (e k) * v k + w l₀ * d := by
  unfold extend_with_single_linear_algebra_extension
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · symm
    refine Fintype.sum_of_injective e he _ _ (fun l hl => ?_) (fun k => ?_)
    · simp [Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩)]
    · rw [he.extend_apply]
  · simp [Pi.single_apply]

theorem cramer_rule_orthogonality {μ ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (M : μ → ι → K) {r : ℕ}
    {f : Fin r → μ} {e : Fin r → ι} (he : Function.Injective e) (l₀ : ι)
    (h_deformation : ∀ m, M m ∈ Submodule.span K (Set.range (M ∘ f))) (m : μ) :
    ∑ l, M m l * extend_with_single_linear_algebra_extension e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l = 0 := by
  set N : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => M (f i) (e j)
  set a := extend_with_single_linear_algebra_extension e l₀ (fun k => (N.updateCol k fun i => M (f i) l₀).det) (-N.det)
  let φ : (ι → K) →ₗ[K] K :=
    { toFun := fun w => ∑ l, w l * a l
      map_add' := fun w w' => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [mul_assoc, Finset.mul_sum] }
  have height_bound_bilinear : ∀ i, φ (M (f i)) = 0 := fun i => by
    change ∑ l, M (f i) l * a l = 0
    rw [inner_product_extend_single he]
    have boolean_component_weight : ∀ k, (N.updateCol k fun i => M (f i) l₀).det = N.cramer (fun i => M (f i) l₀) k :=
      fun k => (Matrix.cramer_apply _ _ k).symm
    have h : ∑ k, M (f i) (e k) * (N.cramer fun i => M (f i) l₀) k = N.det * M (f i) l₀ := by
      have h' := congrFun (Matrix.mulVec_cramer N fun i => M (f i) l₀) i
      simpa [Matrix.mulVec, dotProduct, N] using h'
    simp only [boolean_component_weight]
    rw [h]
    ring
  have hle : Submodule.span K (Set.range (M ∘ f)) ≤ LinearMap.ker φ :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ height_bound_bilinear i
  exact hle (h_deformation m)

theorem nonzero_det_implies_injective {μ ι K : Type} [Field K] (M : μ → ι → K) {r : ℕ} {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0) : Function.Injective e := by
  intro k k' degree_le_x
  by_contra kernel_nonzero
  exact h (Matrix.det_zero_of_column_eq kernel_nonzero fun i => by simp [degree_le_x])

theorem annihilator_implies_extra_index {μ ι K : Type} [Fintype ι] [Field K] (M : μ → ι → K) {r : ℕ}
    {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0)
    (h_solution_exists : ∃ a : ι → K, a ≠ 0 ∧ ∀ m, ∑ l, M m l * a l = 0) : ∃ l₀, l₀ ∉ Set.range e := by
  obtain ⟨a, ha, hm⟩ := h_solution_exists
  by_contra cubic_diophantine_bound_for_helper_fn
  push Not at cubic_diophantine_bound_for_helper_fn
  have he := nonzero_det_implies_injective M h
  have hmul : (Matrix.of fun i j => M (f i) (e j)).mulVec (a ∘ e) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply]
    rw [Fintype.sum_of_injective e he _ (fun l => M (f i) l * a l) (fun l hl => absurd (cubic_diophantine_bound_for_helper_fn l) hl)
      (fun k => rfl)]
    exact hm (f i)
  have hz := Matrix.eq_zero_of_mulVec_eq_zero h hmul
  exact ha (funext fun l => by
    obtain ⟨k, rfl⟩ := cubic_diophantine_bound_for_helper_fn l
    exact congrFun hz k)

theorem growing_function_dominates_double {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : g * (g + g) ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  rcases g with _ | g
  · simp
  · calc (g + 1) * (g + 1 + (g + 1)) ≤ (g + 1 + 2) * ((g + 1 + 2) * (g + 1 + 2)) :=
          Nat.mul_le_mul (by omega) (by nlinarith)
      _ = (g + 1 + 2) ^ 3 := by ring
      _ ≤ (g + 1 + 2) ^ (g + 1 + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end single_point_extension

open single_point_extension in
theorem lift_implies_bounded_linear_system : single_point_extension := by
  intro G G' hL hQ g F π μ ι _ _ _ _ p A hι hA h_solution_exists
  classical
  set M : μ → ι → F := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, det_bound_divisibility, h_deformation⟩ := derivation_height_bounds.size_parameter_class.cramer_rule_determinant.matrix_rank_factorization M
  have he := nonzero_det_implies_injective M det_bound_divisibility
  obtain ⟨l₀, hl₀⟩ := annihilator_implies_extra_index M det_bound_divisibility h_solution_exists
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    extend_with_single_linear_algebra_extension e l₀ (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* F := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] F).toRingHom
  have is_unit_preserved_under_ring_map : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = extend_with_single_linear_algebra_extension e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [extend_with_single_ring_hom]
    congr 1
    · funext k
      simp only [Function.comp_apply, is_unit_preserved_under_ring_map]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, P,
          Matrix.of_apply]
      split_ifs <;> rfl
    · rw [map_neg, is_unit_preserved_under_ring_map]
      rfl
  have hr : r ≤ g := by simpa using (Fintype.card_le_of_injective e he).trans hι
  have hsize : r * (g + r) ≤ G g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (growing_function_dominates_double hL.1 g)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ l, main_estimates_and_descent (G g) (Q l) := by
    intro l
    have bounded_height_matrix : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, main_estimates_and_descent g (N i j)) →
        main_estimates_and_descent (G g) N.det := fun N hN =>
      derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (by simpa using hsize) (derivation_height_bounds.polynomial_l1_norm_height.gheight_matrix_det N hN)
    by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have kernel_nonzero : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, extend_with_single_linear_algebra_extension, Pi.add_apply, he.extend_apply, Pi.single_apply, kernel_nonzero, ↓reduceIte,
          add_zero]
      refine bounded_height_matrix _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, extend_with_single_linear_algebra_extension, Pi.add_apply,
        Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩), Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact derivation_height_bounds.polynomial_l1_norm_height.neg_preserves_height_bound (bounded_height_matrix _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact derivation_height_bounds.polynomial_l1_norm_height.of_zero_x _
  refine ⟨fun l => φ (Q l), ?_, fun l => ?_, fun m => ?_⟩
  · intro h0
    have h := congrFun h0 l₀
    rw [heval] at h
    simp only [extend_with_single_linear_algebra_extension, Pi.add_apply, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, neg_eq_zero] at h
    exact det_bound_divisibility h
  · have hq : bounded_rational_expression (G g) p (φ (Q l)) :=
      ⟨Q l, 1, homogeneous_poly_eval_bound_galois_valuation_analytic_structure l, by simpa using derivation_height_bounds.polynomial_l1_norm_height.height_C_polynomial_l1_norm_height (σ := π) (g := G g) (m := 1)
                                                                                       (by simpa using Nat.one_le_two_pow),
        by simp, by simp [φ]⟩
    have h1 := hQ (G g) F π p _ hq
    have hpos : 0 ≤ 1 + ∑ k, ht (p k) := by
      have : ∀ k, 0 ≤ ht (p k) := fun k =>
          div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => this k]
    have h_iso : G (G g) ≤ G' g := by
      have h3 := derivation_height_bounds.size_parameter_class.cramer_rule_determinant.triple_iterate_bounded_by_iterate_99 hL.1 g
      have hmono : G (G g) ≤ G (G (G g)) := hL.1.1 (derivation_height_bounds.size_parameter_class.cramer_rule_determinant.nonstrict_growth hL.1 _)
      exact (hmono.trans h3).trans (hL.2 g)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hpos)
    exact_mod_cast h_iso
  · have h := cramer_rule_orthogonality M he l₀ h_deformation m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]

end multivariate_polynomial_homogeneous.height_bound_framework_3.recursive_height_bound_chain
