module
public import Proofs.derivation_valuation_extension
public import Proofs.vandermonde_derivation_ratio
public import Proofs.valuation_subring_membership

@[expose] public section

noncomputable section
namespace bounded_height_framework.derivation_valuation_main.gaussian_space_structure
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_counting_lift.resultant_valuation_derivations

theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {a : K} {g g' : ℕ}
    (h : bounded_dependence_with_constant g y a) (hg : g ≤ g') : bounded_dependence_with_constant g' y a := by
  obtain ⟨H, hH, ⟨h₁, h₂⟩, hz⟩ := h
  exact ⟨H, hH, ⟨h₁.trans hg, h₂.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling {σ K : Type} [Field K] {p : MvPolynomial σ ℤ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : K) (x : σ → K) :
    aeval (fun i => c * x i) p = c ^ d * aeval x p := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have total_coeff_degree := hp (mem_support_iff.1 hs)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hd : ∑ i ∈ s.support, s i = d := by
    rw [← total_coeff_degree]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hd]
  ring

theorem aeval_ratio_scaling (P : Pair) (b : Fin (P.M + 1)) (j : Fin P.r) :
    aeval (fun i => P.x i / P.x b) (P.g j) = (P.x b)⁻¹ ^ P.deg j * aeval P.x (P.g j) := by
  rw [← aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling (P.homogeneous j)]
  simp only [div_eq_inv_mul]

theorem ratio_degree_bound (P : Pair) {g : ℕ} (hg : 1 ≤ g) (i b : Fin (P.M + 1)) :
    bounded_rational_expression g P.x (P.x i / P.x b) := by
  have hX : ∀ l : Fin (P.M + 1), bounded_height_number_field_structure g (X l : MvPolynomial (Fin (P.M + 1)) ℤ) := fun l =>
    ⟨by simpa using hg, by simp [support_X, coeff_X, Nat.one_le_two_pow]⟩
  exact ⟨X i, X b, hX i, hX b, by simpa using P.x_ne b, by simp [mul_div_cancel₀ _ (P.x_ne b)]⟩

theorem evaluated_ratio_degree_bound (P : Pair) {g : ℕ} (b : Fin (P.M + 1)) {j : Fin P.r}
    (hj : bounded_height_number_field_structure g (P.g j)) (kernel_nonzero : aeval P.x (P.g j) ≠ 0) :
    bounded_rational_expression g P.x (aeval (fun i => P.x i / P.x b) (P.g j)) := by
  have total_coeff_degree : P.deg j ≤ g := by
    rw [← (P.homogeneous j).totalDegree fun h => kernel_nonzero (by simp [h])]
    exact hj.1
  refine ⟨P.g j, X b ^ P.deg j, hj, ⟨by simpa using total_coeff_degree, ?_⟩,
    by simpa using pow_ne_zero _ (P.x_ne b), ?_⟩
  · simp [X_pow_eq_monomial, support_monomial, Nat.one_le_two_pow]
  · rw [aeval_ratio_scaling, map_pow, aeval_X, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (P.x_ne b)), one_mul]

theorem valuation_membership_main_pair_derivation_vandermonde {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : has_nat_size.entropy_admissibility G)
    (alg : derivation_extension_algebraic_approximation_derivation_extension G) (unit : derivation_valuation_membership_derivation_valuation_main G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : pair_good_condition g P T) (O : ValuationSubring P.K)
    (b : Fin (P.M + 1)) (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O)
    (q : PrimeSpectrum (P.local_deriv_bound b))
    (hq : ∀ s : P.local_deriv_bound b, s ∉ q.asIdeal → O.valuation (s : P.K) = 1)
    (v : Fin P.n → P.K) (frame_derivative_formula : P.determinant_ratio v ≠ 0)
    (hbound : ∀ i a, bounded_dependence_with_constant (G (G (G g))) (P.x ∘ T) a → pair_derivation P v i a / a ∈ O)
    (w : Fin P.n → P.K) (hw : ∀ l, P.unit_condition b q (w l)) :
    P.determinant_ratio w / P.determinant_ratio v ∈ O := by
  classical
  let φ : P.K →ₐ[ℚ] AlgebraicClosure P.K := IsScalarTower.toAlgHom ℚ P.K (AlgebraicClosure P.K)
  obtain ⟨O', h_comap_bound⟩ := exists_extension_to_algebraic_closure O
  have h_equivariant_perm := pair_good_condition_yields_transcendence_basis hP
  let E : alg_indep_data_algebraic_independence_bounding := ⟨AlgebraicClosure P.K, Fin P.n, algebraMap P.K _ ∘ P.x ∘ T, h_equivariant_perm.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  let E₀ : alg_indep_data_algebraic_independence_bounding := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  obtain ⟨j₀, sieve_bound⟩ := P.proper
  have hr : 1 ≤ P.r := Fin.pos j₀
  have hM : P.M + 1 ≤ g := by have := hP.1; omega
  have hn : P.n ≤ g := by
    have hinj : Function.Injective T := fun a c h => hP.2.1.injective (by simp [h])
    have := Fintype.card_le_of_injective T hinj
    simp only [Fintype.card_fin] at this
    omega
  have hg₁ : g ≤ G g := (hG.lower_tail_sup g).le
  have hg₂ : G g ≤ G (G g) := hG.1 hg₁
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = algebraMap P.K _ q from (map_ratCast _ q).symm, h_comap_bound]
    exact hQ q
  have hsize : ∀ a, bounded_rational_expression g P.x a → bounded_dependence_with_constant (G g) E.y (algebraMap P.K _ a) := fun a ha =>
    (bounded_dependence_invariant_under_algebra_map _ _ _).2 ((f_is_additive.2.1 E₀ g (Fin (P.M + 1))).1 P.x a hP.2.2.1 ha)
  have bounded_submodule_family : E.good_tuple_structure_truncated_gauge_approximation (G (G g)) (algebraMap P.K E.K ∘ P.x) := by
    refine ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩
    exact (bounded_dependence_invariant_under_algebra_map _ _ _).2 (evaluation_divisibility_monotone (hP.2.2.1 l) (hg₁.trans hg₂))
  let A : Set E.K := Set.range fun i => algebraMap P.K _ (P.x i / P.x b)
  let h₀ : P.K := aeval (fun i => P.x i / P.x b) (P.g j₀)
  have hA : ∀ c ∈ P.local_deriv_bound b, algebraMap P.K E.K c ∈ Algebra.adjoin ℚ A := by
    intro c hc
    have : Algebra.adjoin ℚ A = (P.local_deriv_bound b).map φ := by
      rw [Pair.local_deriv_bound, AlgHom.map_adjoin, ← Set.range_comp]
      rfl
    rw [this]
    exact Subalgebra.mem_map.2 ⟨c, hc, rfl⟩
  have hh₀ : h₀ ∈ P.local_deriv_bound b := by
    change aeval _ (P.g j₀) ∈ _
    induction P.g j₀ using MvPolynomial.induction_on with
    | C a => simp
    | add p p' hp hp' => simp only [map_add]; exact add_mem hp hp'
    | mul_X p i hp => simpa using mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have h_remaining_11 : ∀ a ∈ insert (algebraMap P.K E.K h₀) A, bounded_dependence_with_constant (G g) E.y a ∧ a ∈ O' := by
    rintro a (rfl | ⟨i, rfl⟩)
    · exact ⟨hsize _ (evaluated_ratio_degree_bound P b (hP.2.2.2 j₀) sieve_bound),
        (h_comap_bound _).2 (element_in_valuation_subring_resultant_valuation_derivations P O b hQ hx hh₀)⟩
    · exact ⟨hsize _ (ratio_degree_bound P (by omega) i b), (h_comap_bound _).2 (hx i)⟩
  have kernel_nonzero : algebraMap P.K E.K h₀ ≠ 0 := by
    rw [ne_eq, map_eq_zero, show h₀ = _ from aeval_ratio_scaling P b j₀]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (P.x_ne b))) sieve_bound
  have key : ∀ l i, pair_derivation P v i (w l) / w l ∈ O := by
    intro l i
    obtain ⟨D, hD⟩ := derivation_extension_to_algebraic_closure_pair_derivation_vandermonde (pair_derivation P v i)
    have h_b3_exists : derivation_vanishes_on_set E O' False D (gen (algebraMap P.K E.K ∘ P.x)) (G (G (G g))) := by
      intro a ha hs
      obtain ⟨a₀, rfl⟩ := gen_element_comes_from_base_field P ha
      refine ⟨?_, fun h => h.elim⟩
      rw [hD, ← map_div₀, O'.valuation_le_one_iff, h_comap_bound]
      exact hbound i a₀ ((bounded_dependence_invariant_under_algebra_map _ _ _).1 hs)
    have hB₂ : derivation_vanishes_on_set E O' False D Set.univ (G (G g)) := fun a _ ha =>
      alg E O' (G (G g)) (Fin (P.M + 1)) (algebraMap P.K E.K ∘ P.x) hQ' bounded_submodule_family False D h_b3_exists a
        (pair_generated_field_is_algebraic P a) ha
    obtain ⟨N, ⟨s, hs, theta_series_eq⟩, ⟨s', hs', h_sprime_prop⟩⟩ := (hw l).2 j₀
    have hu := unit E O' (G g) A (algebraMap P.K E.K h₀) (algebraMap P.K E.K (w l))
      (algebraMap P.K E.K s) (algebraMap P.K E.K s') N D hQ' h_equivariant_perm
      (by simp only [E, Fintype.card_fin]; omega) h_remaining_11 kernel_nonzero
      (valuation_trivial_on_field h_comap_bound (hq s hs))
      (valuation_trivial_on_field h_comap_bound (hq s' hs')) ?_ hB₂
    · rwa [hD, ← map_div₀, h_comap_bound] at hu
    · rintro a (rfl | rfl | rfl | rfl)
      · exact hA _ s.2
      · exact hA _ s'.2
      · rw [← map_pow, ← map_mul, ← map_mul]
        exact hA _ theta_series_eq
      · rw [← map_inv₀, ← map_pow, ← map_mul, ← map_mul]
        exact hA _ h_sprime_prop
  rw [vandermonde_det_ratio_formula P v frame_derivative_formula w, mul_div_assoc, div_self frame_derivative_formula, mul_one]
  let B : Matrix (Fin P.n) (Fin P.n) O := Matrix.of fun l i => ⟨_, key l i⟩
  have hB : (Matrix.of fun l i => pair_derivation P v i (w l) / w l) = O.subtype.mapMatrix B := by
    ext l i
    rfl
  rw [hB, ← RingHom.map_det]
  exact (Matrix.det B).2

end bounded_height_framework.derivation_valuation_main.gaussian_space_structure
