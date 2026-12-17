import Proofs.local_section_smoothness
import Proofs.smooth_restriction_norm

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.local_biholomorphism_and_approximability
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {f : Fin n → X → ℂ} {h u H : X → ℂ}

def approximable_by_vanishing_order (U : structure_with_polynomial_data X n) (h φ : X → ℂ) : Prop :=
  ∃ (N : ℕ) (G : X → ℂ), U.polynomial_growth_holomorphic G ∧ ∀ x ∈ U.Ω, h x ≠ 0 → G x = h x ^ N * φ x

private theorem approximable_by_vanishing_order.growth_bound_norm_of_function (hu : U.polynomial_growth_holomorphic u) : approximable_by_vanishing_order U h u :=
  ⟨0, u, hu, fun x _ _ => by simp⟩

private theorem approximable_by_vanishing_order.add {φ ψ : X → ℂ} (hh : U.polynomial_growth_holomorphic h) (hφ : approximable_by_vanishing_order U h φ) (hψ : approximable_by_vanishing_order U h ψ) :
    approximable_by_vanishing_order U h fun x => φ x + ψ x := by
  obtain ⟨N, G, hG, e⟩ := hφ
  obtain ⟨N', G', hG', e'⟩ := hψ
  refine ⟨N + N', _, regular_add (bounded_product_v2 (regular_pow hh N') hG) (bounded_product_v2 (regular_pow hh N) hG'),
    fun x hx h₀ => ?_⟩
  rw [e x hx h₀, e' x hx h₀]
  ring

private theorem approximable_by_vanishing_order.mul {φ ψ : X → ℂ} (hφ : approximable_by_vanishing_order U h φ) (hψ : approximable_by_vanishing_order U h ψ) :
    approximable_by_vanishing_order U h fun x => φ x * ψ x := by
  obtain ⟨N, G, hG, e⟩ := hφ
  obtain ⟨N', G', hG', e'⟩ := hψ
  refine ⟨N + N', _, bounded_product_v2 hG hG', fun x hx h₀ => ?_⟩
  rw [e x hx h₀, e' x hx h₀]
  ring

theorem eval_ratio_mv_poly_admissible (hf : ∀ i, U.polynomial_growth_holomorphic (f i)) (hh : U.polynomial_growth_holomorphic h) (Q : MvPolynomial (Fin n) ℂ) :
    approximable_by_vanishing_order U h fun x => MvPolynomial.eval (fun i => f i x / h x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using approximable_by_vanishing_order.growth_bound_norm_of_function (regular_constant_function a)
  | add P Q hP hQ => simpa only [map_add] using hP.add hh hQ
  | mul_X P i hP =>
    have hi : approximable_by_vanishing_order U h fun x => f i x / h x := ⟨1, f i, hf i, fun x _ h₀ => by field_simp⟩
    simpa only [map_mul, MvPolynomial.eval_X] using hP.mul hi

theorem eval_ratio_poly_of_mv_poly_admissible (hf : ∀ i, U.polynomial_growth_holomorphic (f i)) (hh : U.polynomial_growth_holomorphic h) (hu : U.polynomial_growth_holomorphic u)
    (Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    approximable_by_vanishing_order U h fun x => Q.eval₂ (MvPolynomial.eval fun i => f i x / h x) (u x) := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [Polynomial.eval₂_add] using hP.add hh hQ
  | monomial k P =>
    simpa only [Polynomial.eval₂_monomial] using
      (eval_ratio_mv_poly_admissible hf hh P).mul (approximable_by_vanishing_order.growth_bound_norm_of_function (regular_pow hu k))

theorem root_height_bound_local_biholomorphism_and_approximability (Q : Polynomial (MvPolynomial (Fin n) ℂ)) : ∃ (C : ℝ) (M : ℕ), 0 < C ∧
    ∀ (a : complex_vector_main_multivariable_approximation n) (s : ℂ), Q.eval₂ (MvPolynomial.eval a) s = 0 →
      ‖MvPolynomial.eval a Q.leadingCoeff‖ * ‖s‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation a) ^ M := by
  choose B hB b using fun k => polynomial_eval_growth_bound_discriminant_height_main (Q.coeff k)
  refine ⟨∑ k ∈ Finset.range (Q.natDegree + 1), B k, ∑ k ∈ Finset.range (Q.natDegree + 1), (Q.coeff k).totalDegree,
    Finset.sum_pos (fun k _ => hB k) Finset.nonempty_range_add_one, fun a s hs => ?_⟩
  rw [Polynomial.eval₂_eq_sum_range] at hs
  refine (leading_coefficient_norm_bound (c := fun k => MvPolynomial.eval a (Q.coeff k)) hs).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => (b k a).trans (mul_le_mul_of_nonneg_left ?_ (hB k).le)
  exact pow_le_pow_right₀ (one_le_one_plus_norm_bound a)
    (Finset.single_le_sum (f := fun k => (Q.coeff k).totalDegree) (fun _ _ => Nat.zero_le _) hk)

def bounded_growth_condition_local_biholomorphism_and_approximability (U : structure_with_polynomial_data X n) (H : X → ℂ) (D : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ) (t : complex_vector_main_multivariable_approximation n) (x : X) : Prop :=
  (∀ j, ‖MvPolynomial.eval t D‖ * ‖U.p x j‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation t) ^ M) ∧
    ‖MvPolynomial.eval t D‖ * ‖(MvPolynomial.eval (U.p x) U.Δ)⁻¹‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation t) ^ M ∧
      ‖MvPolynomial.eval t D‖ * ‖(H x)⁻¹‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation t) ^ M

omit [TopologicalSpace X] in
private theorem uniform_bound_from_pointwise_local_biholomorphism_and_approximability {ι : Type} [Fintype ι] {S : Set X} {t : X → complex_vector_main_multivariable_approximation n} {v : ι → X → ℂ}
    (fatou_component : ∀ i, ∃ (P : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), P ≠ 0 ∧ 0 < C ∧ ∀ x ∈ S,
      ‖MvPolynomial.eval (t x) P‖ * ‖v i x‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation (t x)) ^ M) :
    ∃ (D : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), D ≠ 0 ∧ ∀ x ∈ S, ∀ i,
      ‖MvPolynomial.eval (t x) D‖ * ‖v i x‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation (t x)) ^ M := by
  classical
  choose P C M hP hC b using fatou_component
  choose B hB b' using fun i => polynomial_eval_growth_bound_discriminant_height_main (∏ j ∈ Finset.univ.erase i, P j)
  refine ⟨∏ i, P i, ∑ i, B i * C i, ∑ i, ((∏ j ∈ Finset.univ.erase i, P j).totalDegree + M i),
    Finset.prod_ne_zero_iff.2 fun i _ => hP i, fun x hx i => ?_⟩
  have h₁ := one_le_one_plus_norm_bound (t x)
  have hBi := (hB i).le
  have hpos : ∀ j ∈ Finset.univ, 0 ≤ B j * C j := fun j _ => (mul_pos (hB j) (hC j)).le
  calc _ = ‖MvPolynomial.eval (t x) (∏ j ∈ Finset.univ.erase i, P j)‖ *
        (‖MvPolynomial.eval (t x) (P i)‖ * ‖v i x‖) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, norm_mul]; ring
    _ ≤ B i * (1 + squared_norm_sum_main_multivariable_approximation (t x)) ^ (∏ j ∈ Finset.univ.erase i, P j).totalDegree * (C i * (1 + squared_norm_sum_main_multivariable_approximation (t x)) ^ M i) :=
        mul_le_mul (b' i _) (b i x hx) (by positivity) (by positivity)
    _ = B i * C i * (1 + squared_norm_sum_main_multivariable_approximation (t x)) ^ ((∏ j ∈ Finset.univ.erase i, P j).totalDegree + M i) := by ring
    _ ≤ _ := mul_le_mul (Finset.single_le_sum hpos (Finset.mem_univ i)) (pow_le_pow_right₀ h₁
        (Finset.single_le_sum (f := fun i => (∏ j ∈ Finset.univ.erase i, P j).totalDegree + M i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (Finset.sum_nonneg hpos)

private theorem ratio_growth_bound (al : hypothesis_bundle_discriminant_height_main) (hU : U.connected_branch_chart) (hf : ∀ i, U.polynomial_growth_holomorphic (f i)) (hh : U.polynomial_growth_holomorphic h)
    (hi : U.Indep f h) {g g' : X → ℂ} (hg : U.polynomial_growth_holomorphic g) (hg' : U.polynomial_growth_holomorphic g') (g₀ : ∃ x ∈ U.Ω, g' x ≠ 0) :
    ∃ (P : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), P ≠ 0 ∧ 0 < C ∧ ∀ x ∈ U.Ω, h x ≠ 0 → g' x ≠ 0 →
      ‖MvPolynomial.eval (fun i => f i x / h x) P‖ * ‖g x / g' x‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation fun i => f i x / h x) ^ M := by
  obtain ⟨Q, hQ, x₀, -, -, -, hQ'⟩ := (al n X U h hU hh).2 f g g' hf hi hg hg' g₀
  obtain ⟨C, M, hC, b⟩ := root_height_bound_local_biholomorphism_and_approximability Q
  refine ⟨Q.leadingCoeff, C, M, Polynomial.leadingCoeff_ne_zero.2 ?_, hC,
    fun x hx h₀ h₁ => b _ _ (hQ x hx h₀ h₁)⟩
  rintro rfl
  simp at hQ'

theorem denominator_growth_bound (al : hypothesis_bundle_discriminant_height_main) (hU : U.connected_branch_chart) (hf : ∀ i, U.polynomial_growth_holomorphic (f i)) (hh : U.polynomial_growth_holomorphic h)
    (hi : U.Indep f h) (hH : U.polynomial_growth_holomorphic H) (H₀ : ∃ x ∈ U.Ω, H x ≠ 0) :
    ∃ (D : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), D ≠ 0 ∧ ∀ x ∈ U.Ω, h x ≠ 0 → H x ≠ 0 →
      bounded_growth_condition_local_biholomorphism_and_approximability U H D C M (fun i => f i x / h x) x := by
  have one : ∃ x ∈ U.Ω, (1 : ℂ) ≠ 0 := hU.2.nonempty.imp fun x hx => ⟨hx, one_ne_zero⟩
  obtain ⟨D, C, M, hD, b⟩ := uniform_bound_from_pointwise_local_biholomorphism_and_approximability (S := {x ∈ U.Ω | h x ≠ 0 ∧ H x ≠ 0}) (t := fun x i => f i x / h x)
    (v := Sum.elim (fun j x => U.p x j)
      (fun c : Bool => cond c (fun x => (MvPolynomial.eval (U.p x) U.Δ)⁻¹) fun x => (H x)⁻¹)) (by
      rintro (j | _ | _)
      · obtain ⟨P, C, M, hP, hC, b⟩ := ratio_growth_bound al hU hf hh hi (mvpoly_eval_preserves_differentiability (.X j)) (regular_constant_function 1) one
        exact ⟨P, C, M, hP, hC, fun x hx => by simpa using b x hx.1 hx.2.1 one_ne_zero⟩
      · obtain ⟨P, C, M, hP, hC, b⟩ := ratio_growth_bound al hU hf hh hi (regular_constant_function 1) hH H₀
        exact ⟨P, C, M, hP, hC, fun x hx => by simpa using b x hx.1 hx.2.1 hx.2.2⟩
      · obtain ⟨P, C, M, hP, hC, b⟩ := ratio_growth_bound al hU hf hh hi (regular_constant_function 1) (mvpoly_eval_preserves_differentiability U.Δ)
          (hU.2.nonempty.imp fun x hx => ⟨hx, hU.1.2.1 x hx⟩)
        exact ⟨P, C, M, hP, hC, fun x hx => by simpa using b x hx.1 hx.2.1 (hU.1.2.1 x hx.1)⟩)
  exact ⟨D, C, M, hD, fun x hx h₀ h₁ => ⟨fun j => b x ⟨hx, h₀, h₁⟩ (.inl j), b x ⟨hx, h₀, h₁⟩ (.inr true),
    b x ⟨hx, h₀, h₁⟩ (.inr false)⟩⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.local_biholomorphism_and_approximability
