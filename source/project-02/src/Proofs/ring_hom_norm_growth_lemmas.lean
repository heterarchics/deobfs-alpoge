import Proofs.hypothesis_chain_props

noncomputable section

open Metric Set

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

section Values
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K}

private lemma val_agrees_with_phi_height_bound_roth_theorem_2 {s : K} (hs : s ∈ R) (φ : complex_points_of_subalgebra R) : φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp [complex_points_of_subalgebra.val, hs]

private lemma valuation_val_mul {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : complex_points_of_subalgebra R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 hs, val_agrees_with_phi_height_bound_roth_theorem_2 ht, val_agrees_with_phi_height_bound_roth_theorem_2 (R.mul_mem hs ht)]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma ring_hom_preserves_pow_discriminant_height_main {s : K} (hs : s ∈ R) (e : ℕ) (φ : complex_points_of_subalgebra R) : φ.val (s ^ e) = φ.val s ^ e := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 hs, val_agrees_with_phi_height_bound_roth_theorem_2 (R.pow_mem hs e)]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ e

private lemma ring_hom_preserves_one_discriminant_height_main (φ : complex_points_of_subalgebra R) : φ.val (1 : K) = 1 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 R.one_mem]
  exact map_one (show R →ₐ[k] ℂ from φ)

private lemma ring_hom_invertible_nonzero {s : K} (hs : s ∈ R) (hi : s⁻¹ ∈ R) (kernel_nonzero : s ≠ 0) (φ : complex_points_of_subalgebra R) : φ.val s ≠ 0 := by
  intro h0
  have h1 := valuation_val_mul hs hi φ
  rw [mul_inv_cancel₀ kernel_nonzero, ring_hom_preserves_one_discriminant_height_main, h0, zero_mul] at h1
  exact one_ne_zero h1

end Values

section Growth
variable {n : ℕ}

private lemma sup_norm_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma mv_poly_eval_growth_bound_discriminant_height_main (P : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, ∀ ξ : lifting_data_valuation_ring_axioms n, ‖MvPolynomial.eval ξ P‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ P.totalDegree := by
  refine ⟨∑ s ∈ P.support, ‖P.coeff s‖, fun ξ => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + squared_norm_sum_main_multivariable_approximation ξ := le_add_of_nonneg_right (sup_norm_nonneg ξ)
  have hξ : ∀ i, ‖ξ i‖ ≤ 1 + squared_norm_sum_main_multivariable_approximation ξ := by
    intro i
    have h2 : ‖ξ i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖ξ i‖ - 1), norm_nonneg (ξ i)]
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ξ i ^ s i‖ ≤ ∏ i, (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ s i := by
        gcongr with i
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hξ i) _
    _ = (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ (∑ i, s i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ P.totalDegree := by
        refine pow_le_pow_right₀ h1 ?_
        have := MvPolynomial.le_totalDegree hs
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma mem_space_of_norm_bound {X ι : Type} [TopologicalSpace X] [Fintype ι] (U : structure_with_polynomial_data X n)
    (g : ι → X → ℂ) (f : X → ℂ) (m : ℕ) (C : ℝ) (hg : ∀ i, U.polynomial_growth_holomorphic (g i)) (hf : U.monodromy_around_circle f)
    (h : ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * squared_norm_sum_main_multivariable_approximation (fun i => g i x) ^ m) : U.polynomial_growth_holomorphic f := by
  refine ⟨hf, ?_⟩
  obtain ⟨K, hK⟩ := mv_poly_eval_growth_bound_discriminant_height_main U.Δ
  choose a C' hC' using fun i => (hg i).2
  set D := U.Δ.totalDegree
  set A := ∑ i, a i
  have hP : ∀ x : X, (1 : ℝ) ≤ 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := fun x => le_add_of_nonneg_right (sup_norm_nonneg _)
  have h_module_closure : ∀ i, ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖ ≤
      (max K 0 ^ (A - a i) * max (C' i) 0) * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (A * (D + 1)) := by
    intro i x hx
    have hai : a i ≤ A := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
    have hQ : (0 : ℝ) ≤ 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := zero_le_one.trans (hP x)
    have hΔ : ‖MvPolynomial.eval (U.p x) U.Δ‖ ≤ max K 0 * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (D + 1) :=
      calc _ ≤ K * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ D := hK _
        _ ≤ max K 0 * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ D := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hQ _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hP x) (Nat.le_succ _)) (le_max_right _ _)
    have hgi : ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a i * ‖g i x‖ ≤
        max (C' i) 0 * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (a i * (D + 1)) :=
      (hC' i x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hQ _))
    calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖
        = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (A - a i) * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a i * ‖g i x‖) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hai]
      _ ≤ (max K 0 * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (D + 1)) ^ (A - a i) *
            (max (C' i) 0 * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (a i * (D + 1))) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hΔ _) hgi (by positivity)
            (pow_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg hQ _)) _)
      _ = _ := by
          rw [mul_pow, ← pow_mul, mul_mul_mul_comm, ← pow_add]
          congr 2
          rw [mul_comm (D + 1), ← add_mul, Nat.sub_add_cancel hai]
  set S := ∑ i, (max K 0 ^ (A - a i) * max (C' i) 0) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * squared_norm_sum_main_multivariable_approximation (fun i => g i x) ≤
      S * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (2 * (A * (D + 1))) := by
    intro x hx
    rw [show squared_norm_sum_main_multivariable_approximation (fun i => g i x) = ∑ i, ‖g i x‖ ^ 2 from rfl, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * ‖g i x‖ ^ 2
        = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖) ^ 2 := by ring
      _ ≤ ((max K 0 ^ (A - a i) * max (C' i) 0) * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (A * (D + 1))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (h_module_closure i x hx) 2
      _ = _ := by ring
  refine ⟨A * m, Real.sqrt (max C 0 * S ^ m), fun x hx => ?_⟩
  have hQ : (0 : ℝ) ≤ 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := zero_le_one.trans (hP x)
  have hM : 0 ≤ max C 0 * S ^ m := mul_nonneg (le_max_right _ _) (pow_nonneg hS _)
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
  calc (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (A * m) * ‖f x‖) ^ 2
      = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A)) ^ m * ‖f x‖ ^ 2 := by ring
    _ ≤ (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A)) ^ m * (max C 0 * squared_norm_sum_main_multivariable_approximation (fun i => g i x) ^ m) :=
        mul_le_mul_of_nonneg_left ((h x hx).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (sup_norm_nonneg _) _))) (by positivity)
    _ = max C 0 * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * squared_norm_sum_main_multivariable_approximation (fun i => g i x)) ^ m := by ring
    _ ≤ max C 0 * (S * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (2 * (A * (D + 1)))) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity) (sup_norm_nonneg _))
          (hsum x hx) m) (le_max_right _ _)
    _ = _ := by rw [mul_pow (Real.sqrt _), Real.sq_sqrt hM]; ring

end Growth

private lemma sum_pow_le_card_pow_sum_pow {ι : Type} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) {m : ℕ}
    (hm : 0 < m) : (∑ i, x i) ^ m ≤ (Fintype.card ι : ℝ) ^ m * ∑ i, x i ^ m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [zero_add]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have h1 := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun i _ => hx i) j
  rw [Finset.card_univ] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => pow_nonneg (hx i) _))
  exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos) (Nat.le_succ j)

private lemma sup_norm_product {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → ℂ) (b : κ → ℂ) :
    squared_norm_sum_main_multivariable_approximation (fun p : ι × κ => a p.1 * b p.2) = squared_norm_sum_main_multivariable_approximation a * squared_norm_sum_main_multivariable_approximation b := by
  simp only [squared_norm_sum_main_multivariable_approximation, Fintype.sum_prod_type, norm_mul, mul_pow, Finset.sum_mul_sum]

theorem five_hypothesis_valuation_bound_result : five_hypotheses_implies_valuation_bound := by
  intro _ _ _ _ k K _ _ _ _ n d c y A R U _ _ hy1 h_triangle_ineq h_witt finrank_eq_3 q hq h_witness_54
  obtain ⟨k₀, hk₀, h, ⟨non_splitting_chain, house_zero_eq_zero_house_function_and_theta_polynomials, C, hC⟩, kernel_nonzero⟩ := h_witness_54
  set m := k₀ * q with hm
  have hm0 : 0 < m := Nat.mul_pos hk₀ hq
  have hw : ∀ i, A.w i ∈ R := h_witt.1
  have hyR : ∀ j, y j ∈ R := fun j => (h_witt.2.1 j).1
  have hσ : ∀ b, A.σ b ∈ R := fun b => hw _
  have mv_poly_bounded : ∀ b, A.ring b ≤ R := fun b => Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    show A.w i / A.σ b ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (hw i) (h_witt.2.2 b).1)
  have hz : ∀ b i, A.z b i ∈ R ∧ A.z b i ≠ 0 := fun b i =>
    ⟨mv_poly_bounded b ((A.local_deriv_bound b).2.mem i).1, ((A.local_deriv_bound b).2.mem i).2⟩
  have denominator_ne_zero_x : ∀ b, grid_point (A.a b) (A.z b) ∈ R ∧ (grid_point (A.a b) (A.z b))⁻¹ ∈ R ∧
      grid_point (A.a b) (A.z b) ≠ 0 := by
    intro b
    refine ⟨R.prod_mem fun i _ => (hz b i).1, ?_, Finset.prod_ne_zero_iff.2 fun i _ => (hz b i).2⟩
    rw [grid_point, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => (h_witt.2.2 b).2.2.2 i
  have hL : ∀ b, A.cone_weight_ratio b ∈ R ∧ (A.cone_weight_ratio b)⁻¹ ∈ R ∧ A.cone_weight_ratio b ≠ 0 := by
    intro b
    have h1 := h_witt.2.2 b
    refine ⟨?_, ?_, div_ne_zero (h_triangle_ineq.2 b).1 (denominator_ne_zero_x b).2.2⟩
    · show A.atom_2 b / grid_point (A.a b) (A.z b) ∈ R
      rw [div_eq_mul_inv]
      exact R.mul_mem h1.2.1 (denominator_ne_zero_x b).2.1
    · show (A.atom_2 b / grid_point (A.a b) (A.z b))⁻¹ ∈ R
      rw [inv_div, div_eq_mul_inv]
      exact R.mul_mem (denominator_ne_zero_x b).1 h1.2.2.1
  have hS : ∀ b, A.σ b ^ c * A.cone_weight_ratio b ∈ R ∧ (A.σ b ^ c * A.cone_weight_ratio b)⁻¹ ∈ R ∧
      A.σ b ^ c * A.cone_weight_ratio b ≠ 0 := by
    intro b
    refine ⟨R.mul_mem (R.pow_mem (hσ b) c) (hL b).1, ?_, mul_ne_zero (pow_ne_zero _ (A.ne b)) (hL b).2.2⟩
    rw [mul_inv, ← inv_pow]
    exact R.mul_mem (R.pow_mem (h_witt.2.2 b).1 c) (hL b).2.1
  have hN : 0 < A.N := by
    obtain ⟨b, -⟩ := h_triangle_ineq.1 ⊤ (fun _ => ValuationSubring.mem_top _)
    exact Fin.pos b
  have hu : ∀ φ : complex_points_of_subalgebra R, squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (A.w ∘ A.o)) = 1 + squared_norm_sum_main_multivariable_approximation (U.p φ) := by
    intro φ
    rw [finrank_eq_3.proj]
    simp only [squared_norm_sum_main_multivariable_approximation, complex_points_of_subalgebra.evaluate_tag, Fin.sum_univ_succ, Function.comp_apply, A.one, ring_hom_preserves_one_discriminant_height_main, norm_one, one_pow]
    rfl
  have hP : ∀ φ : complex_points_of_subalgebra R, 1 ≤ 1 + squared_norm_sum_main_multivariable_approximation (U.p φ) := fun φ =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hY : ∀ φ : complex_points_of_subalgebra R, 1 ≤ squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag y) := by
    intro φ
    have := Finset.single_le_sum (f := fun j => ‖φ.evaluate_tag y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ 1)
    unfold squared_norm_sum_main_multivariable_approximation
    simpa [complex_points_of_subalgebra.evaluate_tag, hy1, ring_hom_preserves_one_discriminant_height_main] using this
  have hV : ∀ φ : complex_points_of_subalgebra R, 0 < squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag fun b => A.σ b ^ c * A.cone_weight_ratio b) := by
    intro φ
    have := Finset.single_le_sum (f := fun b => ‖φ.evaluate_tag (fun b => A.σ b ^ c * A.cone_weight_ratio b) b‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ ⟨0, hN⟩)
    refine lt_of_lt_of_le ?_ this
    have := ring_hom_invertible_nonzero (hS ⟨0, hN⟩).1 (hS ⟨0, hN⟩).2.1 (hS ⟨0, hN⟩).2.2 φ
    simp only [complex_points_of_subalgebra.evaluate_tag]
    positivity
  obtain ⟨h_bound_exists, bound_witness, h_bound_47⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : complex_points_of_subalgebra R) b,
      ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + squared_norm_sum_main_multivariable_approximation (U.p φ)) := by
    have := fun b => finrank_eq_3.height_one_set (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun i => hw _) (hσ b) (A.dom (A.s b)).1
    choose B hB using this
    refine ⟨∑ b, max (B b) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, fun φ b => ?_⟩
    have hP : 0 ≤ 1 + squared_norm_sum_main_multivariable_approximation (U.p φ) := by rw [← hu]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ‖φ.val (A.σ b)‖ ^ 2 ≤ B b * (1 + squared_norm_sum_main_multivariable_approximation (U.p φ)) := by rw [← hu]; exact hB b φ
      _ ≤ max (B b) 0 * (1 + squared_norm_sum_main_multivariable_approximation (U.p φ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hP
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun b => max (B b) 0) (fun  b _ => le_max_right (B b) 0)
            (Finset.mem_univ b)) hP
  have exp_nilpotent_intertiner : ∀ φ : complex_points_of_subalgebra R, Real.exp (((k₀ : ℝ) • (A.masked_perturbed_ratio_flat_main_constructions U c - eval_at_gen_hom (complex_points_of_subalgebra.evaluate_tag y) + (q : ℝ)⁻¹ • U.α) : complex_points_of_subalgebra R → ℝ) φ) ^ q *
      (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag y) ^ m * (1 + squared_norm_sum_main_multivariable_approximation (U.p φ)) ^ (c * m)) =
        squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag fun b => A.σ b ^ c * A.cone_weight_ratio b) ^ m * (1 + squared_norm_sum_main_multivariable_approximation (U.p φ)) ^ k₀ := by
    intro φ
    have hP0 : 0 < 1 + squared_norm_sum_main_multivariable_approximation (U.p φ) := one_pos.trans_le (hP φ)
    have log_height_nonneg_4 : 0 < squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag y) := lt_of_lt_of_le one_pos (hY φ)
    rw [← Real.exp_log (hV φ), ← Real.exp_log log_height_nonneg_4, ← Real.exp_log hP0, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add]
    congr 1
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, extended_polynomial_valuation_conditions.masked_perturbed_ratio_flat_main_constructions, eval_at_gen_hom, structure_with_polynomial_data.α, hm]
    have zero_character_bounded_denominator : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast
    field_simp
    ring
  have log_bound_2 : ∀ φ ∈ U.Ω, ‖h φ ^ q‖ ^ 2 * (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag y) ^ m * (1 + squared_norm_sum_main_multivariable_approximation (U.p φ)) ^ (c * m)) ≤
      max C 0 ^ q * (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag fun b => A.σ b ^ c * A.cone_weight_ratio b) ^ m * (1 + squared_norm_sum_main_multivariable_approximation (U.p φ)) ^ k₀) := by
    intro φ hφ
    rw [← exp_nilpotent_intertiner, ← mul_assoc (max C 0 ^ q), ← mul_pow]
    refine mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (pow_nonneg (zero_le_one.trans (hY φ)) _) (pow_nonneg (zero_le_one.trans (hP φ)) _))
    rw [norm_pow, ← pow_mul, mul_comm q 2, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) ((hC φ hφ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) q
  have poly_growth_holomorphic : U.polynomial_growth_holomorphic fun φ => h φ ^ q := by
    refine mem_space_of_norm_bound U
      (fun (p : Fin A.N × Fin (n + 1)) φ => φ.val (A.σ p.1 ^ c * A.cone_weight_ratio p.1 * A.w (A.o p.2)))
      _ m (max C 0 ^ q) (fun p => finrank_eq_3.weakly_differentiable_of_norm_bounded _ (R.mul_mem (hS p.1).1 (hw _)))
      (fun O σ hσ' => (non_splitting_chain O σ hσ').pow q) (fun φ hφ => ?_)
    have analytic_at_squared_norm : squared_norm_sum_main_multivariable_approximation (fun p : Fin A.N × Fin (n + 1) => φ.val (A.σ p.1 ^ c * A.cone_weight_ratio p.1 * A.w (A.o p.2))) =
        squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag fun b => A.σ b ^ c * A.cone_weight_ratio b) * (1 + squared_norm_sum_main_multivariable_approximation (U.p φ)) := by
      rw [← hu, ← sup_norm_product]
      congr 1
      funext p
      exact valuation_val_mul (hS p.1).1 (hw _) φ
    rw [analytic_at_squared_norm, mul_pow]
    calc ‖h φ ^ q‖ ^ 2 ≤ ‖h φ ^ q‖ ^ 2 * (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag y) ^ m * (1 + squared_norm_sum_main_multivariable_approximation (U.p φ)) ^ (c * m)) :=
          le_mul_of_one_le_right (sq_nonneg _)
            (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hY φ)) (one_le_pow₀ (hP φ)))
      _ ≤ _ := log_bound_2 φ hφ
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (hP φ) (by rw [hm]; exact Nat.le_mul_of_pos_right k₀ hq))
          (pow_nonneg (hV φ).le _)) (pow_nonneg (le_max_right _ _) _)
  have h_eval_bound_4 : ∃ φ ∈ U.Ω, h φ ^ q ≠ 0 := by
    obtain ⟨φ, hφ⟩ : ∃ φ, h φ ≠ 0 := by
      by_contra H
      push Not at H
      exact kernel_nonzero (funext H)
    exact ⟨φ, by_contra fun h' => hφ (house_zero_eq_zero_house_function_and_theta_polynomials φ h'), pow_ne_zero _ hφ⟩
  obtain ⟨f, rational_in_zmultiples_implies_zero, hf⟩ := finrank_eq_3.bounded_coefficient_condition _ poly_growth_holomorphic h_eval_bound_4
  refine ⟨k₀, f, hk₀, rational_in_zmultiples_implies_zero, fun O b hO j => ?_⟩
  have : Nonempty (Fin A.N) := ⟨⟨0, hN⟩⟩
  have hdom := hf (Fin A.N × Fin (n + 1))
    (fun p => (A.σ p.1 ^ c * A.cone_weight_ratio p.1) ^ m * A.w (A.o p.2) ^ k₀) (y j ^ m * A.σ b ^ (c * m))
    (h_bound_exists ^ (c * m) * (max C 0 ^ q * ((A.N : ℝ) ^ m * ((n : ℝ) + 1) ^ k₀)))
    (fun p => R.mul_mem (R.pow_mem (hS p.1).1 _) (R.pow_mem (hw _) _))
    (R.mul_mem (R.pow_mem (hyR j) _) (R.pow_mem (hσ b) _)) (fun φ hφ => ?_)
  · obtain ⟨⟨b', i⟩, hi⟩ := hdom O (fun a => hO _ ((A.ring b).algebraMap_mem a))
    refine ⟨i, ?_⟩
    set v := O.valuation
    have h_sigma_exists_2 : A.σ b ≠ 0 := A.ne b
    have h_supported_2 : v (A.σ b) ^ (c * m) ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 h_sigma_exists_2)
    have v_le_bound_expr : v (A.σ b' ^ c * A.cone_weight_ratio b') ≤ v (A.σ b ^ c * A.cone_weight_ratio b) := by
      have ht := (O.valuation_le_one_iff _).2 (hO _ ((h_triangle_ineq.2 b').2.2.2 b).2.2)
      have heq : A.σ b' ^ c * A.cone_weight_ratio b' =
          (A.σ b' / A.σ b) ^ c * (A.cone_weight_ratio b' / A.cone_weight_ratio b) * (A.σ b ^ c * A.cone_weight_ratio b) := by
        have l_pos := (hL b).2.2
        rw [div_pow]
        field_simp
      rw [heq, map_mul]
      exact mul_le_of_le_one_left' ht
    have h2 : v (A.σ b) ^ (c * m) * v (y j ^ m * f) ≤
        v (A.σ b) ^ (c * m) * (v (A.cone_weight_ratio b) ^ m * v (A.w (A.o i)) ^ k₀) := by
      calc _ = v (f * (y j ^ m * A.σ b ^ (c * m))) := by simp only [map_mul, map_pow]; ac_rfl
        _ ≤ _ := hi
        _ = v (A.σ b' ^ c * A.cone_weight_ratio b') ^ m * v (A.w (A.o i)) ^ k₀ := by simp only [map_mul, map_pow]
        _ ≤ v (A.σ b ^ c * A.cone_weight_ratio b) ^ m * v (A.w (A.o i)) ^ k₀ :=
          mul_le_mul' (pow_le_pow_left' v_le_bound_expr m) le_rfl
        _ = _ := by simp only [map_mul, map_pow]; rw [mul_pow, ← pow_mul, mul_assoc]
    calc _ = (v (A.σ b) ^ (c * m))⁻¹ * (v (A.σ b) ^ (c * m) * v (y j ^ m * f)) :=
          (inv_mul_cancel_left₀ h_supported_2 _).symm
      _ ≤ (v (A.σ b) ^ (c * m))⁻¹ * (v (A.σ b) ^ (c * m) * (v (A.cone_weight_ratio b) ^ m * v (A.w (A.o i)) ^ k₀)) :=
          mul_le_mul' le_rfl h2
      _ = _ := inv_mul_cancel_left₀ h_supported_2 _
  have hg : squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag fun p : Fin A.N × Fin (n + 1) => (A.σ p.1 ^ c * A.cone_weight_ratio p.1) ^ m * A.w (A.o p.2) ^ k₀) =
      (∑ b, (‖φ.val (A.σ b ^ c * A.cone_weight_ratio b)‖ ^ 2) ^ m) * ∑ i, (‖φ.val (A.w (A.o i))‖ ^ 2) ^ k₀ := by
    have e : (φ.evaluate_tag fun p : Fin A.N × Fin (n + 1) => (A.σ p.1 ^ c * A.cone_weight_ratio p.1) ^ m * A.w (A.o p.2) ^ k₀) =
        fun p => φ.val (A.σ p.1 ^ c * A.cone_weight_ratio p.1) ^ m * φ.val (A.w (A.o p.2)) ^ k₀ := by
      funext p
      simp only [complex_points_of_subalgebra.evaluate_tag]
      rw [valuation_val_mul (R.pow_mem (hS p.1).1 _) (R.pow_mem (hw _) _), ring_hom_preserves_pow_discriminant_height_main (hS p.1).1, ring_hom_preserves_pow_discriminant_height_main (hw _)]
    rw [e, sup_norm_product (fun b => φ.val (A.σ b ^ c * A.cone_weight_ratio b) ^ m) (fun i => φ.val (A.w (A.o i)) ^ k₀)]
    simp only [squared_norm_sum_main_multivariable_approximation, norm_pow]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have h_rxj_in_o : ‖φ.val (y j)‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag y) :=
    Finset.single_le_sum (f := fun j => ‖φ.evaluate_tag y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  have hVs : squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag fun b => A.σ b ^ c * A.cone_weight_ratio b) ^ m ≤
      (A.N : ℝ) ^ m * ∑ b, (‖φ.val (A.σ b ^ c * A.cone_weight_ratio b)‖ ^ 2) ^ m := by
    have := sum_pow_le_card_pow_sum_pow (fun b : Fin A.N => ‖φ.val (A.σ b ^ c * A.cone_weight_ratio b)‖ ^ 2)
      (fun _ => sq_nonneg _) hm0
    simpa [squared_norm_sum_main_multivariable_approximation, complex_points_of_subalgebra.evaluate_tag] using this
  have hus : (1 + squared_norm_sum_main_multivariable_approximation (U.p φ)) ^ k₀ ≤ ((n : ℝ) + 1) ^ k₀ * ∑ i, (‖φ.val (A.w (A.o i))‖ ^ 2) ^ k₀ := by
    have := sum_pow_le_card_pow_sum_pow (fun i : Fin (n + 1) => ‖φ.val (A.w (A.o i))‖ ^ 2)
      (fun _ => sq_nonneg _) hk₀
    rw [← hu]
    simpa [squared_norm_sum_main_multivariable_approximation, complex_points_of_subalgebra.evaluate_tag] using this
  have h_alg_indep_apply : 0 ≤ ‖h φ ^ q‖ ^ 2 := sq_nonneg _
  show ‖h φ ^ q * φ.val (y j ^ m * A.σ b ^ (c * m))‖ ^ 2 ≤ _
  rw [valuation_val_mul (R.pow_mem (hyR j) _) (R.pow_mem (hσ b) _), ring_hom_preserves_pow_discriminant_height_main (hyR j), ring_hom_preserves_pow_discriminant_height_main (hσ b), hg]
  calc ‖h φ ^ q * (φ.val (y j) ^ m * φ.val (A.σ b) ^ (c * m))‖ ^ 2
      = ‖h φ ^ q‖ ^ 2 * ((‖φ.val (y j)‖ ^ 2) ^ m * (‖φ.val (A.σ b)‖ ^ 2) ^ (c * m)) := by
        simp only [norm_mul, norm_pow]; ring
    _ ≤ ‖h φ ^ q‖ ^ 2 * (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag y) ^ m * (h_bound_exists * (1 + squared_norm_sum_main_multivariable_approximation (U.p φ))) ^ (c * m)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) h_rxj_in_o m)
          (pow_le_pow_left₀ (sq_nonneg _) (h_bound_47 φ b) _) (pow_nonneg (sq_nonneg _) _)
          (pow_nonneg (zero_le_one.trans (hY φ)) _)) h_alg_indep_apply
    _ = h_bound_exists ^ (c * m) * (‖h φ ^ q‖ ^ 2 * (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag y) ^ m * (1 + squared_norm_sum_main_multivariable_approximation (U.p φ)) ^ (c * m))) := by
        rw [mul_pow]; ring
    _ ≤ h_bound_exists ^ (c * m) * (max C 0 ^ q * (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag fun b => A.σ b ^ c * A.cone_weight_ratio b) ^ m *
          (1 + squared_norm_sum_main_multivariable_approximation (U.p φ)) ^ k₀)) := mul_le_mul_of_nonneg_left (log_bound_2 φ hφ) (pow_nonneg bound_witness _)
    _ ≤ h_bound_exists ^ (c * m) * (max C 0 ^ q * (((A.N : ℝ) ^ m * ∑ b, (‖φ.val (A.σ b ^ c * A.cone_weight_ratio b)‖ ^ 2) ^ m) *
          (((n : ℝ) + 1) ^ k₀ * ∑ i, (‖φ.val (A.w (A.o i))‖ ^ 2) ^ k₀))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul hVs hus
          (pow_nonneg (zero_le_one.trans (hP φ)) _) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
            (Finset.sum_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _))) (pow_nonneg (le_max_right _ _) _))
          (pow_nonneg bound_witness _)
    _ = _ := by ring

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
