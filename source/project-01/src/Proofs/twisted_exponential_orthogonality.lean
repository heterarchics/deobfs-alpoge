import Proofs.shifted_kernel_sum
import Proofs.theta_shifted_eval

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.shifted_kernel_sum_bounds
open MvPolynomial Complex theta_shifted_eval

variable {g M : ℕ}

private def root_of_unity_product (N : ℕ) (l : Fin g → ℤ) (b : Fin g → Fin N) : ℂ :=
  exp (2 * Real.pi * I * (∑ j, (l j : ℂ) * ((b j : ℕ) : ℂ)) / N)

private theorem geometric_sum_roots_of_unity_shifted_kernel_sum_bounds {N : ℕ} (hN : N ≠ 0) (l : ℤ) :
    ∑ b : Fin N, exp (2 * Real.pi * I * ((l : ℂ) * ((b : ℕ) : ℂ)) / N) =
      if (N : ℤ) ∣ l then (N : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp N hN
  set ζ := exp (2 * Real.pi * I / N) with zeta_m
  have h1 : ∀ b : ℕ, exp (2 * Real.pi * I * ((l : ℂ) * b) / N) = (ζ ^ l) ^ b := fun b => by
    rw [zeta_m, ← exp_int_mul, ← exp_nat_mul]; congr 1; ring
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range fun b => (ζ ^ l) ^ b]
  split_ifs with h
  · simp [(hζ.zpow_eq_one_iff_dvd l).2 h]
  · have h2 : (ζ ^ l) ^ N = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one,
        _root_.one_zpow]
    rw [geom_sum_eq (mt (hζ.zpow_eq_one_iff_dvd l).1 h), h2, sub_self, zero_div]

private theorem sum_divisibility_shifted_kernel_sum_bounds {N : ℕ} (hN : N ≠ 0) (l : Fin g → ℤ) :
    ∑ b, root_of_unity_product N l b = if ∀ j, (N : ℤ) ∣ l j then (N : ℂ) ^ g else 0 := by
  have h : ∀ b : Fin g → Fin N, root_of_unity_product N l b =
      ∏ j, exp (2 * Real.pi * I * ((l j : ℂ) * ((b j : ℕ) : ℂ)) / N) := fun b => by
    rw [root_of_unity_product, ← Complex.exp_sum, Finset.mul_sum, Finset.sum_div]
  simp only [h]
  rw [← Fintype.prod_sum fun j (b : Fin N) => exp (2 * Real.pi * I * ((l j : ℂ) * ((b : ℕ) : ℂ)) / N)]
  simp only [geometric_sum_roots_of_unity_shifted_kernel_sum_bounds hN]
  split_ifs with h'
  · simp [h']
  · obtain ⟨j, hj⟩ := not_forall.1 h'
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

private def scale_lattice_mod_M (M : ℕ) (a b : Fin g → Fin M) : ℂ :=
  exp (-(2 * Real.pi * I * ∑ j, ((a j : ℕ) : ℂ) / M * (((b j : ℕ) : ℂ) / M)))

private theorem theta_transform_orthogonality (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) (a b : Fin g → Fin M) :
    scale_lattice_mod_M M a b * theta_function_kernel τ (fun j => ((b j : ℕ) : ℂ) / M) (fun j => n j + ((a j : ℕ) : ℝ) / M) =
      theta_function_kernel τ 0 (fun j => n j + ((a j : ℕ) : ℝ) / M) * root_of_unity_product M n b := by
  have hs : (fun j => (((n j : ℝ) + ((a j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ (fun j => ((b j : ℕ) : ℂ) / M) =
      ∑ j, ((a j : ℕ) : ℂ) / M * (((b j : ℕ) : ℂ) / M) + (∑ j, (n j : ℂ) * ((b j : ℕ) : ℂ)) / M := by
    simp only [dotProduct]
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp only [scale_lattice_mod_M, root_of_unity_product, theta_function_kernel, dotProduct_zero, mul_zero, add_zero, ← exp_add]
  congr 1
  rw [hs]
  ring

private def triple_product_term (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) (a a' : Fin g → Fin M)
    (n : (Fin g → ℤ) × (Fin g → ℤ)) : ℂ :=
  complex_eval_multivariate_poly P (fun j => n.1 j + ((a j : ℕ) : ℝ) / M) (fun j => n.2 j + ((a' j : ℕ) : ℝ) / M) *
    theta_function_kernel τ 0 (fun j => n.1 j + ((a j : ℕ) : ℝ) / M) * theta_function_kernel τ 0 (fun j => n.2 j + ((a' j : ℕ) : ℝ) / M)

private theorem triple_product_decomposition_shifted_kernel_sum_bounds (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ)
    (a a' b b' : Fin g → Fin M) (n : (Fin g → ℤ) × (Fin g → ℤ)) :
    scale_lattice_mod_M M a b * scale_lattice_mod_M M a' b' * theta_shifted_eval_product τ ((a, b), (a', b')) P n =
      triple_product_term M τ P a a' n * (root_of_unity_product M n.1 b * root_of_unity_product M n.2 b') := by
  have h1 := theta_transform_orthogonality τ n.1 a b
  have h2 := theta_transform_orthogonality τ n.2 a' b'
  simp only [theta_shifted_eval_product, triple_product_term, complex_eval_multivariate_poly]
  rw [show ∀ w w' F t t' : ℂ, w * w' * (F * t * t') = F * (w * t) * (w' * t') from
    fun _ _ _ _ _ => by ring, h1, h2]
  ring

theorem main_result_129 : vanishing_shifted_sum_prop := by
  intro g M τ P hM hτ hP a a'
  have omega1_relation : M ≠ 0 := hM.ne'
  have hS : ∀ b b' : Fin g → Fin M,
      Summable fun n => scale_lattice_mod_M M a b * scale_lattice_mod_M M a' b' * theta_shifted_eval_product τ ((a, b), (a', b')) P n :=
    fun b b' => (theta_shifted_eval_polynomial_summable hτ _ P).mul_left _
  have h0 : ∑' n, ∑ b, ∑ b', scale_lattice_mod_M M a b * scale_lattice_mod_M M a' b' * theta_shifted_eval_product τ ((a, b), (a', b')) P n = 0 := by
    rw [Summable.tsum_finsetSum fun b _ => summable_sum fun b' _ => hS b b']
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Summable.tsum_finsetSum fun b' _ => hS b b']
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [tsum_mul_left, ← theta_shifted_eval_summable_decomposition, hP, mul_zero]
  set F : (Fin g → ℤ) × (Fin g → ℤ) → ℂ := fun n => triple_product_term M τ P a a' n *
    ((if ∀ j, (M : ℤ) ∣ n.1 j then (M : ℂ) ^ g else 0) * (if ∀ j, (M : ℤ) ∣ n.2 j then (M : ℂ) ^ g else 0))
    with hF
  have h1 : ∀ n, ∑ b, ∑ b', scale_lattice_mod_M M a b * scale_lattice_mod_M M a' b' * theta_shifted_eval_product τ ((a, b), (a', b')) P n = F n :=
    fun n => by
      simp only [triple_product_decomposition_shifted_kernel_sum_bounds, hF]
      rw [← sum_divisibility_shifted_kernel_sum_bounds omega1_relation n.1, ← sum_divisibility_shifted_kernel_sum_bounds omega1_relation n.2, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
  let i : (Fin g → ℤ) × (Fin g → ℤ) → (Fin g → ℤ) × (Fin g → ℤ) :=
    fun k => (fun j => (M : ℤ) * k.1 j, fun j => (M : ℤ) * k.2 j)
  have hi : Function.Injective i := fun k k' h => by
    have morphism_evaluation_at_points : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.2 omega1_relation
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    exact Prod.ext (funext fun j => mul_left_cancel₀ morphism_evaluation_at_points (congrFun e1 j))
      (funext fun j => mul_left_cancel₀ morphism_evaluation_at_points (congrFun e2 j))
  have hsupp : Function.support F ⊆ Set.range i := by
    intro n hn
    have hn' := Function.mem_support.1 hn
    have d1 : ∀ j, (M : ℤ) ∣ n.1 j := by
      by_contra h
      exact hn' (by simp only [hF, if_neg h, zero_mul, mul_zero])
    have d2 : ∀ j, (M : ℤ) ∣ n.2 j := by
      by_contra h
      exact hn' (by simp only [hF, if_neg h, mul_zero])
    choose k hk using d1
    choose k' hk' using d2
    exact ⟨(k, k'), Prod.ext (funext fun j => (hk j).symm) (funext fun j => (hk' j).symm)⟩
  have hu : ∀ (k : Fin g → ℤ) (c : Fin g → Fin M),
      (fun j => ((((M : ℤ) * k j : ℤ) : ℝ) + ((c j : ℕ) : ℝ) / M)) = fun j => ((c j : ℕ) : ℝ) / M + M * k j :=
    fun k c => funext fun j => by push_cast; ring
  have h2 : ∀ k, F (i k) = shifted_kernel_summand M τ (complex_eval_multivariate_poly P) (fun j => ((a j : ℕ) : ℝ) / M)
      (fun j => ((a' j : ℕ) : ℝ) / M) k * ((M : ℂ) ^ g * (M : ℂ) ^ g) := fun k => by
    have p1 : ∀ j, (M : ℤ) ∣ (i k).1 j := fun j => dvd_mul_right _ _
    have p2 : ∀ j, (M : ℤ) ∣ (i k).2 j := fun j => dvd_mul_right _ _
    simp only [hF, if_pos p1, if_pos p2]
    simp only [i, triple_product_term, shifted_kernel_summand, hu k.1 a, hu k.2 a']
  have key : shifted_kernel_sum M τ (complex_eval_multivariate_poly P) (fun j => ((a j : ℕ) : ℝ) / M) (fun j => ((a' j : ℕ) : ℝ) / M) *
      ((M : ℂ) ^ g * (M : ℂ) ^ g) = 0 := by
    rw [shifted_kernel_sum, ← tsum_mul_right, ← tsum_congr h2, hi.tsum_eq hsupp, ← tsum_congr h1, h0]
  have hC : (M : ℂ) ^ g * (M : ℂ) ^ g ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 omega1_relation)) (pow_ne_zero _ (Nat.cast_ne_zero.2 omega1_relation))
  exact (mul_eq_zero.1 key).resolve_right hC

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.shifted_kernel_sum_bounds
