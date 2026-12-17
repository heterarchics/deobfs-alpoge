module
public import Proofs.node_poly_submodule_lift

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds.truncated_coefficient_norm

open spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds Polynomial

def truncated_coeff_sum (N : ℕ) (f : ℤ[X]) : ℤ := ∑ n ∈ Finset.range N, |f.coeff n|

theorem truncated_coeff_sum_nonneg (N : ℕ) (f : ℤ[X]) : 0 ≤ truncated_coeff_sum N f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem truncated_coeff_sum_triangle (N : ℕ) (f g : ℤ[X]) : truncated_coeff_sum N (f + g) ≤ truncated_coeff_sum N f + truncated_coeff_sum N g := by
  unfold truncated_coeff_sum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [coeff_add]; exact abs_add_le _ _

theorem truncated_coeff_sum_scalar_mul (N : ℕ) (a : ℤ) (f : ℤ[X]) : truncated_coeff_sum N (C a * f) = |a| * truncated_coeff_sum N f := by
  unfold truncated_coeff_sum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [coeff_C_mul, abs_mul]

theorem truncated_coeff_sum_X_mul_le (N : ℕ) (f : ℤ[X]) : truncated_coeff_sum N (X * f) ≤ truncated_coeff_sum N f := by
  unfold truncated_coeff_sum
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ', coeff_X_mul_zero, abs_zero, add_zero, Finset.sum_range_succ]
    simp_rw [coeff_X_mul]
    exact le_add_of_nonneg_right (abs_nonneg _)

theorem truncated_coeff_sum_one_le (N : ℕ) : truncated_coeff_sum N 1 ≤ 1 := by
  unfold truncated_coeff_sum
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ']
    simp [coeff_one]

def norm_bounded_by_truncated_coefficient_norm (N : ℕ) (p : ℤ[X]) (c : ℤ) : Prop :=
  ∀ f : ℤ[X], truncated_coeff_sum N (p * f) ≤ c * truncated_coeff_sum N f

theorem norm_bounded_by_one_truncated_coefficient_norm (N : ℕ) : norm_bounded_by_truncated_coefficient_norm N 1 1 := fun f => by rw [one_mul, one_mul]

theorem norm_bounded_by_truncated_coefficient_norm.mul {N : ℕ} {p q : ℤ[X]} {c d : ℤ} (hp : norm_bounded_by_truncated_coefficient_norm N p c) (hq : norm_bounded_by_truncated_coefficient_norm N q d)
    (hc : 0 ≤ c) : norm_bounded_by_truncated_coefficient_norm N (p * q) (c * d) := fun f => by
  rw [mul_assoc, mul_assoc]
  exact (hp _).trans (mul_le_mul_of_nonneg_left (hq f) hc)

theorem norm_bounded_by_truncated_coefficient_norm.mono {N : ℕ} {p : ℤ[X]} {c c' : ℤ} (hp : norm_bounded_by_truncated_coefficient_norm N p c) (h : c ≤ c') :
    norm_bounded_by_truncated_coefficient_norm N p c' := fun f =>
  (hp f).trans (mul_le_mul_of_nonneg_right h (truncated_coeff_sum_nonneg N f))

theorem norm_bounded_by_truncated_coefficient_norm.pow {N : ℕ} {p : ℤ[X]} {c : ℤ} (hp : norm_bounded_by_truncated_coefficient_norm N p c) (hc : 0 ≤ c) (e : ℕ) :
    norm_bounded_by_truncated_coefficient_norm N (p ^ e) (c ^ e) := by
  induction e with
  | zero => simpa using norm_bounded_by_one_truncated_coefficient_norm N
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hp (pow_nonneg hc e)

theorem norm_bounded_by_truncated_coefficient_norm.prod_finite {N : ℕ} {ι : Type*} (s : Finset ι) (p : ι → ℤ[X]) (c : ι → ℤ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hp : ∀ i ∈ s, norm_bounded_by_truncated_coefficient_norm N (p i) (c i)) :
    norm_bounded_by_truncated_coefficient_norm N (∏ i ∈ s, p i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using norm_bounded_by_one_truncated_coefficient_norm N
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hp a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
        (fun i hi => hp i (Finset.mem_insert_of_mem hi)))
      (hc a (Finset.mem_insert_self a s))

theorem norm_bounded_X_plus_C (N : ℕ) (a : ℤ) : norm_bounded_by_truncated_coefficient_norm N (X + C a) (1 + |a|) := fun f => by
  rw [add_mul, add_mul, one_mul, ← truncated_coeff_sum_scalar_mul]
  exact (truncated_coeff_sum_triangle N _ _).trans (add_le_add (truncated_coeff_sum_X_mul_le N f) le_rfl)

variable {k : ℕ} (node : Fin k → ℤ)

theorem taylor_node_product (r : ℤ) : taylor r (node_polynomial node) = ∏ w, (X + C (r - node w)) := by
  rw [taylor_apply, node_polynomial, prod_comp]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [sub_comp, X_comp, C_comp, C_sub]
  ring

theorem node_function_bound {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ)
    (x y : Fin (2 * b) × Fin k) : |taylor_coefficient_matrix node b x y| ≤ (4 * H : ℤ) ^ (6 * k * b) := by
  have h_apply_3 : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have h_intertwining : (0 : ℤ) ≤ 2 * H + 1 := by linarith
  have h_linear_map_2 : ∀ (N : ℕ) (a : ℤ), |a| ≤ 2 * H → norm_bounded_by_truncated_coefficient_norm N (X + C a) (2 * H + 1) :=
    fun N a ha => (norm_bounded_X_plus_C N a).mono (by linarith)
  obtain ⟨⟨m, hm⟩, v⟩ := x
  obtain ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ := y
  have boolean_component_weight := abs_le.1 (hn v)
  have hf : ∀ w ∈ (Finset.univ : Finset (Fin k)),
      norm_bounded_by_truncated_coefficient_norm (m + 1) (X + C (node v - node w)) (2 * H + 1) := by
    intro w _
    apply h_linear_map_2
    have hw := abs_le.1 (hn w)
    rw [abs_le]
    constructor <;> linarith
  have hP := norm_bounded_by_truncated_coefficient_norm.prod_finite (N := m + 1) Finset.univ (fun w => X + C (node v - node w))
    (fun _ => (2 * H + 1 : ℤ)) (fun _ _ => h_intertwining) hf
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hP
  have hB : norm_bounded_by_truncated_coefficient_norm (m + 1) (taylor (node v) (X ^ i * node_polynomial node ^ j))
      ((2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j) := by
    rw [taylor_mul, taylor_X_pow, taylor_pow, taylor_node_product]
    exact ((h_linear_map_2 _ _ (by rw [abs_le]; constructor <;> linarith)).pow h_intertwining i).mul
      (hP.pow (pow_nonneg h_intertwining k) j) (pow_nonneg h_intertwining i)
  have hc : (0 : ℤ) ≤ (2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j := by positivity
  have hcoeff : |(taylor (node v) (X ^ i * node_polynomial node ^ j)).coeff m|
      ≤ truncated_coeff_sum (m + 1) (taylor (node v) (X ^ i * node_polynomial node ^ j)) :=
    Finset.single_le_sum (f := fun n => |(taylor (node v) (X ^ i * node_polynomial node ^ j)).coeff n|)
      (fun _ _ => abs_nonneg _) (Finset.self_mem_range_succ m)
  have h1 := hB 1
  rw [mul_one] at h1
  have hidx : i + k * j ≤ 6 * k * b := by
    have h := Nat.mul_le_mul_left k (show j + 1 ≤ 2 * b by omega)
    nlinarith
  calc |taylor_coefficient_matrix node b (⟨m, hm⟩, v) (⟨j, hj⟩, ⟨i, hi⟩)|
      = |(taylor (node v) (X ^ i * node_polynomial node ^ j)).coeff m| := rfl
    _ ≤ (2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j :=
      hcoeff.trans (h1.trans (mul_le_of_le_one_right hc (truncated_coeff_sum_one_le _)))
    _ = (2 * H + 1) ^ (i + k * j) := by rw [pow_add, pow_mul]
    _ ≤ (4 * H : ℤ) ^ (i + k * j) := pow_le_pow_left₀ h_intertwining (by linarith) _
    _ ≤ (4 * H : ℤ) ^ (6 * k * b) := pow_le_pow_right₀ (by linarith) hidx

end spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds.truncated_coefficient_norm
