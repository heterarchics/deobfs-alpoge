import Proofs.valuation_poly_bounds
import Proofs.homogeneous_poly_involution
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.gauss_norm_height_bounds
open bounded_height_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section copy
variable {K : Type} [Field K] {σ : Type}

theorem totalDegree_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem mvpoly_monomial_degree_bound (s t : σ) {G k : ℕ} (hk : k ≤ G) :
    (X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K)).totalDegree ≤ G := by
  have h1 := totalDegree_mul (X s ^ k * X t ^ (G - k) : MvPolynomial σ K) (G.choose k :
      MvPolynomial σ K)
  have h2 := totalDegree_mul (X s ^ k : MvPolynomial σ K) (X t ^ (G - k))
  have h3 : ((G.choose k : ℕ) : MvPolynomial σ K).totalDegree = 0 := by
    rw [← map_natCast (C : K →+* MvPolynomial σ K)]
    exact totalDegree_C _
  simp only [totalDegree_X_pow] at h2
  omega

theorem bilinear_poly_degree_le_2 (s x t y : σ) : (X s * X x + X t * X y : MvPolynomial σ
    K).totalDegree ≤ 2 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;> refine (totalDegree_mul _ _).trans ?_ <;>
      simp

theorem homogeneous_decomposition_gauss_norm_height_bounds (h : MvPolynomial (Fin 2) K) {δ : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous
    δ)
    (x y s t : σ) (M : K) (G : ℕ) :
    ∃ Q₁ Q₂ Q₃ : MvPolynomial σ K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      Q₃.totalDegree ≤ 2 * G + δ ∧
      C (M ^ G) * X y ^ δ = aeval ![X x, X y] h * Q₁ + X y ^ G * Q₂ + (X s * X x + X t * X y - C
          M) * Q₃ := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 0 ^ k * X 1 ^ (G - k)) = h * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 0 ^ k * X 1 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) k).mul (isHomogeneous_X_pow (R := K) (1
            : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := weight_submodule_polynomial_decomposition.x1_power_division h0 hh hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  have h_aeval_eq_4 : rename ![x, y] h = aeval ![X x, X y] h := by
    have : (rename ![x, y] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial σ K) = aeval ![X x, X y] :=
      algHom_ext fun j => by fin_cases j <;> simp
    exact DFunLike.congr_fun this h
  set L : MvPolynomial σ K := X s * X x + X t * X y with hL
  have hsum : aeval ![X x, X y] h * (∑ k ∈ Finset.range (G + 1),
      X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₁ k)) +
      X y ^ G * (∑ k ∈ Finset.range (G + 1),
      X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₂
          k)) = X y ^ δ * L ^ G := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, hL, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have eval2_hom_from_base := congrArg (rename ![x, y]) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    simp only [map_mul, map_add, map_pow, rename_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      h_aeval_eq_4] at eval2_hom_from_base
    linear_combination (-(X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K))) * eval2_hom_from_base
  have hg : (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)) * (L - C M) = L ^ G - C M ^ G :=
    geom_sum₂_mul _ _ _
  have hL2 : L.totalDegree ≤ 2 := bilinear_poly_degree_le_2 s x t y
  have hD : (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)).totalDegree ≤ 2 * G := by
    refine totalDegree_sum_le _ _ _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have e1 := totalDegree_mul (L ^ i) (C M ^ (G - 1 - i))
    have e2 := totalDegree_pow L i
    have eval_rename_sum_inr_eq_aeval_map := totalDegree_pow (C M : MvPolynomial σ K) (G - 1 - i)
    rw [totalDegree_C, mul_zero] at eval_rename_sum_inr_eq_aeval_map
    have bounded_rational_projection_from_linear_map := Nat.mul_le_mul_left i hL2
    omega
  refine ⟨∑ k ∈ Finset.range (G + 1), X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) *
      rename ![x, y] (q₁ k),
    ∑ k ∈ Finset.range (G + 1), X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ
        K) * rename ![x, y] (q₂ k),
    -(X y ^ δ * ∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)), ?_, ?_, ?_, ?_⟩
  · refine totalDegree_sum_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvpoly_monomial_degree_bound s t hk')
      ((totalDegree_rename_le _ _).trans (h₁ k).totalDegree_le)).trans (by omega))
  · refine totalDegree_sum_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvpoly_monomial_degree_bound s t hk')
      ((totalDegree_rename_le _ _).trans (h₂ k).totalDegree_le)).trans (by omega))
  · rw [totalDegree_neg]
    have := totalDegree_mul (X y ^ δ : MvPolynomial σ K) (∑ i ∈ Finset.range G, L ^ i * C M ^ (G -
        1 - i))
    rw [totalDegree_X_pow] at this
    omega
  · rw [map_pow]
    linear_combination (-1 : MvPolynomial σ K) * hsum + X y ^ δ * hg

end copy

theorem sum_bound_by_recursive_degree_bound (d infinite_place_coefficient_data : ℕ) (G : ℕ → ℕ) (n : ℕ) :
    d * infinite_place_coefficient_data + ∑ i ∈ Finset.range n, (d - 1) * G (i + 2) ≤ recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (n + 1) := by
  induction n with
  | zero => simp [recursive_degree_bound_height_and_lattice_definitions_3]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    show _ ≤ recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (n + 1) + infinite_place_coefficient_data + (d - 1) * G (n + 2)
    omega

theorem monotone_product_family_degree_bounds (d infinite_place_coefficient_data : ℕ) (G : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (a + 1) ≤ recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (b + 1) := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    refine ih.trans ?_
    show _ ≤ recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (b + 1) + infinite_place_coefficient_data + (d - 1) * G (b + 2)
    omega

theorem sum_bound_by_recursive_function (d infinite_place_coefficient_data : ℕ) (G : ℕ → ℕ) {n : ℕ} (hn : n ≤ d) :
    ∑ i : Fin d, (infinite_place_coefficient_data + if (i : ℕ) < n then (d - 1) * G ((i : ℕ) + 2) else 0) ≤ recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (n +
        1) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have e1 := Fin.sum_univ_eq_sum_range (fun i => if i < n then (d - 1) * G (i + 2) else 0) d
  rw [e1]
  have hs : ∑ i ∈ Finset.range d, (if i < n then (d - 1) * G (i + 2) else 0) =
      ∑ i ∈ Finset.range n, (d - 1) * G (i + 2) := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact sum_bound_by_recursive_degree_bound d infinite_place_coefficient_data G n

section eval_finsupp_at_omega
variable {K : Type} [Field K] {d : ℕ}

def eval_poly_at_paired_vars (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (Fin d × Fin 2) K :=
  aeval (![X (i, 0), X (i, 1)] : Fin 2 → MvPolynomial (Fin d × Fin 2) K) (h i)

def weighted_monomial_product_product_family_degree_bounds (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) : MvPolynomial (Fin d × Fin 2) K :=
  X (i, 1) ^ δ i * (∏ i' ∈ Finset.univ.erase i, X (i', 1)) ^ G ((i : ℕ) + 2)

def conditional_polynomial_def (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) (i : Fin
    d) :
    MvPolynomial (Fin d × Fin 2) K :=
  if n ≤ (i : ℕ) then eval_poly_at_paired_vars h i else weighted_monomial_product_product_family_degree_bounds δ G i

def split_product_polynomial (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) :
    MvPolynomial (Fin d × Fin 2) K :=
  ∏ i, conditional_polynomial_def h δ G n i

theorem homogeneous_component_degree_bound_product_family_degree_bounds (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ)
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (i : Fin d) : (eval_poly_at_paired_vars h i).totalDegree ≤ δ i := by
  have H : (eval_poly_at_paired_vars h i).IsHomogeneous (1 * δ i) := by
    unfold eval_poly_at_paired_vars
    rw [aeval_def]
    refine (hh i).eval₂ _ _ (fun c => isHomogeneous_C _ c) (fun k => ?_)
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_X _ _
  rw [one_mul] at H
  exact H.totalDegree_le

theorem product_variables_degree_bound {σ ι : Type} (s : Finset ι) (f : ι → σ) :
    (∏ i ∈ s, (X (f i) : MvPolynomial σ K)).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [totalDegree_X]

theorem degree_bound_gauss_norm_height_bounds_2 (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) :
    (weighted_monomial_product_product_family_degree_bounds (K := K) δ G i).totalDegree ≤ δ i + (d - 1) * G ((i : ℕ) + 2) := by
  unfold weighted_monomial_product_product_family_degree_bounds
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · refine (totalDegree_pow _ _).trans ?_
    have h1 := product_variables_degree_bound (K := K) (Finset.univ.erase i) (fun i' : Fin d => (i', (1 :
        Fin 2)))
    have h2 : (Finset.univ.erase i).card = d - 1 := by simp
    rw [h2] at h1
    rw [Nat.mul_comm (d - 1)]
    exact Nat.mul_le_mul_left _ h1

theorem piecewise_poly_degree_bound {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ →
    ℕ) {infinite_place_coefficient_data : ℕ}
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (hδ : ∀ i, δ i ≤ infinite_place_coefficient_data) (n : ℕ) (i : Fin d) :
    (conditional_polynomial_def h δ G n i).totalDegree ≤ infinite_place_coefficient_data + if (i : ℕ) < n then (d - 1) * G ((i : ℕ) +
        2) else 0 := by
  unfold conditional_polynomial_def
  by_cases hni : n ≤ (i : ℕ)
  · rw [if_pos hni, if_neg (by omega), add_zero]
    exact (homogeneous_component_degree_bound_product_family_degree_bounds h δ hh i).trans (hδ i)
  · rw [if_neg hni, if_pos (by omega)]
    exact (degree_bound_gauss_norm_height_bounds_2 δ G i).trans (by have := hδ i; omega)

theorem degree_bound_gauss_norm_height_bounds_3 {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ → ℕ) {infinite_place_coefficient_data
    : ℕ}
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (hδ : ∀ i, δ i ≤ infinite_place_coefficient_data) {n : ℕ} (hn : n ≤ d) :
    (split_product_polynomial h δ G n).totalDegree ≤ recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (n + 1) := by
  unfold split_product_polynomial
  exact ((totalDegree_finsetProd _ _).trans
    (Finset.sum_le_sum fun i _ => piecewise_poly_degree_bound G hh hδ n i)).trans (sum_bound_by_recursive_function
        d infinite_place_coefficient_data G hn)

theorem recursive_product_decomposition (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) {j :
    ℕ} (hj : j < d) :
    split_product_polynomial h δ G j = eval_poly_at_paired_vars h ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j,
        hj⟩, conditional_polynomial_def h δ G j i ∧
    split_product_polynomial h δ G (j + 1) = weighted_monomial_product_product_family_degree_bounds δ G ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j,
        hj⟩, conditional_polynomial_def h δ G j i := by
  constructor
  · rw [split_product_polynomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    simp [conditional_polynomial_def]
  · rw [split_product_polynomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    · simp [conditional_polynomial_def]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have kernel_nonzero : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [conditional_polynomial_def]
      by_cases h1 : j ≤ (i : ℕ)
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]

variable {ι : Type}

def variable_rename_map (a cc : ι) : Fin d × Fin 2 → ι × Fin d := fun q => (![a, cc] q.2, q.1)

def renamed_product_polynomial (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) :
    MvPolynomial (ι × Fin d) K :=
  rename (variable_rename_map a cc) (split_product_polynomial h δ G n)

theorem renamed_component_as_aeval (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (variable_rename_map a cc) (eval_poly_at_paired_vars h i) = aeval ![X (a, i), X (cc, i)] (h i) := by
  have : (rename (variable_rename_map a cc)).comp
      (aeval (![X (i, 0), X (i, 1)] : Fin 2 → MvPolynomial (Fin d × Fin 2) K)) =
      (aeval ![X (a, i), X (cc, i)] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (ι × Fin d) K) :=
    algHom_ext fun b => by fin_cases b <;> simp [variable_rename_map]
  exact DFunLike.congr_fun this (h i)

theorem renamed_explicit (a cc : ι) (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) :
    rename (variable_rename_map a cc) (weighted_monomial_product_product_family_degree_bounds (K := K) δ G i) =
      X (cc, i) ^ δ i * (∏ i' ∈ Finset.univ.erase i, X (cc, i')) ^ G ((i : ℕ) + 2) := by
  simp [weighted_monomial_product_product_family_degree_bounds, variable_rename_map, map_prod]

theorem base_case_evaluation_product (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) :
    renamed_product_polynomial a cc h δ G 0 = ∏ i, aeval ![X (a, i), X (cc, i)] (h i) := by
  unfold renamed_product_polynomial split_product_polynomial
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => by
      rw [conditional_polynomial_def, if_pos (Nat.zero_le _), renamed_component_as_aeval]

theorem renamed_product_at_d_monomial (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) :
    ∃ e : Fin d → ℕ, renamed_product_polynomial a cc h δ G d = ∏ i, X (cc, i) ^ e i := by
  let P : MvPolynomial (ι × Fin d) K → Prop := fun f => ∃ e : Fin d → ℕ, f = ∏ i, X (cc, i) ^ e i
  have hmul : ∀ f g, P f → P g → P (f * g) := by
    rintro f g ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
    exact ⟨e₁ + e₂, by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]⟩
  have house_one_le_one_house_function_and_theta_polynomials : P 1 := ⟨0, by simp⟩
  have house_pow_le_pow_house : ∀ f (n : ℕ), P f → P (f ^ n) := by
    rintro f n ⟨e, rfl⟩
    exact ⟨fun i => e i * n, by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => (pow_mul _ _ _).symm⟩
  have hX : ∀ i : Fin d, P (X (cc, i)) := by
    intro i
    refine ⟨Pi.single i 1, ?_⟩
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    simp
  have H_product_rule : ∀ s : Finset (Fin d), P (∏ i ∈ s, X (cc, i)) :=
    fun s => Finset.prod_induction _ P hmul house_one_le_one_house_function_and_theta_polynomials fun i _ => hX i
  show P (renamed_product_polynomial a cc h δ G d)
  unfold renamed_product_polynomial split_product_polynomial
  rw [map_prod]
  refine Finset.prod_induction _ P hmul house_one_le_one_house_function_and_theta_polynomials fun i _ => ?_
  rw [conditional_polynomial_def, if_neg (not_le.2 i.isLt), renamed_explicit]
  exact hmul _ _ (house_pow_le_pow_house _ _ (hX i)) (house_pow_le_pow_house _ _ (H_product_rule _))

theorem inductive_step_decomposition_gauss_norm_height_bounds (a cc s₀ t₀ : ι) {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G :
    ℕ → ℕ) (M : K)
    {infinite_place_coefficient_data : ℕ} (hh : ∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ infinite_place_coefficient_data) {j : ℕ} (hj : j < d) :
    ∃ A B integral_valuation_lift : MvPolynomial (ι × Fin d) K,
      A.totalDegree ≤ (d - 1) * G (j + 2) + 2 * G (j + 2) ∧
      B.totalDegree ≤ recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (j + 1) + (G (j + 2) + infinite_place_coefficient_data) ∧
      integral_valuation_lift.totalDegree ≤ recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (j + 1) + (d - 1) * G (j + 2) + (2 * G (j + 2) + infinite_place_coefficient_data) ∧
      C (M ^ G (j + 2)) * renamed_product_polynomial a cc h δ G (j + 1) = renamed_product_polynomial a cc h δ G j * A +
        (∏ i, X (cc, i)) ^ G (j + 2) * B +
        (X (s₀, ⟨j, hj⟩) * X (a, ⟨j, hj⟩) + X (t₀, ⟨j, hj⟩) * X (cc, ⟨j, hj⟩) - C M) * integral_valuation_lift := by
  obtain ⟨hF, spectrum_map_composition_2⟩ := recursive_product_decomposition h δ G hj
  set i0 : Fin d := ⟨j, hj⟩ with kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  obtain ⟨Q₁, Q₂, Q₃, d1, d2, d3, hE⟩ := homogeneous_decomposition_gauss_norm_height_bounds (h i0) (hh i0).1 (hh i0).2.1
    (a, i0) (cc, i0) (s₀, i0) (t₀, i0) M (G (j + 2))
  set R := ∏ i ∈ Finset.univ.erase i0, conditional_polynomial_def h δ G j i with hR
  set C' : MvPolynomial (ι × Fin d) K := (∏ i' ∈ Finset.univ.erase i0, X (cc, i')) ^ G (j +
      2) with hC'
  have power_series_homogenized_eval : (X (cc, i0) : MvPolynomial (ι × Fin d) K) ^ G (j + 2) * C' = (∏ i, X (cc, i)) ^ G (j
      + 2) := by
    rw [hC', ← mul_pow]
    exact congrArg (· ^ G (j + 2)) (Finset.mul_prod_erase Finset.univ
      (fun i => (X (cc, i) : MvPolynomial (ι × Fin d) K)) (Finset.mem_univ i0))
  have hM : rename (variable_rename_map a cc) (weighted_monomial_product_product_family_degree_bounds (K := K) δ G i0) = X (cc, i0) ^ δ i0 * C' :=
    renamed_explicit a cc δ G i0
  have fiber_product_construction : C (M ^ G (j + 2)) * renamed_product_polynomial a cc h δ G (j + 1) = renamed_product_polynomial a cc h δ G j * (C' * Q₁) +
      (∏ i, X (cc, i)) ^ G (j + 2) * (rename (variable_rename_map a cc) R * Q₂) +
      (X (s₀, i0) * X (a, i0) + X (t₀, i0) * X (cc, i0) - C M) * (rename (variable_rename_map a cc) R * C'
          * Q₃) := by
    unfold renamed_product_polynomial
    rw [spectrum_map_composition_2, hF, map_mul, map_mul, hM, renamed_component_as_aeval]
    linear_combination (rename (variable_rename_map a cc) R * C') * hE + (rename (variable_rename_map a cc) R *
        Q₂) * power_series_homogenized_eval
  have h_has_fderiv : R.totalDegree ≤ recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (j + 1) :=
    ((totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      piecewise_poly_degree_bound G (fun i => (hh i).2.1) (fun i => (hh i).2.2) j i).trans
      (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)))).trans (sum_bound_by_recursive_function d infinite_place_coefficient_data G
          hj.le)
  have h_total_degree_bound_3 := (totalDegree_rename_le (variable_rename_map a cc) R).trans h_has_fderiv
  have h_total_degree_bound_4 : C'.totalDegree ≤ (d - 1) * G (j + 2) := by
    refine (totalDegree_pow _ _).trans ?_
    have h1 := product_variables_degree_bound (K := K) (Finset.univ.erase i0) (fun i' : Fin d => (cc, i'))
    have h2 : (Finset.univ.erase i0).card = d - 1 := by simp
    rw [h2] at h1
    rw [Nat.mul_comm (d - 1)]
    exact Nat.mul_le_mul_left _ h1
  have hδ := (hh i0).2.2
  refine ⟨C' * Q₁, rename (variable_rename_map a cc) R * Q₂, rename (variable_rename_map a cc) R * C' * Q₃, ?_,
      ?_, ?_, fiber_product_construction⟩
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact (totalDegree_mul _ _).trans (by omega)
  · have e1 := totalDegree_mul (rename (variable_rename_map a cc) R * C') Q₃
    have e2 := totalDegree_mul (rename (variable_rename_map a cc) R) C'
    omega

end eval_finsupp_at_omega

theorem main_height_bound_theorem_gauss_norm_height_bounds {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} [Fintype
    ι] [Fintype κ]
    [DecidableEq ι] {d m k ceil_t_pow infinite_place_coefficient_data kY : ℕ} {r : witt_vector_family p (κ × Fin d) (computable_with_exp_bound K fun _ : ι × Fin d => m + 1)}
    {index_to_variable : ℕ → ι} {τ : ι → ℝ} {γ : ℕ → ℝ} {g G : ℕ → ℕ} {a cc s₀ t₀ : ι} {M₀ : K}
    {Y : computable_with_exp_bound K fun _ : ι × Fin d => m + 1} {delta_val : ℝ} {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d
        → ℕ}
    (hd : 1 ≤ d) (hM : M₀ ≠ 0) (hτ : ∀ x, 0 ≤ τ x)
    (hst : ∀ j, 1 ≤ j → j ≤ d → index_to_variable j = cc ∧ g j = G (j + 1) ∧
      delta_val + max (τ a) (τ cc) * recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (j + 1) ≤ γ j)
    (degree_le_x : kY + 4 * (recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (d + 1) + G (d + 1) + infinite_place_coefficient_data + 2) ≤ ceil_t_pow) (hk : 2 * ceil_t_pow ≤ k)
    (hrel : ∀ i, map_stab p _ K (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C M₀) ∈ evaluation_submodule_bounded_height_framework p K (m +
        1) k r)
    (hh : ∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ infinite_place_coefficient_data)
    (h_r_bound_le_qy : Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => m + 1) K 1 kY)
    (hyp_cond : Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => m + 1) K (fun x => τ x.1) delta_val)
    (spectrum_map_composition_2 : Y * map_stab p _ K (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (nullspace_filter_polynomial_system_degree_bounds p K d m k r index_to_variable τ γ g 1 ⊔ evaluation_submodule_bounded_height_framework p K (m + 1) k r) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => m +
          1) K 1 ceil_t_pow) :
    ∃ e : Fin d → ℕ, Y * map_stab p _ K (∏ i, X (cc, i) ^ e i) ∈ nullspace_filter_polynomial_system_degree_bounds p K d m k r index_to_variable τ γ g (d +
        1) := by
  obtain ⟨e, he⟩ := renamed_product_at_d_monomial (K := K) a cc h δ G
  refine ⟨e, ?_⟩
  rw [← he]
  have h_deriv_on_ratfunc : 0 ≤ max (τ a) (τ cc) := le_max_of_le_left (hτ a)
  have tuple_product_eq : ∀ v : Fin d × Fin 2, (fun x : ι × Fin d => τ x.1) (variable_rename_map a cc v) ≤ max (τ
      a) (τ cc) := by
    rintro ⟨i, b⟩
    fin_cases b
    · first | exact le_max_left _ _ | simp [variable_rename_map]
    · first | exact le_max_right _ _ | simp [variable_rename_map]
  have total_coeff_degree : ∀ n, 1 ≤ n → n ≤ d →
      Y * map_stab p _ K (renamed_product_polynomial a cc h δ G n) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => m + 1) K 1 (k : ℝ) ∧
      Y * map_stab p _ K (renamed_product_polynomial a cc h δ G n) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => m + 1) K (fun x => τ
          x.1) (γ n) := by
    intro n h1 hn
    have hdn := degree_bound_gauss_norm_height_bounds_3 G (fun i => (hh i).2.1) (fun i => (hh i).2.2) hn
    have hmono := monotone_product_family_degree_bounds d infinite_place_coefficient_data G hn
    obtain ⟨-, -, hγ⟩ := hst n h1 hn
    constructor
    · have hb := gauss_norm_bound_by_total_degree (p := p) (m := m) (renamed_product_polynomial a cc h δ G n)
        ((totalDegree_rename_le _ _).trans (hdn.trans hmono))
      refine ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_r_bound_le_qy hb) ?_
      exact_mod_cast (show kY + recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (d + 1) ≤ k by omega)
    · have hb := rename_poly_in_valued_set (p := p) (m := m) (ω := fun x : ι × Fin d => τ
        x.1) h_deriv_on_ratfunc (variable_rename_map a cc) tuple_product_eq (split_product_polynomial h δ G n)
      refine ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hyp_cond hb) (le_trans ?_ hγ)
      have hc : ((split_product_polynomial h δ G n).totalDegree : ℝ) ≤ recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (n + 1) := by
          exact_mod_cast hdn
      linarith [mul_le_mul_of_nonneg_left hc h_deriv_on_ratfunc]
  refine null_induction (rr := r) (τ := fun x : ι × Fin d => τ x.1) (γ := γ)
    (U := fun j (_ : Unit) => (∏ i, map_stab p (fun _ : ι × Fin d => m + 1) K (X (index_to_variable j, i))) ^ g j)
    (ceil_t_pow := ceil_t_pow) (fun n => Y * map_stab p _ K (renamed_product_polynomial a cc h δ G n)) hd hk ?_ ?_ total_coeff_degree
  · show Y * map_stab p _ K (renamed_product_polynomial a cc h δ G 0) ∈ _
    rw [base_case_evaluation_product]
    exact spectrum_map_composition_2
  · intro j hj _
    obtain ⟨h_index_to_var, hg, -⟩ := hst (j + 1) (by omega) (by omega)
    obtain ⟨A, B, integral_valuation_lift, dA, d_a_param, discriminant_of_z, fiber_product_construction⟩ := inductive_step_decomposition_gauss_norm_height_bounds a cc s₀ t₀ G M₀ hh hj
    have hg' : g (j + 1) = G (j + 2) := hg
    have hA1 : (d - 1) * G (j + 2) ≤ recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (j + 2) := by
      show _ ≤ recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (j + 1) + infinite_place_coefficient_data + (d - 1) * G (j + 2)
      omega
    have hA : (d - 1) * G (j + 2) ≤ recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (d + 1) :=
      hA1.trans (monotone_product_family_degree_bounds d infinite_place_coefficient_data G (show j + 1 ≤ d by omega))
    have den_inverse : recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (j + 1) ≤ recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (d + 1) := monotone_product_family_degree_bounds d infinite_place_coefficient_data G hj.le
    have hG : G (j + 2) ≤ recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (d + 1) + G (d + 1) := by
      by_cases h1 : d = 1
      · have : j + 2 = d + 1 := by omega
        rw [this]
        omega
      · have : G (j + 2) ≤ (d - 1) * G (j + 2) := Nat.le_mul_of_pos_left _ (by omega)
        omega
    have hb : ∀ f : MvPolynomial (ι × Fin d) K, ∀ N : ℕ, f.totalDegree ≤ N → N ≤ ceil_t_pow →
        map_stab p (fun _ : ι × Fin d => m + 1) K f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => m + 1) K 1 (ceil_t_pow : ℝ) :=
      fun f N hf hN => gauss_norm_bound_by_total_degree f (hf.trans hN)
    have h_kappa_prop : ∀ f : MvPolynomial (ι × Fin d) K, ∀ N : ℕ, f.totalDegree ≤ N → kY + N ≤ ceil_t_pow →
        Y * map_stab p (fun _ : ι × Fin d => m + 1) K f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => m + 1) K 1 (ceil_t_pow :
            ℝ) :=
      fun f N hf hN => ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_r_bound_le_qy (gauss_norm_bound_by_total_degree f hf)) (by exact_mod_cast hN)
    have hc : M₀ ^ G (j + 2) ≠ 0 := pow_ne_zero _ hM
    show Y * map_stab p _ K (renamed_product_polynomial a cc h δ G (j + 1)) ∈ (Submodule.span K
        {(∏ i, map_stab p (fun _ : ι × Fin d => m + 1) K (X (index_to_variable (j + 1), i))) ^ g (j +
            1)} ⊔ evaluation_submodule_bounded_height_framework p K (m + 1) k r ⊔
        Submodule.span K {Y * map_stab p _ K (renamed_product_polynomial a cc h δ G j)}) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => m
            + 1) K 1 (ceil_t_pow : ℝ)
    rw [h_index_to_var, hg']
    refine (Submodule.smul_mem_iff _ hc).1 ?_
    have scaled_eval_bound_2 := congrArg (map_stab p (fun _ : ι × Fin d => m + 1) K) fiber_product_construction
    simp only [map_add, map_mul, map_pow, map_prod, derivation_constant_zero] at scaled_eval_bound_2
    have key : (M₀ ^ G (j + 2)) • (Y * map_stab p _ K (renamed_product_polynomial a cc h δ G (j + 1))) =
        Y * map_stab p _ K (renamed_product_polynomial a cc h δ G j) * map_stab p _ K A +
        (∏ i, map_stab p (fun _ : ι × Fin d => m + 1) K (X (cc, i))) ^ G (j + 2) * (Y * map_stab p _ K B) +
        map_stab p _ K (X (s₀, ⟨j, hj⟩) * X (a, ⟨j, hj⟩) + X (t₀, ⟨j, hj⟩) * X (cc, ⟨j, hj⟩) - C M₀) *
          (Y * map_stab p _ K integral_valuation_lift) := by
      rw [Algebra.smul_def, map_pow]
      linear_combination Y * scaled_eval_bound_2
    rw [key]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (hb A _ dA (by omega))
    · exact Submodule.mul_mem_mul
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
        (h_kappa_prop B _ d_a_param (by omega))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_right (hrel _)))
        (h_kappa_prop integral_valuation_lift _ discriminant_of_z (by omega))

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.gauss_norm_height_bounds

namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework
open entropy_decomposition_determinant

theorem main_result_instance_polynomial_system_degree_bounds_2 : key_ideal_membership_proposition := by
  intro p _ ι κ _ _ _ d m k ceil_t_pow infinite_place_coefficient_data kY r index_to_variable τ γ g G a cc s₀ t₀ M₀ Y delta_val h δ hd _ hM hτ hst degree_le_x hk
      hrel hh h_r_bound_le_qy hyp_cond spectrum_map_composition_2
  haveI : CharP (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).injective p
  have hM' : ((M₀ : ℤ) : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := fun e => hM ((CharP.intCast_eq_zero_iff
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p M₀).1 e)
  exact gauss_norm_height_bounds.main_height_bound_theorem_gauss_norm_height_bounds hd hM' hτ hst degree_le_x hk hrel hh h_r_bound_le_qy hyp_cond spectrum_map_composition_2

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
