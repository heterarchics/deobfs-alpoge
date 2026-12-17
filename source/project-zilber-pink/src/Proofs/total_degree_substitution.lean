import Proofs.weight_bound_inductive_step
import Proofs.bivariate_polynomial_involution

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition (x1_power_times_homogeneous_decomposition)

section section_scope_24
variable {K : Type} [Field K]

theorem homogeneous_total_degree_bound_weight_bound_inductive_estimates {σ : Type} {φ : MvPolynomial σ K} {n : ℕ} (h : φ.IsHomogeneous n) :
    φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (h.totalDegree h0).le

theorem sum_total_degree_bound {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem nat_cast_total_degree_zero_weight_bound_inductive_estimates {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def substitute_x0_x1_minus_x0 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := aeval ![X 0, X 1 - X 0] h

theorem substitute_x0_x1_minus_x0_nonzero {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : substitute_x0_x1_minus_x0 h ≠ 0 := by
  have fiber_product_construction : (aeval ![X 0, X 0 + X 1] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K).comp
      (aeval ![X 0, X 1 - X 0]) = AlgHom.id K _ := algHom_ext fun j => by
    fin_cases j <;> simp
  intro e
  apply h0
  have := DFunLike.congr_fun fiber_product_construction h
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
  rw [← this]
  unfold substitute_x0_x1_minus_x0 at e
  rw [e, map_zero]

theorem substitute_preserves_homogeneous {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (substitute_x0_x1_minus_x0 h).IsHomogeneous δ := by
  have := hh.aeval (![X 0, X 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) K) (n := 1) fun j => by
    fin_cases j
    · exact isHomogeneous_X K 0
    · exact (isHomogeneous_X K 1).sub (isHomogeneous_X K 0)
  simpa [substitute_x0_x1_minus_x0] using this

def variable_pair_mapping {d : ℕ} (r : ℕ) (i : Fin d) : Fin 2 → lie_algebra_basis_structure r × Fin d := ![(lie_algebra_basis_structure.a, i), (lie_algebra_basis_structure.c, i)]

theorem rename_substitute_equals_helper {d r : ℕ} (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (variable_pair_mapping r i) (substitute_x0_x1_minus_x0 h) = evaluate_two_var_poly K d r h i := by
  have : (rename (variable_pair_mapping r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp (aeval ![X 0, X 1 - X 0]) =
      aeval ![X (lie_algebra_basis_structure.a, i), X (lie_algebra_basis_structure.c, i) - X (lie_algebra_basis_structure.a, i)] := algHom_ext fun j => by
    fin_cases j <;> simp [variable_pair_mapping]
  exact DFunLike.congr_fun this h

end section_scope_24

section h_section_47
variable (K : Type) [Field K] {d : ℕ} (r : ℕ) (i : Fin d)

def quadratic_form_tsa_ca_scb : MvPolynomial (lie_algebra_basis_structure r × Fin d) K :=
  X (lie_algebra_basis_structure.t, i) * X (lie_algebra_basis_structure.a, i) + X (lie_algebra_basis_structure.s, i) * (X (lie_algebra_basis_structure.c, i) - X (lie_algebra_basis_structure.a, i))

def binomial_term_G_k (G k : ℕ) : MvPolynomial (lie_algebra_basis_structure r × Fin d) K :=
  X (lie_algebra_basis_structure.t, i) ^ k * X (lie_algebra_basis_structure.s, i) ^ (G - k) * (G.choose k : MvPolynomial (lie_algebra_basis_structure r × Fin d) K)

def sum_power_expansion_G (G : ℕ) : MvPolynomial (lie_algebra_basis_structure r × Fin d) K :=
  ∑ j ∈ Finset.range G, X (lie_algebra_basis_structure.m, i) ^ j * quadratic_form_tsa_ca_scb K r i ^ (G - 1 - j)

theorem quadratic_form_total_degree_le_two : (quadratic_form_tsa_ca_scb K r i).totalDegree ≤ 2 := by
  unfold quadratic_form_tsa_ca_scb
  have h1 := totalDegree_mul (X (lie_algebra_basis_structure.t, i) : MvPolynomial (lie_algebra_basis_structure r × Fin d) K) (X (lie_algebra_basis_structure.a, i))
  have h2 := totalDegree_mul (X (lie_algebra_basis_structure.s, i) : MvPolynomial (lie_algebra_basis_structure r × Fin d) K) (X (lie_algebra_basis_structure.c, i) - X (lie_algebra_basis_structure.a, i))
  have h3 := totalDegree_sub (X (lie_algebra_basis_structure.c, i) : MvPolynomial (lie_algebra_basis_structure r × Fin d) K) (X (lie_algebra_basis_structure.a, i))
  have h4 := totalDegree_add (X (lie_algebra_basis_structure.t, i) * X (lie_algebra_basis_structure.a, i) : MvPolynomial (lie_algebra_basis_structure r × Fin d) K)
    (X (lie_algebra_basis_structure.s, i) * (X (lie_algebra_basis_structure.c, i) - X (lie_algebra_basis_structure.a, i)))
  simp only [totalDegree_X, max_self] at h1 h2 h3
  have h5 : max (X (lie_algebra_basis_structure.t, i) * X (lie_algebra_basis_structure.a, i) : MvPolynomial (lie_algebra_basis_structure r × Fin d) K).totalDegree
      (X (lie_algebra_basis_structure.s, i) * (X (lie_algebra_basis_structure.c, i) - X (lie_algebra_basis_structure.a, i))).totalDegree ≤ 2 := max_le (by omega) (by omega)
  exact h4.trans h5

theorem binomial_term_degree_le_G_weight_bound_inductive_estimates {G k : ℕ} (hk : k ≤ G) : (binomial_term_G_k K r i G k).totalDegree ≤ G := by
  unfold binomial_term_G_k
  have h1 := totalDegree_mul (X (lie_algebra_basis_structure.t, i) ^ k * X (lie_algebra_basis_structure.s, i) ^ (G - k) : MvPolynomial (lie_algebra_basis_structure r × Fin d) K)
    (G.choose k : MvPolynomial (lie_algebra_basis_structure r × Fin d) K)
  have h2 := totalDegree_mul (X (lie_algebra_basis_structure.t, i) ^ k : MvPolynomial (lie_algebra_basis_structure r × Fin d) K) (X (lie_algebra_basis_structure.s, i) ^ (G - k))
  rw [nat_cast_total_degree_zero_weight_bound_inductive_estimates] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem mixed_term_degree_bounds (G j : ℕ) (hj : j < G) :
    (X (lie_algebra_basis_structure.s, i) * (X (lie_algebra_basis_structure.m, i) ^ j * quadratic_form_tsa_ca_scb K r i ^ (G - 1 - j)) : MvPolynomial (lie_algebra_basis_structure r × Fin d) K).totalDegree
      ≤ 2 * G - 1 - j ∧
    (X (lie_algebra_basis_structure.m, i) ^ j * quadratic_form_tsa_ca_scb K r i ^ (G - 1 - j) : MvPolynomial (lie_algebra_basis_structure r × Fin d) K).totalDegree ≤ 2 * G := by
  have h1 := totalDegree_mul (X (lie_algebra_basis_structure.s, i) : MvPolynomial (lie_algebra_basis_structure r × Fin d) K)
    (X (lie_algebra_basis_structure.m, i) ^ j * quadratic_form_tsa_ca_scb K r i ^ (G - 1 - j))
  have h2 := totalDegree_mul (X (lie_algebra_basis_structure.m, i) ^ j : MvPolynomial (lie_algebra_basis_structure r × Fin d) K) (quadratic_form_tsa_ca_scb K r i ^ (G - 1 - j))
  have h3 := totalDegree_pow (quadratic_form_tsa_ca_scb K r i) (G - 1 - j)
  have h4 := Nat.mul_le_mul_left (G - 1 - j) (quadratic_form_total_degree_le_two K r i)
  simp only [totalDegree_X, totalDegree_X_pow] at h1 h2
  constructor <;> omega

theorem sum_expansion_degree_le_2G (G : ℕ) : (sum_power_expansion_G K r i G).totalDegree ≤ 2 * G :=
  sum_total_degree_bound _ _ _ fun j hj => (mixed_term_degree_bounds K r i G j (Finset.mem_range.mp hj)).2

theorem s_times_sum_degree_le_2G (G : ℕ) : (X (lie_algebra_basis_structure.s, i) * sum_power_expansion_G K r i G).totalDegree ≤ 2 * G := by
  unfold sum_power_expansion_G
  rw [Finset.mul_sum]
  exact sum_total_degree_bound _ _ _ fun j hj => (mixed_term_degree_bounds K r i G j (Finset.mem_range.mp hj)).1.trans (by omega)

end h_section_47

section h_section_71
variable {K : Type} [Field K] {d r : ℕ}

theorem helper_poly_degree_4_identity (i : Fin d) :
    rename_relation K d r 4 i = X (lie_algebra_basis_structure.c, i) - (X (lie_algebra_basis_structure.a, i) + X (lie_algebra_basis_structure.b, i)) := by
  have : rel r 4 = X lie_algebra_basis_structure.c - (X lie_algebra_basis_structure.a + X lie_algebra_basis_structure.b) := rfl
  simp [rename_relation, this]

theorem helper_poly_degree_5_identity (i : Fin d) :
    rename_relation K d r 5 i = X (lie_algebra_basis_structure.m, i) - (X (lie_algebra_basis_structure.s, i) * X (lie_algebra_basis_structure.b, i) + X (lie_algebra_basis_structure.t, i) * X (lie_algebra_basis_structure.a, i)) := by
  have : rel r 5 = X lie_algebra_basis_structure.m - (X lie_algebra_basis_structure.s * X lie_algebra_basis_structure.b + X lie_algebra_basis_structure.t * X lie_algebra_basis_structure.a) := rfl
  simp [rename_relation, this]

theorem polynomial_identity_expansion (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (Q₁ Q₂ : MvPolynomial (lie_algebra_basis_structure r × Fin d) K)
    (hsum : evaluate_two_var_poly K d r h i * Q₁ + X (lie_algebra_basis_structure.c, i) ^ G * Q₂ = X (lie_algebra_basis_structure.c, i) ^ δ * quadratic_form_tsa_ca_scb K r i ^ G) :
    X (lie_algebra_basis_structure.c, i) ^ δ * X (lie_algebra_basis_structure.m, i) ^ G = evaluate_two_var_poly K d r h i * Q₁ + X (lie_algebra_basis_structure.c, i) ^ G * Q₂ +
      rename_relation K d r 4 i * (-(X (lie_algebra_basis_structure.c, i) ^ δ * (X (lie_algebra_basis_structure.s, i) * sum_power_expansion_G K r i G))) +
      rename_relation K d r 5 i * (X (lie_algebra_basis_structure.c, i) ^ δ * sum_power_expansion_G K r i G) := by
  have hg : sum_power_expansion_G K r i G * (X (lie_algebra_basis_structure.m, i) - quadratic_form_tsa_ca_scb K r i) = X (lie_algebra_basis_structure.m, i) ^ G - quadratic_form_tsa_ca_scb K r i ^ G :=
    geom_sum₂_mul _ _ _
  rw [helper_poly_degree_4_identity, helper_poly_degree_5_identity]
  unfold quadratic_form_tsa_ca_scb at hsum hg
  linear_combination (-1 : MvPolynomial (lie_algebra_basis_structure r × Fin d) K) * hsum - X (lie_algebra_basis_structure.c, i) ^ δ * hg

theorem existence_bounded_polynomial_decomposition (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (lie_algebra_basis_structure r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      evaluate_two_var_poly K d r h i * Q₁ + X (lie_algebra_basis_structure.c, i) ^ G * Q₂ = X (lie_algebra_basis_structure.c, i) ^ δ * quadratic_form_tsa_ca_scb K r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 0 ^ k * (X 1 - X 0) ^ (G - k)) = substitute_x0_x1_minus_x0 h * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 0 ^ k * (X 1 - X 0) ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) k).mul
          (((isHomogeneous_X K (1 : Fin 2)).sub (isHomogeneous_X K 0)).pow (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := x1_power_times_homogeneous_decomposition (substitute_x0_x1_minus_x0_nonzero h0) (substitute_preserves_homogeneous hh) hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), binomial_term_G_k K r i G k * rename (variable_pair_mapping r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), binomial_term_G_k K r i G k * rename (variable_pair_mapping r i) (q₂ k), ?_, ?_, ?_⟩
  · refine sum_total_degree_bound _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (binomial_term_degree_le_G_weight_bound_inductive_estimates K r i hk')
      ((totalDegree_rename_le _ _).trans (homogeneous_total_degree_bound_weight_bound_inductive_estimates (h₁ k)))).trans (by omega))
  · refine sum_total_degree_bound _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (binomial_term_degree_le_G_weight_bound_inductive_estimates K r i hk')
      ((totalDegree_rename_le _ _).trans (homogeneous_total_degree_bound_weight_bound_inductive_estimates (h₂ k)))).trans (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, quadratic_form_tsa_ca_scb, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have eval_poly_mv_at := congrArg (rename (variable_pair_mapping r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have f_i_nonzero : variable_pair_mapping r i 0 = (lie_algebra_basis_structure.a, i) := rfl
    have f1 : variable_pair_mapping r i 1 = (lie_algebra_basis_structure.c, i) := rfl
    simp only [map_mul, map_add, map_pow, map_sub, rename_X, rename_substitute_equals_helper, f_i_nonzero, f1] at eval_poly_mv_at
    unfold binomial_term_G_k
    simp only [mul_pow]
    linear_combination (-(X (lie_algebra_basis_structure.t, i) ^ k * X (lie_algebra_basis_structure.s, i) ^ (G - k) *
      (G.choose k : MvPolynomial (lie_algebra_basis_structure r × Fin d) K))) * eval_poly_mv_at

theorem lift_to_power_ring : bivariate_poly_degree_swap := by
  intro K _ d r h δ G i h0 hh
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := existence_bounded_polynomial_decomposition (r := r) h δ G i h0 hh
  refine ⟨Q₁, Q₂, -(X (lie_algebra_basis_structure.c, i) ^ δ * (X (lie_algebra_basis_structure.s, i) * sum_power_expansion_G K r i G)), X (lie_algebra_basis_structure.c, i) ^ δ * sum_power_expansion_G K r i G,
    hQ₁, hQ₂.trans (by omega), ?_, ?_, polynomial_identity_expansion h δ G i Q₁ Q₂ hsum⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (lie_algebra_basis_structure.c, i) ^ δ : MvPolynomial (lie_algebra_basis_structure r × Fin d) K) (X (lie_algebra_basis_structure.s, i) * sum_power_expansion_G K r i G)
    have := s_times_sum_degree_le_2G K r i G
    simp only [totalDegree_X_pow] at *
    omega
  · have := totalDegree_mul (X (lie_algebra_basis_structure.c, i) ^ δ : MvPolynomial (lie_algebra_basis_structure r × Fin d) K) (sum_power_expansion_G K r i G)
    have := sum_expansion_degree_le_2G K r i G
    simp only [totalDegree_X_pow] at *
    omega

end h_section_71

end bounded_height_framework.A
