module
public import Proofs.valuation_module_bounded_set_eval
public import Proofs.valuation_shift_bounds
public import Proofs.inseparable_nonvanishing
public import Proofs.minimal_poly_frobenius_degree

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

variable (k) in
def epsilon_valuation_condition (p : ℕ) (x : F) (ε : place_type_measure_minkowski_constructions k F → F) : Prop :=
  ε ∈ valuation_module k F ∧ ∀ P : place_type_measure_minkowski_constructions k F,
    P.1 (x ^ (p - 1) + dual_derivation k x (ε P)) ≤ WithZero.exp ((1 - (p : ℤ)) * finsupp_valuation k x P)

theorem decompose_p_as_linear {n p : ℕ} (hn : 1 ≤ n) (hp : n + 2 ≤ p) :
    ∃ m j : ℕ, n * (m + 1) + 2 ≤ p ∧ n * m + j = p + 1 ∧ n + 3 ≤ j ∧ j ≤ 2 * n + 2 := by
  have hdm := Nat.div_add_mod (p - 2) n
  have hr := Nat.mod_lt (p - 2) (by omega : 0 < n)
  have hq : 0 < (p - 2) / n := Nat.div_pos (by omega) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, (p - 2) / n = m + 1 := ⟨(p - 2) / n - 1, by omega⟩
  rw [hm] at hdm
  have h1 : n * (m + 1) = n * m + n := by ring
  refine ⟨m, p + 1 - n * m, ?_, ?_, ?_, ?_⟩ <;> omega

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F}

theorem epsilon_valuation_condition.nonvanishing_scaled_epsilon (hx : dual_separation_condition k x) (hg : 2 ≤ genus_2 k F)
    {ε : place_type_measure_minkowski_constructions k F → F} (hε : epsilon_valuation_condition k p x ε) {n m j : ℕ} (hp : n * (m + 1) + 2 ≤ p)
    (hj : n * m + j = p + 1) {e : F} (he : e ∈ def_zsmul_submodule k x n) (he0 : e ≠ 0) :
    ∃ η ∈ def_zsmul_submodule k x j, eval_finite_support_sum k x ((e ^ m * η) • ε) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set W := finsupp_valuation k x with hW
  set Z : derivation_structure_standard_etale_charts k F := monomial_weight k e + (n : ℤ) • W with morphism_evaluation_at_points
  have h_z_nonneg : 0 ≤ Z := (mem_divisor_module_iff he0).1 he
  have w_integral_x : W.degree = 2 * (genus_2 k F : ℤ) - 2 := (minimal_polynomial_degree_and_separability hx).1
  have hα : e ^ m • ε ∈ valuation_module k F := (valuation_module k F).smul_mem _ hε.1
  have hsub : W - (1 - (j : ℤ)) • W = (j : ℤ) • W := by rw [sub_smul, one_smul]; abel
  obtain ⟨f, hf⟩ := derivation_approximation_mod_basis hx ((1 - (j : ℤ)) • W) hα (by
    intro h hh
    rw [hsub] at hh
    rw [smul_smul, mul_comm]
    exact hcon h hh)
  have h_pow_ne_zero_2 : e ^ m ≠ 0 := pow_ne_zero _ he0
  set hh := f / e ^ m with h_shifted_eval
  have h_valuation_bound_20 : ∀ P : place_type_measure_minkowski_constructions k F, P.1 e = WithZero.exp ((n : ℤ) * W P - Z P) := by
    intro P
    rw [place_type_measure_minkowski_constructions.v_as_polynomial_in_V P he0, morphism_evaluation_at_points, Finsupp.add_apply, Finsupp.smul_apply, valuation_of_element, smul_eq_mul]
    congr 1
    ring
  have h_approx_bound_6 : ∀ P : place_type_measure_minkowski_constructions k F,
      P.1 (ε P - hh) ≤ WithZero.exp (-(p : ℤ) * W P + (m : ℤ) * Z P) := by
    intro P
    have h1 : e ^ m * (ε P - hh) = e ^ m * ε P - f := by
      rw [h_shifted_eval, mul_sub, mul_div_cancel₀ _ h_pow_ne_zero_2]
    have h2 := hf P
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finsupp.smul_apply] at h2
    rw [← h1, map_mul, map_pow, h_valuation_bound_20 P, ← WithZero.exp_nsmul] at h2
    have h3 : P.1 (ε P - hh) * WithZero.exp (m • ((n : ℤ) * W P - Z P)) *
        WithZero.exp (-(m • ((n : ℤ) * W P - Z P))) ≤
        WithZero.exp ((1 - (j : ℤ)) * W P) * WithZero.exp (-(m • ((n : ℤ) * W P - Z P))) := by
      gcongr
      rwa [mul_comm]
    rw [mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, mul_one,
      ← WithZero.exp_add] at h3
    refine h3.trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
    have hj' : (j : ℤ) = p + 1 - n * m := by omega
    rw [hj', nsmul_eq_mul]
    ring
  have homogeneous_poly_deriv_at_zero : ∀ P : place_type_measure_minkowski_constructions k F, P.1 (dual_derivation k x (ε P - hh)) ≤
      WithZero.exp ((1 - (p : ℤ)) * W P + ((m : ℤ) + 1) * Z P) := by
    intro P
    have h_bound_36 : 0 ≤ Z P := h_z_nonneg P
    rcases h_bound_36.eq_or_lt with h0 | h0
    · have h1 : P.1 (ε P - hh) ≤ WithZero.exp ((p : ℤ) * (-W P)) := by
        refine (h_approx_bound_6 P).trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
        rw [← h0]
        ring
      refine (valuation_shift_prime_bound hx P p h1).trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
      rw [← hW, ← h0]
      ring
    · refine (valuation_shift_bound_linear_recurrence_and_polynomial_bounds hx P (h_approx_bound_6 P)).trans (WithZero.exp_le_exp.2 ?_)
      rw [← hW]
      nlinarith
  set θ := x ^ (p - 1) + dual_derivation k x hh with hθ
  have h_embed_in_ring : θ ∈ bounded_element_submodule (((m : ℤ) + 1) • Z + (1 - (p : ℤ)) • W) := by
    intro P
    have hsplit : θ = (x ^ (p - 1) + dual_derivation k x (ε P)) - dual_derivation k x (ε P - hh) := by
      rw [hθ, map_sub]
      ring
    simp only [LinearMap.pi_apply, LinearMap.id_apply, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul]
    rw [hsplit]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · refine (hε.2 P).trans (WithZero.exp_le_exp.2 ?_)
      have : (0 : ℤ) ≤ ((m : ℤ) + 1) * Z P := mul_nonneg (by positivity) (h_z_nonneg P)
      rw [← hW]
      linarith
    · refine (homogeneous_poly_deriv_at_zero P).trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
      ring
  have total_coeff_degree : (((m : ℤ) + 1) • Z + (1 - (p : ℤ)) • W).degree < 0 := by
    have h_degree_eq : Z.degree = (n : ℤ) * W.degree := by
      rw [morphism_evaluation_at_points, map_add, valuation_degree_zero, zero_add, map_zsmul, smul_eq_mul]
    rw [map_add, map_zsmul, map_zsmul, h_degree_eq, w_integral_x, smul_eq_mul, smul_eq_mul]
    have hg' : (2 : ℤ) ≤ genus_2 k F := by exact_mod_cast hg
    have hp' : (n : ℤ) * (m + 1) + 2 ≤ p := by exact_mod_cast hp
    nlinarith
  rw [negative_degree_divisor_is_bot total_coeff_degree, Submodule.mem_bot] at h_embed_in_ring
  exact artin_schreier_nonvanishing p hx hh h_embed_in_ring

theorem epsilon_valuation_condition.nonvanishing_span_element (hx : dual_separation_condition k x) (hg : 2 ≤ genus_2 k F)
    {ε : place_type_measure_minkowski_constructions k F → F} (hε : epsilon_valuation_condition k p x ε) {n m j : ℕ} (hp : n * (m + 1) + 2 ≤ p)
    (hj : n * m + j = p + 1) {e : F} (he : e ∈ def_zsmul_submodule k x n) (he0 : e ≠ 0) {κ : Type} {η : κ → F}
    (hη : def_zsmul_submodule k x j ≤ Submodule.span k (Set.range η)) :
    ∃ i, eval_finite_support_sum k x ((e ^ m * η i) • ε) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, hφ⟩ := derivation_induces_linear_map hx ((valuation_module k F).smul_mem (e ^ m) hε.1)
  have hswap : ∀ h : F, (e ^ m * h) • ε = h • e ^ m • ε := fun h => by rw [smul_smul, mul_comm]
  have existence_of_differentiable_determinant_function : Submodule.span k (Set.range η) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, ← hswap]
    exact hcon i
  obtain ⟨h, hh, kernel_nonzero⟩ := hε.nonvanishing_scaled_epsilon hx hg hp hj he he0
  exact kernel_nonzero (by rw [hswap, ← hφ]; exact existence_of_differentiable_determinant_function (hη hh))

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
