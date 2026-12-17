import Proofs.height_bound_framework
import Proofs.witt_vector_factorization

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_framework
open Finset

private theorem geometric_sum_bound_height_bound_framework_4 (d : ℝ) (hd : 1 ≤ d) (n : ℕ) :
    (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) ≤ (d - 7 / 8) * (8 * d) ^ (n + 1) := by
  induction n with
  | zero => simp; nlinarith
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have hx : 0 ≤ (8 * d) ^ (n + 1) := by positivity
    have house_pow_le_pow_house : (8 * d) ^ (n + 1 + 1) = (8 * d) ^ (n + 1) * (8 * d) := pow_succ _ _
    rw [house_pow_le_pow_house]
    nlinarith

private theorem coeff_bound_by_height (d K κ : ℝ) (hd : 1 ≤ d) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (n : ℕ) :
    d * (K + κ) + (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) * (K + κ + 1) ≤
      (8 * d) ^ (n + 1) * (K + κ + 1) * (d - 3 / 4) := by
  rw [← sum_mul]
  have hg := geometric_sum_bound_height_bound_framework_4 d hd n
  have hE : 0 ≤ K + κ + 1 := by linarith
  have hx : 8 * d ≤ (8 * d) ^ (n + 1) := le_self_pow₀ (by linarith) (by omega)
  nlinarith [mul_le_mul_of_nonneg_right hg hE, mul_le_mul_of_nonneg_right hx hE]

private theorem linear_bound_in_parameters_height_bound_framework_4 (s m κ d q t : ℕ) (hd : 1 ≤ d) (hq : 3 ≤ q) :
    10 * d * (2 * bound_q_m q m + 9 * d * q) ≤ composite_natural_number_function s m κ d q t := by
  have hr : 1 ≤ q_t_bound q t ^ 4 := Nat.one_le_pow _ _ (by unfold q_t_bound; positivity)
  have hE : 1 ≤ bound_with_kappa q s (s_q_t_bound s q t) m κ := by unfold bound_with_kappa; omega
  have hx : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have hG : d ≤ power_sum_coefficient_sequence d q s (s_q_t_bound s q t) m κ (d + 1) := by
    simp only [power_sum_coefficient_sequence]; nlinarith
  unfold composite_natural_number_function global_bound_constant
  set X := bound_m_times_base s (s_q_t_bound s q t) m + bound_q_s_l_m q s (s_q_t_bound s q t) m
  set K' := bound_q_m q m
  set G := power_sum_coefficient_sequence d q s (s_q_t_bound s q t) m κ (d + 1)
  set R := q_t_bound q t ^ 4
  have h1 : 2 * K' + 9 * d * q ≤ 10 * q * (K' + X + G) := by nlinarith
  calc 10 * d * (2 * K' + 9 * d * q) ≤ 10 * d * (10 * q * (K' + X + G)) := by gcongr
    _ = 100 * d * q * 1 * (K' + X + G) := by ring
    _ ≤ 100 * d * q * R * (K' + X + G) := by gcongr
    _ = _ := by simp only [X]; ring

private theorem bounded_by_ratio (q t : ℕ) (hq : 3 ≤ q) (h o A J : ℝ)
    (w : move_type (q_t_bound q t) → ℝ)
    (left_kernel_of_one_minus_eps : 0 < J) (hh : 0 < h) (ho : 0 ≤ o) :
    0 ≤ height_bound_max_expression q (q_t_bound q t) (piecewise_weight_function q (q_t_bound q t) h o A J w) ∧
      height_bound_max_expression q (q_t_bound q t) (piecewise_weight_function q (q_t_bound q t) h o A J w) ≤ (h + o) / J := by
  have hr : (0 : ℝ) < q_t_bound q t := by unfold q_t_bound; push_cast; positivity
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  simp only [height_bound_max_expression, piecewise_weight_function]
  simp
  refine ⟨?_, ?_⟩
  · exact Or.inl (by positivity)
  have hβ : (q_t_bound q t : ℝ) * ((q * h - A + o) / (q_t_bound q t * J)) = (q * h - A + o) / J := by
    field_simp
  rw [hβ, ← add_div, div_div, div_le_div_iff₀ (by positivity) left_kernel_of_one_minus_eps]
  nlinarith [mul_nonneg (mul_nonneg ho left_kernel_of_one_minus_eps.le) (by linarith : (0 : ℝ) ≤ q - 2)]

theorem main_bound_prop_j_positive_height_bound_framework_4_2 : main_bound_prop_j_positive_height_bound_framework_4_3 := by
  intro d q t s m κ h o A w hd hq hh ho le_mul_of_one _ _ j hj1 h_j_def
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have left_kernel_of_one_minus_eps : 0 < scaling_factor_expression d q m h := by unfold scaling_factor_expression; positivity
  obtain ⟨h_obtained_3, h_submodule_pow_le⟩ := bounded_by_ratio q t hq h o A (scaling_factor_expression d q m h) w left_kernel_of_one_minus_eps hh ho
  have hk : 10 * (d : ℝ) * (2 * (bound_q_m q m : ℝ) + 9 * d * q) ≤ (composite_natural_number_function s m κ d q t : ℝ) := by
    exact_mod_cast linear_bound_in_parameters_height_bound_framework_4 s m κ d q t hd hq
  simp only [recursive_sequence_definition, power_sum_coefficient_sequence, bound_with_kappa]
  push_cast
  set J := scaling_factor_expression d q m h with def_j_eq
  set χ := height_bound_max_expression q (q_t_bound q t) (piecewise_weight_function q (q_t_bound q t) h o A J w)
  set K := (bound_q_s_l_m q s (s_q_t_bound s q t) m : ℝ)
  set k := (composite_natural_number_function s m κ d q t : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set G := (8 * (d : ℝ)) ^ (i + 1) * (K + κ + 1)
  have hC := coeff_bound_by_height d K κ hd' hK hκ i
  have valuation_compat_2 : 0 ≤ d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1),
      (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) := by
    have : 0 ≤ ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) :=
      sum_nonneg fun x _ => by positivity
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  refine ⟨mul_nonneg valuation_compat_2 h_obtained_3, ?_⟩
  have hG : 8 ≤ G := by
    have z_sub_x_ne_zero : 8 * (d : ℝ) ≤ (8 * d) ^ (i + 1) := le_self_pow₀ (by linarith) (by omega)
    have : 1 ≤ K + κ + 1 := by linarith
    nlinarith
  have h_left_kernel_4 : J ≤ h * k := by
    rw [def_j_eq, scaling_factor_expression]
    nlinarith [mul_le_mul_of_nonneg_right hk hh.le]
  have transition_matrix_existence : 0 < k := by
    have : 0 < 10 * (d : ℝ) * (2 * (bound_q_m q m : ℝ) + 9 * d * q) := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq
      positivity
    linarith
  have h_inv_k_le_h_j : 1 / k ≤ h / J := by
    rw [div_le_div_iff₀ transition_matrix_existence left_kernel_of_one_minus_eps]
    linarith
  have hsize : (d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1),
      (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1)) * χ ≤
      G * (d - 3 / 4) * ((h + o) / J) :=
    mul_le_mul hC h_submodule_pow_le h_obtained_3 (by nlinarith)
  have key : G * (d - 3 / 4) * (h + o) + h ≤ G * (d * (h - o)) := by
    nlinarith [mul_le_mul_of_nonneg_left le_mul_of_one (by linarith : (0 : ℝ) ≤ G),
        mul_nonneg (by linarith : (0 : ℝ) ≤ G) ho,
      mul_nonneg (by linarith : (0 : ℝ) ≤ G - 2) hh.le]
  calc _ ≤ G * (d - 3 / 4) * ((h + o) / J) + h / J := add_le_add hsize h_inv_k_le_h_j
    _ = (G * (d - 3 / 4) * (h + o) + h) / J := by ring
    _ ≤ G * (d * (h - o)) / J := div_le_div_of_nonneg_right key left_kernel_of_one_minus_eps.le
    _ = G * (d * (h - o) / J) := by ring

end bounded_height_framework.height_bound_framework

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_framework
open entropy_decomposition_determinant MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

namespace homogeneous_degree_bounds_2

variable {R : Type} [CommRing R]

theorem weighted_log_sum_le_log_m {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have hs : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, hs]
  have hshift := Finset.sum_range_succ' (fun i => i) (r ^ 2)
  rw [add_zero] at hshift
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2), ← hshift]
  have hg := Finset.sum_range_id_mul_two (r ^ 2 + 1)
  simp only [Nat.add_sub_cancel] at hg
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by
    have : 4 ≤ r ^ 2 := by nlinarith
    nlinarith
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

end homogeneous_degree_bounds_2

end bounded_height_framework.height_bound_framework

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system

namespace log_house_valuation_properties
variable {F : Type} [Field F] [NumberField F]

theorem integral_height_mul_le_add (x y : 𝓞 F) : log_house (x * y) ≤ log_house x + log_house y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    push_cast
    exact house_mul_le _ _
  unfold log_house
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _)
        (by positivity))

theorem valuation_neg_log_house_valuation_properties (x : 𝓞 F) : log_house (-x) = log_house x := by
  unfold log_house house
  push_cast
  rw [map_neg, norm_neg]

theorem degree_of_integer (n : ℤ) : log_house (n : 𝓞 F) = negation_vector n := by
  have h : ((n : 𝓞 F) : F) = (n : F) := map_intCast (algebraMap (𝓞 F) F) n
  unfold log_house negation_vector
  rw [h, house_intCast, Int.cast_abs]

theorem valuation_one_log_house_valuation_properties : log_house (1 : 𝓞 F) = 0 := by
  have h := degree_of_integer (F := F) 1
  push_cast at h
  rw [h]
  simp [negation_vector]

theorem valuation_zero_valuation_coeff_bounds : log_house (0 : 𝓞 F) = 0 := by
  have h := degree_of_integer (F := F) 0
  push_cast at h
  rw [h]
  simp [negation_vector]

theorem integral_height_pow_le_mul (x : 𝓞 F) (n : ℕ) : log_house (x ^ n) ≤ n * log_house x := by
  induction n with
  | zero => simp [valuation_one_log_house_valuation_properties]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [integral_height_mul_le_add (x ^ n) x]

end log_house_valuation_properties

end bounded_height_framework.height_bound_framework

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework

open entropy_decomposition_determinant Polynomial

namespace homogeneous_witt_factorization

section subalgebra_extension_existence

variable {R : Type} [CommRing R] {q : ℕ}

theorem homogeneous_bivariate_coeff_degree {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (h : G.coeff d ≠ 0) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG h

theorem fin2_finsupp_eq_of_sum_and_second {d e : Fin 2 →₀ ℕ} (hde : d 0 + d 1 = e 0 + e 1) (h1 : d 1 = e 1) :
    d = e := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; omega
  · simpa using h1

theorem to_univariate_in_x1 (G : MvPolynomial (Fin 2) R) :
    bivariate_to_univariate G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * X ^ d 1 := by
  simp [bivariate_to_univariate, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two,
    Polynomial.algebraMap_eq]

theorem dehomogenize_coeff_of_homogeneous {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (d : Fin 2 →₀ ℕ) (hd : d 0 + d 1 = q) : (bivariate_to_univariate G).coeff (d 1) = G.coeff d := by
  rw [to_univariate_in_x1, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single d]
  · simp
  · intro b hb homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    by_cases h1 : d 1 = b 1
    · exact absurd (fin2_finsupp_eq_of_sum_and_second (by rw [homogeneous_bivariate_coeff_degree hG
        (MvPolynomial.mem_support_iff.1 hb), hd]) h1.symm) homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    · simp [h1]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem dehomogenize_coeff_vanishes_above_degree {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) {j : ℕ}
    (hj : q < j) : (bivariate_to_univariate G).coeff j = 0 := by
  rw [to_univariate_in_x1, finsetSum_coeff]
  refine Finset.sum_eq_zero fun b hb => ?_
  have := homogeneous_bivariate_coeff_degree hG (MvPolynomial.mem_support_iff.1 hb)
  have kernel_nonzero : j ≠ b 1 := by omega
  simp [coeff_C_mul, coeff_X_pow, kernel_nonzero]

theorem dehomogenize_leading_coeff_dehomogenize_homogeneous_coefficients {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (bivariate_to_univariate G).coeff q = eval_two_var_poly G 0 1 := by
  have h := dehomogenize_coeff_of_homogeneous hG (Finsupp.single 1 q) (by simp)
  simp only [Finsupp.single_eq_same] at h
  rw [h, eval_two_var_poly, MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro b hb homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    have hsum := homogeneous_bivariate_coeff_degree hG (MvPolynomial.mem_support_iff.1 hb)
    have h0 : b 0 ≠ 0 := fun h0 => homogeneous_poly_eval_bound_galois_valuation_analytic_structure (fin2_finsupp_eq_of_sum_and_second (by simp; omega) (by simp; omega))
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem dehomogenize_injective_on_homogeneous {G H : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (hH : H.IsHomogeneous q) (h : bivariate_to_univariate G = bivariate_to_univariate H) : G = H := by
  ext d
  by_cases hd : d 0 + d 1 = q
  · rw [← dehomogenize_coeff_of_homogeneous hG d hd, ← dehomogenize_coeff_of_homogeneous hH d hd, h]
  · have h_min_spec : G.coeff d = 0 := by
      by_contra h'; exact hd (homogeneous_bivariate_coeff_degree hG h')
    have h_alg_indep_apply : H.coeff d = 0 := by
      by_contra h'; exact hd (homogeneous_bivariate_coeff_degree hH h')
    rw [h_min_spec, h_alg_indep_apply]

theorem dehomogenize_natDegree_eq_dehomogenize_homogeneous_coefficients {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (h : eval_two_var_poly G 0 1 ≠ 0) : (bivariate_to_univariate G).natDegree = q := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rwa [dehomogenize_leading_coeff_dehomogenize_homogeneous_coefficients hG])
  exact natDegree_le_iff_coeff_eq_zero.2 fun N hN => dehomogenize_coeff_vanishes_above_degree hG hN

theorem scaled_product_linear_factors_homogeneous (c : R) (θ : Fin q → R) :
    (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R).IsHomogeneous q := by
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun v => (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0 : MvPolynomial (Fin 2) R))
    (fun _ => 1) fun v _ => (MvPolynomial.isHomogeneous_X R 1).sub
      (MvPolynomial.isHomogeneous_C_mul_X (θ v) 0)
  simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c).mul hp

theorem mvpoly_to_poly_linear_factorization (c : R) (θ : Fin q → R) :
    bivariate_to_univariate (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C
        (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R) = Polynomial.C c * ∏ v, (X - Polynomial.C (θ v)) := by
  simp [bivariate_to_univariate, map_prod, Polynomial.algebraMap_eq]

end subalgebra_extension_existence

section Witt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

theorem witt_vector_mem_p_span_iff_coeff_zero (z : WittVector p k) :
    z ∈ Ideal.span {(p : WittVector p k)} ↔ z.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [mul_comm, ← WittVector.verschiebung_frobenius, WittVector.verschiebung_coeff_zero]
  · intro h
    by_cases hz : z = 0
    · rw [hz]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
    cases m with
    | zero => simp at h; exact absurd h hb
    | succ m => exact (dvd_pow_self _ (Nat.succ_ne_zero m)).mul_right _

theorem hensels_lemma_witt_vectors (f : (WittVector p k)[X]) (hf : IsUnit f.leadingCoeff) (a : k)
    (ha : (f.map WittVector.constantCoeff).eval a = 0)
    (hd : (f.map WittVector.constantCoeff).derivative.eval a ≠ 0) :
    ∃ ρ : WittVector p k, f.eval ρ = 0 ∧ ρ.coeff 0 = a := by
  have := WittVector.isAdicCompleteIdealSpanP (p := p) (k := k)
  have := IsAdicComplete.henselianRing (WittVector p k) (Ideal.span {(p : WittVector p k)})
  have hφ : ∀ x : WittVector p k, WittVector.constantCoeff x = x.coeff 0 := fun _ => rfl
  have c0 : ∀ (g : (WittVector p k)[X]) (x : WittVector p k),
      (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
    intro g x
    rw [← hφ, ← hφ, eval_map, eval₂_hom]
  obtain ⟨u, hu⟩ := hf
  have h_nat_degree_bound : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hgm : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).map WittVector.constantCoeff =
      Polynomial.C (WittVector.constantCoeff (↑u⁻¹ : WittVector p k)) * f.map
          WittVector.constantCoeff := by
    rw [Polynomial.map_mul, Polynomial.map_C]
  have hcu : WittVector.constantCoeff (↑u⁻¹ : WittVector p k) ≠ 0 :=
    (u⁻¹.isUnit.map WittVector.constantCoeff).ne_zero
  obtain ⟨ρ, hρ, h_tsupport_subset⟩ := HenselianRing.is_henselian _ h_nat_degree_bound (WittVector.teichmuller p a) (by
      rw [witt_vector_mem_p_span_iff_coeff_zero, c0, WittVector.teichmuller_coeff_zero, hgm, eval_mul, eval_C, ha,
          mul_zero])
    (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := k) _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero, ← derivative_map, hgm, derivative_C_mul, eval_mul,
        eval_C]
      exact mul_ne_zero hcu hd)
  refine ⟨ρ, ?_, ?_⟩
  · have e : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).eval ρ = 0 := hρ
    rw [eval_mul, eval_C] at e
    exact (u⁻¹.isUnit.mul_right_eq_zero).1 e
  · have e := (witt_vector_mem_p_span_iff_coeff_zero p _).1 h_tsupport_subset
    have hs : (ρ - WittVector.teichmuller p a).coeff 0 = ρ.coeff 0 - a := by
      rw [← hφ, map_sub, hφ, hφ, WittVector.teichmuller_coeff_zero]
    rw [hs, sub_eq_zero] at e
    exact e

end Witt

end homogeneous_witt_factorization

open homogeneous_witt_factorization

theorem witt_vector_main_theorem_height_bound_framework_4 : homogeneous_witt_factorization := by
  intro p _ q G _ hG hg h_delta_2 u w hΔ hrel
  classical
  set f := bivariate_to_univariate G with hf_def
  set φ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := WittVector.constantCoeff
  have hg0 : eval_two_var_poly G 0 1 ≠ 0 := hg.ne_zero
  have total_coeff_degree : f.natDegree = q := dehomogenize_natDegree_eq_dehomogenize_homogeneous_coefficients hG hg0
  have hlead : f.leadingCoeff = eval_two_var_poly G 0 1 := by
    rw [leadingCoeff, total_coeff_degree, hf_def, dehomogenize_leading_coeff_dehomogenize_homogeneous_coefficients hG]
  have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => hg0 (by rw [← hlead, h, leadingCoeff_zero])
  set fb := f.map φ with hfb
  have hφg : φ (eval_two_var_poly G 0 1) ≠ 0 := (hg.map φ).ne_zero
  have h_nat_degree : fb.natDegree = q := by
    rw [hfb, natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [hlead]), total_coeff_degree]
  have hc : φ h_delta_2 ≠ 0 := (hΔ.map φ).ne_zero
  have scaled_eval_bound : u.map φ * fb + w.map φ * fb.derivative = Polynomial.C (φ h_delta_2) := by
    rw [hfb, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hrel,
      Polynomial.map_C]
  have hsep : fb.Separable := by
    refine ⟨Polynomial.C (φ h_delta_2)⁻¹ * u.map φ, Polynomial.C (φ h_delta_2)⁻¹ * w.map φ, ?_⟩
    calc Polynomial.C (φ h_delta_2)⁻¹ * u.map φ * fb + Polynomial.C (φ h_delta_2)⁻¹ * w.map φ * fb.derivative
        = Polynomial.C (φ h_delta_2)⁻¹ * (u.map φ * fb + w.map φ * fb.derivative) := by ring
      _ = 1 := by rw [scaled_eval_bound, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  have hcard : fb.roots.card = q := by
    have := IsAlgClosed.card_aroots_eq_natDegree (A := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (B := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (p := fb)
    simpa [aroots, h_nat_degree] using this
  set s := fb.roots.toFinset
  have hs : Fintype.card s = q := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hsep), hcard]
  set e := Fintype.equivFinOfCardEq hs
  set a : Fin q → probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := fun v => (e.symm v : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
  have ha : Function.Injective a := fun v v' h => e.symm.injective (Subtype.ext h)
  have fb_ne_zero : fb ≠ 0 := fun h => by simp [h] at h_nat_degree; omega
  have bounded_integral_power_and_root : ∀ v, fb.eval (a v) = 0 := fun v =>
    ((mem_roots fb_ne_zero).1 (Multiset.mem_toFinset.1 (e.symm v).2))
  have homogeneous_poly_deriv_at_zero : ∀ v, fb.derivative.eval (a v) ≠ 0 := by
    intro v h
    have := congrArg (eval (a v)) scaled_eval_bound
    simp only [eval_add, eval_mul, bounded_integral_power_and_root v, h, mul_zero, add_zero, eval_C] at this
    exact hc this.symm
  have hL : ∀ v, ∃ ρ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), f.eval ρ = 0 ∧ ρ.coeff 0 = a v := fun v =>
    hensels_lemma_witt_vectors p f (by rw [hlead]; exact hg) (a v) (bounded_integral_power_and_root v) (homogeneous_poly_deriv_at_zero v)
  choose θ h_theta_eq zero_lin_term_eq_one using hL
  have h_siegel_exists : (fun v => (θ v).coeff 0) = a := funext zero_lin_term_eq_one
  have h_theta_injective : Function.Injective θ := fun v v' h => ha (by rw [← zero_lin_term_eq_one, ← zero_lin_term_eq_one, h])
  refine ⟨θ, by rw [h_siegel_exists]; exact ha, ?_⟩
  have hnd : (Finset.univ.val.map θ).Nodup := Multiset.Nodup.map h_theta_injective Finset.univ.nodup
  have hle : Finset.univ.val.map θ ≤ f.roots := (Multiset.le_iff_subset hnd).2 fun x hx => by
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.1 hx
    exact (mem_roots rational_in_zmultiples_implies_zero).2 (h_theta_eq v)
  have card_kernel_le_s : (Finset.univ.val.map θ).card = q := by simp
  have hroots : Finset.univ.val.map θ = f.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [card_kernel_le_s, ← total_coeff_degree]; exact card_roots' f)
  have hfac : f = Polynomial.C (eval_two_var_poly G 0 1) * ∏ v, (X - Polynomial.C (θ v)) := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f) (by rw [← hroots, card_kernel_le_s, total_coeff_degree])
    rw [← hroots, Multiset.map_map, hlead] at this
    rw [Finset.prod_eq_multiset_prod]
    exact this.symm
  refine dehomogenize_injective_on_homogeneous hG (scaled_product_linear_factors_homogeneous _ θ) ?_
  rw [mvpoly_to_poly_linear_factorization, ← hf_def]
  exact hfac

end bounded_height_framework.height_bound_framework

end

end
