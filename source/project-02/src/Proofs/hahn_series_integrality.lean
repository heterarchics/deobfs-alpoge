import Proofs.valuation_ring_saturation
import Proofs.hahn_series_coefficients_7
import Proofs.hahn_series_order_evaluation

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.hahn_span_and_integrality

open bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.homogenization_and_approximation
  bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.saturation_subalgebra_valuation

variable {K : Type} [Field K]

attribute [local instance 2000] Algebra.toModule

variable {δ : ℕ} {G : quotient_etale_pderiv_vanishing K} {X : Fin 3 → K⸨X⸩} {E : ℕ → quotient_etale_pderiv_vanishing K}

private lemma hahn_series_single_in_span (hP : normalized_hensel_setup δ G X) (N a k : ℕ) (hk : k < δ) (c : K) :
    HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) ∈
      Subalgebra.toSubmodule (aeval X : quotient_etale_pderiv_vanishing K →ₐ[K] K⸨X⸩).range ⊔
        Subalgebra.toSubmodule (saturation_subalgebra_homogeneous X) ⊔ Submodule.span K (Set.range (hahn_series_power_term δ X)) := by
  have hs : ∀ i : ℕ, HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ i = HahnSeries.single ((i : ℤ) - N) 1 := by
    intro i
    rw [hP.2.2.2.1, HahnSeries.single_pow, HahnSeries.single_mul_single]
    congr 1
    · ring_nf
    · simp
  rcases le_or_gt N a with h | h
  ·
    refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    refine ⟨C c * MvPolynomial.X 0 ^ (a - N) * MvPolynomial.X 2 ^ k, ?_⟩
    have e1 : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) =
        algebraMap K K⸨X⸩ c * (HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ a) * X 2 ^ k := by ring
    rw [e1, hs, show ((a : ℤ) - N) = ((a - N : ℕ) : ℤ) by omega]
    have : HahnSeries.single (((a - N : ℕ) : ℤ)) (1 : K) = X 0 ^ (a - N) := by
      rw [hP.2.2.2.1, HahnSeries.single_pow]; simp
    rw [this]
    simp
  rcases le_or_gt (a + k) N with h' | h'
  ·
    refine Submodule.mem_sup_left (Submodule.mem_sup_right ?_)
    refine ⟨N - a, C c * MvPolynomial.X 2 ^ k * MvPolynomial.X 1 ^ (N - a - k), ?_, ?_⟩
    · have h1 := (isHomogeneous_C (Fin 3) c).mul ((isHomogeneous_X_pow (R := K) 2 k).mul
        (isHomogeneous_X_pow (R := K) 1 (N - a - k)))
      rw [mul_assoc]
      convert h1 using 1
      omega
    · have e1 : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) *
          X 0 ^ (N - a) = algebraMap K K⸨X⸩ c * (HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ (a + (N - a))) *
            X 2 ^ k := by ring
      rw [e1, hs, show ((a + (N - a) : ℕ) : ℤ) - N = 0 by omega]
      simp [hP.2.2.2.2.1]
  ·
    refine Submodule.mem_sup_right ?_
    have hmem : (⟨k, N - a⟩ : (_ : ℕ) × ℕ) ∈ (Finset.range δ).sigma fun k => Finset.Ioo 0 k := by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo]
      omega
    set ι := (grid_pairs δ).symm ⟨_, hmem⟩
    have hι : (grid_pairs δ ι : (_ : ℕ) × ℕ) = ⟨k, N - a⟩ := by simp [ι]
    have : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) =
        algebraMap K K⸨X⸩ c * hahn_series_power_term δ X ι := by
      rw [hahn_series_power_term, hι]
      dsimp only
      have e1 : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) =
          algebraMap K K⸨X⸩ c * (HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ a) * X 2 ^ k := by ring
      rw [e1, hs, show ((a : ℤ) - N) = -(((N - a : ℕ) : ℤ)) by omega]
      ring
    rw [this, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self ι))

lemma hahn_subalgebra_le_span (hP : normalized_hensel_setup δ G X) :
    Subalgebra.toSubmodule (saturation_subalgebra_range X) ≤ Subalgebra.toSubmodule (aeval X : quotient_etale_pderiv_vanishing K →ₐ[K] K⸨X⸩).range ⊔
      Subalgebra.toSubmodule (saturation_subalgebra_homogeneous X) ⊔
      Submodule.span K (Set.range (hahn_series_power_term δ X)) := by
  rintro q ⟨N, F, hF⟩
  have hδ : 0 < δ := hahn_series_coefficient_substitution.delta_positive_hahn_series_coefficient_substitution hP
  obtain ⟨ackermann_13, total_coeff_degree, hF0⟩ := hahn_series_coefficient_substitution.image_decomposition_System hP hδ F
  have hF' : aeval X F = q * X 0 ^ N := hF
  have hq : q = HahnSeries.single (-(N : ℤ)) (1 : K) * aeval X ackermann_13 := by
    rw [hF0, hF', mul_left_comm, single_neg_j_mul_X0_pow_j_eq_one hP, mul_one]
  have hsum : aeval X ackermann_13 = ∑ m ∈ ackermann_13.support, algebraMap K K⸨X⸩ (ackermann_13.coeff m) * X 0 ^ m 0 * X 2 ^ m 2 := by
    conv_lhs => rw [ackermann_13.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three, hP.2.2.2.2.1, one_pow, mul_one, mul_assoc]
  rw [hq, hsum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  exact hahn_series_single_in_span hP N (m 0) (m 2) ((degreeOf_lt_iff hδ).mp total_coeff_degree m hm) _

private lemma hahn_leading_coeff_pow (y : K⸨X⸩) (n : ℕ) : (y ^ n).leadingCoeff = y.leadingCoeff ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, HahnSeries.leadingCoeff_mul, ih, pow_succ]

private lemma hahn_coeff_at_order_pow (y : K⸨X⸩) (n : ℕ) : (y ^ n).coeff (n • y.order) = y.leadingCoeff ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    have h := HahnSeries.coeff_mul_order_add_order (y ^ n) y
    rw [HahnSeries.order_pow] at h
    rw [pow_succ, succ_nsmul, h, hahn_leading_coeff_pow, pow_succ]

private lemma coeff_int_mul_smul (c : K) (x : K⸨X⸩) (a : ℤ) :
    (algebraMap K K⸨X⸩ c * x).coeff a = c * x.coeff a := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  simp

private lemma hahn_negative_order_not_integral {y : K⸨X⸩} (hy : y ≠ 0) (ho : y.order < 0) : ¬ IsIntegral K y := by
  rintro ⟨p, pm_intertwining, hpy⟩
  set n := p.natDegree
  have hsum : (Polynomial.aeval y p).coeff (n • y.order) = y.leadingCoeff ^ n := by
    rw [Polynomial.aeval_eq_sum_range,
      Finset.sum_congr rfl (fun i _ => Algebra.smul_def (p.coeff i) (y ^ i)),
      HahnSeries.coeff_sum, Finset.sum_eq_single n]
    · rw [coeff_int_mul_smul, pm_intertwining.coeff_natDegree, one_mul, hahn_coeff_at_order_pow]
    · intro i hi opaque_X_property_from_group_data
      have hlt : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) opaque_X_property_from_group_data
      rw [coeff_int_mul_smul, HahnSeries.coeff_eq_zero_of_lt_order, mul_zero]
      rw [HahnSeries.order_pow, nsmul_eq_mul, nsmul_eq_mul]
      have : (i : ℤ) < n := by exact_mod_cast hlt
      nlinarith
    · intro h
      exact absurd (Finset.self_mem_range_succ n) h
  have h0 : (Polynomial.aeval y p) = 0 := hpy
  rw [h0, HahnSeries.coeff_zero] at hsum
  exact pow_ne_zero n (HahnSeries.leadingCoeff_ne_zero.mpr hy) hsum.symm

lemma hahn_module_not_finite
    (h1 : ∀ c : ℕ →₀ K, (c.sum fun n a => a • coeff_vector_of_good_seq δ E n) = 0 →
      ∃ y ∈ special_subalgebra X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) :
    ¬ Module.Finite K (special_subalgebra X) := by
  intro hfin
  have not_indep_x : ¬ LinearIndependent K (fun i : Fin (genus_2 δ + 1) => coeff_vector_of_good_seq δ E i) := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨w, hw, i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Fintype.not_linearIndependent_iff.mp not_indep_x
  let f : ℕ → K := fun n => if h : n < genus_2 δ + 1 then w ⟨n, h⟩ else 0
  have hf : ∀ n, f n ≠ 0 → n ∈ Finset.range (genus_2 δ + 1) := by
    intro n hn
    by_contra h
    exact hn (dif_neg (fun h' => h (Finset.mem_range.mpr h')))
  let c : ℕ →₀ K := Finsupp.onFinset (Finset.range (genus_2 δ + 1)) f hf
  have hc : (c.sum fun n a => a • coeff_vector_of_good_seq δ E n) = 0 := by
    rw [show c = Finsupp.onFinset _ f hf from rfl, Finsupp.onFinset_sum (g := fun n (a : K) => a • coeff_vector_of_good_seq δ E n) hf (fun _ => zero_smul K _), ← hw,
      ← Fin.sum_univ_eq_sum_range (fun n => f n • coeff_vector_of_good_seq δ E n)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, dif_pos i.2, Fin.eta]
  obtain ⟨y, hy, hyc⟩ := h1 c hc
  have hy0 : y.coeff (-((i0 : ℕ) + 1 : ℕ) : ℤ) ≠ 0 := by
    rw [hyc]
    show f i0 ≠ 0
    simpa only [f, dif_pos i0.2] using kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have y_ne_zero_2 : y ≠ 0 := fun h => hy0 (by simp [h])
  have ho : y.order < 0 :=
    (HahnSeries.order_le_of_coeff_ne_zero hy0).trans_lt (by omega)
  have hint : IsIntegral K (⟨y, hy⟩ : special_subalgebra X) := IsIntegral.of_finite K _
  obtain ⟨p, pm_intertwining, hp⟩ := hint
  refine hahn_negative_order_not_integral y_ne_zero_2 ho ⟨p, pm_intertwining, ?_⟩
  have h2 : ((Polynomial.aeval (⟨y, hy⟩ : special_subalgebra X) p : special_subalgebra X) : K⸨X⸩) = 0 := by
    rw [Polynomial.aeval_def, hp]
    rfl
  rw [Polynomial.aeval_subalgebra_coe] at h2
  exact h2


lemma single_basis_vector_in_span (hK : kernel_intersection_bound) (hP : normalized_hensel_setup δ G X) (hE : good_sequence_def_homogenization_and_approximation δ X E) (ι : Fin (genus_2 δ))
    (h : hahn_series_power_term δ X ι ∈ valuation_ring_submodule X E) :
    Pi.single ι 1 ∈ Submodule.span K (Set.range (coeff_vector_of_good_seq δ E)) := by
  have hδ := hahn_series_coefficient_substitution.delta_positive_hahn_series_coefficient_substitution hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  obtain ⟨a, ha, p, hp, hap⟩ := Submodule.mem_sup.mp h
  obtain ⟨r, hr, x, hx, hrx⟩ := Submodule.mem_sup.mp ha
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  rw [Subalgebra.mem_toSubmodule] at hr hx
  obtain ⟨n₀, H, hH, hxH⟩ := hx
  have hmem := (grid_pairs δ ι).2
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hmem
  set pair_element := (grid_pairs δ ι).1.2 with j_eq_j_prime
  set ceil_t_pow := (grid_pairs δ ι).1.1 with degree_le_2
  set L := c.support.sup id + δ + 1 with hL
  have struct_factor_bound_def : ∀ n ∈ c.support, n + 1 ≤ L := fun n hn => by
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  have hsL : ∀ m : ℕ, m ≤ L → HahnSeries.single (-(m : ℤ)) (1 : K) * X 0 ^ L = X 0 ^ (L - m) := by
    intro m hm
    conv_lhs => rw [show L = m + (L - m) by omega]
    rw [pow_add, ← mul_assoc, single_neg_j_mul_X0_pow_j_eq_one hP, one_mul]
  set F : quotient_etale_pderiv_vanishing K := MvPolynomial.X 0 ^ (L - pair_element) * MvPolynomial.X 2 ^ ceil_t_pow -
    ∑ n ∈ c.support, C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n) with hF
  have hsum : (r + x) * X 0 ^ L = aeval X F := by
    rw [hrx, eq_sub_of_add_eq hap]
    rw [hF, map_sub, map_mul, map_pow, map_pow, aeval_X, aeval_X, map_sum, sub_mul, Finsupp.sum,
      Finset.sum_mul, hahn_series_power_term, mul_comm (HahnSeries.single _ _) _, mul_assoc, hsL pair_element (by omega),
      mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hA : algebraMap K K⸨X⸩ (c n) * hahn_series_shifted_eval X E n * X 0 ^ L =
        aeval X (C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n)) := by
      rw [map_mul, aeval_C, map_mul, map_pow, aeval_X, hahn_series_shifted_eval, ← hsL (n + 1) (struct_factor_bound_def n hn)]
      ring
    refine Eq.trans ?_ hA
    congr 1
  have h_approx_8 : degreeOf 2 F < δ := by
    rw [hF]
    refine lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide : (2 : Fin 3) ≠ 0), zero_add]
      refine lt_of_le_of_lt (degreeOf_pow_le _ _ _) ?_
      rw [degreeOf_X, if_pos rfl, mul_one]
      exact hmem.1
    · refine Finset.sum_induction _ (fun P : quotient_etale_pderiv_vanishing K => degreeOf 2 P < δ) (fun a b ha hb =>
        lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
      intro n _
      exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _)
        (hahn_series_coefficient_substitution.degree_of_two_mul_x0_pow (hE n).1 _)
  have h_homogeneous_in_set := fun {j k : ℕ} (hj : 0 < j) (hjk : j < k) (h_s_lt_j_plus_l : j ≤ L) =>
    hahn_series_coefficient_substitution.coeff_vanishes_under_range_condition hK hP h_approx_8 hr hH hxH hsum hj hjk h_s_lt_j_plus_l
  rw [Finsupp.mem_span_range_iff_exists_finsupp]
  refine ⟨c, ?_⟩
  funext ι'
  have tau_maps_into_o := (grid_pairs δ ι').2
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at tau_maps_into_o
  have h0 := h_homogeneous_in_set tau_maps_into_o.2.1 tau_maps_into_o.2.2 (by omega : (grid_pairs δ ι').1.2 ≤ L)
  rw [hF, hahn_series_coefficient_substitution.hahn_coeff_subtractive, hahn_series_coefficient_substitution.hahn_coeff_finset_sum,
    hahn_series_coefficient_substitution.coeff_x0_pow_mul, X_pow_eq_monomial, hahn_order_truncation_independence.monomial_bidegree_coefficient,
    sub_eq_zero] at h0
  rw [Finsupp.sum, Finset.sum_apply]
  have key : ∑ n ∈ c.support, coeff_sum_by_indices (C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n))
      (L - (grid_pairs δ ι').1.2) (grid_pairs δ ι').1.1 = ∑ n ∈ c.support, (c n • coeff_vector_of_good_seq δ E n) ι' := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have := struct_factor_bound_def n hn
    rw [hahn_series_coefficient_substitution.hahn_coeff_smul, hahn_series_coefficient_substitution.coeff_x0_pow_mul, Pi.smul_apply,
      smul_eq_mul, coeff_vector_of_good_seq]
    congr 1
    by_cases hjn : (grid_pairs δ ι').1.2 ≤ n + 1
    · rw [ite_cond_eq_true _ _ (eq_true (by omega)), ite_cond_eq_true _ _ (eq_true hjn)]
      congr 1
      omega
    · rw [ite_cond_eq_false _ _ (eq_false (by omega)), ite_cond_eq_false _ _ (eq_false hjn)]
  rw [← key, ← h0, Pi.single_apply]
  have hiff : ι' = ι ↔ (grid_pairs δ ι').1.2 = pair_element ∧ (grid_pairs δ ι').1.1 = ceil_t_pow := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h2, h1⟩
      apply (grid_pairs δ).injective
      apply Subtype.ext
      exact Sigma.ext h1 (heq_of_eq (by simpa [h1] using h2))
  by_cases hι : ι' = ι
  · rw [if_pos hι, if_pos (by omega), if_pos (by simp; have := hiff.mp hι; omega)]
  · rw [if_neg hι]
    split_ifs with h3 h4
    · exfalso; apply hι; apply hiff.mpr
      simp at h4
      omega
    · rfl
    · rfl

theorem span_is_top_hahn_span_and_integrality (hB : hensel_laurent_derivatives) (hK : kernel_intersection_bound) (hP : normalized_hensel_setup δ G X) (hE : good_sequence_def_homogenization_and_approximation δ X E)
    (h1 : ∀ c : ℕ →₀ K, (c.sum fun n a => a • coeff_vector_of_good_seq δ E n) = 0 →
      ∃ y ∈ special_subalgebra X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) :
    Submodule.span K (Set.range (coeff_vector_of_good_seq δ E)) = ⊤ := by
  have hle := submodule_stability_endomorphism.submodule_equality_via_finite_span (Subalgebra.toSubmodule (saturation_subalgebra_range X)) (valuation_ring_submodule X E) (special_subalgebra X)
    (Set.range (hahn_series_power_term δ X)) (Set.finite_range _)
    (by rintro _ ⟨ι, rfl⟩; exact mem_saturation_subalgebra_valuation hP ι)
    (by
      refine (hahn_subalgebra_le_span hP).trans (sup_le_sup_right ?_ _)
      exact sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_left))
    (valuation_ring_submodule_le hP)
    (fun f hf q hq => mul_mem_ideal_of_special_mul hB hP hf hq)
    (fun f hf q hq => mul_mem_subideal_of_special_mul hB hP hE hf hq)
    (fun f hf rational_in_zmultiples_implies_zero q hq => exists_approx_modulo_subideal hB hP hf rational_in_zmultiples_implies_zero hq)
    (hahn_module_not_finite h1)
  rw [eq_top_iff]
  intro v _
  rw [show v = ∑ ι, v ι • Pi.single ι (1 : K) by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  exact Submodule.sum_mem _ fun ι _ => Submodule.smul_mem _ _
    (single_basis_vector_in_span hK hP hE ι (hle (mem_saturation_subalgebra_valuation hP ι)))

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.hahn_span_and_integrality
