import Proofs.shifted_poly_evaluation
import Proofs.gauss_norm_valuation
import Proofs.linear_form_coefficient_bounds

noncomputable section

namespace bounded_height_framework.derivation_interpolation_data.main_development

open MvPolynomial

namespace gauss_norm_bounds

variable {K σ : Type} [Field K] (v : AbsoluteValue K ℝ)

theorem mvpoly_coeff_sum_triangle (p p' : MvPolynomial σ K) : sum_natAbs_coeffs v (p + p') ≤ sum_natAbs_coeffs v p + sum_natAbs_coeffs v p' := by
  classical
  have hsum : ∀ (r : MvPolynomial σ K) (S : Finset (σ →₀ ℕ)), r.support ⊆ S →
      sum_natAbs_coeffs v r = ∑ μ ∈ S, v (r.coeff μ) :=
    fun r S h => Finset.sum_subset h fun μ _ hμ => by rw [notMem_support_iff.mp hμ, map_zero]
  rw [hsum _ _ support_add, hsum p _ Finset.subset_union_left, hsum p' _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by simpa using v.add_le (p.coeff μ) (p'.coeff μ)

theorem valuation_finset_sum_gauss_norm_bounds {α : Type} (s : Finset α) (f : α → MvPolynomial σ K) :
    sum_natAbs_coeffs v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_natAbs_coeffs v (f i) :=
  Finset.le_sum_of_subadditive _ (by simp [sum_natAbs_coeffs]) (mvpoly_coeff_sum_triangle v) _ _

theorem gauss_lemma_mul_const_le (c : K) (p : MvPolynomial σ K) : sum_natAbs_coeffs v (C c * p) ≤ v c * sum_natAbs_coeffs v p := by
  have hsub : (C c * p).support ⊆ p.support := fun μ hμ =>
    mem_support_iff.mpr (right_ne_zero_of_mul (by simpa only [coeff_C_mul] using mem_support_iff.mp hμ))
  calc sum_natAbs_coeffs v (C c * p) ≤ ∑ μ ∈ p.support, v ((C c * p).coeff μ) := by
        unfold sum_natAbs_coeffs
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => v.nonneg _
    _ = v c * sum_natAbs_coeffs v p := by simp only [coeff_C_mul, map_mul, sum_natAbs_coeffs, Finset.mul_sum]

theorem gauss_lemma_const_le (c : K) : sum_natAbs_coeffs v (C c : MvPolynomial σ K) ≤ v c := by
  have house_one_le_one_house_function_and_theta_polynomials : sum_natAbs_coeffs v (1 : MvPolynomial σ K) ≤ 1 := by
    simpa using (gauss_norm_product_bound_main K v σ ℕ ∅ fun _ => 1).1
  calc sum_natAbs_coeffs v (C c : MvPolynomial σ K) = sum_natAbs_coeffs v (C c * 1) := by rw [mul_one]
    _ ≤ v c * sum_natAbs_coeffs v (1 : MvPolynomial σ K) := gauss_lemma_mul_const_le v c          1
    _ ≤ v c := mul_le_of_le_one_right (v.nonneg c) house_one_le_one_house_function_and_theta_polynomials

theorem sup_norm_const_le (c : K) : linf_norm_polynomial v (C c : MvPolynomial σ K) ≤ v c := by
  classical
  refine Real.iSup_le (fun μ => ?_) (v.nonneg c)
  rw [coeff_C]
  split_ifs <;> simp

theorem coeff_le_sup_norm (p : MvPolynomial σ K) (μ : σ →₀ ℕ) : v (p.coeff μ) ≤ linf_norm_polynomial v p := by
  by_cases hμ : μ ∈ p.support
  · exact le_ciSup (f := fun ν : p.support => v (p.coeff ν)) (Set.finite_range _).bddAbove ⟨μ, hμ⟩
  · rw [notMem_support_iff.mp hμ, map_zero]
    exact Real.iSup_nonneg fun _ => v.nonneg _

theorem gauss_lemma_pow_le (p : MvPolynomial σ K) (k : ℕ) : sum_natAbs_coeffs v (p ^ k) ≤ sum_natAbs_coeffs v p ^ k := by
  simpa using (gauss_norm_product_bound_main K v σ ℕ (Finset.range k) fun _ => p).1

theorem sup_norm_pow_le_nonarchimedean (boolean_component_weight : IsNonarchimedean v) (p : MvPolynomial σ K) (k : ℕ) :
    linf_norm_polynomial v (p ^ k) ≤ linf_norm_polynomial v p ^ k := by
  simpa using (gauss_norm_product_bound_main K v σ ℕ (Finset.range k) fun _ => p).2 boolean_component_weight

theorem mv_poly_support_card_bound_height_and_support_cardinality_bounds {τ : Type} [Fintype τ] (p : MvPolynomial (τ ⊕ τ) K) (d : ℕ)
    (h : ∀ μ ∈ p.support, ∀ x, μ x ≤ d) : p.support.card ≤ (d + 1) ^ (2 * Fintype.card τ) := by
  classical
  have hmaps : Set.MapsTo (fun μ : (τ ⊕ τ) →₀ ℕ => (μ : τ ⊕ τ → ℕ)) (p.support : Set ((τ ⊕ τ) →₀ ℕ))
      ((Fintype.piFinset fun _ : τ ⊕ τ => Finset.range (d + 1)) : Set (τ ⊕ τ → ℕ)) := by
    intro μ hμ
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    exact fun x => Finset.mem_range.mpr (Nat.lt_succ_of_le (h μ (Finset.mem_coe.mp hμ) x))
  have hinj : Set.InjOn (fun μ : (τ ⊕ τ) →₀ ℕ => (μ : τ ⊕ τ → ℕ)) p.support :=
    fun μ _ ν _ hμν => DFunLike.coe_injective hμν
  calc p.support.card ≤ (Fintype.piFinset fun _ : τ ⊕ τ => Finset.range (d + 1)).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = (d + 1) ^ (2 * Fintype.card τ) := by simp [Fintype.card_piFinset, Fintype.card_sum, two_mul]

open Classical in
theorem convex_on_deriv_bounds {τ : Type} (Λ : Set τ) (z : τ → K) {q : ℕ} (y : Fin q → τ → K) (b l : τ)
    (hΛ : ∀ l ∈ Λ, z l ≠ 0) (hy : ∀ j, v (y j l) ≤ v (if l ∈ Λ then z l else z b)) :
    sum_natAbs_coeffs v ((if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j : MvPolynomial (Fin q) K) ≤
        q * v (z b) ^ (if l ∈ Λ then 0 else 1) ∧
      linf_norm_polynomial v ((if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j : MvPolynomial (Fin q) K) ≤
        v (z b) ^ (if l ∈ Λ then 0 else 1) := by
  set u : K := if l ∈ Λ then (z l)⁻¹ else 1
  have group_convolution_form : ((if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j : MvPolynomial (Fin q) K) =
      ∑ j, C (u * y j l) * X j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [u]
    split_ifs <;> simp [C_mul, mul_assoc]
  have hcoeff : ∀ j, v (u * y j l) ≤ v (z b) ^ (if l ∈ Λ then 0 else 1) := fun j => by
    have hj := hy j
    simp only [u]
    split_ifs at hj ⊢ with hl
    · rw [map_mul, map_inv₀, pow_zero]
      exact (inv_mul_le_one₀ (v.pos (hΛ l hl))).mpr hj
    · rw [one_mul, pow_one]
      exact hj
  rw [group_convolution_form]
  refine ⟨(resultant_gauss_norm_bound.absval_linear_form_bound v _).trans ?_, resultant_gauss_norm_bound.absval_linear_form_uniform_bound v _ (by positivity) hcoeff⟩
  calc ∑ j, v (u * y j l) ≤ ∑ _j : Fin q, v (z b) ^ (if l ∈ Λ then 0 else 1) := Finset.sum_le_sum fun j _ => hcoeff j
    _ = q * v (z b) ^ (if l ∈ Λ then 0 else 1) := by simp

end gauss_norm_bounds

open gauss_norm_bounds

theorem instance_gauss_lemma_bundle : gauss_norm_bounds := by
  intro F _ v n τ _ Λ s z q y b b' a hτ hm hW hz hΛ hy
  classical
  set P := s.σ (a, b')
  set S := ⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)
  set V := v (z b)
  let g : τ ⊕ τ → MvPolynomial (Fin q) F :=
    Sum.elim (fun l => C (z l)) fun l => (if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun _ => v.nonneg _
  have hV0 : 0 ≤ V := v.nonneg _
  have sum_abs_nonneg : ∀ p : MvPolynomial (Fin q) F, 0 ≤ sum_natAbs_coeffs v p := fun _ => Finset.sum_nonneg fun _ _ => v.nonneg _
  have sup_norm_nonneg : ∀ p : MvPolynomial (Fin q) F, 0 ≤ linf_norm_polynomial v p := fun _ => Real.iSup_nonneg fun _ => v.nonneg _
  have imag_lower_bound : ∀ μ ∈ P.support, v (P.coeff μ) ≤ S := fun μ hμ =>
    le_ciSup (f := fun p : Σ i, (s.σ i).support => v ((s.σ p.1).coeff p.2)) (Set.finite_range _).bddAbove
      ⟨(a, b'), ⟨μ, hμ⟩⟩
  have exp_nilpotent_intertiner : log_deriv_pairing s z y b' a = ∑ μ ∈ P.support, C (P.coeff μ) * ∏ x, g x ^ μ x := by
    rw [log_deriv_pairing, aeval_def, eval₂_eq', algebraMap_eq]
  have total_coeff_degree : ∀ μ ∈ P.support, ∑ l, μ (Sum.inl l) + ∑ l, (if l ∈ Λ then 0 else 1) * μ (Sum.inr l) = s.W ∧
      ∑ l, μ (Sum.inr l) = s.m := by
    intro μ hμ
    have h := s.homogeneous (a, b') (mem_support_iff.mp hμ)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [Fintype.sum_sum_type, Prod.fst_sum, Prod.snd_sum] at h1 h2
    exact ⟨by simpa using h1, by simpa using h2⟩
  have hmono : ∀ μ ∈ P.support, sum_natAbs_coeffs v (∏ x, g x ^ μ x) ≤ (q : ℝ) ^ s.m * V ^ s.W ∧
      (IsNonarchimedean v → linf_norm_polynomial v (∏ x, g x ^ μ x) ≤ V ^ s.W) := by
    intro μ hμ
    obtain ⟨hW', hm'⟩ := total_coeff_degree μ hμ
    have htan := fun l => convex_on_deriv_bounds v Λ z y b l hΛ fun j => hy j l
    have house_pow_le_pow_house : ∀ k : τ → ℕ, (∏ l, ((q : ℝ) * V ^ (if l ∈ Λ then 0 else 1)) ^ k l) =
        (q : ℝ) ^ (∑ l, k l) * V ^ (∑ l, (if l ∈ Λ then 0 else 1) * k l) := by
      intro k
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← pow_mul]
    have c_power_form : ∀ k : τ → ℕ, (∏ l, (V ^ (if l ∈ Λ then 0 else 1)) ^ k l) =
        V ^ (∑ l, (if l ∈ Λ then 0 else 1) * k l) := by
      intro k
      simp only [Finset.prod_pow_eq_pow_sum, ← pow_mul]
    refine ⟨?_, fun boolean_component_weight => ?_⟩
    · calc sum_natAbs_coeffs v (∏ x, g x ^ μ x) ≤ ∏ x, sum_natAbs_coeffs v (g x ^ μ x) :=
            (gauss_norm_product_bound_main F v (Fin q) (τ ⊕ τ) Finset.univ _).1
        _ ≤ ∏ x, sum_natAbs_coeffs v (g x) ^ μ x :=
            Finset.prod_le_prod₀ (fun _ _ => sum_abs_nonneg _) fun x _ => gauss_lemma_pow_le v _ _
        _ = (∏ l, sum_natAbs_coeffs v (g (Sum.inl l)) ^ μ (Sum.inl l)) *
              ∏ l, sum_natAbs_coeffs v (g (Sum.inr l)) ^ μ (Sum.inr l) := Fintype.prod_sum_type _
        _ ≤ (∏ l, V ^ μ (Sum.inl l)) * ∏ l, ((q : ℝ) * V ^ (if l ∈ Λ then 0 else 1)) ^ μ (Sum.inr l) := by
            refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (sum_abs_nonneg _) _) fun l _ => ?_)
              (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (sum_abs_nonneg _) _) fun l _ => ?_)
              (Finset.prod_nonneg fun _ _ => pow_nonneg (sum_abs_nonneg _) _)
              (Finset.prod_nonneg fun _ _ => pow_nonneg hV0 _)
            · exact pow_le_pow_left₀ (sum_abs_nonneg _) ((gauss_lemma_const_le v _).trans (hz l)) _
            · exact pow_le_pow_left₀ (sum_abs_nonneg _) (htan l).1 _
        _ = (q : ℝ) ^ s.m * V ^ s.W := by
            rw [house_pow_le_pow_house, Finset.prod_pow_eq_pow_sum, hm', ← hW', pow_add]
            ring
    · calc linf_norm_polynomial v (∏ x, g x ^ μ x) ≤ ∏ x, linf_norm_polynomial v (g x ^ μ x) :=
            (gauss_norm_product_bound_main F v (Fin q) (τ ⊕ τ) Finset.univ _).2 boolean_component_weight
        _ ≤ ∏ x, linf_norm_polynomial v (g x) ^ μ x :=
            Finset.prod_le_prod₀ (fun _ _ => sup_norm_nonneg _) fun x _ => sup_norm_pow_le_nonarchimedean v boolean_component_weight _ _
        _ = (∏ l, linf_norm_polynomial v (g (Sum.inl l)) ^ μ (Sum.inl l)) *
              ∏ l, linf_norm_polynomial v (g (Sum.inr l)) ^ μ (Sum.inr l) := Fintype.prod_sum_type _
        _ ≤ (∏ l, V ^ μ (Sum.inl l)) * ∏ l, (V ^ (if l ∈ Λ then 0 else 1)) ^ μ (Sum.inr l) := by
            refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (sup_norm_nonneg _) _) fun l _ => ?_)
              (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (sup_norm_nonneg _) _) fun l _ => ?_)
              (Finset.prod_nonneg fun _ _ => pow_nonneg (sup_norm_nonneg _) _)
              (Finset.prod_nonneg fun _ _ => pow_nonneg hV0 _)
            · exact pow_le_pow_left₀ (sup_norm_nonneg _) ((sup_norm_const_le v _).trans (hz l)) _
            · exact pow_le_pow_left₀ (sup_norm_nonneg _) (htan l).2 _
        _ = V ^ s.W := by
            rw [c_power_form, Finset.prod_pow_eq_pow_sum, ← hW', pow_add]
  have hbound : ∀ μ ∈ P.support, ∀ x, μ x ≤ 2 * n := by
    intro μ hμ x
    obtain ⟨hW', hm'⟩ := total_coeff_degree μ hμ
    cases x with
    | inl l =>
      have := Finset.single_le_sum (f := fun l => μ (Sum.inl l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      omega
    | inr l =>
      have := Finset.single_le_sum (f := fun l => μ (Sum.inr l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      omega
  have hcard : (P.support.card : ℝ) ≤ (2 * n + 1) ^ (2 * n) := by
    have h := mv_poly_support_card_bound_height_and_support_cardinality_bounds P (2 * n) hbound
    have h' : (2 * n + 1) ^ (2 * Fintype.card τ) ≤ (2 * n + 1) ^ (2 * n) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h.trans h'
  rw [exp_nilpotent_intertiner]
  refine ⟨?_, fun boolean_component_weight => ?_⟩
  · calc sum_natAbs_coeffs v (∑ μ ∈ P.support, C (P.coeff μ) * ∏ x, g x ^ μ x)
        ≤ ∑ μ ∈ P.support, sum_natAbs_coeffs v (C (P.coeff μ) * ∏ x, g x ^ μ x) := valuation_finset_sum_gauss_norm_bounds v _ _
      _ ≤ ∑ _μ ∈ P.support, S * ((q : ℝ) ^ s.m * V ^ s.W) := Finset.sum_le_sum fun μ hμ =>
          (gauss_lemma_mul_const_le v _ _).trans (mul_le_mul (imag_lower_bound μ hμ) (hmono μ hμ).1 (sum_abs_nonneg _) hS0)
      _ = P.support.card * (S * ((q : ℝ) ^ s.m * V ^ s.W)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * n + 1) ^ (2 * n) * (S * ((q : ℝ) ^ s.m * V ^ s.W)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 * n + 1) ^ (2 * n) * q ^ s.m * S * V ^ s.W := by ring
  · have hB : 0 ≤ S * V ^ s.W := by positivity
    refine Real.iSup_le (fun ν => ?_) hB
    rw [coeff_sum]
    simp only [coeff_C_mul]
    refine Finset.sum_induction _ (fun x => v x ≤ S * V ^ s.W) (fun x x' hx hx' => (boolean_component_weight x x').trans (max_le hx hx'))
      (by rw [map_zero]; exact hB) fun μ hμ => ?_
    rw [map_mul]
    exact mul_le_mul (imag_lower_bound μ hμ) ((coeff_le_sup_norm v _ _).trans ((hmono μ hμ).2 boolean_component_weight)) (v.nonneg _) hS0

end bounded_height_framework.derivation_interpolation_data.main_development
