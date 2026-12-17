module
public import Proofs.dual_valuation_props

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
namespace valuation_algebra_compat
open scoped NNReal

variable {E F : Type} [Field E] [Field F] [Algebra E F] {g : ℕ} {T : Fin g → F}
  {u : Valuation E ℝ≥0} {v : Valuation F ℝ≥0}

theorem residue_map_on_base_field (h : valuation_subring_condition_Frame u v T) (r : E) : v (algebraMap E F r) = u r := by
  classical
  have hr := h (MvPolynomial.C r)
  rw [MvPolynomial.aeval_C] at hr
  rw [hr]
  by_cases h0 : r = 0
  · simp [h0]
  · rw [MvPolynomial.C_apply, MvPolynomial.support_monomial, if_neg h0, Finset.sup_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

theorem valuation_of_aeval_coefficient (h : valuation_subring_condition_Frame u v T) {P : MvPolynomial (Fin g) E} (hP : P ≠ 0) :
    ∃ d ∈ P.support, v (MvPolynomial.aeval T P) = u (P.coeff d) := by
  rw [h P]
  exact Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hP)) _

theorem valuation_coefficient_bound_valuation_algebra_compat (h : valuation_subring_condition_Frame u v T) (P : MvPolynomial (Fin g) E) (d : Fin g →₀ ℕ) :
    u (P.coeff d) ≤ v (MvPolynomial.aeval T P) := by
  rw [h P]
  by_cases hd : d ∈ P.support
  · exact Finset.le_sup (f := fun d => u (P.coeff d)) hd
  · have hc : P.coeff d = 0 := by simpa using hd
    rw [hc, map_zero]
    exact zero_le

theorem exists_unit_valuation_scaling_integral (hT : IntermediateField.adjoin E (Set.range T) = ⊤) (x : F) :
    ∃ a b : MvPolynomial (Fin g) E, MvPolynomial.aeval T b ≠ 0 ∧
      x * MvPolynomial.aeval T b = MvPolynomial.aeval T a := by
  have hx : x ∈ IntermediateField.adjoin E (Set.range T) := by rw [hT]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hr
  obtain ⟨b, rfl⟩ := (AlgHom.mem_range _).1 hs
  by_cases hb : MvPolynomial.aeval T b = 0
  · exact ⟨0, 1, by simp, by simp [hb]⟩
  · exact ⟨a, b, hb, div_mul_cancel₀ _ hb⟩

theorem kernel_period_integer_matrix (h : valuation_subring_condition_Frame u v T) (hT : IntermediateField.adjoin E (Set.range T) = ⊤) (x : F)
    (hx : v x ≤ 1) : ∃ a b : MvPolynomial (Fin g) E, (∀ d, u (a.coeff d) ≤ 1 ∧ u (b.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T b) = 1 ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a := by
  obtain ⟨a, b, hb, hab⟩ := exists_unit_valuation_scaling_integral hT x
  have corollary_Q : b ≠ 0 := by
    rintro rfl
    exact hb (map_zero _)
  obtain ⟨d₀, hd₀, hvb⟩ := valuation_of_aeval_coefficient h corollary_Q
  have hc : b.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have huc : u (b.coeff d₀) ≠ 0 := (Valuation.ne_zero_iff u).2 hc
  refine ⟨MvPolynomial.C (b.coeff d₀)⁻¹ * a, MvPolynomial.C (b.coeff d₀)⁻¹ * b, fun d => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (valuation_coefficient_bound_valuation_algebra_compat h _ d).trans ?_
    rw [map_mul, MvPolynomial.aeval_C, ← hab, map_mul, map_mul, residue_map_on_base_field h, hvb, map_inv₀,
      mul_comm (v x), ← mul_assoc, inv_mul_cancel₀ huc, one_mul]
    exact hx
  · rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 huc), mul_one]
    exact (valuation_coefficient_bound_valuation_algebra_compat h b d).trans hvb.le
  · rw [map_mul, MvPolynomial.aeval_C, map_mul, residue_map_on_base_field h, hvb, map_inv₀, inv_mul_cancel₀ huc]
  · rw [map_mul, map_mul, MvPolynomial.aeval_C, ← hab]
    ring

def subfield_of_ratios_with_coefficients_in_K (T : Fin g → F) (K : Subfield E) : Subfield F where
  carrier := {y | ∃ P Q : MvPolynomial (Fin g) E, (∀ d, P.coeff d ∈ K) ∧ (∀ d, Q.coeff d ∈ K) ∧
    MvPolynomial.aeval T Q ≠ 0 ∧ y * MvPolynomial.aeval T Q = MvPolynomial.aeval T P}
  mul_mem' := by
    rintro y₁ y₂ ⟨P₁, Q₁, hP₁, hQ₁, h₁, e₁⟩ ⟨P₂, Q₂, hP₂, hQ₂, h₂, e₂⟩
    refine ⟨P₁ * P₂, Q₁ * Q₂, fun d => ?_, fun d => ?_, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    · rw [MvPolynomial.coeff_mul]
      exact K.sum_mem fun i _ => K.mul_mem (hP₁ _) (hP₂ _)
    · rw [MvPolynomial.coeff_mul]
      exact K.sum_mem fun i _ => K.mul_mem (hQ₁ _) (hQ₂ _)
    · rw [map_mul, map_mul, ← e₁, ← e₂]
      ring
  one_mem' := ⟨1, 1, fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp,
    fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp, by simp, by simp⟩
  add_mem' := by
    rintro y₁ y₂ ⟨P₁, Q₁, hP₁, hQ₁, h₁, e₁⟩ ⟨P₂, Q₂, hP₂, hQ₂, h₂, e₂⟩
    refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, fun d => ?_, fun d => ?_, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      exact K.add_mem (K.sum_mem fun i _ => K.mul_mem (hP₁ _) (hQ₂ _))
        (K.sum_mem fun i _ => K.mul_mem (hP₂ _) (hQ₁ _))
    · rw [MvPolynomial.coeff_mul]
      exact K.sum_mem fun i _ => K.mul_mem (hQ₁ _) (hQ₂ _)
    · rw [map_add, map_mul, map_mul, map_mul, ← e₁, ← e₂]
      ring
  zero_mem' := ⟨0, 1, fun d => by simp, fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp,
    by simp, by simp⟩
  neg_mem' := by
    rintro y ⟨P, Q, hP, hQ, h, e⟩
    refine ⟨-P, Q, fun d => ?_, hQ, h, ?_⟩
    · rw [MvPolynomial.coeff_neg]
      exact K.neg_mem (hP d)
    · rw [map_neg, ← e]
      ring
  inv_mem' := by
    rintro y ⟨P, Q, hP, hQ, h, e⟩
    by_cases hy : y = 0
    · refine ⟨0, 1, fun d => by simp, fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp,
        by simp, by simp [hy]⟩
    · refine ⟨Q, P, hQ, hP, ?_, ?_⟩
      · rw [← e]
        exact mul_ne_zero hy h
      · rw [← e]
        field_simp

theorem valuation_power_of_c (h : valuation_subring_condition_Frame u v T) {K : Subfield E} {c : ℝ≥0}
    (hK : ∀ y ∈ K, y ≠ 0 → ∃ n : ℤ, u y = c ^ n) {P : MvPolynomial (Fin g) E} (hP : ∀ d, P.coeff d ∈ K)
    (h0 : MvPolynomial.aeval T P ≠ 0) : ∃ n : ℤ, v (MvPolynomial.aeval T P) = c ^ n := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact h0 (map_zero _)
  obtain ⟨d, hd, e⟩ := valuation_of_aeval_coefficient h hP0
  obtain ⟨n, hn⟩ := hK _ (hP d) (MvPolynomial.mem_support_iff.1 hd)
  exact ⟨n, e.trans hn⟩

variable [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q F] [IsScalarTower dual_algebraic_closure_Q E F]

theorem valuation_satisfies_axiom {s : ultrametric_data} (hu : dual_place_compatibility s u) (h : valuation_subring_condition_Frame u v T)
    (hT : IntermediateField.adjoin E (Set.range T) = ⊤) : dual_place_compatibility s v where
  const c := by rw [IsScalarTower.algebraMap_apply dual_algebraic_closure_Q E F, residue_map_on_base_field h, hu.const]
  level S := by
    classical
    choose a b hb hab using fun x : F => exists_unit_valuation_scaling_integral hT x
    obtain ⟨K, π, hC, hπ, pi_ne_zero_2, h_level_bound_2, hK⟩ := hu.level (S.biUnion fun x => (a x).coeffs ∪ (b x).coeffs)
    have hπ' : s.v π ≠ 0 := (Valuation.ne_zero_iff _).2 pi_ne_zero_2
    refine ⟨subfield_of_ratios_with_coefficients_in_K T K, π, fun x hx => ?_, ?_, pi_ne_zero_2, h_level_bound_2, ?_⟩
    · refine ⟨a x, b x, fun d => ?_, fun d => ?_, hb x, hab x⟩
      · by_cases h0 : (a x).coeff d = 0
        · rw [h0]
          exact K.zero_mem
        · exact hC (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_union_left _ (MvPolynomial.coeff_mem_coeffs _ h0)⟩)
      · by_cases h0 : (b x).coeff d = 0
        · rw [h0]
          exact K.zero_mem
        · exact hC (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_union_right _ (MvPolynomial.coeff_mem_coeffs _ h0)⟩)
    · refine ⟨MvPolynomial.C (algebraMap dual_algebraic_closure_Q E π), 1, fun d => ?_,
        fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp, by simp, ?_⟩
      · rw [MvPolynomial.coeff_C]
        split_ifs
        · exact hπ
        · exact K.zero_mem
      · rw [map_one, mul_one, MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply dual_algebraic_closure_Q E F]
    · rintro y ⟨P, Q, hP, hQ, h_log_height_nonneg_2, e⟩ hy
      have hP0 : MvPolynomial.aeval T P ≠ 0 := by
        rw [← e]
        exact mul_ne_zero hy h_log_height_nonneg_2
      obtain ⟨prime_count_in_interval, h_remaining_assumption⟩ := valuation_power_of_c h hK hP hP0
      obtain ⟨h_size_bound_7, n_lt_q⟩ := valuation_power_of_c h hK hQ h_log_height_nonneg_2
      have e' : v y * s.v π ^ h_size_bound_7 = s.v π ^ prime_count_in_interval := by rw [← n_lt_q, ← h_remaining_assumption, ← map_mul, e]
      refine ⟨prime_count_in_interval - h_size_bound_7, ?_⟩
      rw [zpow_sub₀ hπ', eq_div_iff (zpow_ne_zero _ hπ'), e']

end valuation_algebra_compat

public theorem dual_symmetry : dual_prop_h := by
  unfold dual_prop_h valuation_algebra_compat dual_universal_property_pair
  intro E F _ _ _ _ _ _ g T s u v hu hT h
  exact ⟨valuation_algebra_compat.valuation_satisfies_axiom hu h hT, fun x hx => valuation_algebra_compat.kernel_period_integer_matrix h hT x hx⟩

end bounded_height_framework.gaussian_theta_transformations.Dual
