module
public import Proofs.valuation_ring_specialization

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.frobenius_rational_polynomial
open Polynomial

variable {κ : Type} [Field κ] {r n : ℕ} {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ}
  {V : Type} [AddCommGroup V] (c : coordinate_function_structure law V) {q : ℕ} {π : Module.End ℤ V}

theorem iterate_frobenius_power_rule (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (i : ℕ) {v : V}
    {x : Fin (r + 1) → κ} (h : c.Has v x) : c.Has ((π ^ i) v) fun l => x l ^ q ^ i := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    convert hπ _ _ ih using 1
    funext l
    rw [← pow_mul, pow_succ]

theorem finite_fixed_points_of_frobenius_power (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (hq : 2 ≤ q) {j : ℕ} (hj : j ≠ 0) :
    {v : V | (π ^ j) v = v}.Finite := by
  classical
  have hQ : 1 < q ^ j := Nat.one_lt_pow hj (by omega)
  have kernel_nonzero : (X ^ (q ^ j) - X : κ[X]) ≠ 0 := by
    intro h
    have := congrArg (fun P => coeff P (q ^ j)) h
    simp only [coeff_sub, coeff_X_pow, if_pos rfl, coeff_X, coeff_zero] at this
    rw [if_neg (ne_of_lt hQ)] at this
    norm_num at this
  let T := (X ^ (q ^ j) - X : κ[X]).roots.toFinset
  refine (Set.finite_iUnion (fun y : Fin (r + 1) → T =>
    Set.Subsingleton.finite (s := {v : V | c.Has v fun l => (y l : κ)}) fun v frame_derivative_formula w hw => c.ext frame_derivative_formula hw)).subset ?_
  intro v frame_derivative_formula
  obtain ⟨x, hx⟩ := c.common_zero_gives_projective_point v
  obtain ⟨o, ho⟩ := Function.ne_iff.1 (c.ne_zero hx)
  have ho' : x o ≠ 0 := by simpa using ho
  have hx' : c.Has v ((x o)⁻¹ • x) := (c.torsor_equiv_characterization hx).2 ⟨(x o)⁻¹, inv_ne_zero ho', rfl⟩
  have hxo : ((x o)⁻¹ • x) o = 1 := by simp [ho']
  have h2 := iterate_frobenius_power_rule c hπ j hx'
  rw [show (π ^ j) v = v from frame_derivative_formula] at h2
  obtain ⟨c₀, -, hc₀⟩ := (c.torsor_equiv_characterization hx').1 h2
  have h1 : c₀ = 1 := by simpa [hxo] using (congrFun hc₀ o).symm
  have hmem : ∀ l, ((x o)⁻¹ • x) l ∈ T := by
    intro l
    rw [Multiset.mem_toFinset, mem_roots kernel_nonzero]
    have := congrFun hc₀ l
    simp only [h1, one_smul] at this
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, this, sub_self]
  exact Set.mem_iUnion.2 ⟨fun l => ⟨_, hmem l⟩, hx'⟩

theorem trivial_group_hom_finite_range {W : Type} [AddCommGroup W] (φ : W →+ V) (gauss_valuation_on_polynomials : divisible_subgroup (⊤ : AddSubgroup W))
    (hfin : (Set.range φ).Finite) (w : W) : φ w = 0 := by
  haveI : Finite φ.range := Set.Finite.to_subtype (by rw [AddMonoidHom.coe_range]; exact hfin)
  obtain ⟨w', -, hw'⟩ := gauss_valuation_on_polynomials (Nat.card φ.range) Nat.card_pos.ne' w (AddSubgroup.mem_top w)
  have := card_nsmul_eq_zero' (G := φ.range) (x := ⟨φ w', w', rfl⟩)
  rw [← hw', map_nsmul]
  simpa using congrArg Subtype.val this

theorem scalar_mul_coefficient_integrality (p : ℚ[X]) :
    ∃ (P : ℤ[X]) (k : ℤ), k ≠ 0 ∧ P.map (algebraMap ℤ ℚ) = C (algebraMap ℤ ℚ k) * p := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, b, nonZeroDivisors.ne_zero hb, ?_⟩
  rw [h, ← smul_eq_C_mul, algebraMap_smul]

end valuation_height_bounds_3.derivation_height_main.frobenius_rational_polynomial

namespace valuation_height_bounds_3.derivation_height_main
open Polynomial frobenius_rational_polynomial

theorem nonzero_polynomial_special_annihilation : frobenius_rational_polynomial := by
  intro shift_span_pair_third κ _ _ r n law V _ c q π hq hπ W _ s f hf gauss_valuation_on_polynomials bound_helper hfin
  classical
  have hex : ∃ k, ∃ F : ℤ[X], F ≠ 0 ∧ F.natDegree = k ∧ ∀ w, aeval π F (f w) = 0 := by
    obtain ⟨F, hF, h_nested_poly_bounded⟩ := shift_span_pair_third κ r n law V c q π hq hπ W s f hf gauss_valuation_on_polynomials bound_helper hfin
    exact ⟨_, F, hF, rfl, h_nested_poly_bounded⟩
  obtain ⟨F, hF0, h_exists_f_3, h_nested_poly_bounded⟩ := Nat.find_spec hex
  have exists_orthogonal_nilpotent_element : ∀ G : ℤ[X], G ≠ 0 → (∀ w, aeval π G (f w) = 0) → F.natDegree ≤ G.natDegree := by
    intro G hG h_poly_weight_bounded
    rw [h_exists_f_3]
    exact Nat.find_min' hex ⟨G, hG, rfl, h_poly_weight_bounded⟩
  refine ⟨F, fun j hj => ?_, h_nested_poly_bounded⟩
  have coeff_zero_injective : Function.Injective (algebraMap ℤ ℚ) := (algebraMap ℤ ℚ).injective_int
  have hinj : Function.Injective (Polynomial.map (algebraMap ℤ ℚ)) := map_injective _ coeff_zero_injective
  by_cases hcop : IsCoprime (F.map (algebraMap ℤ ℚ)) ((X ^ j - 1 : ℤ[X]).map (algebraMap ℤ ℚ))
  · obtain ⟨a', b', hab⟩ := hcop
    obtain ⟨a, scaled_la_minus_delta, hka, ha⟩ := scalar_mul_coefficient_integrality a'
    obtain ⟨b, index_degree, diophantine_approximation_property_holds_integral_extension_auto, hb⟩ := scalar_mul_coefficient_integrality b'
    refine ⟨C index_degree * a, C scaled_la_minus_delta * b, scaled_la_minus_delta * index_degree, mul_ne_zero hka diophantine_approximation_property_holds_integral_extension_auto, hinj ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb, map_mul, C_mul]
    linear_combination (C (algebraMap ℤ ℚ scaled_la_minus_delta) * C (algebraMap ℤ ℚ index_degree)) * hab
  · exfalso
    have hF' : F.map (algebraMap ℤ ℚ) ≠ 0 := fun h => hF0 (hinj (by rw [h, Polynomial.map_zero]))
    obtain ⟨z, hzu, norm_nonneg_z, ⟨F₁', h_factor_5⟩, ⟨h', hh'⟩⟩ : ∃ z : ℚ[X], z ∈ nonunits ℚ[X] ∧ z ≠ 0 ∧
        z ∣ F.map (algebraMap ℤ ℚ) ∧ z ∣ (X ^ j - 1 : ℤ[X]).map (algebraMap ℤ ℚ) := by
      by_contra! H
      exact hcop (EuclideanDomain.isCoprime_of_dvd (fun h => hF' h.1) fun z hz norm_nonneg_z h_factorization_3 => H z hz norm_nonneg_z h_factorization_3)
    have h_f1_ne_zero_2 : F₁' ≠ 0 := by rintro rfl; exact hF' (by rw [h_factor_5, mul_zero])
    have hz_exists : 0 < z.natDegree := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      obtain ⟨x, rfl⟩ := natDegree_eq_zero.1 h0
      exact hzu (isUnit_C.2 (isUnit_iff_ne_zero.2 fun hx => norm_nonneg_z (by rw [hx, C_0])))
    obtain ⟨F₁, k₁, hk₁, hF₁⟩ := scalar_mul_coefficient_integrality F₁'
    obtain ⟨H, uniform_zero_bound, h_coeff_integrality, hH⟩ := scalar_mul_coefficient_integrality h'
    have hrel : C uniform_zero_bound * ((X ^ j - 1) * F₁) = C k₁ * (H * F) := by
      apply hinj
      simp only [Polynomial.map_mul, Polynomial.map_C, hF₁, hH]
      rw [h_factor_5, hh']
      ring
    have h_int_map_ne_zero : algebraMap ℤ ℚ k₁ ≠ 0 := fun h => hk₁ (coeff_zero_injective (by rw [h, map_zero]))
    have h_f1_ne_zero : F₁ ≠ 0 := by
      rintro rfl
      rw [Polynomial.map_zero] at hF₁
      exact mul_ne_zero (C_ne_zero.2 h_int_map_ne_zero) h_f1_ne_zero_2 hF₁.symm
    set G := C uniform_zero_bound * F₁
    have h_min_spec : G ≠ 0 := mul_ne_zero (C_ne_zero.2 h_coeff_integrality) h_f1_ne_zero
    have find_spec_prop : G.natDegree < F.natDegree := by
      have e1 : F₁.natDegree = F₁'.natDegree := by
        rw [← natDegree_map_eq_of_injective coeff_zero_injective F₁, hF₁, natDegree_C_mul h_int_map_ne_zero]
      have e2 : F.natDegree = z.natDegree + F₁'.natDegree := by
        rw [← natDegree_map_eq_of_injective coeff_zero_injective F, h_factor_5, natDegree_mul norm_nonneg_z h_f1_ne_zero_2]
      have eval_one_neg_three_sum_twelve : G.natDegree ≤ F₁.natDegree := natDegree_C_mul_le _ _
      omega
    have hfix : ∀ w, (π ^ j) (aeval π G (f w)) = aeval π G (f w) := by
      intro w
      have h1 : aeval π ((X ^ j - 1) * G) (f w) = 0 := by
        have e : (X ^ j - 1) * G = C k₁ * H * F := by
          simp only [G]
          linear_combination hrel
        rw [e, map_mul, Module.End.mul_apply, h_nested_poly_bounded, map_zero]
      rw [map_mul, Module.End.mul_apply] at h1
      simpa [sub_eq_zero] using h1
    have h_frobenius : (Set.range ((aeval π G).toAddMonoidHom.comp f)).Finite := by
      refine (finite_fixed_points_of_frobenius_power c hπ hq hj).subset ?_
      rintro _ ⟨w, rfl⟩
      exact hfix w
    have h_poly_weight_bounded : ∀ w, aeval π G (f w) = 0 := fun w =>
      trivial_group_hom_finite_range _ gauss_valuation_on_polynomials h_frobenius w
    exact absurd (exists_orthogonal_nilpotent_element G h_min_spec h_poly_weight_bounded) (not_le.2 find_spec_prop)

end valuation_height_bounds_3.derivation_height_main
