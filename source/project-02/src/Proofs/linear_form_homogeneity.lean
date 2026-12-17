import Proofs.valuation_norm_properties
import Proofs.norm_decomposition_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section section_name_22

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]

theorem linear_form_expansion (e : Basis (Fin 2) K W) (w : W) :
    valuation_eventually_max e w = C (e.repr w 0) * X 0 + C (e.repr w 1) * X 1 := by
  simp [valuation_eventually_max, Basis.constr_apply_fintype, Fin.sum_univ_two, smul_eq_C_mul]

theorem linear_form_eval_valuation_module_main_theorems (e : Basis (Fin 2) K W) (p : Fin 2 → K) (w : W) :
    eval p (valuation_eventually_max e w) = e.repr w 0 * p 0 + e.repr w 1 * p 1 := by
  simp [linear_form_expansion]

theorem linear_form_is_homogeneous_one_valuation_module_main_theorems (e : Basis (Fin 2) K W) (w : W) : (valuation_eventually_max e w).IsHomogeneous 1 := by
  rw [linear_form_expansion]
  exact ((isHomogeneous_X K 0).C_mul _).add ((isHomogeneous_X K 1).C_mul _)

theorem power_of_linear_forms_homogeneous (e : Basis (Fin 2) K W) (S : Set W) :
    ∀ n, ∀ g ∈ (valuation_eventually_max e '' S) ^ n, g.IsHomogeneous n := by
  intro n
  induction n with
  | zero =>
    intro g hg
    rw [pow_zero, Set.mem_one] at hg
    subst hg
    exact isHomogeneous_one _ _
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg
    obtain ⟨w, -, rfl⟩ := hb
    exact (ih a ha).mul (linear_form_is_homogeneous_one_valuation_module_main_theorems e w)

theorem valuation_bound_on_power_of_linear_forms (e : Basis (Fin 2) K W) (S : Set W) (V : ValuationSubring K) (p : Fin 2 → K)
    (h : ∀ g ∈ S, V.valuation (eval p (valuation_eventually_max e g)) ≤ 1) :
    ∀ n, ∀ g ∈ (valuation_eventually_max e '' S) ^ n, V.valuation (eval p g) ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro g hg
    rw [pow_zero, Set.mem_one] at hg
    subst hg
    simp
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg
    obtain ⟨w, hw, rfl⟩ := hb
    rw [map_mul, map_mul]
    exact mul_le_one' (ih a ha) (h w hw)

theorem aeval_homogeneous_nat_degree_bound {φ : MvPolynomial (Fin 2) K} {n : ℕ} (h : φ.IsHomogeneous n) :
    (aeval ![(Polynomial.X : Polynomial K), 1] φ).natDegree ≤ n := by
  rw [φ.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, Polynomial.algebraMap_eq]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem homogenize_factors_as_linear_forms [IsAlgClosed K] (e : Basis (Fin 2) K W) :
    ∀ (n : ℕ) (p : Polynomial K), p ≠ 0 →
    p.natDegree ≤ n → ∃ (a : K) (w : Fin n → W), a ≠ 0 ∧ (∀ i, w i ≠ 0) ∧
      p.homogenize n = C a * ∏ i, valuation_eventually_max e (w i) := by
  intro n
  induction n with
  | zero =>
    intro p hp hd
    refine ⟨p.coeff 0, Fin.elim0, fun h => hp ?_, fun i => i.elim0, ?_⟩
    · rw [Polynomial.eq_C_of_natDegree_le_zero hd, h, map_zero]
    · conv_lhs => rw [Polynomial.eq_C_of_natDegree_le_zero hd]
      simp
  | succ n ih =>
    intro p hp hd
    by_cases hn : p.natDegree ≤ n
    · obtain ⟨a, w, ha, hw, h⟩ := ih p hp hn
      refine ⟨a, Fin.snoc (α := fun _ => W) w (e 1), ha, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using e.ne_zero 1
        · simpa using hw j
      · have := Polynomial.homogenize_mul p 1 hn (n := 1) (by simp)
        rw [mul_one] at this
        rw [this, h, Fin.prod_univ_castSucc]
        simp [valuation_eventually_max, mul_assoc]
    · have total_coeff_degree : p.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hp]
        exact_mod_cast (show p.natDegree ≠ 0 by omega)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p total_coeff_degree
      have hpq : (Polynomial.X - Polynomial.C r) * (p /ₘ (Polynomial.X - Polynomial.C r)) = p :=
        Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hr
      set q := p /ₘ (Polynomial.X - Polynomial.C r)
      have hq : q ≠ 0 := by
        rintro h
        rw [h, mul_zero] at hpq
        exact hp hpq.symm
      have h_fourth_component_3 : q.natDegree = n := by
        have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq
        rw [hpq, Polynomial.natDegree_X_sub_C] at this
        omega
      obtain ⟨a, w, ha, hw, h⟩ := ih q hq h_fourth_component_3.le
      refine ⟨a, Fin.snoc (α := fun _ => W) w (e 0 - r • e 1), ha, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
          intro h0
          have := congrArg (fun v => e.repr v 0) h0
          simp at this
        · simpa using hw j
      · have := Polynomial.homogenize_mul q (Polynomial.X - Polynomial.C r) h_fourth_component_3.le (n := 1)
          (by rw [Polynomial.natDegree_X_sub_C])
        rw [mul_comm q, hpq] at this
        rw [this, h, Fin.prod_univ_castSucc]
        simp [valuation_eventually_max, mul_assoc, smul_eq_C_mul, sub_eq_add_neg]

theorem homogeneous_factors_as_linear_forms [IsAlgClosed K] (e : Basis (Fin 2) K W) {φ : MvPolynomial (Fin 2) K} {n : ℕ}
    (h : φ.IsHomogeneous n) (h0 : φ ≠ 0) : ∃ (a : K) (w : Fin n → W), a ≠ 0 ∧ (∀ i, w i ≠ 0) ∧
      φ = C a * ∏ i, valuation_eventually_max e (w i) := by
  have hh := Polynomial.homogenize_eq_of_isHomogeneous h rfl
  have hp : aeval ![(Polynomial.X : Polynomial K), 1] φ ≠ 0 := by
    intro hz
    rw [hz, Polynomial.homogenize_zero] at hh
    exact h0 hh.symm
  obtain ⟨a, w, ha, hw, e'⟩ := homogenize_factors_as_linear_forms e n _ hp (aeval_homogeneous_nat_degree_bound h)
  exact ⟨a, w, ha, hw, hh ▸ e'⟩

theorem determinant_nonzero_from_ordering (o : monomial_order_type (Fin 2)) (e : Basis (Fin 2) K W) (F : Fin 2 → W)
    (hz : ∀ i j, monomial_order_lt_single o i j → e.repr (F i) j = 0) (hd : ∀ i, e.repr (F i) i ≠ 0) :
    e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0 ≠ 0 := by
  rcases monomial_order_lt_single.sum_phi o (show (0 : Fin 2) ≠ 1 by decide) with h | h
  · rw [hz 0 1 h, zero_mul, sub_zero]
    exact mul_ne_zero (hd 0) (hd 1)
  · rw [hz 1 0 h, mul_zero, sub_zero]
    exact mul_ne_zero (hd 0) (hd 1)

theorem inverse_2x2_decomposition {a b c d x y : K} (h : a * d - b * c ≠ 0) :
    x = (x * d - y * c) / (a * d - b * c) * a + (y * a - x * b) / (a * d - b * c) * c ∧
      y = (x * d - y * c) / (a * d - b * c) * b + (y * a - x * b) / (a * d - b * c) * d := by
  constructor <;>
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
    ring

theorem solve_2x2_system {a b c d : K} (h : a * d - b * c ≠ 0) (γ : K) :
    a * ((d - γ * b) / (a * d - b * c)) + b * ((γ * a - c) / (a * d - b * c)) = 1 ∧
      c * ((d - γ * b) / (a * d - b * c)) + d * ((γ * a - c) / (a * d - b * c)) = γ := by
  constructor
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq h]
    ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]
    ring

theorem expand_in_basis_via_cramer (e : Basis (Fin 2) K W) (F : Fin 2 → W)
    (hΔ : e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0 ≠ 0) (w : W) :
    w = ((e.repr w 0 * e.repr (F 1) 1 - e.repr w 1 * e.repr (F 1) 0) /
        (e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0)) • F 0 +
      ((e.repr w 1 * e.repr (F 0) 0 - e.repr w 0 * e.repr (F 0) 1) /
        (e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0)) • F 1 := by
  have h := inverse_2x2_decomposition (x := e.repr w 0) (y := e.repr w 1) hΔ
  refine e.ext_elem (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  · exact h.1
  · exact h.2

theorem interpolate_linear_forms (e : Basis (Fin 2) K W) (F : Fin 2 → W)
    (hΔ : e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0 ≠ 0) (γ : K) :
    ∃ p : Fin 2 → K, eval p (valuation_eventually_max e (F 0)) = 1 ∧ eval p (valuation_eventually_max e (F 1)) = γ := by
  have h := solve_2x2_system hΔ γ
  refine ⟨![(e.repr (F 1) 1 - γ * e.repr (F 0) 1) /
      (e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0),
    (γ * e.repr (F 0) 0 - e.repr (F 1) 0) /
      (e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0)], ?_, ?_⟩ <;>
    simp only [linear_form_eval_valuation_module_main_theorems, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact h.1
  · exact h.2

end section_name_22

theorem valuation_of_algebra_map_is_one_valuation_module_main_theorems {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
    {V : ValuationSubring K} (hV : Over L Ω V) {l : L} (hl : l ≠ 0) :
    V.valuation (card_le_pow_self Ω l : K) = 1 := by
  have hu : IsUnit (⟨card_le_pow_self Ω l, hV l⟩ : V) :=
    IsUnit.of_mul_eq_one ⟨card_le_pow_self Ω l⁻¹, hV l⁻¹⟩ (Subtype.ext (by simp [card_le_pow_self, hl]))
  exact (V.valuation_eq_one_iff _).mp hu

theorem implies_conclusion_d_proof : prop_full_chain_to_conclusion := by
  intro sl_condition h_extra_hypothesis_7 L Ω K _ _ _ _ _ t x ht hx W _ _ o G e M hC m D φ hφ hS
  have := hx.closed
  have : Module.Finite K W := Module.Finite.of_basis e
  by_cases hV : ∃ V : ValuationSubring K, Over L Ω V
  swap
  · push Not at hV
    exact ⟨fun _ => e 0, fun _ => 0,
      fun _ => ⟨by simpa using e.ne_zero 0, fun V hV' => absurd hV' (hV V)⟩,
      ⟨1, one_ne_zero, fun V hV' => absurd hV' (hV V)⟩⟩
  obtain ⟨V₀, v_bound⟩ := hV
  have hframe : ∀ V, Over L Ω V → ∃ F : Fin 2 → W, (∀ i, F i ∈ mem_3 V 1 (G : Set W)) ∧
      (∀ i j, monomial_order_lt_single o i j → e.repr (F i) j = 0) ∧ (∀ i, e.repr (F i) i ≠ 0) ∧
      ∀ g ∈ mem_3 V 1 (G : Set W), ∃ c : Fin 2 → K, (∀ i, c i ∈ V) ∧ g = ∑ i, c i • F i := by
    intro V hV
    obtain ⟨F, hF, hc⟩ := h_extra_hypothesis_7 L Ω K t x ht hx W (Fin 2) o G e M hC V hV
    refine ⟨F, fun i => (hF i).1, fun i j h => (hF i).2.1 j h, fun i h0 => divisor_valuation_ne_zero (M i) V ?_, hc⟩
    rw [← (hF i).2.2, h0, map_zero]
  have h_deformation : Submodule.span K (G : Set W) = ⊤ := by
    obtain ⟨F, hF, hz, hd, -⟩ := hframe V₀ v_bound
    have hΔ := determinant_nonzero_from_ordering o e F hz hd
    rw [eq_top_iff]
    intro w _
    rw [expand_in_basis_via_cramer e F hΔ w]
    exact add_mem (Submodule.smul_mem _ _ (basis_image_in_span (hF 0)))
      (Submodule.smul_mem _ _ (basis_image_in_span (hF 1)))
  have hhom : φ.IsHomogeneous m := by
    rw [← mem_homogeneousSubmodule]
    refine module_le_add_subgroup (H := (homogeneousSubmodule (Fin 2) K m).toAddSubgroup) (fun c g hg _ => ?_)
      (show φ ∈ mem_3 V₀ (weight_function_sieve_bilinear_intersection_axioms D V₀) ((valuation_eventually_max e '' (G : Set W)) ^ m) from hS V₀ v_bound)
    exact Submodule.smul_mem _ c ((mem_homogeneousSubmodule _ _).2 (power_of_linear_forms_homogeneous e _ m g hg))
  obtain ⟨a, w, ha, hw, hφa⟩ := homogeneous_factors_as_linear_forms e hhom hφ
  have reduce_polynomial_identity_to_S : ∀ i, ∃ N, matrix_reduction_step L Ω G ⊥ (w i) N := fun i =>
    (sl_condition L Ω K t x ht hx W G ⊥ (w i)).1 h_deformation (by simpa using hw i)
  choose N hN using reduce_polynomial_identity_to_S
  refine ⟨w, N, hN, bounded_iff_exists_valuation_bound.mpr ⟨a, ha, fun V hV => ?_⟩⟩
  rw [S_bound_add_le_shift, valuation_finset_sum_divisor]
  obtain ⟨F, hF, hz, hd, hc⟩ := hframe V hV
  choose c hc0 h_s_c_ne_zero using fun i => divisor_valuation_exists_nonzero (N i) V
  have hu : ∀ i, c i • w i ∈ mem_3 V 1 (G : Set W) := fun i => by
    obtain ⟨z, hz', hm⟩ := ((hN i).2 V hV (c i)).mpr (h_s_c_ne_zero i).le
    rw [Submodule.mem_bot] at hz'
    rwa [hz', add_zero] at hm
  choose co h_choice_8 hcoe using fun i => hc _ (hu i)
  have hprim : ∀ i, ¬(V.valuation (co i 0) < 1 ∧ V.valuation (co i 1) < 1) := by
    rintro i ⟨hα, hβ⟩
    obtain ⟨δ, delta_exists, h_delta_7, hδ1⟩ : ∃ δ : K, V.valuation (co i 0) ≤ V.valuation δ ∧
        V.valuation (co i 1) ≤ V.valuation δ ∧ V.valuation δ < 1 := by
      rcases le_total (V.valuation (co i 0)) (V.valuation (co i 1)) with h | h
      · exact ⟨co i 1, h, le_rfl, hβ⟩
      · exact ⟨co i 0, le_rfl, h, hα⟩
    have h_delta_nonneg : δ ≠ 0 := by
      rintro rfl
      have h0 : co i 0 = 0 := by simpa using delta_exists
      have h1 : co i 1 = 0 := by simpa using h_delta_7
      have := hcoe i
      rw [Fin.sum_univ_two, h0, h1, zero_smul, zero_smul, add_zero] at this
      exact smul_ne_zero (hc0 i) (hw i) this
    have h_delta_4 : 0 < V.valuation δ := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h_delta_nonneg)
    have heq : (δ⁻¹ * c i) • w i = (δ⁻¹ * co i 0) • F 0 + (δ⁻¹ * co i 1) • F 1 := by
      rw [← smul_smul, hcoe i, Fin.sum_univ_two, smul_add, smul_smul, smul_smul]
    have hmem : (δ⁻¹ * c i) • w i ∈ mem_3 V 1 (G : Set W) := by
      rw [heq]
      refine add_mem (submodule_smul_mem_iff _ ?_ (hF 0)) (submodule_smul_mem_iff _ ?_ (hF 1)) <;>
        rw [mul_one, map_mul, map_inv₀, inv_mul_le_iff₀ h_delta_4, mul_one] <;> assumption
    have hle := ((hN i).2 V hV (δ⁻¹ * c i)).mp ⟨0, zero_mem _, by rwa [add_zero]⟩
    rw [← h_s_c_ne_zero i, map_mul, map_inv₀, inv_mul_le_iff₀ h_delta_4] at hle
    have hcpos : 0 < V.valuation (c i) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 i))
    have hlt : V.valuation δ * V.valuation (c i) < 1 * V.valuation (c i) :=
      mul_lt_mul_of_pos_right hδ1 hcpos
    rw [one_mul] at hlt
    exact lt_irrefl _ (lt_of_le_of_lt hle hlt)
  have := ht.char
  have := CharZero.infinite L
  have ht_result : ∀ i, {l : L | V.valuation (co i 0 + co i 1 * card_le_pow_self Ω l) < 1}.Subsingleton := by
    intro i l hl l' hl'
    by_contra kernel_nonzero
    have hu1 : V.valuation (card_le_pow_self Ω (l - l') : K) = 1 := valuation_of_algebra_map_is_one_valuation_module_main_theorems hV (sub_ne_zero.mpr kernel_nonzero)
    have hβ : V.valuation (co i 1) < 1 := by
      have heq : co i 1 * card_le_pow_self Ω (l - l') =
          (co i 0 + co i 1 * card_le_pow_self Ω l) - (co i 0 + co i 1 * card_le_pow_self Ω l') := by
        simp only [card_le_pow_self, map_sub]
        ring
      have h2 := V.valuation.map_sub (co i 0 + co i 1 * card_le_pow_self Ω l) (co i 0 + co i 1 * card_le_pow_self Ω l')
      rw [← heq, map_mul, hu1, mul_one] at h2
      exact lt_of_le_of_lt h2 (max_lt hl hl')
    have hα : V.valuation (co i 0) < 1 := by
      have heq : co i 0 = (co i 0 + co i 1 * card_le_pow_self Ω l) - co i 1 * card_le_pow_self Ω l := by ring
      rw [heq]
      refine lt_of_le_of_lt (V.valuation.map_sub _ _) (max_lt hl ?_)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).mpr (hV l))) hβ
    exact hprim i ⟨hα, hβ⟩
  obtain ⟨l, hl⟩ := ((Set.finite_iUnion fun i => (ht_result i).finite).infinite_compl).nonempty
  have cone_satisfaction : ∀ i, V.valuation (co i 0 + co i 1 * card_le_pow_self Ω l) = 1 := fun i => by
    refine le_antisymm ((V.valuation_le_one_iff _).mpr
      (add_mem (h_choice_8 i 0) (mul_mem (h_choice_8 i 1) (hV l)))) (not_lt.mp fun h => hl ?_)
    exact Set.mem_iUnion.mpr ⟨i, h⟩
  obtain ⟨p, hp0, hp1⟩ := interpolate_linear_forms e F (determinant_nonzero_from_ordering o e F hz hd) (card_le_pow_self Ω l)
  have eval_integral_step : ∀ d : Fin 2 → K, eval p (valuation_eventually_max e (∑ j, d j • F j)) = d 0 + d 1 * card_le_pow_self Ω l := by
    intro d
    simp only [Fin.sum_univ_two, map_add, map_smul, smul_eval, hp0, hp1, mul_one]
  have h_valuation_bound_25 : ∀ g ∈ (G : Set W), V.valuation (eval p (valuation_eventually_max e g)) ≤ 1 := by
    intro g hg
    obtain ⟨d, h_derivative_2, rfl⟩ := hc g (unit_valuation_membership hg)
    rw [eval_integral_step]
    exact (V.valuation_le_one_iff _).mpr (add_mem (h_derivative_2 0) (mul_mem (h_derivative_2 1) (hV l)))
  have h_phi_eq_sum : V.valuation (eval p φ) ≤ weight_function_sieve_bilinear_intersection_axioms D V := by
    have h1 := mem_sub_map (aeval p).toLinearMap
      (show φ ∈ mem_3 V (weight_function_sieve_bilinear_intersection_axioms D V) ((valuation_eventually_max e '' (G : Set W)) ^ m) from hS V hV)
    have h2 : V.valuation ((aeval p).toLinearMap φ) ≤ weight_function_sieve_bilinear_intersection_axioms D V * 1 := valuation_coefficient_bound_valuation_module_main_theorems (fun s hs => by
      obtain ⟨g, hg, rfl⟩ := hs
      simpa [coe_aeval_eq_eval] using valuation_bound_on_power_of_linear_forms e _ V p h_valuation_bound_25 m g hg) h1
    simpa [coe_aeval_eq_eval] using h2
  have hwi : ∀ i, c i * eval p (valuation_eventually_max e (w i)) = co i 0 + co i 1 * card_le_pow_self Ω l := fun i => by
    rw [← eval_integral_step, ← hcoe i, map_smul, smul_eval]
  have key : V.valuation a = V.valuation (eval p φ) * ∏ i, weight_function_sieve_bilinear_intersection_axioms (N i) V := by
    have h1 : ∏ i, V.valuation (c i * eval p (valuation_eventually_max e (w i))) = 1 := by
      simp only [hwi, cone_satisfaction, Finset.prod_const_one]
    simp only [map_mul, Finset.prod_mul_distrib, h_s_c_ne_zero] at h1
    rw [hφa, eval_mul, eval_C, map_prod, map_mul, map_prod]
    calc V.valuation a = V.valuation a *
        ((∏ i, weight_function_sieve_bilinear_intersection_axioms (N i) V) * ∏ i, V.valuation (eval p (valuation_eventually_max e (w i)))) := by rw [h1, mul_one]
      _ = _ := by ac_rfl
  rw [key]
  calc _ ≤ weight_function_sieve_bilinear_intersection_axioms D V * ∏ i, weight_function_sieve_bilinear_intersection_axioms (N i) V := mul_le_mul' h_phi_eq_sum le_rfl
    _ = _ := mul_comm _ _


end bounded_height_framework.scheme_height_bounds.integral_element_structure
