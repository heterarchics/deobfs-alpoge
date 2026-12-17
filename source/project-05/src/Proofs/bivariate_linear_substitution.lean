module
public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section

namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation

namespace valuation_pullback_relations

open Polynomial

theorem supported_on_finset_sum_eq (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem defect_le_self_pairing {f : MvPolynomial (Fin 2) ℚ} {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support) :
    m 0 + m 1 ≤ f.totalDegree := by
  rw [← supported_on_finset_sum_eq]
  exact MvPolynomial.le_totalDegree hm

theorem eval_expansion_fin_two (f : MvPolynomial (Fin 2) ℚ) (s t : ℚ) :
    MvPolynomial.eval ![s, t] f = ∑ m ∈ f.support, f.coeff m * (s ^ m 0 * t ^ m 1) := by
  simp [MvPolynomial.eval_eq', Fin.prod_univ_two]

theorem linear_polynomial_eval_formula {f : MvPolynomial (Fin 2) ℚ} (hf : f.totalDegree ≤ 1) (s t : ℚ) :
    MvPolynomial.eval ![s, t] f = MvPolynomial.eval ![0, 0] f
      + s * (MvPolynomial.eval ![1, 0] f - MvPolynomial.eval ![0, 0] f)
      + t * (MvPolynomial.eval ![0, 1] f - MvPolynomial.eval ![0, 0] f) := by
  calc MvPolynomial.eval ![s, t] f
        = ∑ m ∈ f.support, f.coeff m * (s ^ m 0 * t ^ m 1) := eval_expansion_fin_two f s t
    _ = ∑ m ∈ f.support, (f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1)
          + s * (f.coeff m * ((1 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1)
            - f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1))
          + t * (f.coeff m * ((0 : ℚ) ^ m 0 * (1 : ℚ) ^ m 1)
            - f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1))) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have h := (defect_le_self_pairing hm).trans hf
      obtain h | h | h :
          (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
      all_goals simp [h.1, h.2, mul_comm]
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, eval_expansion_fin_two]

theorem linear_polynomial_not_injective {f : MvPolynomial (Fin 2) ℚ} (hf : f.totalDegree ≤ 1) :
    ¬ Function.Injective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f := by
  intro hinj
  set a := MvPolynomial.eval ![1, 0] f - MvPolynomial.eval ![0, 0] f with ha
  set b := MvPolynomial.eval ![0, 1] f - MvPolynomial.eval ![0, 0] f with hb
  have h1 : ((b, -a) : ℚ × ℚ) = (0, 0) := hinj (by
    simp only
    rw [linear_polynomial_eval_formula hf b (-a), linear_polynomial_eval_formula hf 0 0]
    ring)
  have ha0 : a = 0 := by simpa using congrArg Prod.snd h1
  have h2 : ((1, 0) : ℚ × ℚ) = (0, 0) := hinj (by
    simp only
    linarith)
  simp at h2

def span_single (c : ℚ) : lie_adjoint_and_bilinear_forms := C X + C (C c) * X

theorem linear_substitution_natDegree_le_one (c : ℚ) : (span_single c).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))

theorem linear_substitution_coeff_one (c : ℚ) : (span_single c).coeff 1 = C c := by
  simp [span_single]

def substitute_first_var (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) : lie_adjoint_and_bilinear_forms :=
  MvPolynomial.eval₂ (C.comp C) ![span_single c, X] f

theorem substitute_first_var_eval (f : MvPolynomial (Fin 2) ℚ) (c x y : ℚ) :
    (substitute_first_var f c).evalEval x y = MvPolynomial.eval ![x + c * y, y] f := by
  rw [← coe_evalEvalRingHom, substitute_first_var, MvPolynomial.eval₂_comp_left]
  change _ = MvPolynomial.eval₂ (RingHom.id ℚ) ![x + c * y, y] f
  congr 1
  · ext a
    simp
  · funext i
    fin_cases i <;> simp [span_single]

theorem substitute_first_var_expansion (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    substitute_first_var f c = ∑ m ∈ f.support, C (C (f.coeff m)) * (span_single c ^ m 0 * X ^ m 1) := by
  simp [substitute_first_var, MvPolynomial.eval₂_eq', Fin.prod_univ_two]

theorem substituted_monomial_natDegree_bound (c a : ℚ) (i j : ℕ) :
    (C (C a) * (span_single c ^ i * X ^ j) : lie_adjoint_and_bilinear_forms).natDegree ≤ i + j := by
  calc (C (C a) * (span_single c ^ i * X ^ j) : lie_adjoint_and_bilinear_forms).natDegree ≤ (span_single c ^ i * X ^ j).natDegree :=
        natDegree_C_mul_le _ _
    _ ≤ (span_single c ^ i).natDegree + (X ^ j : lie_adjoint_and_bilinear_forms).natDegree := natDegree_mul_le
    _ ≤ i * 1 + j :=
        add_le_add (natDegree_pow_le_of_le i (linear_substitution_natDegree_le_one c)) (natDegree_X_pow_le j)
    _ = i + j := by rw [mul_one]

theorem substituted_monomial_leading_coeff (c a : ℚ) (i j : ℕ) :
    (C (C a) * (span_single c ^ i * X ^ j) : lie_adjoint_and_bilinear_forms).coeff (i + j) = C (a * c ^ i) := by
  have h := coeff_pow_of_natDegree_le (m := i) (linear_substitution_natDegree_le_one c)
  rw [mul_one] at h
  rw [coeff_C_mul, coeff_mul_X_pow, h, linear_substitution_coeff_one, map_mul, map_pow]

def leading_form (f : MvPolynomial (Fin 2) ℚ) : ℚ[X] :=
  ∑ m ∈ f.support, if m 0 + m 1 = f.totalDegree then C (f.coeff m) * X ^ m 0 else 0

theorem substitute_natDegree_le_totalDegree (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    (substitute_first_var f c).natDegree ≤ f.totalDegree := by
  rw [substitute_first_var_expansion]
  exact natDegree_sum_le_of_forall_le _ _ fun m hm => (substituted_monomial_natDegree_bound c _ _ _).trans (defect_le_self_pairing hm)

theorem substitute_leading_coeff (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    (substitute_first_var f c).coeff f.totalDegree = C ((leading_form f).eval c) := by
  rw [substitute_first_var_expansion, finsetSum_coeff, leading_form, eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  split_ifs with h
  · rw [← h, substituted_monomial_leading_coeff]
    simp
  · rw [coeff_eq_zero_of_natDegree_lt ((substituted_monomial_natDegree_bound c _ _ _).trans_lt
      (lt_of_le_of_ne (defect_le_self_pairing hm) h))]
    simp

theorem leading_form_nonzero {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) : leading_form f ≠ 0 := by
  have kernel_nonzero : f.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by simpa using hf)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support kernel_nonzero fun s => s.sum fun _ e => e
  have hd : m 0 + m 1 = f.totalDegree := by
    rw [← supported_on_finset_sum_eq, MvPolynomial.totalDegree, hmax]
  intro h0
  have h := congrArg (fun p => Polynomial.coeff p (m 0)) h0
  simp only [leading_form, finsetSum_coeff, coeff_zero] at h
  rw [Finset.sum_eq_single m] at h
  · exact (MvPolynomial.mem_support_iff.1 hm) (by simpa [hd] using h)
  · intro m' hm' hne'
    split_ifs with h'
    · rw [coeff_C_mul, coeff_X_pow]
      split_ifs with k_nonneg
      · refine absurd (Finsupp.ext fun i => ?_) hne'
        fin_cases i <;> simp <;> omega
      · exact mul_zero _
    · exact coeff_zero _
  · intro hm'
    exact absurd hm hm'

theorem shear_bijective (c : ℚ) :
    Function.Bijective fun z : ℚ × ℚ => (z.1 + c * z.2, z.2) := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    simp only [Prod.mk.injEq, and_true]
    linarith
  · rintro ⟨u, v⟩
    exact ⟨(u - c * v, v), by simp⟩

end valuation_pullback_relations

open Polynomial valuation_pullback_relations in
theorem eval_succ_poly : valuation_pullback_relations := by
  intro f hf
  have hd : 2 ≤ f.totalDegree := by
    by_contra h
    exact linear_polynomial_not_injective (by omega) hf.1
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    simp at hd
  have cubic_diophantine_bound_for_helper_fn : ¬ ∀ r, (leading_form f).eval r = 0 := fun h =>
    leading_form_nonzero rational_in_zmultiples_implies_zero (Polynomial.funext fun r => by simpa using h r)
  obtain ⟨c, hc⟩ := not_forall.1 cubic_diophantine_bound_for_helper_fn
  set e := (leading_form f).eval c
  have hcoeff : (C (C e⁻¹) * substitute_first_var f c).coeff f.totalDegree = 1 := by
    rw [coeff_C_mul, substitute_leading_coeff, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have total_coeff_degree : (C (C e⁻¹) * substitute_first_var f c).natDegree = f.totalDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_C_mul_le _ _).trans (substitute_natDegree_le_totalDegree f c))
      (by rw [hcoeff]; exact one_ne_zero)
  refine ⟨C (C e⁻¹) * substitute_first_var f c, ?_, total_coeff_degree ▸ hd, ?_⟩
  · rw [Monic, leadingCoeff, total_coeff_degree, hcoeff]
  · have h : ev (C (C e⁻¹) * substitute_first_var f c) = (fun w => e⁻¹ * w) ∘
        (fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f) ∘
          fun z : ℚ × ℚ => (z.1 + c * z.2, z.2) := by
      funext z
      simp [ev, substitute_first_var_eval]
    rw [h]
    exact (mulLeft_bijective₀ _ (inv_ne_zero hc)).comp (hf.comp (shear_bijective c))

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
