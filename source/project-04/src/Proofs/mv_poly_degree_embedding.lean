import Mathlib
import Proofs.ten_var_poly_valuation
import Proofs.coeff_nat_abs_sum_bounds
import Proofs.gram_matrix_null_vector

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.integer_polynomial_embedding

open MvPolynomial elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E

noncomputable section

abbrev strong_transcendental_witness : Type := MvPolynomial (Fin 10) ℚ

abbrev int_to_mv_polynomial_map : ten_var_poly →+* strong_transcendental_witness := map (Int.castRingHom ℚ)

theorem int_cast_rat_injective : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _

theorem int_to_mv_poly_injective : Function.Injective int_to_mv_polynomial_map := map_injective _ int_cast_rat_injective

theorem total_degree_preserved_integer_polynomial_embedding (p : ten_var_poly) : (int_to_mv_polynomial_map p).totalDegree = p.totalDegree := by
  unfold totalDegree; rw [support_map_of_injective _ int_cast_rat_injective]

theorem vars_preserved (p : ten_var_poly) : (int_to_mv_polynomial_map p).vars = p.vars := vars_map_of_injective _ int_cast_rat_injective

theorem irreducibility_preserved_under_map {w : Fin 10} {N : ten_var_poly} (h : is_leading_term_filtered_submodule_leading_term_transcendence w N) : is_leading_term_filtered_submodule_leading_term_transcendence w (int_to_mv_polynomial_map N) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [vars_preserved]; exact h.1.1
  · rw [total_degree_preserved_integer_polynomial_embedding, coeff_map]; exact fun h' => h.1.2 (int_cast_rat_injective (by simpa using h'))
  · rw [total_degree_preserved_integer_polynomial_embedding]; exact h.2

theorem product_degree_lower_bound (p q : strong_transcendental_witness) (hp : p ≠ 0) : q.totalDegree ≤ (p * q).totalDegree := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [totalDegree_mul_of_isDomain hp hq]; omega

theorem coprime_via_variable_absence (w : Fin 10) (N R d : strong_transcendental_witness) (hN : is_leading_term_filtered_submodule_leading_term_transcendence w N) (hR : R ≠ 0)
    (mul_inv_cancel_3 : ∀ m ∈ R.support, m w = 0) (h1 : d ∣ N) (h2 : d ∣ R) : IsUnit d := by
  obtain ⟨e, he⟩ := h1
  obtain ⟨f, hf⟩ := h2
  have valuation_bound_submodule_2 : N ≠ 0 := by
    intro h; have := hN.2; rw [h, totalDegree_zero] at this; omega
  have hd : d ≠ 0 := by rintro rfl; rw [zero_mul] at he; exact valuation_bound_submodule_2 he
  have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; exact valuation_bound_submodule_2 he
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by rintro rfl; rw [mul_zero] at hf; exact hR hf
  have h_sign_order_bounds : degreeOf w R = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_le_iff).mpr fun m hm => (mul_inv_cancel_3 m hm).le)
  have diagonal_neg_x : degreeOf w d = 0 := by rw [hf, degreeOf_mul_eq hd rational_in_zmultiples_implies_zero] at h_sign_order_bounds; omega
  have h_beta_nat_multiple : N.totalDegree ≤ degreeOf w N := by
    have hm : Finsupp.single w N.totalDegree ∈ N.support := mem_support_iff.mpr hN.1.2
    simpa using monomial_le_degreeOf w hm
  have total_coeff_degree := totalDegree_mul_of_isDomain hd he0
  rw [← he] at total_coeff_degree
  have h3 : degreeOf w N = degreeOf w e := by rw [he, degreeOf_mul_eq hd he0, diagonal_neg_x, zero_add]
  have h4 := degreeOf_le_totalDegree e w
  have moller_character_formula : d.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at moller_character_formula
  have hc : d.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at moller_character_formula; exact hd moller_character_formula
  rw [moller_character_formula]
  exact (isUnit_iff_ne_zero.mpr hc).map C

theorem rel_prime_from_integer_coprime (w : Fin 10) (z : ℕ) (hz : w.val + 1 = z) (valuation_bound_submodule index_three : ten_var_poly) (hN : is_leading_term_filtered_submodule_leading_term_transcendence w valuation_bound_submodule)
    (hc : variable_reduction_property z valuation_bound_submodule index_three) : IsRelPrime (int_to_mv_polynomial_map valuation_bound_submodule) (int_to_mv_polynomial_map index_three) := by
  obtain ⟨A, B, -, -, kernel_nonzero, fatou_component⟩ := hc
  intro d h1 h2
  refine coprime_via_variable_absence w (int_to_mv_polynomial_map valuation_bound_submodule) (int_to_mv_polynomial_map (A * valuation_bound_submodule + B * index_three)) d (irreducibility_preserved_under_map hN) ?_ ?_ h1 ?_
  · exact fun h => kernel_nonzero (int_to_mv_poly_injective (by simpa using h))
  · intro m hm
    rw [support_map_of_injective _ int_cast_rat_injective] at hm
    by_contra hmw
    have hw : w ∈ (A * valuation_bound_submodule + B * index_three).vars := (mem_vars_iff_mem_support w).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmw⟩
    have := fatou_component hw
    simp [fin_lt_prefix_10] at this; omega
  · rw [map_add, map_mul, map_mul]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

def teichmuller_product (w : Fin 10) : strong_transcendental_witness →ₐ[ℚ] strong_transcendental_witness := bind₁ (fun i => if i ≤ w then (X i : strong_transcendental_witness) else 0)

theorem proj_fixes_on_support (w : Fin 10) (p : strong_transcendental_witness) (hp : p ∈ supported ℚ {i : Fin 10 | i ≤ w}) : teichmuller_product w p = p := by
  rw [mem_supported] at hp
  have h := MvPolynomial.hom_congr_vars (f₁ := (teichmuller_product w).toRingHom) (f₂ := RingHom.id strong_transcendental_witness)
    (p₁ := p) (p₂ := p) ?_ ?_ rfl
  · simpa using h
  · ext c; simp [teichmuller_product]
  · intro i hi _
    have : i ≤ w := hp hi
    simp [teichmuller_product, this]

theorem proj_support_subset (w : Fin 10) (p : strong_transcendental_witness) : teichmuller_product w p ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
  classical
  rw [mem_supported]
  intro i hi
  have := vars_bind₁ (fun i => if i ≤ w then (X i : strong_transcendental_witness) else 0) p (Finset.mem_coe.mp hi)
  rw [Finset.mem_biUnion] at this
  obtain ⟨j, -, hj⟩ := this
  split_ifs at hj with h_nilpotent
  · rw [vars_X, Finset.mem_singleton] at hj; subst hj; exact h_nilpotent
  · simp at hj

theorem strict_lt_subset_le (w : Fin 10) : {i : Fin 10 | i < w} ⊆ {i : Fin 10 | i ≤ w} := Set.ofPred_subset_ofPred.mpr fun _ h => le_of_lt h


theorem parameterization_lemma (h_rld_existence : rational_linear_dependence_field_extension_existence_3) (w : Fin 10) (δ : ℕ) (hδ : 1024 ≤ δ) (valuation_bound_submodule index_three : ten_var_poly) (hN : is_leading_term_filtered_submodule_leading_term_transcendence w valuation_bound_submodule)
    (h_det_nonzero : valuation_bound_submodule.totalDegree ≤ δ ^ 14) (hbs : int_to_mv_polynomial_map index_three ∈ supported ℚ {i : Fin 10 | i ≤ w})
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : index_three.totalDegree ≤ δ ^ 43) (hcop : IsRelPrime (int_to_mv_polynomial_map valuation_bound_submodule) (int_to_mv_polynomial_map index_three)) :
    ∃ α β P : strong_transcendental_witness, P ≠ 0 ∧ P ∈ supported ℚ {i : Fin 10 | i < w} ∧
      α ∈ supported ℚ {i : Fin 10 | i ≤ w} ∧ β ∈ supported ℚ {i : Fin 10 | i ≤ w} ∧
      α.totalDegree ≤ δ ^ 61 ∧ β.totalDegree ≤ δ ^ 61 ∧ P.totalDegree ≤ δ ^ 61 ∧
      P = α * int_to_mv_polynomial_map valuation_bound_submodule + β * int_to_mv_polynomial_map index_three := by
  classical
  obtain ⟨h_intro_20, h_pos_n⟩ := hN
  obtain ⟨D, hD⟩ : ∃ D, valuation_bound_submodule.totalDegree = D := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = D * 12 ^ 9 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = k * δ ^ 43 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := hD ▸ h_pos_n
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have imaginary_part_inequality : 1 ≤ a := by
    rw [ha, hk]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have w_le_nine : w.val ≤ 9 := by have := w.isLt; omega
  have h_family_bound : int_to_mv_polynomial_map valuation_bound_submodule ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [mem_supported, vars_preserved]; intro i hi
    have := h_intro_20.1 (Finset.mem_coe.mp hi); simpa [fin_le_prefix] using this
  let e : (Fin w.val → Fin a) → (Fin 10 →₀ ℕ) := fun f =>
    Finsupp.equivFunOnFinite.symm (fun i => if h : i.val < w.val then ((f ⟨i.val, h⟩ : Fin a) : ℕ) else 0)
  have he : ∀ f i, e f i = if h : i.val < w.val then ((f ⟨i.val, h⟩ : Fin a) : ℕ) else 0 :=
    fun f i => by simp [e]
  have e_injective_3 : Function.Injective e := by
    intro f g hfg; funext j
    have h1 := congrArg (fun m : Fin 10 →₀ ℕ => m ⟨j.val, by omega⟩) hfg
    simp only [he, dif_pos j.isLt] at h1
    exact Fin.ext h1
  let M : (Fin w.val → Fin a) → strong_transcendental_witness := fun f => monomial (e f) 1
  have hMs : ∀ f, M f ∈ supported ℚ {i : Fin 10 | i < w} := by
    intro f; rw [mem_supported, vars_monomial one_ne_zero]
    intro i hi
    rw [Finset.mem_coe, Finsupp.mem_support_iff, he] at hi
    split_ifs at hi with h
    · exact Fin.lt_def.mpr h
    · exact absurd rfl hi
  have h_det_eq_3 : ∀ f, (M f).totalDegree ≤ 10 * a := by
    intro f
    rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ i, e f i ≤ ∑ _i : Fin 10, a := Finset.sum_le_sum fun i _ => by
            rw [he]; split_ifs
            · exact (f _).isLt.le
            · exact Nat.zero_le _
      _ = 10 * a := by simp
  let I := Fin (k + 1) × (Fin w.val → Fin a)
  let Ψ : I → strong_transcendental_witness := fun ι => M ι.2 * int_to_mv_polynomial_map index_three ^ (ι.1 : ℕ)
  have h_total_degree_bound : ∀ ι, (Ψ ι).totalDegree ≤ 11 * a := by
    intro ι
    refine (totalDegree_mul _ _).trans ?_
    have h1 := h_det_eq_3 ι.2
    have h2 : (int_to_mv_polynomial_map index_three ^ (ι.1 : ℕ)).totalDegree ≤ a := by
      refine (totalDegree_pow _ _).trans ?_
      rw [total_degree_preserved_integer_polynomial_embedding]
      exact (Nat.mul_le_mul (Nat.lt_succ_iff.mp ι.1.isLt) homogeneous_poly_eval_bound_galois_valuation_analytic_structure).trans ha.symm.le
    omega
  let Rel : Fin 10 → Polynomial strong_transcendental_witness := fun j => Polynomial.C (if j = w then int_to_mv_polynomial_map valuation_bound_submodule else X j)
  have h_val_bound_10 : ∀ j : Fin 10, w.val ≤ j.val → is_leading_term_filtered_submodule_leading_term_transcendence j ((Rel j).coeff 0) := by
    intro j _
    simp only [Rel, Polynomial.coeff_C_zero]
    split_ifs with h_nilpotent
    · subst h_nilpotent; exact irreducibility_preserved_under_map ⟨h_intro_20, h_pos_n⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [vars_X]; intro i hi; rw [Finset.mem_singleton] at hi; subst hi; simp [fin_le_prefix]
      · rw [totalDegree_X]; simp
      · rw [totalDegree_X]; exact Nat.one_pos
  have total_degree_nonneg : ∀ j : Fin 10, w.val ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ 0 * i := by
    intro j _ i hi; simp [Rel, Polynomial.coeff_C, show i ≠ 0 by omega]
  have hwu : w ∈ fin_ge_suffix (n := 10) w.val := by simp [fin_ge_suffix]
  have H_product_rule : ∏ j ∈ fin_ge_suffix (n := 10) w.val, ((Rel j).coeff 0).totalDegree = D := by
    rw [Finset.prod_eq_single w]
    · simp [Rel, total_degree_preserved_integer_polynomial_embedding, hD]
    · intro j _ h_nilpotent; simp [Rel, h_nilpotent, totalDegree_X]
    · intro h; exact absurd hwu h
  have hcard : Fintype.card I = (k + 1) * a ^ w.val := by
    simp [I, Fintype.card_prod]
  have h_factorization_11 : 1 * (∏ j ∈ fin_ge_suffix (n := 10) w.val, ((Rel j).coeff 0).totalDegree) *
      (11 * a + 0 * 1 + 1) ^ w.val < Fintype.card I := by
    rw [H_product_rule, hcard]
    have h1 : (11 * a + 0 * 1 + 1) ^ w.val ≤ 12 ^ 9 * a ^ w.val := by
      calc (11 * a + 0 * 1 + 1) ^ w.val ≤ (12 * a) ^ w.val := Nat.pow_le_pow_left (by omega) _
        _ = 12 ^ w.val * a ^ w.val := mul_pow _ _ _
        _ ≤ 12 ^ 9 * a ^ w.val := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) w_le_nine)
    have h2 : 0 < a ^ w.val := pow_pos (by omega) _
    calc 1 * D * (11 * a + 0 * 1 + 1) ^ w.val ≤ D * (12 ^ 9 * a ^ w.val) := by
          rw [one_mul]; exact Nat.mul_le_mul_left _ h1
      _ = k * a ^ w.val := by rw [hk]; ring
      _ < (k + 1) * a ^ w.val := by rw [add_mul, one_mul]; omega
  obtain ⟨v, cons_le_sum_pairs, A, -, hA⟩ := h_rld_existence 10 w.val 1 0 (11 * a) Rel I Ψ h_val_bound_10 total_degree_nonneg h_total_degree_bound h_factorization_11
  have h_poly_coeff_nonneg := hA 0 Nat.one_pos
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff, Rel,
    Polynomial.coeff_mul_C] at h_poly_coeff_nonneg
  have h_s_exists : (∑ ι, v ι • Ψ ι) ∈ supported ℚ {i : Fin 10 | i ≤ w} :=
    Subalgebra.sum_mem _ fun ι _ => Subalgebra.smul_mem _ (Subalgebra.mul_mem _
      (supported_mono (strict_lt_subset_le w) (hMs _)) (Subalgebra.pow_mem _ hbs _)) _
  have hS : (∑ ι, v ι • Ψ ι) = teichmuller_product w ((A w).coeff 0) * int_to_mv_polynomial_map valuation_bound_submodule := by
    have h1 := congrArg (teichmuller_product w) (sub_eq_zero.mp h_poly_coeff_nonneg)
    rw [proj_fixes_on_support w _ h_s_exists, map_sum] at h1
    rw [h1, Finset.sum_eq_single w]
    · simp [proj_fixes_on_support w _ h_family_bound]
    · intro j hj h_nilpotent
      have hj' : ¬ j ≤ w := by
        intro hle; apply h_nilpotent; simp [fin_ge_suffix] at hj; exact Fin.ext (by have := Fin.le_def.mp hle; omega)
      simp [h_nilpotent, teichmuller_product, hj']
    · intro h; exact absurd hwu h
  let mv_poly_8_vars : Polynomial strong_transcendental_witness := ∑ ι : I, Polynomial.monomial (ι.1 : ℕ) (v ι • M ι.2)
  have eval_eq_sum_2 : mv_poly_8_vars.eval (int_to_mv_polynomial_map index_three) = ∑ ι, v ι • Ψ ι := by
    simp only [mv_poly_8_vars, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Ψ, smul_mul_assoc]
  have coeff_sum_eq_x : ∀ j, mv_poly_8_vars.coeff j = ∑ ι : I, if (ι.1 : ℕ) = j then v ι • M ι.2 else 0 := by
    intro j; simp only [mv_poly_8_vars, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  have h_coeff_supported : ∀ j, mv_poly_8_vars.coeff j ∈ supported ℚ {i : Fin 10 | i < w} := by
    intro j; rw [coeff_sum_eq_x]
    exact Subalgebra.sum_mem _ fun ι _ => by
      split_ifs
      · exact Subalgebra.smul_mem _ (hMs _) _
      · exact Subalgebra.zero_mem _
  have coeff_degree_bound : ∀ j, (mv_poly_8_vars.coeff j).totalDegree ≤ 10 * a := by
    intro j; rw [coeff_sum_eq_x]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ => ?_)
    split_ifs
    · exact (totalDegree_smul_le _ _).trans (h_det_eq_3 _)
    · simp
  have hermitian_struct_ne_zero : mv_poly_8_vars ≠ 0 := by
    obtain ⟨h_coeff_8, dual_alg_hom⟩ := Function.ne_iff.mp cons_le_sum_pairs
    intro hP
    have h1 : (mv_poly_8_vars.coeff (h_coeff_8.1 : ℕ)).coeff (e h_coeff_8.2) = v h_coeff_8 := by
      rw [coeff_sum_eq_x, coeff_sum, Finset.sum_eq_single h_coeff_8]
      · simp [M, coeff_monomial]
      · intro ι _ kernel_nonzero
        split_ifs with h
        · rw [coeff_smul, coeff_monomial, if_neg, smul_zero]
          intro e2_intertwining; exact kernel_nonzero (Prod.ext (Fin.ext h) (e_injective_3 e2_intertwining))
        · simp
      · simp
    rw [hP] at h1; simp at h1; exact dual_alg_hom h1.symm
  obtain ⟨Q, hQ, image_bound_2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd mv_poly_8_vars hermitian_struct_ne_zero 0
  simp only [map_zero, sub_zero] at hQ image_bound_2
  obtain ⟨r, hr⟩ : ∃ r, Polynomial.rootMultiplicity 0 mv_poly_8_vars = r := ⟨_, rfl⟩
  rw [hr] at hQ
  have one_minus_eps_commutes_with_ad : ∀ j, Q.coeff j = mv_poly_8_vars.coeff (j + r) := fun j => by rw [hQ, Polynomial.coeff_X_pow_mul]
  have hP0 : Q.coeff 0 ≠ 0 := fun h => image_bound_2 (Polynomial.X_dvd_iff.mpr h)
  have hPs : Q.coeff 0 ∈ supported ℚ {i : Fin 10 | i < w} := by rw [one_minus_eps_commutes_with_ad]; exact h_coeff_supported _
  have h_divides : (Q.coeff 0).totalDegree ≤ 10 * a := by rw [one_minus_eps_commutes_with_ad]; exact coeff_degree_bound _
  have hYE : Q.eval (int_to_mv_polynomial_map index_three) = Q.divX.eval (int_to_mv_polynomial_map index_three) * int_to_mv_polynomial_map index_three + Q.coeff 0 := by
    have := congrArg (Polynomial.eval (int_to_mv_polynomial_map index_three)) (Polynomial.divX_mul_X_add Q)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at this
    exact this.symm
  have quadratic_form_decomp : (∑ ι, v ι • Ψ ι) = int_to_mv_polynomial_map index_three ^ r * Q.eval (int_to_mv_polynomial_map index_three) := by
    rw [← eval_eq_sum_2, hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have h_ne_zero_6 : int_to_mv_polynomial_map valuation_bound_submodule ≠ 0 := fun h => by
    have := congrArg totalDegree h; rw [total_degree_preserved_integer_polynomial_embedding, totalDegree_zero] at this; omega
  have int_to_mv_map_ne_zero : int_to_mv_polynomial_map index_three ≠ 0 := by
    intro h
    rw [h] at hcop
    obtain ⟨u, hu'⟩ := (isRelPrime_zero_right.mp hcop).exists_right_inv
    have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu'; exact zero_ne_one hu'
    have := totalDegree_mul_of_isDomain h_ne_zero_6 hu0
    rw [hu', totalDegree_one, total_degree_preserved_integer_polynomial_embedding] at this
    omega
  have hdvd : int_to_mv_polynomial_map valuation_bound_submodule ∣ int_to_mv_polynomial_map index_three ^ r * Q.eval (int_to_mv_polynomial_map index_three) := ⟨teichmuller_product w ((A w).coeff 0), by rw [← quadratic_form_decomp, hS, mul_comm]⟩
  obtain ⟨α0, hα0⟩ := (hcop.pow_right (n := r)).dvd_of_dvd_mul_left hdvd
  have hQs : ∀ j, Q.coeff j ∈ supported ℚ {i : Fin 10 | i ≤ w} := fun j => by
    rw [one_minus_eps_commutes_with_ad]; exact supported_mono (strict_lt_subset_le w) (h_coeff_supported _)
  have h_im_symm : Q.eval (int_to_mv_polynomial_map index_three) ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [Polynomial.eval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hQs j) (Subalgebra.pow_mem _ hbs _)
  have h_trans_4 : Q.divX.eval (int_to_mv_polynomial_map index_three) ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [Polynomial.eval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _
      (by rw [Polynomial.coeff_divX]; exact hQs _) (Subalgebra.pow_mem _ hbs _)
  have alpha0_in_support : α0 ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    have h1 : int_to_mv_polynomial_map valuation_bound_submodule * teichmuller_product w α0 = int_to_mv_polynomial_map valuation_bound_submodule * α0 := by
      have := congrArg (teichmuller_product w) hα0
      rw [map_mul, proj_fixes_on_support w _ h_family_bound, proj_fixes_on_support w _ h_im_symm] at this
      rw [← this, hα0]
    rw [← mul_left_cancel₀ h_ne_zero_6 h1]; exact proj_support_subset w α0
  have hSd : (∑ ι, v ι • Ψ ι).totalDegree ≤ 11 * a :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ => (totalDegree_smul_le _ _).trans (h_total_degree_bound ι))
  have h_diff_at_7 : (Q.eval (int_to_mv_polynomial_map index_three)).totalDegree ≤ 11 * a := by
    have := product_degree_lower_bound (int_to_mv_polynomial_map index_three ^ r) (Q.eval (int_to_mv_polynomial_map index_three)) (pow_ne_zero _ int_to_mv_map_ne_zero); rw [← quadratic_form_decomp] at this; omega
  have h_degree_bound_42 : α0.totalDegree ≤ 11 * a := by
    have := product_degree_lower_bound (int_to_mv_polynomial_map valuation_bound_submodule) α0 h_ne_zero_6; rw [← hα0] at this; omega
  have disc_formula : (Q.divX.eval (int_to_mv_polynomial_map index_three)).totalDegree ≤ 11 * a := by
    have h1 := product_degree_lower_bound (int_to_mv_polynomial_map index_three) (Q.divX.eval (int_to_mv_polynomial_map index_three)) int_to_mv_map_ne_zero
    have h2 : int_to_mv_polynomial_map index_three * Q.divX.eval (int_to_mv_polynomial_map index_three) = Q.eval (int_to_mv_polynomial_map index_three) - Q.coeff 0 := by rw [hYE]; ring
    rw [h2] at h1
    exact h1.trans ((totalDegree_sub _ _).trans (max_le h_diff_at_7 (by omega)))
  have h_q_pow_le_t_2 : 11 * a ≤ δ ^ 61 := by
    have h4 : 11 * 12 ^ 9 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    have h_norm_bound_9 : D ≤ δ ^ 14 := hD ▸ h_det_nonzero
    calc 11 * a = 11 * 12 ^ 9 * (D * δ ^ 43) := by rw [ha, hk]; ring
      _ ≤ δ ^ 4 * (δ ^ 14 * δ ^ 43) := Nat.mul_le_mul h4 (Nat.mul_le_mul_right _ h_norm_bound_9)
      _ = δ ^ 61 := by ring
  refine ⟨α0, -Q.divX.eval (int_to_mv_polynomial_map index_three), Q.coeff 0, hP0, hPs, alpha0_in_support, neg_mem h_trans_4, by omega,
    by rw [totalDegree_neg]; omega, by omega, ?_⟩
  linear_combination hα0 - hYE


def to_int_finsupp (f : ten_var_poly) : (Fin 10 →₀ ℕ) →₀ ℤ :=
  Finsupp.onFinset f.support (fun m => f.coeff m) (fun _ h => mem_support_iff.mpr h)

theorem to_int_finsupp_coeff (f : ten_var_poly) (m : Fin 10 →₀ ℕ) : to_int_finsupp f m = f.coeff m := rfl

theorem to_int_finsupp_height_eq (f : ten_var_poly) : finsupp_l1_norm (to_int_finsupp f) = mv_polynomial_l1_norm_height_bounds_and_derivations f := by
  classical
  unfold finsupp_l1_norm mv_polynomial_l1_norm_height_bounds_and_derivations
  have : (to_int_finsupp f).support = f.support := by
    ext m; rw [Finsupp.mem_support_iff, to_int_finsupp_coeff, mem_support_iff]
  rw [this]; rfl

theorem rational_linear_dependence_to_integer {T : Type} [Fintype T] (Φ : T → ten_var_poly) (c : T → ℚ) (t₀ : T) (h : ℕ)
    (hΦ : ∀ t, mv_polynomial_l1_norm_height_bounds_and_derivations (Φ t) ≤ 2 ^ h) (hc : c t₀ ≠ 0) (hrel : ∑ t, c t • int_to_mv_polynomial_map (Φ t) = 0) :
    ∃ d : T → ℤ, d t₀ ≠ 0 ∧ (∀ t, |d t| ≤ 2 ^ (Fintype.card T * (2 * h + Fintype.card T))) ∧
      ∑ t, d t • Φ t = 0 := by
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  obtain ⟨v, cons_le_sum_pairs, hvb, h_null_vector⟩ := elliptic_torsion_conjecture.G.integer_null_vector_existence_main (Fin 10 →₀ ℕ) (Fintype.card T) h
    (fun i => to_int_finsupp (Φ (e i))) (e.symm t₀) (fun i => by rw [to_int_finsupp_height_eq]; exact hΦ _)
    ⟨fun i => c (e i), by simpa using hc, fun x => by
      have := congrArg (fun q : strong_transcendental_witness => q.coeff x) hrel
      simp only [coeff_sum, coeff_smul, coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul] at this
      rw [← e.sum_comp] at this
      simpa [to_int_finsupp_coeff] using this⟩
  refine ⟨fun t => v (e.symm t), cons_le_sum_pairs, fun t => hvb _, ?_⟩
  ext x
  have := h_null_vector x
  rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ← e.sum_comp]
  simp only [coeff_smul, Equiv.symm_apply_apply, smul_eq_mul]
  simpa only [to_int_finsupp_coeff] using this

theorem sum_monomial_support_subset (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) :
    (∑ m : s, monomial m.1 (g m) : ten_var_poly).support ⊆ s := by
  classical
  intro x hx
  have := support_sum hx
  rw [Finset.mem_biUnion] at this
  obtain ⟨m, -, hm⟩ := this
  have := support_monomial_subset hm
  rw [Finset.mem_singleton] at this; subst this; exact m.2

theorem sum_monomial_height_bound (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (B : ℕ) (hg : ∀ m, |g m| ≤ B) :
    mv_polynomial_l1_norm_height_bounds_and_derivations (∑ m : s, monomial m.1 (g m) : ten_var_poly) ≤ s.card * B := by
  refine (elliptic_curve_lattice_period.nat_abs_sum_finset_sum_le_polynomial_coefficient_nat_abs_sum _ _).trans ?_
  simp only [elliptic_curve_lattice_period.nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum]
  calc ∑ m : s, (g m).natAbs ≤ ∑ _m : s, B := Finset.sum_le_sum fun m _ => by
          have h := hg m; rw [← Int.natCast_natAbs] at h; exact_mod_cast h
    _ = s.card * B := by simp

theorem sum_monomial_coeff_extract (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (x : Fin 10 →₀ ℕ) (hx : x ∈ s) :
    (∑ m : s, monomial m.1 (g m) : ten_var_poly).coeff x = g ⟨x, hx⟩ := by
  classical
  rw [coeff_sum, Finset.sum_eq_single ⟨x, hx⟩]
  · simp [coeff_monomial]
  · intro m _ hm; rw [coeff_monomial, if_neg]; intro h; exact hm (Subtype.ext h)
  · simp

theorem support_subset_total_degree_le (p : ten_var_poly) (q : strong_transcendental_witness) (h : p.support ⊆ q.support) : p.totalDegree ≤ q.totalDegree := by
  unfold totalDegree; exact Finset.sup_mono h

theorem support_subset_vars_le (p : ten_var_poly) (q : strong_transcendental_witness) (h : p.support ⊆ q.support) : p.vars ⊆ q.vars := by
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨d, hd, fiber_product_construction⟩ := hi
  exact ⟨d, h hd, fiber_product_construction⟩

theorem gheight_support_bound (p : strong_transcendental_witness) (Dg : ℕ) (hp : p.totalDegree ≤ Dg) : p.support.card ≤ (Dg + 1) ^ 10 := by
  classical
  have := Finset.card_le_card_of_injOn (s := p.support) (t := Fintype.piFinset fun _ : Fin 10 => Finset.range (Dg + 1))
    (fun m : Fin 10 →₀ ℕ => (⇑m : Fin 10 → ℕ)) ?_ ?_
  · simpa [Fintype.card_piFinset] using this
  · intro m hm
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have := (monomial_le_degreeOf i (Finset.mem_coe.mp hm)).trans (degreeOf_le_totalDegree p i)
    show m i < Dg + 1
    omega
  · intro m _ m' _ h; exact DFunLike.coe_injective h

theorem sum_extend_embedding (p : strong_transcendental_witness) : ∑ m : p.support, p.coeff m.1 • monomial m.1 (1 : ℚ) = p := by
  calc ∑ m : p.support, p.coeff m.1 • monomial m.1 (1 : ℚ)
      = ∑ m ∈ p.support, p.coeff m • monomial m (1 : ℚ) :=
        Finset.sum_coe_sort _ (fun m => p.coeff m • monomial m (1 : ℚ))
    _ = p := by simp only [smul_monomial, smul_eq_mul, mul_one]; exact (as_sum p).symm

theorem integer_relation_height_bound_integer_polynomial_embedding (α β P : strong_transcendental_witness) (valuation_bound_submodule index_three : ten_var_poly) (h : ℕ) (hP0 : P ≠ 0)
    (hrel : P = α * int_to_mv_polynomial_map valuation_bound_submodule + β * int_to_mv_polynomial_map index_three) (hN : mv_polynomial_l1_norm_height_bounds_and_derivations valuation_bound_submodule ≤ 2 ^ h) (hb : mv_polynomial_l1_norm_height_bounds_and_derivations index_three ≤ 2 ^ h) :
    ∃ αi βi Pi : ten_var_poly, Pi ≠ 0 ∧ αi.support ⊆ α.support ∧ βi.support ⊆ β.support ∧
      Pi.support ⊆ P.support ∧ Pi = αi * valuation_bound_submodule + βi * index_three ∧
      ∀ n, α.support.card + β.support.card + P.support.card ≤ n →
        mv_polynomial_l1_norm_height_bounds_and_derivations αi ≤ n * 2 ^ (n * (2 * h + n)) ∧ mv_polynomial_l1_norm_height_bounds_and_derivations βi ≤ n * 2 ^ (n * (2 * h + n)) ∧
        mv_polynomial_l1_norm_height_bounds_and_derivations Pi ≤ n * 2 ^ (n * (2 * h + n)) := by
  classical
  obtain ⟨mu_is_nonzero, hμ0⟩ := ne_zero_iff.mp hP0
  have h_in_support_2 : mu_is_nonzero ∈ P.support := mem_support_iff.mpr hμ0
  let T := α.support ⊕ (β.support ⊕ P.support)
  let Φ : T → ten_var_poly := Sum.elim (fun m => monomial m.1 1 * valuation_bound_submodule)
    (Sum.elim (fun m => monomial m.1 1 * index_three) (fun m => monomial m.1 (-1)))
  let c : T → ℚ := Sum.elim (fun m => α.coeff m.1) (Sum.elim (fun m => β.coeff m.1) (fun m => P.coeff m.1))
  have hΦ : ∀ t, mv_polynomial_l1_norm_height_bounds_and_derivations (Φ t) ≤ 2 ^ h := by
    rintro (m | m | m)
    · exact (elliptic_curve_lattice_period.valuation_mul_le_polynomial_height_bounds_7 _ _).trans (by rw [elliptic_curve_lattice_period.nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum]; simpa using hN)
    · exact (elliptic_curve_lattice_period.valuation_mul_le_polynomial_height_bounds_7 _ _).trans (by rw [elliptic_curve_lattice_period.nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum]; simpa using hb)
    · simp only [Φ, Sum.elim_inr, elliptic_curve_lattice_period.nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum]; exact Nat.one_le_two_pow
  have e1 : ∀ (p : strong_transcendental_witness) (f : ten_var_poly), ∑ m : p.support, p.coeff m.1 • int_to_mv_polynomial_map (monomial m.1 1 * f) = p * int_to_mv_polynomial_map f := by
    intro p f
    simp only [map_mul, map_monomial, map_one]
    simp only [← smul_mul_assoc]
    rw [← Finset.sum_mul, sum_extend_embedding]
  have eval_rename_sum_inr_eq_aeval_map : ∑ m : P.support, P.coeff m.1 • int_to_mv_polynomial_map (monomial m.1 (-1)) = -P := by
    simp only [map_monomial, map_neg, map_one, smul_neg, Finset.sum_neg_distrib]
    rw [sum_extend_embedding]
  have h_alg_extension_eq : ∑ t, c t • int_to_mv_polynomial_map (Φ t) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Φ, c, Sum.elim_inl, Sum.elim_inr]
    rw [e1, e1, eval_rename_sum_inr_eq_aeval_map, hrel]; ring
  let t₀ : T := Sum.inr (Sum.inr ⟨mu_is_nonzero, h_in_support_2⟩)
  obtain ⟨d, moller_character_formula, hdb, integer_relation⟩ := rational_linear_dependence_to_integer Φ c t₀ h hΦ hμ0 h_alg_extension_eq
  let αi : ten_var_poly := ∑ m : α.support, monomial m.1 (d (Sum.inl m))
  let βi : ten_var_poly := ∑ m : β.support, monomial m.1 (d (Sum.inr (Sum.inl m)))
  let Pi : ten_var_poly := ∑ m : P.support, monomial m.1 (d (Sum.inr (Sum.inr m)))
  have f1 : ∀ (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (f : ten_var_poly),
      ∑ m : s, g m • (monomial m.1 1 * f) = (∑ m : s, monomial m.1 (g m)) * f := by
    intro s g f
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  have parametric_hypotheses_imply_cardinality_bound : ∑ m : P.support, d (Sum.inr (Sum.inr m)) • (monomial m.1 (-1) : ten_var_poly) = -Pi := by
    simp only [Pi, map_neg, smul_neg, Finset.sum_neg_distrib, smul_monomial, smul_eq_mul, mul_one]
  have h_pi_decomposition : Pi = αi * valuation_bound_submodule + βi * index_three := by
    have := integer_relation
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simp only [Φ, Sum.elim_inl, Sum.elim_inr] at this
    rw [f1, f1, parametric_hypotheses_imply_cardinality_bound] at this
    linear_combination -this
  have h_pi_ne_zero : Pi ≠ 0 := by
    intro h0
    have := sum_monomial_coeff_extract P.support (fun m => d (Sum.inr (Sum.inr m))) mu_is_nonzero h_in_support_2
    rw [show (∑ m : P.support, monomial m.1 (d (Sum.inr (Sum.inr m))) : ten_var_poly) = Pi from rfl, h0,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact moller_character_formula this.symm
  refine ⟨αi, βi, Pi, h_pi_ne_zero, sum_monomial_support_subset _ _, sum_monomial_support_subset _ _, sum_monomial_support_subset _ _, h_pi_decomposition, ?_⟩
  intro n hn
  have h_case : Fintype.card T = α.support.card + β.support.card + P.support.card := by
    simp [T, Fintype.card_sum, add_assoc]
  have h_weight_le_w : ∀ t, |d t| ≤ ((2 ^ (n * (2 * h + n)) : ℕ) : ℤ) := by
    intro t
    refine (hdb t).trans ?_
    have : Fintype.card T * (2 * h + Fintype.card T) ≤ n * (2 * h + n) := by
      rw [h_case]; exact Nat.mul_le_mul hn (by omega)
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) this
  refine ⟨?_, ?_, ?_⟩
  · exact (sum_monomial_height_bound _ _ _ fun m => h_weight_le_w _).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (sum_monomial_height_bound _ _ _ fun m => h_weight_le_w _).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (sum_monomial_height_bound _ _ _ fun m => h_weight_le_w _).trans (Nat.mul_le_mul_right _ (by omega))

theorem exponential_bound_n_delta (δ n : ℕ) (hδ : 1024 ≤ δ) (hn : n ≤ 3 * (δ ^ 61 + 1) ^ 10) :
    n * 2 ^ (n * (2 * δ ^ 892 + n)) ≤ 2 ^ (δ ^ 1530) := by
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have hN : n ≤ δ ^ 612 := by
    have h1 : δ ^ 61 + 1 ≤ 2 * δ ^ 61 := by have := Nat.one_le_pow 61 δ hδ1; omega
    have h2 : 3 * 2 ^ 10 ≤ δ ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 2)
    calc n ≤ 3 * (2 * δ ^ 61) ^ 10 := hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _))
      _ = 3 * 2 ^ 10 * δ ^ 610 := by ring
      _ ≤ δ ^ 2 * δ ^ 610 := Nat.mul_le_mul_right _ h2
      _ = δ ^ 612 := by ring
  have h3 : 2 * δ ^ 892 + n + 1 ≤ δ ^ 893 := by
    have a1 : δ ^ 612 ≤ δ ^ 892 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a2 := Nat.one_le_pow 892 δ hδ1
    have a3 : δ ^ 892 * 4 ≤ δ ^ 893 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have h4 : n * (2 * δ ^ 892 + n + 1) ≤ δ ^ 1530 :=
    calc n * (2 * δ ^ 892 + n + 1) ≤ δ ^ 612 * δ ^ 893 := Nat.mul_le_mul hN h3
      _ = δ ^ 1505 := by ring
      _ ≤ δ ^ 1530 := Nat.pow_le_pow_right hδ1 (by norm_num)
  calc n * 2 ^ (n * (2 * δ ^ 892 + n)) ≤ 2 ^ n * 2 ^ (n * (2 * δ ^ 892 + n)) :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := n)).le
    _ = 2 ^ (n * (2 * δ ^ 892 + n + 1)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (δ ^ 1530) := Nat.pow_le_pow_right (by norm_num) h4

theorem x_le_two_pow_delta_892 (δ : ℕ) (hδ : 1024 ≤ δ) (x : ℕ) (hx : x ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) :
    x ≤ 2 ^ (δ ^ 892) := by
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have h1 : δ ^ 14 + 2 ≤ 2 ^ (δ ^ 15) := by
    have a : δ ^ 14 + 2 ≤ δ ^ 15 := by
      have := Nat.one_le_pow 14 δ hδ1
      have b : δ ^ 14 * 1024 ≤ δ ^ 15 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hδ
      omega
    exact a.trans (Nat.lt_two_pow_self (n := δ ^ 15)).le
  have h2 : (δ ^ 14 + 2) ^ (δ ^ 14) ≤ 2 ^ (δ ^ 29) := by
    calc (δ ^ 14 + 2) ^ (δ ^ 14) ≤ (2 ^ (δ ^ 15)) ^ (δ ^ 14) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (δ ^ 29) := by rw [← pow_mul, ← pow_add]
  have h3 : δ ^ 312 + δ ^ 29 ≤ δ ^ 892 := by
    have a1 : δ ^ 29 ≤ δ ^ 312 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a2 : δ ^ 313 ≤ δ ^ 892 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a3 : δ ^ 312 * 2 ≤ δ ^ 313 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  calc x ≤ 2 ^ (δ ^ 312) * 2 ^ (δ ^ 29) := hx.trans (Nat.mul_le_mul_left _ h2)
    _ = 2 ^ (δ ^ 312 + δ ^ 29) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (δ ^ 892) := Nat.pow_le_pow_right (by norm_num) h3

end

end elliptic_torsion_conjecture.X.integer_polynomial_embedding

namespace elliptic_torsion_conjecture.X

open MvPolynomial elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E elliptic_torsion_conjecture.X.integer_polynomial_embedding

theorem rational_dependence_implies_place_wise_height_bound (h_rld_existence : rational_linear_dependence_field_extension_existence_3) : place_wise_height_bound := by
  intro z δ w hz hδ valuation_bound_submodule index_three hN h_det_nonzero h_n_inl hbv homogeneous_poly_eval_bound_galois_valuation_analytic_structure number_field_height_bound_main hc
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have hbs : int_to_mv_polynomial_map index_three ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [mem_supported, vars_preserved]; intro i hi
    have := hbv (Finset.mem_coe.mp hi); simp [fin_lt_prefix_10] at this
    show i ≤ w; rw [Fin.le_def]; omega
  obtain ⟨α, β, P, hP0, hPs, alpha_shift_formula, h_graded_ring_cond, h_alpha_snd_2, h_le_min, h_divides, hrel⟩ :=
    parameterization_lemma h_rld_existence w δ hδ valuation_bound_submodule index_three hN h_det_nonzero hbs homogeneous_poly_eval_bound_galois_valuation_analytic_structure (rel_prime_from_integer_coprime w z hz valuation_bound_submodule index_three hN hc)
  obtain ⟨αi, βi, Pi, h_pi_ne_zero, h_remaining_6, h_alpha_beta, h_remaining_26, h_pi_decomposition, hnorm⟩ :=
    integer_relation_height_bound_integer_polynomial_embedding α β P valuation_bound_submodule index_three (δ ^ 892) hP0 hrel (x_le_two_pow_delta_892 δ hδ _ h_n_inl) number_field_height_bound_main
  have c1 := gheight_support_bound α _ h_alpha_snd_2
  have c2 := gheight_support_bound β _ h_le_min
  have matrix_divisibility_implies_subspace_preservation := gheight_support_bound P _ h_divides
  obtain ⟨h1, h2, h3⟩ := hnorm _ le_rfl
  have hB := exponential_bound_n_delta δ (α.support.card + β.support.card + P.support.card) hδ (by omega)
  have h_lambda_shrink : δ ^ 61 ≤ δ ^ 62 := Nat.pow_le_pow_right hδ1 (by norm_num)
  have global_presentation_existence_conjecture_trivial : ∀ (p : ten_var_poly) (q : strong_transcendental_witness), p.support ⊆ q.support → q ∈ supported ℚ {i : Fin 10 | i ≤ w} →
      p.vars ⊆ fin_lt_prefix_10 z := by
    intro p q hpq hq i hi
    have := mem_supported.mp hq (Finset.mem_coe.mpr (support_subset_vars_le p q hpq hi))
    have := Fin.le_def.mp this
    simp [fin_lt_prefix_10]; omega
  refine ⟨αi, βi, ?_⟩
  rw [← h_pi_decomposition]
  refine ⟨global_presentation_existence_conjecture_trivial αi α h_remaining_6 alpha_shift_formula, global_presentation_existence_conjecture_trivial βi β h_alpha_beta h_graded_ring_cond, h_pi_ne_zero, ?_, ?_, ?_, ?_, h1.trans hB, h2.trans hB,
    h3.trans hB⟩
  · intro i hi
    have := mem_supported.mp hPs (Finset.mem_coe.mpr (support_subset_vars_le Pi P h_remaining_26 hi))
    have := Fin.lt_def.mp this
    simp [fin_lt_prefix_10]; omega
  · exact (support_subset_total_degree_le αi α h_remaining_6).trans (h_alpha_snd_2.trans h_lambda_shrink)
  · exact (support_subset_total_degree_le βi β h_alpha_beta).trans (h_le_min.trans h_lambda_shrink)
  · exact (support_subset_total_degree_le Pi P h_remaining_26).trans (h_divides.trans h_lambda_shrink)

end elliptic_torsion_conjecture.X
