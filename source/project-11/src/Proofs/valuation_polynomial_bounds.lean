import Proofs.bivariate_poly_homogenization

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module bounded_height_framework.D
open scoped WithZero

section Helpers

variable {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω]

private lemma algebra_map_valuation_bounded (v : theory_with_continuous_lub Ω) (c : algebraic_closure_Q_galois_stabilizer_arithmetic) : v.1 (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (v.2.2 c hc).le

private lemma valuation_le_one_on_polynomial_eval (v : theory_with_continuous_lub Ω) {z : Ω} (hz : v.1 z ≤ 1) (q : algebraic_closure_Q_galois_stabilizer_arithmetic[X]) :
    v.1 (aeval z q) ≤ 1 := by
  refine Polynomial.induction_on q (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · simpa using algebra_map_valuation_bounded v a
  · rw [map_add]; exact v.1.map_add_le hp hq
  · rw [pow_succ, ← mul_assoc, map_mul, map_mul, aeval_X]
    exact mul_le_one' h hz

private lemma polynomial_factorization_at_point (q : algebraic_closure_Q_galois_stabilizer_arithmetic[X]) (e : algebraic_closure_Q_galois_stabilizer_arithmetic) (z : Ω) :
    ∃ q' : algebraic_closure_Q_galois_stabilizer_arithmetic[X], aeval z q - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (q.eval e) =
        (z - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω e) * aeval z q' := by
  refine ⟨(q - C (q.eval e)) /ₘ (X - C e), ?_⟩
  have h := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr
      (show IsRoot (q - C (q.eval e)) e by simp))
  simp only [map_mul, map_sub, aeval_X, aeval_C] at h
  exact h.symm

private lemma bivariate_aeval_decomposition (F : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic) (x y : Ω) :
    MvPolynomial.aeval ![x, y] F = (mv_to_univariate_eval_height_bound_transcendence F).eval₂ (aeval x).toRingHom y := by
  rw [mv_to_univariate_eval_height_bound_transcendence, ← Polynomial.coe_eval₂RingHom, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  congr 1
  · ext c; simp
  · funext i; fin_cases i <;> simp

private lemma polynomial_root_product_formula_house_gauss_norm_bounds (p : algebraic_closure_Q_galois_stabilizer_arithmetic[X]) (z : Ω) :
    aeval z p = algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω p.leadingCoeff * (p.roots.map fun r =>
        z - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω r).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := p) IsAlgClosed.card_roots_eq_natDegree]
  simp [map_multiset_prod, Multiset.map_map]

private lemma bivariate_polynomial_factorization_house_gauss_norm_bounds (P : algebraic_closure_Q_galois_stabilizer_arithmetic[X][X]) (e : algebraic_closure_Q_galois_stabilizer_arithmetic) (x y : Ω) :
    ∃ h ∈ Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic ({x, y} : Set Ω), P.eval₂ (aeval x).toRingHom y -
      aeval y (P.map (evalRingHom e)) = (x - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω e) * h := by
  choose q hq using fun j => polynomial_factorization_at_point (P.coeff j) e x
  have hx : x ∈ Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
  have hy : y ∈ Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
  refine ⟨∑ j ∈ Finset.range (P.natDegree + 1), aeval x (q j) * y ^ j,
    Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ hy _), ?_⟩
  · rw [← Polynomial.aeval_subalgebra_coe (q j) _ ⟨x, hx⟩]; exact Subtype.property _
  · rw [aeval_def, eval₂_map, eval₂_eq_sum_range, eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
        coe_evalRingHom]
    rw [← sub_mul, hq j, mul_assoc]

private lemma with_zero_exp_characterization {t : ℤᵐ⁰} (ht : t ≠ 0) (h1 : t ≤ 1) : ∃ n : ℕ, t =
    WithZero.exp (-(n : ℤ)) := by
  have hl : WithZero.log t ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log ht]; simpa using h1
  exact ⟨(-WithZero.log t).toNat, by
      rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log ht]⟩

end Helpers

theorem valuation_equality_exp_neg_one {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω]
    (F : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic) (x y : Ω)
    (e : algebraic_closure_Q_galois_stabilizer_arithmetic) (hgen : algebraic_closure_Q_galois_stabilizer_arithmetic⟮x, y⟯ = ⊤) (hF : MvPolynomial.aeval ![x, y] F = 0)
    (hlead : (mv_to_univariate_eval_height_bound_transcendence F).leadingCoeff.eval e ≠ 0) (hsep : ((mv_to_univariate_eval_height_bound_transcendence F).map (evalRingHom e)).Separable)
    (v : theory_with_continuous_lub Ω) (boolean_component_weight : v.1 (x - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω e) < 1) :
    v.1 (x - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω e) = WithZero.exp (-1 : ℤ) := by
  classical
  set u := x - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω e with h_u_exists
  set A := Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic ({x, y} : Set Ω) with set_a_def
  have hxA : x ∈ A := Algebra.subset_adjoin (by simp)
  have hyA : y ∈ A := Algebra.subset_adjoin (by simp)
  have hermitian_matrix_eq : ∀ c : algebraic_closure_Q_galois_stabilizer_arithmetic, algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω c ∈ A := fun c => Subalgebra.algebraMap_mem A c
  have hvc : ∀ c : algebraic_closure_Q_galois_stabilizer_arithmetic, c ≠ 0 → v.1 (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω c) = 1 := v.2.2
  have val_le_one : ∀ c : algebraic_closure_Q_galois_stabilizer_arithmetic, v.1 (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω c) ≤ 1 := algebra_map_valuation_bounded v
  have hvx : v.1 x ≤ 1 := by
    have : x = algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω e + u := by rw [h_u_exists]; ring
    rw [this]; exact v.1.map_add_le (val_le_one e) boolean_component_weight.le
  set P := mv_to_univariate_eval_height_bound_transcendence F with hP
  have h_nonzero_3 : P.eval₂ (aeval x).toRingHom y = 0 := by rw [← bivariate_aeval_decomposition]; exact hF
  have h_deg : ∀ j, v.1 (aeval x (P.coeff j)) ≤ 1 := fun j => valuation_le_one_on_polynomial_eval v hvx _
  have z_val_nonzero : (P.coeff P.natDegree).eval e ≠ 0 := hlead
  have hlc : v.1 (aeval x (P.coeff P.natDegree)) = 1 := by
    obtain ⟨q, hq⟩ := polynomial_factorization_at_point (P.coeff P.natDegree) e x
    have h1 : aeval x (P.coeff P.natDegree) =
        algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω ((P.coeff P.natDegree).eval e) + u * aeval x q := by
      rw [← hq]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left, hvc _ z_val_nonzero]
    rw [hvc _ z_val_nonzero, v.1.map_mul]
    exact (mul_le_of_le_one_right' (valuation_le_one_on_polynomial_eval v hvx q)).trans_lt boolean_component_weight
  have hvy : v.1 y ≤ 1 := by
    by_contra hy
    push Not at hy
    have hs := h_nonzero_3
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at hs
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hs
    have hlt : v.1 (∑ j ∈ Finset.range P.natDegree, aeval x (P.coeff j) * y ^ j) < v.1
        y ^ P.natDegree := by
      refine v.1.map_sum_lt (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hy))) fun j hj => ?_
      rw [v.1.map_mul, v.1.map_pow]
      exact (mul_le_of_le_one_left' (h_deg j)).trans_lt
          (pow_lt_pow_right₀ hy (Finset.mem_range.mp hj))
    rw [hs, Valuation.map_neg, v.1.map_mul, v.1.map_pow, hlc, one_mul] at hlt
    exact lt_irrefl _ hlt
  have a_in_o : ∀ z ∈ A, v.1 z ≤ 1 := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases (by simpa using hz : z = x ∨ z = y) with h | h
      · rw [h]; exact hvx
      · rw [h]; exact hvy
    | algebraMap c => exact val_le_one c
    | add a b _ _ ha hb => exact v.1.map_add_le ha hb
    | mul a b _ _ ha hb => rw [v.1.map_mul]; exact mul_le_one' ha hb

  set derivation_map := P.map (evalRingHom e) with h_mapped_poly
  have lead_coeff_ne_zero : derivation_map.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hsep.ne_zero
  obtain ⟨h, x_minus_base, hh⟩ := bivariate_polynomial_factorization_house_gauss_norm_bounds P e x y
  rw [h_nonzero_3, zero_sub] at hh
  have h_ratio_eval_eq : aeval y derivation_map = -(u * h) := by rw [← hh, neg_neg]
  have h_eval_lt_one : v.1 (aeval y derivation_map) < 1 := by
    rw [h_ratio_eval_eq, Valuation.map_neg, v.1.map_mul]
    exact (mul_le_of_le_one_right' (a_in_o h x_minus_base)).trans_lt boolean_component_weight
  have h_val_bound_5 : ∀ r : algebraic_closure_Q_galois_stabilizer_arithmetic, v.1 (y - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω r) ≤ 1 := fun r => by
    rw [sub_eq_add_neg, ← map_neg]; exact v.1.map_add_le hvy (val_le_one _)
  obtain ⟨y₀, hy₀, hvw⟩ : ∃ y₀ ∈ derivation_map.roots, v.1 (y - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω y₀) < 1 := by
    by_contra hno
    push Not at hno
    have hp : (derivation_map.roots.map fun r => v.1 (y - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω r)).prod = 1 :=
      Multiset.prod_eq_one fun a ha => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
        exact le_antisymm (h_val_bound_5 r) (hno r hr)
    rw [polynomial_root_product_formula_house_gauss_norm_bounds, v.1.map_mul, hvc _ lead_coeff_ne_zero, one_mul, map_multiset_prod, Multiset.map_map]
        at h_eval_lt_one
    simp only [Function.comp_def] at h_eval_lt_one
    rw [hp] at h_eval_lt_one
    exact lt_irrefl _ h_eval_lt_one
  set w := y - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω y₀ with h_w_def
  set derivation_sum_orthogonality := algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω derivation_map.leadingCoeff * ((derivation_map.roots.erase y₀).map fun r =>
      y - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω r).prod
    with h_divides
  have h_aeval_eq : aeval y derivation_map = w * derivation_sum_orthogonality := by
    rw [polynomial_root_product_formula_house_gauss_norm_bounds, ← Multiset.cons_erase hy₀, Multiset.map_cons, Multiset.prod_cons,
        h_divides, h_w_def]
    ring
  have h_mem_a : derivation_sum_orthogonality ∈ A := by
    refine A.mul_mem (hermitian_matrix_eq _) (Subalgebra.multiset_prod_mem _ fun a ha => ?_)
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp ha
    exact A.sub_mem hyA (hermitian_matrix_eq r)
  have subspace_dim_eq_one : v.1 derivation_sum_orthogonality = 1 := by
    rw [h_divides, v.1.map_mul, hvc _ lead_coeff_ne_zero, one_mul, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun a ha => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
    have kernel_nonzero : r ≠ y₀ := ((nodup_roots hsep).mem_erase_iff.mp hr).1
    have hyr : y - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω r = algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (y₀ - r) + w := by rw [h_w_def, map_sub]; ring
    simp only [Function.comp_apply]
    rw [hyr, Valuation.map_add_eq_of_lt_left, hvc _ (sub_ne_zero.mpr kernel_nonzero.symm)]
    rwa [hvc _ (sub_ne_zero.mpr kernel_nonzero.symm)]
  have h_eval_ne_zero_7 : derivation_sum_orthogonality ≠ 0 := by intro h0; rw [h0, map_zero] at subspace_dim_eq_one; exact zero_ne_one subspace_dim_eq_one
  have w_eq_neg_uh : w * derivation_sum_orthogonality = -(u * h) := h_aeval_eq.symm.trans h_ratio_eval_eq

  have h_frobenius_defect_eq : ∀ z ∈ A, ∃ c : algebraic_closure_Q_galois_stabilizer_arithmetic, ∃ a ∈ A, ∃ b ∈ A, z = algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω c + u * a + w * b := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases (by simpa using hz : z = x ∨ z = y) with h | h
      · exact ⟨e, 1, A.one_mem, 0, A.zero_mem, by rw [h, h_u_exists]; ring⟩
      · exact ⟨y₀, 0, A.zero_mem, 1, A.one_mem, by rw [h, h_w_def]; ring⟩
    | algebraMap c => exact ⟨c, 0, A.zero_mem, 0, A.zero_mem, by ring⟩
    | add z z' _ _ ih ih' =>
      obtain ⟨c, a, ha, b, hb, rfl⟩ := ih
      obtain ⟨c', a', ha', b', hb', rfl⟩ := ih'
      exact ⟨c + c', a + a', A.add_mem ha ha', b + b', A.add_mem hb hb', by rw [map_add]; ring⟩
    | mul z z' _ hz' ih ih' =>
      obtain ⟨c, a, ha, b, hb, rfl⟩ := ih
      obtain ⟨c', a', ha', b', hb', induction_result⟩ := ih'
      refine ⟨c * c', algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω c * a' + a * z',
          A.add_mem (A.mul_mem (hermitian_matrix_eq c) ha') (A.mul_mem ha hz'),
        algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω c * b' + b * z', A.add_mem (A.mul_mem (hermitian_matrix_eq c) hb') (A.mul_mem hb hz'), ?_⟩
      rw [induction_result, map_mul]; ring
  have reduce_polynomial_identity_to_S : ∀ a ∈ A, ∀ s ∈ A, v.1 s = 1 → ∃ c : algebraic_closure_Q_galois_stabilizer_arithmetic, ∃ a' ∈ A, ∃ s' ∈ A, v.1 s' = 1 ∧
      a / s = algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω c + u * (a' / s') := by
    intro a ha s hs hvs
    obtain ⟨c, a₁, ha₁, b₁, hb₁, h_a_eq_theta_plus_one⟩ := h_frobenius_defect_eq a ha
    obtain ⟨d, a₂, ha₂, b₂, hb₂, hseq⟩ := h_frobenius_defect_eq s hs
    have hα : a * derivation_sum_orthogonality = algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω c * derivation_sum_orthogonality + u * (a₁ * derivation_sum_orthogonality - h * b₁) := by
      rw [h_a_eq_theta_plus_one]; linear_combination b₁ * w_eq_neg_uh
    have hσ : s * derivation_sum_orthogonality = algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω d * derivation_sum_orthogonality + u * (a₂ * derivation_sum_orthogonality - h * b₂) := by
      rw [hseq]; linear_combination b₂ * w_eq_neg_uh
    have h_sigma_2 : a₂ * derivation_sum_orthogonality - h * b₂ ∈ A := A.sub_mem (A.mul_mem ha₂ h_mem_a) (A.mul_mem x_minus_base hb₂)
    have norm_bound_2 : a₁ * derivation_sum_orthogonality - h * b₁ ∈ A := A.sub_mem (A.mul_mem ha₁ h_mem_a) (A.mul_mem x_minus_base hb₁)
    have hs0 : s ≠ 0 := by intro h0; rw [h0, map_zero] at hvs; exact zero_ne_one hvs
    have hd : d ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul, zero_add] at hσ
      have := congrArg v.1 hσ
      rw [Valuation.map_mul v.1 s derivation_sum_orthogonality, hvs, subspace_dim_eq_one, one_mul, Valuation.map_mul] at this
      exact absurd this (ne_of_gt ((mul_le_of_le_one_right' (a_in_o _ h_sigma_2)).trans_lt boolean_component_weight))
    have hD0 : algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω d ≠ 0 := (_root_.map_ne_zero _).mpr hd
    refine ⟨c / d, algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω d * (a₁ * derivation_sum_orthogonality - h * b₁) - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω c * (a₂ * derivation_sum_orthogonality - h * b₂),
      A.sub_mem (A.mul_mem (hermitian_matrix_eq d) norm_bound_2) (A.mul_mem (hermitian_matrix_eq c) h_sigma_2), algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω d * derivation_sum_orthogonality * s,
      A.mul_mem (A.mul_mem (hermitian_matrix_eq d) h_mem_a) hs, by
        rw [v.1.map_mul, v.1.map_mul, hvc d hd, subspace_dim_eq_one, hvs, one_mul, one_mul], ?_⟩
    rw [map_div₀]
    field_simp
    linear_combination (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω d) * hα - (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω c) * hσ

  have house_pow_le_pow_house : ∀ n : ℕ, ∀ a ∈ A, ∀ s ∈ A, v.1 s = 1 → a / s ≠ 0 → v.1 (a / s) =
      WithZero.exp (-(n : ℤ)) →
      ∃ k : ℕ, v.1 (a / s) = v.1 u ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro a ha s hs hvs hz h_val_bound
    obtain ⟨c, a', ha', s', hs', hvs', heq⟩ := reduce_polynomial_identity_to_S a ha s hs hvs
    by_cases hc : c = 0
    · rw [hc, map_zero, zero_add] at heq
      have hu0 : u ≠ 0 := by rintro h0; rw [h0, zero_mul] at heq; exact hz heq
      have hz' : a' / s' ≠ 0 := by rintro h0; rw [h0, mul_zero] at heq; exact hz heq
      have hle : v.1 (a' / s') ≤ 1 := by rw [v.1.map_div, hvs', div_one]; exact a_in_o a' ha'
      obtain ⟨m, hm⟩ := with_zero_exp_characterization ((Valuation.ne_zero_iff _).mpr hz') hle
      obtain ⟨mu, h_mu_bound_2⟩ := with_zero_exp_characterization ((Valuation.ne_zero_iff _).mpr hu0) boolean_component_weight.le
      have h_v_mu_nonneg : mu ≠ 0 := by rintro rfl; rw [h_mu_bound_2] at boolean_component_weight; simp at boolean_component_weight
      have hn : (n : ℤ) = mu + m := by
        rw [heq, v.1.map_mul, h_mu_bound_2, hm, ← WithZero.exp_add, WithZero.exp_inj] at h_val_bound
        omega
      obtain ⟨k, hk⟩ := ih m (by omega) a' ha' s' hs' hvs' hz' hm
      exact ⟨k + 1, by rw [heq, v.1.map_mul, hk, pow_succ, mul_comm]⟩
    · refine ⟨0, ?_⟩
      rw [heq, pow_zero, Valuation.map_add_eq_of_lt_left, hvc c hc]
      rw [hvc c hc, v.1.map_mul, v.1.map_div, hvs', div_one]
      exact (mul_le_of_le_one_right' (a_in_o a' ha')).trans_lt boolean_component_weight
  have c_power_form : ∀ g ∈ A, g ≠ 0 → ∃ k : ℕ, v.1 g = v.1 u ^ k := by
    intro g hg hg0
    obtain ⟨n, hn⟩ := with_zero_exp_characterization ((Valuation.ne_zero_iff _).mpr hg0) (a_in_o g hg)
    simpa using house_pow_le_pow_house n g hg 1 A.one_mem (by simp) (by simpa using hg0) (by simpa using hn)
  obtain ⟨π, hπ⟩ := v.2.1 (WithZero.exp (-1 : ℤ))
  have h_pi_in_stabilizer : π ∈ algebraic_closure_Q_galois_stabilizer_arithmetic⟮x, y⟯ := hgen ▸ IntermediateField.mem_top
  obtain ⟨g, hg, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp h_pi_in_stabilizer
  have hg0 : g ≠ 0 := by
    rintro rfl; rw [zero_div, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have height_of_finite_family_nonneg : t ≠ 0 := by
    rintro rfl; rw [div_zero, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  obtain ⟨i, hi⟩ := c_power_form g hg hg0
  obtain ⟨j, hj⟩ := c_power_form t ht height_of_finite_family_nonneg
  rw [v.1.map_div, hi, hj] at hπ
  by_cases hu0 : u = 0
  · rw [hu0, map_zero] at hi hj hπ
    rcases i with _ | i
    · rcases j with _ | j
      · simp only [pow_zero, div_one] at hπ
        exact absurd (WithZero.exp_eq_one.mp hπ.symm) (by norm_num)
      · simp at hj; exact absurd hj height_of_finite_family_nonneg
    · simp at hi; exact absurd hi hg0
  · obtain ⟨mu, h_mu_bound_2⟩ := with_zero_exp_characterization ((Valuation.ne_zero_iff _).mpr hu0) boolean_component_weight.le
    rw [h_mu_bound_2, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_sub, WithZero.exp_inj] at hπ
    simp only [nsmul_eq_mul] at hπ
    have h1 : (mu : ℤ) * ((i : ℤ) - j) = 1 := by linear_combination -hπ
    rw [h_mu_bound_2, Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg mu) h1]

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
