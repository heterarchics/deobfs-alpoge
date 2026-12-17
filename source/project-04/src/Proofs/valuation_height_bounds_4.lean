import Proofs.schneider_transcendence_height
import Proofs.valuation_ring_properties_2
import Proofs.transcendence_primitive_element
import Proofs.vandermonde_interpolation_height
import Proofs.monic_poly_height
import Proofs.discriminant_degree_bound

noncomputable section

open MvPolynomial bounded_height_framework.V NumberField Module Height

namespace bounded_height_framework.schneider_transcendence_height.algebraic_integer_height_bounds

open bounded_height_framework.schneider_transcendence_height bounded_height_framework.schneider_transcendence_height.valuation_height_transcendence

section valuation_transfer_main

variable {F E : Type} [Field F] [Field E]

theorem val_at_zero_is_zero (z : pointed_stalk_hom F E) : z.val 0 = 0 := by
  rw [alg_hom_coeval_eq z z.A.zero_mem]
  exact map_zero z.φ

theorem valuation_inverse_algebraic_integer_height_bounds {π : pointed_stalk_hom F E} (hπ : valuation_trivial_on_inverse π) {a : F} (ha : a ∈ π.A) (h0 : π.val a ≠ 0) :
    a⁻¹ ∈ π.A ∧ π.val a⁻¹ = (π.val a)⁻¹ := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 (val_at_zero_is_zero π)
  rcases hπ a⁻¹ with h | ⟨h1, h2⟩
  · refine ⟨h, ?_⟩
    have hm := valuation_val_mul π ha h
    rw [mul_inv_cancel₀ ha0, alg_hom_val_one] at hm
    exact (eq_inv_of_mul_eq_one_right hm.symm)
  · rw [inv_inv] at h2
    exact absurd h2 h0

theorem val_sum_on_A {α : Type} (z : pointed_stalk_hom F E) (s : Finset α) (c : α → F) (hc : ∀ x ∈ s, c x ∈ z.A) :
    (∑ x ∈ s, c x) ∈ z.A ∧ z.val (∑ x ∈ s, c x) = ∑ x ∈ s, z.val (c x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [z.A.zero_mem, val_at_zero_is_zero]
  | insert x s hx ih =>
    have hcx : c x ∈ z.A := hc x (Finset.mem_insert_self x s)
    have ih' := ih fun y hy => hc y (Finset.mem_insert_of_mem hy)
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact ⟨z.A.add_mem hcx ih'.1, by rw [valuation_additive_height_bound_algebraic_independence z hcx ih'.1, ih'.2]⟩

variable [CharZero E]

theorem valuation_rational_algebraic_integer_height_bounds [CharZero F] {π : pointed_stalk_hom F E} (hπ : valuation_trivial_on_inverse π) (q : ℚ) : (q : F) ∈ π.A ∧ π.val q = q := by
  have hint : ∀ m : ℤ, (m : F) ∈ π.A ∧ π.val m = m := fun m => by
    have hm : (m : F) ∈ π.A := intCast_mem π.A m
    refine ⟨hm, ?_⟩
    rw [alg_hom_coeval_eq π hm]
    have : (⟨(m : F), hm⟩ : π.A) = (m : π.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  obtain ⟨hd, h_forall_k_j⟩ := hint q.den
  have moller_character_formula : π.val ((q.den : ℤ) : F) ≠ 0 := by
    rw [h_forall_k_j]
    exact_mod_cast q.den_nz
  obtain ⟨hdi, log_height_division_bound⟩ := valuation_inverse_algebraic_integer_height_bounds hπ hd moller_character_formula
  obtain ⟨hn, norm_sq_le_bound⟩ := hint q.num
  have hq : (q : F) = (q.num : F) * ((q.den : ℤ) : F)⁻¹ := by
    rw [← div_eq_mul_inv, Rat.cast_def]
    push_cast
    rfl
  rw [hq]
  refine ⟨π.A.mul_mem hn hdi, ?_⟩
  rw [valuation_val_mul π hn hdi, norm_sq_le_bound, log_height_division_bound, h_forall_k_j, ← div_eq_mul_inv]
  push_cast
  exact_mod_cast (Rat.num_div_den q)

end valuation_transfer_main

section adjoin_height_bound

theorem denominator_le_mul_height {E : Type} [Field E] [NumberField E] (q : ℚ) : (q.den : ℝ) ≤ mulHeight₁ (q : E) := by
  obtain ⟨m, hm, hle, hint⟩ := NumberField.exists_nat_le_mulHeight₁ (q : E)
  have h1 : IsIntegral ℤ ((m : ℚ) * q) := by
    have : IsIntegral ℤ (algebraMap ℚ E ((m : ℚ) * q)) := by simpa using hint
    exact isIntegral_algebraMap_iff.mp this
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hq : q = Rat.divInt z m := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [eq_intCast] at hz
    rw [hz]
    field_simp
  have hd : (q.den : ℤ) ∣ m := hq ▸ Rat.den_dvd z m
  have : q.den ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (by exact_mod_cast hd)
  calc (q.den : ℝ) ≤ m := by exact_mod_cast this
    _ ≤ _ := hle

theorem log_height_monotone_embedding {E : Type} [Field E] [NumberField E] (q : ℚ) :
    logHeight₁ q ≤ logHeight₁ (algebraMap ℚ E q) := by
  have h1 := denominator_le_mul_height (E := E) q
  have h2 : (q.num.natAbs : ℝ) ≤ mulHeight₁ (q : E) := by
    rcases eq_or_ne q 0 with rfl | zero_character_bounded_denominator
    · simp
    · have := denominator_le_mul_height (E := E) q⁻¹
      rwa [Rat.cast_inv, mulHeight₁_inv, Rat.den_inv_of_ne_zero zero_character_bounded_denominator] at this
  rw [logHeight₁, logHeight₁, Rat.mulHeight₁_eq_max, eq_ratCast]
  apply Real.log_le_log
  · have : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    exact lt_of_lt_of_le this (by push_cast; exact le_max_right _ _)
  · push_cast
    exact max_le (by exact_mod_cast h2) (by exact_mod_cast h1)

end adjoin_height_bound

section Values

variable {F E : Type} [Field F] [Field E]

theorem val_of_power (z : pointed_stalk_hom F E) {a : F} (ha : a ∈ z.A) (j : ℕ) : a ^ j ∈ z.A ∧ z.val (a ^ j) = z.val a ^ j := by
  induction j with
  | zero => exact ⟨by rw [pow_zero]; exact z.A.one_mem, by simp [alg_hom_val_one]⟩
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact ⟨z.A.mul_mem ih.1 ha, by rw [valuation_val_mul z ih.1 ha, ih.2]⟩

variable [CharZero F] [CharZero E]

theorem mem_A_aeval_val_eq_eval {π : pointed_stalk_hom F E} (hπ : valuation_trivial_on_inverse π) {r : ℕ} {t : Fin r → F} {t₀ : Fin r → ℚ}
    (ht : ∀ j, t j ∈ π.A ∧ π.val (t j) = t₀ j) (R : MvPolynomial (Fin r) ℚ) :
    MvPolynomial.aeval t R ∈ π.A ∧ π.val (MvPolynomial.aeval t R) = (MvPolynomial.eval t₀ R : E) := by
  obtain ⟨h1, h2⟩ := val_respects_aeval π (valuation_rational_algebraic_integer_height_bounds hπ) t (fun j => (ht j).1) R
  refine ⟨h1, ?_⟩
  rw [h2]
  simp only [fun j => (ht j).2]
  clear h1 h2
  induction R using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem mem_A_sum_rational_coeffs_theta {π : pointed_stalk_hom F E} (hπ : valuation_trivial_on_inverse π) {r n : ℕ} {t : Fin r → F} {t₀ : Fin r → ℚ}
    (ht : ∀ j, t j ∈ π.A ∧ π.val (t j) = t₀ j) {θ : F} (hθ : θ ∈ π.A) (a : Fin n → MvPolynomial (Fin r) ℚ)
    (b : MvPolynomial (Fin r) ℚ) (hb : MvPolynomial.eval t₀ b ≠ 0) :
    (∑ j, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) ∈ π.A ∧
      π.val (∑ j, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) =
        ∑ j, ((MvPolynomial.eval t₀ (a j) / MvPolynomial.eval t₀ b : ℚ) : E) * π.val θ ^ (j : ℕ) := by
  obtain ⟨hb1, hb2⟩ := mem_A_aeval_val_eq_eval (E := E) hπ ht b
  have corollary_Q : π.val (MvPolynomial.aeval t b) ≠ 0 := by
    rw [hb2]
    exact_mod_cast hb
  obtain ⟨hi1, norm_inv_two_i_complex_le_one⟩ := valuation_inverse_algebraic_integer_height_bounds hπ hb1 corollary_Q
  have log_height_bound : ∀ j : Fin n, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ) ∈ π.A ∧
      π.val (MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) =
        ((MvPolynomial.eval t₀ (a j) / MvPolynomial.eval t₀ b : ℚ) : E) * π.val θ ^ (j : ℕ) := fun j => by
    obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := mem_A_aeval_val_eq_eval (E := E) hπ ht (a j)
    obtain ⟨hp1, hp2⟩ := val_of_power π hθ j
    rw [div_eq_mul_inv]
    have hq : MvPolynomial.aeval t (a j) * (MvPolynomial.aeval t b)⁻¹ ∈ π.A := π.A.mul_mem imaginary_part_inequality hi1
    refine ⟨π.A.mul_mem hq hp1, ?_⟩
    rw [valuation_val_mul π hq hp1, valuation_val_mul π imaginary_part_inequality hi1, main_implication_one_holds_number_theoretic_transfer, norm_inv_two_i_complex_le_one, hb2, hp2]
    push_cast
    rw [div_eq_mul_inv]
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := val_sum_on_A π Finset.univ _ fun j _ => (log_height_bound j).1
  exact ⟨hs1, by rw [pfaffian_as_determinant_of_submatrix]; exact Finset.sum_congr rfl fun j _ => (log_height_bound j).2⟩

end Values

end bounded_height_framework.schneider_transcendence_height.algebraic_integer_height_bounds

namespace bounded_height_framework.schneider_transcendence_height

open algebraic_integer_height_bounds valuation_height_transcendence Polynomial

theorem implication_chain_four_holds_schneider_transcendence_height : implication_chain_4_schneider_transcendence_height := by
  intro h_prime_ideal_2 h_s_eq F ι _ _ _ r t C hFG hT
  classical
  obtain ⟨θ, P, u, v, ρ, h_nat_degree_bound_2, hirr, total_coeff_degree, bounded_integral_power_and_root, hadj, hρ, huv, hrep⟩ := transcendence_basis_primitive_element hFG hT
  obtain ⟨A1, sl2_triple_module_conversion, hB1, h_lagrange_interpolation⟩ := height_bound_vandermonde_interpolation P.natDegree
  obtain ⟨A2, etale_lifting, etale_lifting_3, monic_root_height_bound⟩ := log_height_bound_for_monic_poly P h_nat_degree_bound_2 total_coeff_degree
  obtain ⟨D, K, hD, height_bounds_all⟩ := monic_poly_integer_clearing_with_coeff_bound P h_nat_degree_bound_2
  choose a b hb hx using hrep
  have h_aeval_zero_11 : ∀ c : MvPolynomial (Fin r) ℚ, c ≠ 0 → MvPolynomial.aeval t c ≠ 0 := fun c hc h0 =>
    hc (hT.1 (by rw [h0, map_zero]))
  have h_nonzero_c_implies : ∀ c : MvPolynomial (Fin r) ℚ, c ≠ 0 →
      algebraMap (MvPolynomial (Fin r) ℚ) (FractionRing (MvPolynomial (Fin r) ℚ)) c ≠ 0 := fun c hc =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hc
  let coord : (ι → F) → (ι × Fin P.natDegree → FractionRing (MvPolynomial (Fin r) ℚ)) := fun σ p =>
    algebraMap _ _ (a (σ p.1) p.2) / algebraMap _ _ (b (σ p.1))
  have h_c_prime_4 : ∀ (x : F) (a' : Fin P.natDegree → MvPolynomial (Fin r) ℚ) (b' : MvPolynomial (Fin r) ℚ), b' ≠ 0 →
      (∀ j, algebraMap _ (FractionRing (MvPolynomial (Fin r) ℚ)) (a x j) / algebraMap _ _ (b x) *
        algebraMap _ _ b' = algebraMap _ _ (a' j)) →
      x = ∑ j, MvPolynomial.aeval t (a' j) / MvPolynomial.aeval t b' * θ ^ (j : ℕ) := by
    intro x a' b' hb' h
    rw [hx x]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have h1 := h j
    rw [div_mul_eq_mul_div, div_eq_iff (h_nonzero_c_implies _ (hb x)), ← map_mul, ← map_mul] at h1
    have h2 := congrArg (MvPolynomial.aeval t) (IsFractionRing.injective _ _ h1)
    simp only [map_mul] at h2
    rw [div_eq_div_iff (h_aeval_zero_11 _ (hb x)) (h_aeval_zero_11 _ hb')]
    exact h2
  have hinj : Function.Injective coord := by
    intro σ σ' h
    funext i
    refine (h_c_prime_4 (σ i) (a (σ' i)) (b (σ' i)) (hb _) fun j => ?_).trans (hx (σ' i)).symm
    have hij := congrFun h (i, j)
    simp only [coord] at hij
    rw [hij, div_mul_cancel₀ _ (h_nonzero_c_implies _ (hb _))]
  let n := P.natDegree
  let N : ℕ := n ^ n
  let bounded_degree_nonvanishing : ℝ := ∑ e ∈ Finset.range (N + 1), |C e|
  let full_reduction_construction : ℝ := 2 * N * Real.log N + 2 * N * (n * n) * Real.log (1 + n) + 2 * N * (n * n) * |K|
  let natural_params_struct : ℝ := N * |A1| + sl2_triple_module_conversion * n * (N * |A2| + etale_lifting * N + bounded_degree_nonvanishing * (1 + full_reduction_construction + N))
  refine ((h_s_eq r (ι × Fin P.natDegree) ρ natural_params_struct hρ).preimage hinj.injOn).subset ?_
  intro σ hσ
  rw [Set.mem_ofPred_eq] at hσ
  rw [Set.mem_preimage, Set.mem_ofPred_eq]
  intro a' b' t0 hab kernel_nonzero p
  obtain ⟨i0, ring_int_embedding⟩ := p
  let t0_as_rat : Fin r → ℚ := fun j => (t0 j : ℚ)
  have h_delta_bound_4 : MvPolynomial.eval t0_as_rat ρ ≠ 0 := fun h0 => kernel_nonzero (by rw [map_mul]; exact mul_eq_zero_of_left h0 _)
  have corollary_Q : MvPolynomial.eval t0_as_rat b' ≠ 0 := fun h0 => kernel_nonzero (by rw [map_mul]; exact mul_eq_zero_of_right _ h0)
  have h_basis_prop_2 : b' ≠ 0 := fun h0 => corollary_Q (by rw [h0, map_zero])
  have sigma_expansion : ∀ i, σ i = ∑ j, MvPolynomial.aeval t (a' (i, j)) / MvPolynomial.aeval t b' * θ ^ (j : ℕ) :=
    fun i => h_c_prime_4 (σ i) (fun j => a' (i, j)) b' h_basis_prop_2 fun j => hab (i, j)

  let f : Polynomial ℚ := P.map (MvPolynomial.eval t0_as_rat)
  have monic_3 : f.Monic := h_nat_degree_bound_2.map _
  have h_eq_aeval : f.natDegree = n := h_nat_degree_bound_2.natDegree_map _
  have h_separable_2 : f.Separable := by
    have h := congrArg (Polynomial.map (MvPolynomial.eval t0_as_rat)) huv
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map] at h
    refine ⟨Polynomial.C (MvPolynomial.eval t0_as_rat ρ)⁻¹ * u.map (MvPolynomial.eval t0_as_rat),
      Polynomial.C (MvPolynomial.eval t0_as_rat ρ)⁻¹ * v.map (MvPolynomial.eval t0_as_rat), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← Polynomial.C_mul, inv_mul_cancel₀ h_delta_bound_4, Polynomial.C_1]
  let E := f.SplittingField
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have : NumberField E := ⟨⟩
  have hcard : Fintype.card (f.rootSet E) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree h_separable_2 (Polynomial.SplittingField.splits f), h_eq_aeval]
  let e : Fin n ≃ f.rootSet E := (Fintype.equivFinOfCardEq hcard).symm
  let rk : Fin n → E := fun k => (e k : E)
  have rank_injective_circuit_complexity_encoding : Function.Injective rk := Subtype.val_injective.comp e.injective
  have adjoin_single_finite_dim_le_degree : ∀ k, Polynomial.aeval (rk k) f = 0 := fun k => (Polynomial.mem_rootSet.mp (e k).2).2
  have pos_log_bound : ∀ k, ∃ π : pointed_stalk_hom F E, valuation_trivial_on_inverse π ∧ θ ∈ π.A ∧ π.val θ = rk k ∧
      ∀ i, t i ∈ π.A ∧ π.val (t i) = t0_as_rat i := fun k =>
    h_prime_ideal_2 F E r t θ P t0_as_rat (rk k) hT.1 hadj h_nat_degree_bound_2 hirr bounded_integral_power_and_root (adjoin_single_finite_dim_le_degree k)
      (h_separable_2.aeval_derivative_ne_zero (adjoin_single_finite_dim_le_degree k))
  choose π hπ theta_le_ssup aeval_eq_theta ht using pos_log_bound
  have complex_sign_to_zmod2 : ∀ k i, σ i ∈ (π k).A ∧ (π k).val (σ i) =
      ∑ j, ((MvPolynomial.eval t0_as_rat (a' (i, j)) / MvPolynomial.eval t0_as_rat b' : ℚ) : E) * rk k ^ (j : ℕ) := by
    intro k i
    rw [sigma_expansion i, ← aeval_eq_theta k]
    exact mem_A_sum_rational_coeffs_theta (hπ k) (ht k) (theta_le_ssup k) (fun j => a' (i, j)) b' corollary_Q

  obtain ⟨g, h_degree_2, h_nat_degree_le_p, h_aeval_zero, h_g⟩ := height_bounds_all t0
  let approx_condition_A : ℝ := ∑ j, logHeight₁ ((t0 j : ℚ))
  let division_polynomial_partial_fractions : ℝ := 1 + approx_condition_A
  have approx_cond_nonneg : 0 ≤ approx_condition_A := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hX1 : 1 ≤ division_polynomial_partial_fractions := by simp only [division_polynomial_partial_fractions]; linarith
  have h_log_height_nonneg_3 : 0 ≤ division_polynomial_partial_fractions := by linarith
  have hgen : Algebra.adjoin ℚ (Set.range fun k => (D : E) * rk k) = ⊤ := by
    rw [eq_top_iff, ← Polynomial.SplittingField.adjoin_rootSet f]
    refine Algebra.adjoin_le fun x hx => ?_
    have hD0 : (D : E) ≠ 0 := by exact_mod_cast hD.ne'
    have hx' : x = algebraMap ℚ E (D : ℚ)⁻¹ * ((D : E) * rk (e.symm ⟨x, hx⟩)) := by
      simp only [rk, Equiv.apply_symm_apply, map_inv₀, map_natCast]
      field_simp
    rw [hx']
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have hdisc := degree_and_discriminant_bound_from_monic_poly (E := E) (n := n) (m := n) (g := g) (x := fun k => (D : E) * rk k)
    (B := Real.exp (K * division_polynomial_partial_fractions)) h_degree_2 h_nat_degree_le_p (fun k => h_aeval_zero E (rk k) (adjoin_single_finite_dim_le_degree k)) hgen (Real.exp_pos _).le
    (fun i _ => h_g i)
  let d := finrank ℚ E
  have moller_column_decomposition : 1 ≤ d := Module.finrank_pos
  have term_rhlwzk : d ≤ N := hdisc.1
  have h_d_le_n : (d : ℝ) ≤ N := by exact_mod_cast term_rhlwzk
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast moller_column_decomposition.trans term_rhlwzk
  have h_const_apply : (totalWeight E : ℝ) = d := by exact_mod_cast NumberField.totalWeight_eq_finrank E
  let L : ℝ := Real.log |(discr E : ℝ)|
  have l_pos : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero E))
  have h_log_nonneg_7 : Real.log (1 + n * Real.exp (K * division_polynomial_partial_fractions)) ≤ Real.log (1 + n) + |K| * division_polynomial_partial_fractions := by
    have he1 : 1 ≤ Real.exp (|K| * division_polynomial_partial_fractions) := Real.one_le_exp (by positivity)
    have e2_intertwining : Real.exp (K * division_polynomial_partial_fractions) ≤ Real.exp (|K| * division_polynomial_partial_fractions) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self K) h_log_height_nonneg_3)
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    calc Real.log (1 + n * Real.exp (K * division_polynomial_partial_fractions)) ≤ Real.log ((1 + n) * Real.exp (|K| * division_polynomial_partial_fractions)) := by
          apply Real.log_le_log (by positivity)
          nlinarith
      _ = Real.log (1 + n) + |K| * division_polynomial_partial_fractions := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have h_valuation_comap : L ≤ full_reduction_construction * division_polynomial_partial_fractions := by
    have h := hdisc.2
    have log_bound_3 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have log_le_log_height : 0 ≤ Real.log (1 + (n : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have h_n_inl : (0 : ℝ) ≤ 2 * N * (n * n) := by positivity
    have hcast : ((n ^ n : ℕ) : ℝ) = (n : ℝ) ^ n := by push_cast; rfl
    calc L ≤ 2 * (n : ℝ) ^ n * (Real.log ((n : ℝ) ^ n) + n * n * Real.log (1 + n * Real.exp (K * division_polynomial_partial_fractions))) := h
      _ = 2 * N * (Real.log N + n * n * Real.log (1 + n * Real.exp (K * division_polynomial_partial_fractions))) := by
          simp only [N]; push_cast; ring
      _ ≤ 2 * N * (Real.log N + n * n * (Real.log (1 + n) + |K| * division_polynomial_partial_fractions)) := by gcongr
      _ = 2 * N * Real.log N + 2 * N * (n * n) * Real.log (1 + n) + 2 * N * (n * n) * |K| * division_polynomial_partial_fractions := by ring
      _ ≤ 2 * N * Real.log N * division_polynomial_partial_fractions + 2 * N * (n * n) * Real.log (1 + n) * division_polynomial_partial_fractions + 2 * N * (n * n) * |K| * division_polynomial_partial_fractions := by
          have h1 : 0 ≤ 2 * N * Real.log N := by positivity
          have h2 : 0 ≤ 2 * N * (n * n) * Real.log (1 + n) := by positivity
          nlinarith
      _ = full_reduction_construction * division_polynomial_partial_fractions := by simp only [full_reduction_construction]; ring
  have log_height_bound_2 : ∀ j, logHeight₁ ((t0_as_rat j : ℚ) : E) ≤ d * logHeight₁ ((t0 j : ℚ)) := by
    intro j
    have h1 := log_height_one_int_le_total_weight_log (F := E) (t0 j)
    rw [h_const_apply] at h1
    have h2 : Real.log (t0 j).natAbs ≤ logHeight₁ ((t0 j : ℚ)) := by
      rw [Rat.logHeight₁_eq_log_max]
      rcases Nat.eq_zero_or_pos (t0 j).natAbs with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
      · apply Real.log_le_log (by exact_mod_cast h0)
        simp
    calc logHeight₁ ((t0_as_rat j : ℚ) : E) = logHeight₁ ((t0 j : ℤ) : E) := by simp [t0_as_rat]
      _ ≤ d * Real.log (t0 j).natAbs := h1
      _ ≤ d * logHeight₁ ((t0 j : ℚ)) := by gcongr
  have hSE : ∑ j, logHeight₁ ((t0_as_rat j : ℚ) : E) ≤ N * approx_condition_A := by
    calc ∑ j, logHeight₁ ((t0_as_rat j : ℚ) : E) ≤ ∑ j, (d : ℝ) * logHeight₁ ((t0 j : ℚ)) :=
          Finset.sum_le_sum fun j _ => log_height_bound_2 j
      _ = d * approx_condition_A := by rw [← Finset.mul_sum]
      _ ≤ N * approx_condition_A := by gcongr

  have hr : ∀ k, logHeight₁ (rk k) ≤ N * |A2| + etale_lifting * (N * approx_condition_A) := by
    intro k
    have h := monic_root_height_bound E t0_as_rat (rk k) (adjoin_single_finite_dim_le_degree k)
    rw [h_const_apply] at h
    have h1 : (d : ℝ) * A2 ≤ N * |A2| :=
      (mul_le_mul_of_nonneg_left (le_abs_self A2) (Nat.cast_nonneg d)).trans
        (mul_le_mul_of_nonneg_right h_d_le_n (abs_nonneg A2))
    have h2 : etale_lifting * ∑ j, logHeight₁ ((t0_as_rat j : ℚ) : E) ≤ etale_lifting * (N * approx_condition_A) := mul_le_mul_of_nonneg_left hSE etale_lifting_3
    linarith
  let evaluation_construction_data := C d
  have h_finrank_bound_2 : |evaluation_construction_data| ≤ bounded_degree_nonvanishing :=
    Finset.single_le_sum (f := fun e => |C e|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le term_rhlwzk))
  have h_c_nonneg : 0 ≤ bounded_degree_nonvanishing := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs : ∀ k, logHeight₁ ((π k).val (σ i0)) ≤ bounded_degree_nonvanishing * (1 + full_reduction_construction * division_polynomial_partial_fractions + N * approx_condition_A) := by
    intro k
    have h := hσ E (π k) (hπ k) (fun j => (ht k j).1) (fun i => (complex_sign_to_zmod2 k i).1) i0
    simp only [fun j => (ht k j).2] at h
    have hY : 0 ≤ 1 + L + ∑ j, logHeight₁ ((t0_as_rat j : ℚ) : E) :=
      add_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _)
    calc logHeight₁ ((π k).val (σ i0)) ≤ evaluation_construction_data * (1 + L + ∑ j, logHeight₁ ((t0_as_rat j : ℚ) : E)) := h
      _ ≤ |evaluation_construction_data| * (1 + L + ∑ j, logHeight₁ ((t0_as_rat j : ℚ) : E)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hY
      _ ≤ bounded_degree_nonvanishing * (1 + L + ∑ j, logHeight₁ ((t0_as_rat j : ℚ) : E)) := mul_le_mul_of_nonneg_right h_finrank_bound_2 hY
      _ ≤ bounded_degree_nonvanishing * (1 + full_reduction_construction * division_polynomial_partial_fractions + N * approx_condition_A) := by gcongr
  let γ : Fin n → ℚ := fun j => MvPolynomial.eval t0_as_rat (a' (i0, j)) / MvPolynomial.eval t0_as_rat b'
  have h_complexity := h_lagrange_interpolation E rk (fun k => (π k).val (σ i0)) (fun j => (γ j : E)) rank_injective_circuit_complexity_encoding (fun k => (complex_sign_to_zmod2 k i0).2) ring_int_embedding
  rw [h_const_apply] at h_complexity
  have hsum : ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) ≤
      n * (N * |A2| + etale_lifting * (N * approx_condition_A) + bounded_degree_nonvanishing * (1 + full_reduction_construction * division_polynomial_partial_fractions + N * approx_condition_A)) := by
    calc ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) ≤
          ∑ _k : Fin n, (N * |A2| + etale_lifting * (N * approx_condition_A) + bounded_degree_nonvanishing * (1 + full_reduction_construction * division_polynomial_partial_fractions + N * approx_condition_A)) :=
          Finset.sum_le_sum fun k _ => add_le_add (hr k) (hs k)
      _ = n * (N * |A2| + etale_lifting * (N * approx_condition_A) + bounded_degree_nonvanishing * (1 + full_reduction_construction * division_polynomial_partial_fractions + N * approx_condition_A)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hA1 : (d : ℝ) * A1 ≤ N * |A1| * division_polynomial_partial_fractions := by
    have h1 : (d : ℝ) * A1 ≤ N * |A1| :=
      (mul_le_mul_of_nonneg_left (le_abs_self A1) (Nat.cast_nonneg d)).trans
        (mul_le_mul_of_nonneg_right h_d_le_n (abs_nonneg A1))
    have h2 : (N : ℝ) * |A1| ≤ N * |A1| * division_polynomial_partial_fractions := le_mul_of_one_le_right (by positivity) hX1
    linarith
  have h_nonneg_cont : 0 ≤ full_reduction_construction := by
    have log_bound_3 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have log_le_log_height : 0 ≤ Real.log (1 + (n : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    simp only [full_reduction_construction]
    positivity
  have hinner : N * |A2| + etale_lifting * (N * approx_condition_A) + bounded_degree_nonvanishing * (1 + full_reduction_construction * division_polynomial_partial_fractions + N * approx_condition_A) ≤
      (N * |A2| + etale_lifting * N + bounded_degree_nonvanishing * (1 + full_reduction_construction + N)) * division_polynomial_partial_fractions := by
    have h_approx_le_linear : approx_condition_A ≤ division_polynomial_partial_fractions := by simp only [division_polynomial_partial_fractions]; linarith
    have e1 : (N : ℝ) * |A2| ≤ N * |A2| * division_polynomial_partial_fractions := le_mul_of_one_le_right (by positivity) hX1
    have e2 : etale_lifting * (N * approx_condition_A) ≤ etale_lifting * N * division_polynomial_partial_fractions := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_approx_le_linear (Nat.cast_nonneg N)) etale_lifting_3
    have eval_rename_sum_inr_eq_aeval_map : 1 + full_reduction_construction * division_polynomial_partial_fractions + N * approx_condition_A ≤ (1 + full_reduction_construction + N) * division_polynomial_partial_fractions := by
      have : (N : ℝ) * approx_condition_A ≤ N * division_polynomial_partial_fractions := mul_le_mul_of_nonneg_left h_approx_le_linear (Nat.cast_nonneg N)
      have h' : (1 + full_reduction_construction + N) * division_polynomial_partial_fractions = division_polynomial_partial_fractions + full_reduction_construction * division_polynomial_partial_fractions + N * division_polynomial_partial_fractions := by ring
      rw [h']
      linarith
    have bounded_rational_projection_with_lifting_main_implication_chains : bounded_degree_nonvanishing * (1 + full_reduction_construction * division_polynomial_partial_fractions + N * approx_condition_A) ≤ bounded_degree_nonvanishing * ((1 + full_reduction_construction + N) * division_polynomial_partial_fractions) := mul_le_mul_of_nonneg_left eval_rename_sum_inr_eq_aeval_map h_c_nonneg
    calc N * |A2| + etale_lifting * (N * approx_condition_A) + bounded_degree_nonvanishing * (1 + full_reduction_construction * division_polynomial_partial_fractions + N * approx_condition_A) ≤
          N * |A2| * division_polynomial_partial_fractions + etale_lifting * N * division_polynomial_partial_fractions + bounded_degree_nonvanishing * ((1 + full_reduction_construction + N) * division_polynomial_partial_fractions) := add_le_add (add_le_add e1 e2) bounded_rational_projection_with_lifting_main_implication_chains
      _ = (N * |A2| + etale_lifting * N + bounded_degree_nonvanishing * (1 + full_reduction_construction + N)) * division_polynomial_partial_fractions := by ring
  calc logHeight₁ (MvPolynomial.eval (fun j => (t0 j : ℚ)) (a' (i0, ring_int_embedding)) /
        MvPolynomial.eval (fun j => (t0 j : ℚ)) b') = logHeight₁ (γ ring_int_embedding) := rfl
    _ ≤ logHeight₁ (algebraMap ℚ E (γ ring_int_embedding)) := log_height_monotone_embedding _
    _ = logHeight₁ ((γ ring_int_embedding : ℚ) : E) := by rw [eq_ratCast]
    _ ≤ d * A1 + sl2_triple_module_conversion * ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) := h_complexity
    _ ≤ N * |A1| * division_polynomial_partial_fractions + sl2_triple_module_conversion * (n * ((N * |A2| + etale_lifting * N + bounded_degree_nonvanishing * (1 + full_reduction_construction + N)) * division_polynomial_partial_fractions)) := by
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg n))
    _ = natural_params_struct * (1 + ∑ j, logHeight₁ ((t0 j : ℚ))) := by simp only [natural_params_struct, division_polynomial_partial_fractions, approx_condition_A]; ring

end bounded_height_framework.schneider_transcendence_height
