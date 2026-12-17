module
public import Proofs.height_bound_predicates
public import Proofs.valuation_height_bounds_5
import Proofs.height_discriminant_bounds_2

@[expose] public section

namespace computable_height_bounds_2

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds valuation_height_bounds_4 Polynomial

def weighted_partial_sum_computable_height_bounds_2 (c : ℕ → ℕ) (d k : ℕ) : ℕ :=
  (∑ j ∈ Finset.range (d * k ^ 2 + 1), c j) * (30 * (d * k ^ 2) ^ 6) + 1

theorem weighted_partial_sum_monotone {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d k : ℕ) :
    weighted_partial_sum_computable_height_bounds_2 c d k ≤ weighted_partial_sum_computable_height_bounds_2 c' d k :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (Finset.sum_le_sum fun j _ => h j)) 1

private theorem finset_sum_as_nat_rec_computable_height_bounds_2 (c : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, c j = Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]

theorem computable_pair_from_computable_nat {c : ℕ → ℕ} (hc : Computable c) :
    Computable₂ (weighted_partial_sum_computable_height_bounds_2 c) := by
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have bound_add_diophantine_approximation_bounds_7 : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hB : Computable fun p : ℕ × ℕ => p.1 * p.2 ^ 2 :=
    (hmul.comp Computable.fst (hmul.comp Computable.snd Computable.snd)).of_eq fun p => by ring
  have hS : Computable fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) (p.1 * p.2 ^ 2 + 1) :=
    Computable.nat_rec (bound_add_diophantine_approximation_bounds_7.comp hB (Computable.const 1)) (Computable.const 0)
      (bound_add_diophantine_approximation_bounds_7.comp (Computable.snd.comp Computable.snd)
        (hc.comp (Computable.fst.comp Computable.snd))).to₂
  have etale_lifting_3 : Computable fun p : ℕ × ℕ => p.1 * p.2 ^ 2 * (p.1 * p.2 ^ 2) :=
    hmul.comp hB hB
  have h_dual_bound : Computable fun p : ℕ × ℕ => 30 * (p.1 * p.2 ^ 2) ^ 6 :=
    (hmul.comp (Computable.const 30) (hmul.comp (hmul.comp etale_lifting_3 etale_lifting_3) etale_lifting_3)).of_eq fun p => by ring
  refine (bound_add_diophantine_approximation_bounds_7.comp (hmul.comp hS h_dual_bound) (Computable.const 1)).of_eq fun p => ?_
  simp only [weighted_partial_sum_computable_height_bounds_2, finset_sum_as_nat_rec_computable_height_bounds_2]
section Local

variable {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))

private theorem valuation_integral_element_bounded {z : L} (hz : IsIntegral ℤ z) :
    v.valuation L z ≤ 1 :=
  v.valuation_le_one (K := L) (⟨z, hz⟩ : 𝓞 L)

private theorem valuation_natural_number_bounded (n : ℕ) : v.valuation L (n : L) ≤ 1 := by
  simpa using v.valuation_le_one (K := L) (n : 𝓞 L)

private theorem valuation_polynomial_eval_bounded_computable_height_bounds_2 {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1)
    {z : L} (hz : v.valuation L z ≤ 1) : v.valuation L (p.eval z) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp i) (pow_le_one' hz _)

private theorem valuation_hensel_lemma {p : L[X]}
    (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1) {e x : L} (he : v.valuation L e ≤ 1)
    (hpe : p.eval e = 0) (hd : v.valuation L (p.derivative.eval e) = 1)
    (hxe : v.valuation L (x - e) < 1) : v.valuation L (p.eval x) = v.valuation L (x - e) := by
  set q := taylor e p
  set t := x - e
  have hq : ∀ i, v.valuation L (q.coeff i) ≤ 1 := fun i => by
    rw [taylor_coeff]
    refine valuation_polynomial_eval_bounded_computable_height_bounds_2 v (fun n => ?_) he
    rw [hasseDeriv_coeff, map_mul]
    exact mul_le_one' (valuation_natural_number_bounded v _) (hp _)
  have h0 : q.coeff 0 = 0 := by rw [taylor_coeff_zero, hpe]
  have h1 : (divX q).coeff 0 = p.derivative.eval e := by rw [coeff_divX, taylor_coeff_one]
  have hx : p.eval x = q.eval t := by rw [taylor_eval, sub_add_cancel]
  have e1 : q.eval t = t * (divX q).eval t := by
    conv_lhs => rw [← X_mul_divX_add q]
    simp [h0]
  have e2 : (divX q).eval t = t * (divX (divX q)).eval t + p.derivative.eval e := by
    conv_lhs => rw [← X_mul_divX_add (divX q)]
    simp [h1]
  have hr : v.valuation L ((divX (divX q)).eval t) ≤ 1 :=
    valuation_polynomial_eval_bounded_computable_height_bounds_2 v (fun i => by simpa [coeff_divX] using hq (i + 1 + 1)) hxe.le
  have hlt : v.valuation L (t * (divX (divX q)).eval t) < v.valuation L (p.derivative.eval e) := by
    rw [hd, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) hxe
  rw [hx, e1, e2, map_mul, Valuation.map_add_eq_of_lt_right _ hlt, hd, mul_one]


private theorem valuation_power_near_root {T : Finset (HeightOneSpectrum (𝓞 L))} {p : L[X]}
    (hp : ∀ i, IsIntegral ℤ (p.coeff i)) {e x y : L} (he : IsIntegral ℤ e) (hpe : p.eval e = 0)
    (hd : ∀ v ∉ T, v.valuation L (p.derivative.eval e) = 1) (hx : integral_outside_set T x) {m : ℕ}
    (hy : y ≠ 0) (hxy : y ^ m = p.eval x) : rth_power_unit_outside_set T m (x - e) := by
  intro v boolean_component_weight
  have hxe : x - e ≠ 0 := by
    rintro h
    rw [sub_eq_zero.mp h, hpe] at hxy
    exact hy (pow_eq_zero_iff'.mp hxy).1
  have hle : v.valuation L (x - e) ≤ 1 :=
    Valuation.map_sub_le _ (hx v boolean_component_weight) (valuation_integral_element_bounded v he)
  rcases hle.lt_or_eq with hlt | heq
  · refine ⟨y, hy, ?_⟩
    have key := valuation_hensel_lemma v
      (fun i => valuation_integral_element_bounded v (hp i)) (valuation_integral_element_bounded v he)
      hpe (hd v boolean_component_weight) hlt
    rw [← hxy] at key
    rw [map_div₀, key, div_self]
    exact (Valuation.ne_zero_iff _).mpr hxe
  · exact ⟨1, one_ne_zero, by simpa using heq⟩

end Local

section measure_minkowski_constructions

private theorem height_sum_bound_computable_height_bounds_2_3 {L : Type} [Field L] [NumberField L] {ι : Type} (s : Finset ι)
    (g : ι → L) : ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [height_add_le_log2_add_height_bound_algebraic_independence (g a) (∑ i ∈ s, g i)]

private theorem height_natural_number_bound_computable_height_bounds_2 {L : Type} [Field L] [NumberField L] (n : ℕ) :
    ht (n : L) ≤ n := by
  have h := height_int_le_natAbs_mul_log2 (F := L) (n : ℤ)
  push_cast at h
  rw [h]
  have : (0 : ℝ) < max (n : ℝ) 1 := lt_max_of_lt_right one_pos
  calc Real.log (max |(n : ℝ)| 1) = Real.log (max (n : ℝ) 1) := by rw [Nat.abs_cast]
    _ ≤ max (n : ℝ) 1 - 1 := Real.log_le_sub_one_of_pos this
    _ ≤ n := by
      have := (n.cast_nonneg : (0 : ℝ) ≤ n)
      rw [sub_le_iff_le_add]
      exact max_le (by linarith) (by linarith)

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private theorem coefficient_height_measure_nonneg (f : F[X]) : 0 ≤ poly_height f :=
  Finset.sum_nonneg fun _ _ => height_elem_nonneg _

private theorem coefficient_height_bound_by_measure (f : F[X]) (i : ℕ) : ht (f.coeff i) ≤ poly_height f := by
  rcases le_or_gt i f.natDegree with h | h
  · exact Finset.single_le_sum (f := fun j => ht (f.coeff j)) (fun j _ => height_elem_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  · rw [coeff_eq_zero_of_natDegree_lt h, height_zero_height_bound_algebraic_independence]
    exact coefficient_height_measure_nonneg f

private theorem derivative_height_bound_monic {f : F[X]} (hf : f.Monic) {k : ℕ} (hk : f.natDegree = k)
    (from_membership : 1 ≤ k) {ρ : L} (hρ : aeval ρ f = 0) :
    ht (aeval ρ (derivative f)) ≤ 3 * k ^ 2 * (1 + poly_height f) := by
  set H := poly_height f
  have hH := coefficient_height_measure_nonneg f
  have h_main_hyp : ht ρ ≤ H + 1 := by
    linarith [height_of_algebraic_integer_bound_valuation_height_bounds_5 hf hρ, Real.log_two_lt_d9]
  have hlt : (derivative f).natDegree < k := hk ▸ natDegree_derivative_lt (by omega)
  rw [aeval_eq_sum_range' hlt]
  refine (height_sum_bound_computable_height_bounds_2_3 _ _).trans ?_
  have log_height_bound : ∀ i ∈ Finset.range k,
      ht ((derivative f).coeff i • ρ ^ i) + Real.log 2 ≤ H + k + k * (H + 1) + 1 := by
    intro i hi
    have hi' : (i : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hi).le
    rw [Algebra.smul_def, coeff_derivative]
    have h1 := height_mul_le_add_height_bound_algebraic_independence (algebraMap F L (f.coeff (i + 1) * (i + 1))) (ρ ^ i)
    rw [height_invariant_under_extension, ht_pow] at h1
    have h2 := height_mul_le_add_height_bound_algebraic_independence (f.coeff (i + 1)) ((i : F) + 1)
    have h3 : ht ((i : F) + 1) ≤ k := by
      have := height_natural_number_bound_computable_height_bounds_2 (L := F) (i + 1)
      push_cast at this
      have : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Finset.mem_range.mp hi
      push_cast at this
      linarith
    have h4 := coefficient_height_bound_by_measure f (i + 1)
    have h5 : (i : ℝ) * ht ρ ≤ k * (H + 1) :=
      mul_le_mul hi' h_main_hyp (height_elem_nonneg ρ) (by positivity)
    linarith [Real.log_two_lt_d9]
  refine (Finset.sum_le_sum log_height_bound).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast from_membership
  have degree_le_x : (k : ℝ) ≤ k ^ 2 := by nlinarith
  have scaled_k_pow8_eq : (k : ℝ) * H ≤ k ^ 2 * H := mul_le_mul_of_nonneg_right degree_le_x hH
  nlinarith

end measure_minkowski_constructions

section finsupp_weight_filtration

variable {F : Type} [Field F] [NumberField F]

private theorem discriminant_log_nonneg_valuation_height_bounds_5 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast this

omit [NumberField F] in
private theorem root_of_monic_integral_is_integral_computable_height_bounds_2 {L : Type} [Field L] [NumberField L] [Algebra F L]
    {f : F[X]} (h_nat_degree_bound : f.Monic) (total_coeff_degree : f.natDegree ≠ 0) (hint : ∀ i, IsIntegral ℤ (f.coeff i))
    {ρ : L} (hρ : aeval ρ f = 0) : IsIntegral ℤ ρ :=
  IsIntegral.of_aeval_monic_of_isIntegral_coeff (p := f.map (algebraMap F L)) (h_nat_degree_bound.map _)
    (by rwa [natDegree_map]) (by rw [eval_map_algebraMap, hρ]; exact isIntegral_zero)
    (fun i => by rw [coeff_map]; exact (hint i).algebraMap)

private theorem real_inequality_simplification_computable_height_bounds_2 {lL def_index_map h H₁ : ℝ} {n iterated_shift_composition B : ℕ} (hn : n ≤ B) (hd : iterated_shift_composition ≤ B)
    (hB : 1 ≤ B) (h_main_goal : 0 ≤ def_index_map) (height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h) (hh : h ≤ H₁) (hH₁ : 1 ≤ H₁)
    (reduce_polynomial_identity_to_S : lL ≤ n * def_index_map + 2 * iterated_shift_composition * (n : ℝ) ^ 2 * ((iterated_shift_composition * n + 1) * h + 1)) :
    lL ≤ B * def_index_map + 6 * (B : ℝ) ^ 5 * H₁ := by
  have hn' : (n : ℝ) ≤ B := by exact_mod_cast hn
  have hd' : (iterated_shift_composition : ℝ) ≤ B := by exact_mod_cast hd
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h1 : (n : ℝ) * def_index_map ≤ B * def_index_map := mul_le_mul_of_nonneg_right hn' h_main_goal
  have h2 : 2 * iterated_shift_composition * (n : ℝ) ^ 2 * ((iterated_shift_composition * n + 1) * h + 1) ≤
      2 * B * (B : ℝ) ^ 2 * ((B * B + 1) * H₁ + 1) := by
    gcongr
  have h3 : (B * B + 1 : ℝ) * H₁ + 1 ≤ 3 * (B : ℝ) ^ 2 * H₁ := by
    have h_lin_form_bound : (1 : ℝ) ≤ (B : ℝ) ^ 2 := one_le_pow₀ hB'
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ H₁) h_lin_form_bound
    nlinarith
  have h4 : 2 * B * (B : ℝ) ^ 2 * ((B * B + 1) * H₁ + 1) ≤ 2 * B * (B : ℝ) ^ 2 * (3 * B ^ 2 * H₁) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

private theorem height_bound_perfect_power (h_extra_63 : discriminant_bound_adjoin) {c : ℕ → ℝ}
    (hc : ∀ D, height_bound_two_mth_power_diff D (c D)) {k : ℕ} (hk : 2 ≤ k) {f : F[X]} (h_nat_degree_bound : f.Monic)
    (total_coeff_degree : f.natDegree = k) (hsq : Squarefree f) (hint : ∀ i, IsIntegral ℤ (f.coeff i))
    (S : Finset (HeightOneSpectrum (𝓞 F))) {m : ℕ} (hm : 3 ≤ m) {x y : F}
    (hx : integral_outside_set S x) (hy : y ≠ 0) (hxy : y ^ m = f.eval x) :
    ∃ D ≤ finrank ℚ F * k ^ 2, ht x ≤ |c D| * (30 * ((finrank ℚ F * k ^ 2 : ℕ) : ℝ) ^ 6 *
      (1 + poly_height f + Real.log |(discr F : ℝ)| + sum_log_abs_norm_valuation_height_bounds_5 S)) := by
  classical
  set d := finrank ℚ F with hd
  set H := poly_height f with h_height_def
  set discr_log_bound_height_bound_monomial_system := Real.log |(discr F : ℝ)| with h_log_d_le_e
  set B := d * k ^ 2 with b_def
  have hH : 0 ≤ H := coefficient_height_measure_nonneg f
  have h_discr_nonneg : 0 ≤ discr_log_bound_height_bound_monomial_system := discriminant_log_nonneg_valuation_height_bounds_5 F
  have moller_column_decomposition : 1 ≤ d := Module.finrank_pos
  have degree_le_x : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have transition_matrix_existence : f.natDegree ≠ 0 := by omega
  obtain ⟨L₁, _, _, _, e₁, he₁, adjoin_reduction_fn, hn₁⟩ := root_in_number_field_extension (f := f) (by omega)
  have is_root_mapped : IsRoot (f.map (algebraMap F L₁)) e₁ := by
    simpa [IsRoot] using he₁
  set g := f.map (algebraMap F L₁) /ₘ (X - C e₁) with hg
  have hfg : (X - C e₁) * g = f.map (algebraMap F L₁) := mul_divByMonic_eq_iff_isRoot.mpr is_root_mapped
  have h_nat_degree_le_p : g.natDegree = k - 1 := by
    rw [hg, natDegree_divByMonic _ (monic_X_sub_C e₁), natDegree_map, total_coeff_degree, natDegree_X_sub_C]
  have independent_on_Z : g.eval e₁ ≠ 0 := by
    have h := hsep.aeval_derivative_ne_zero he₁
    rw [← eval_map_algebraMap, ← derivative_map, ← hfg] at h
    simpa [derivative_mul] using h
  obtain ⟨L, _, _, _, e₂, he₂, h_root_in_extension, hn₂⟩ := root_in_number_field_extension (f := g) (by omega)
  let _ : Algebra F L := ((algebraMap L₁ L).comp (algebraMap F L₁)).toAlgebra
  have : IsScalarTower F L₁ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set E₁ := algebraMap L₁ L e₁ with h_e1_def
  have h_approx_condition : aeval E₁ f = 0 := by rw [aeval_algebraMap_apply, he₁, map_zero]
  have h_prob_indep_bound : aeval e₂ f = 0 := by
    rw [← aeval_map_algebraMap L₁, ← hfg, map_mul, he₂, mul_zero]
  have kernel_nonzero : E₁ ≠ e₂ := by
    intro h
    apply independent_on_Z
    have h' : aeval E₁ g = 0 := h ▸ he₂
    rw [aeval_algebraMap_apply, coe_aeval_eq_eval] at h'
    exact (map_eq_zero _).mp h'
  have h_is_integral_13 : IsIntegral ℤ E₁ := root_of_monic_integral_is_integral_computable_height_bounds_2 h_nat_degree_bound transition_matrix_existence hint h_approx_condition
  have e2_is_integral : IsIntegral ℤ e₂ := root_of_monic_integral_is_integral_computable_height_bounds_2 h_nat_degree_bound transition_matrix_existence hint h_prob_indep_bound
  have h_finrank_mul_2 : finrank ℚ L₁ = d * finrank F L₁ := (Module.finrank_mul_finrank ℚ F L₁).symm
  have tower_degree_lower_bound : finrank ℚ L = finrank ℚ L₁ * finrank L₁ L :=
    (Module.finrank_mul_finrank ℚ L₁ L).symm
  have h_finrank_le_4 : finrank F L₁ ≤ k := total_coeff_degree ▸ hn₁
  have h_finrank_le_2 : finrank L₁ L ≤ k := by omega
  have finrank_bound_4 : finrank ℚ L₁ ≤ B := by
    rw [h_finrank_mul_2, b_def]; exact Nat.mul_le_mul_left d (h_finrank_le_4.trans degree_le_x)
  have h_intro_var2 : finrank ℚ L ≤ B := by
    rw [tower_degree_lower_bound, h_finrank_mul_2, b_def, pow_two, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left d h_finrank_le_4) h_finrank_le_2
  have hH₁ : 1 ≤ H + 1 := by linarith
  have h_lift_prop : ht e₁ ≤ H + 1 := by
    linarith [height_of_algebraic_integer_bound_valuation_height_bounds_5 h_nat_degree_bound he₁, Real.log_two_lt_d9]
  have h_ht_bound_2 : ht E₁ ≤ H + 1 := by
    linarith [height_of_algebraic_integer_bound_valuation_height_bounds_5 h_nat_degree_bound h_approx_condition, Real.log_two_lt_d9]
  have ht_bound_5 : ht e₂ ≤ H + 1 := by
    linarith [height_of_algebraic_integer_bound_valuation_height_bounds_5 h_nat_degree_bound h_prob_indep_bound, Real.log_two_lt_d9]
  have h_discr_log_bound : Real.log |(discr L₁ : ℝ)| ≤ B * discr_log_bound_height_bound_monomial_system + 6 * (B : ℝ) ^ 5 * (H + 1) :=
    real_inequality_simplification_computable_height_bounds_2 (h_finrank_le_4.trans (degree_le_x.trans (Nat.le_mul_of_pos_left _ moller_column_decomposition)))
      (Nat.le_mul_of_pos_right d (by positivity)) hB1 h_discr_nonneg (height_elem_nonneg _) h_lift_prop hH₁
      (h_extra_63 F L₁ e₁ adjoin_reduction_fn)
  have hDL : Real.log |(discr L : ℝ)| ≤
      B * Real.log |(discr L₁ : ℝ)| + 6 * (B : ℝ) ^ 5 * (H + 1) :=
    real_inequality_simplification_computable_height_bounds_2 (h_finrank_le_2.trans (degree_le_x.trans (Nat.le_mul_of_pos_left _ moller_column_decomposition))) finrank_bound_4 hB1
      (discriminant_log_nonneg_valuation_height_bounds_5 L₁) (height_elem_nonneg _) ht_bound_5 hH₁ (h_extra_63 L₁ L e₂ h_root_in_extension)
  set d₁ := aeval E₁ (derivative f)
  set d₂ := aeval e₂ (derivative f)
  have hd₁ : d₁ ≠ 0 := hsep.aeval_derivative_ne_zero h_approx_condition
  have hd₂ : d₂ ≠ 0 := hsep.aeval_derivative_ne_zero h_prob_indep_bound
  set T := primes_over_finite_set_valuation_height_bounds_5 L S ∪ (support_finset d₁ ∪ support_finset d₂) with hT
  have height_bound_witness : sum_log_abs_norm_valuation_height_bounds_5 T ≤ sum_log_abs_norm_valuation_height_bounds_5 S + 2 * ht d₁ + 2 * ht d₂ := by
    have := (union_le_x (primes_over_finite_set_valuation_height_bounds_5 L S) (support_finset d₁ ∪ support_finset d₂)).trans
      (add_le_add (card_primes_over_le_card_S S) ((union_le_x _ _).trans
        (add_le_add (support_sum_le_two_height d₁) (support_sum_le_two_height d₂))))
    linarith
  have h_deriv_height_bound := derivative_height_bound_monic h_nat_degree_bound total_coeff_degree (by omega) h_approx_condition
  have h_deriv_height := derivative_height_bound_monic h_nat_degree_bound total_coeff_degree (by omega) h_prob_indep_bound
  set p := f.map (algebraMap F L)
  have h_eval_zero_6 : ∀ i, IsIntegral ℤ (p.coeff i) := fun i => by
    rw [coeff_map]; exact (hint i).algebraMap
  have hxL : integral_outside_set T (algebraMap F L x) := fun v boolean_component_weight =>
    integral_outside_set.preserved_under_extension_valuation_height_bounds_5_4 hx v fun h => boolean_component_weight (Finset.mem_union_left _ h)
  have hyL : algebraMap F L y ≠ 0 := (_root_.map_ne_zero _).mpr hy
  have algebra_map_eq_eval : algebraMap F L y ^ m = p.eval (algebraMap F L x) := by
    rw [← map_pow, hxy, eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
  have hunit : ∀ {z : L} (hz : z ≠ 0), ∀ v ∉ support_finset z, v.valuation L z = 1 :=
    fun hz v boolean_component_weight => not_not.mp fun h => boolean_component_weight ((mem_support_iff_valuation_ne_one hz).mpr h)
  have h_vardi : rth_power_unit_outside_set T m (algebraMap F L x - E₁) :=
    valuation_power_near_root h_eval_zero_6 h_is_integral_13 (by rw [eval_map_algebraMap, h_approx_condition])
      (fun v boolean_component_weight => by
        rw [derivative_map, eval_map_algebraMap]
        exact hunit hd₁ v fun h => boolean_component_weight (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
      hxL hyL algebra_map_eq_eval
  have rth_power_outside : rth_power_unit_outside_set T m (algebraMap F L x - e₂) :=
    valuation_power_near_root h_eval_zero_6 e2_is_integral (by rw [eval_map_algebraMap, h_prob_indep_bound])
      (fun v boolean_component_weight => by
        rw [derivative_map, eval_map_algebraMap]
        exact hunit hd₂ v fun h => boolean_component_weight (Finset.mem_union_right _ (Finset.mem_union_right _ h)))
      hxL hyL algebra_map_eq_eval
  have coord_ne_zero : ∀ {e : L}, aeval e f = 0 → algebraMap F L x ≠ e := by
    intro e he h
    rw [h, eval_map_algebraMap, he] at algebra_map_eq_eval
    exact hyL (pow_eq_zero_iff'.mp algebra_map_eq_eval).1
  have htwo := hc (finrank ℚ L) L rfl T m E₁ e₂ (algebraMap F L x) hm h_is_integral_13 e2_is_integral kernel_nonzero hxL
    (coord_ne_zero h_approx_condition) (coord_ne_zero h_prob_indep_bound) h_vardi rth_power_outside
  rw [height_invariant_under_extension] at htwo
  refine ⟨finrank ℚ L, h_intro_var2, ?_⟩
  set Q := 1 + ht E₁ + ht e₂ + Real.log |(discr L : ℝ)| + sum_log_abs_norm_valuation_height_bounds_5 T
  have h_log_height_nonneg_2 : 0 ≤ Q := by
    have := nonneg_valuation_height_bounds_5_2 T
    have := discriminant_log_nonneg_valuation_height_bounds_5 L
    have := height_elem_nonneg E₁
    have := height_elem_nonneg e₂
    positivity
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have transfer_prop_a : ((k : ℝ)) ^ 2 ≤ B := by
    have : k ^ 2 ≤ B := Nat.le_mul_of_pos_left _ moller_column_decomposition
    exact_mod_cast this
  have etale_lifting_3 : (B : ℝ) ≤ B ^ 6 := le_self_pow₀ hB' (by norm_num)
  have h_sq_le_pow6 : (B : ℝ) ^ 2 ≤ B ^ 6 := pow_le_pow_right₀ hB' (by norm_num)
  have chain_link : (B : ℝ) ^ 5 ≤ B ^ 6 := pow_le_pow_right₀ hB' (by norm_num)
  have hN := nonneg_valuation_height_bounds_5_2 S
  have hQ : Q ≤ 30 * (B : ℝ) ^ 6 * (1 + H + discr_log_bound_height_bound_monomial_system + sum_log_abs_norm_valuation_height_bounds_5 S) := by
    have h1 : (B : ℝ) * Real.log |(discr L₁ : ℝ)| ≤ B * (B * discr_log_bound_height_bound_monomial_system + 6 * (B : ℝ) ^ 5 * (H + 1)) :=
      mul_le_mul_of_nonneg_left h_discr_log_bound (by positivity)
    have h2 : (B : ℝ) ^ 2 * discr_log_bound_height_bound_monomial_system ≤ B ^ 6 * discr_log_bound_height_bound_monomial_system := mul_le_mul_of_nonneg_right h_sq_le_pow6 h_discr_nonneg
    have h3 : (B : ℝ) ^ 5 * (H + 1) ≤ B ^ 6 * (H + 1) := mul_le_mul_of_nonneg_right chain_link (by linarith)
    have h4 : (k : ℝ) ^ 2 * (1 + H) ≤ B ^ 6 * (1 + H) :=
      mul_le_mul_of_nonneg_right (transfer_prop_a.trans etale_lifting_3) (by linarith)
    have h5 : sum_log_abs_norm_valuation_height_bounds_5 S ≤ B ^ 6 * sum_log_abs_norm_valuation_height_bounds_5 S := le_mul_of_one_le_left hN (hB'.trans etale_lifting_3)
    have reduction_coordinate_height_dichotomy : (1 : ℝ) ≤ B ^ 6 := hB'.trans etale_lifting_3
    nlinarith
  calc ht x ≤ c (finrank ℚ L) * Q := htwo
    _ ≤ |c (finrank ℚ L)| * Q := mul_le_mul_of_nonneg_right (le_abs_self _) h_log_height_nonneg_2
    _ ≤ _ := by
      rw [show ((d * k ^ 2 : ℕ) : ℝ) = B from rfl]
      exact mul_le_mul_of_nonneg_left hQ (abs_nonneg _)

end finsupp_weight_filtration

theorem computable_pair_from_strong_computable {c : ℕ → ℕ} (hc : uniform_bound_property_b_def c) :
    uniform_bound_property_d_def (weighted_partial_sum_computable_height_bounds_2 c) := by
  intro d k hk F _ _ hF f h_nat_degree_bound total_coeff_degree hsq hint S m x y hm hx _ hxy
  subst hF
  have hc' : ∀ D, height_bound_two_mth_power_diff D ((c D : ℕ) : ℝ) := hc
  set B := finrank ℚ F * k ^ 2 with b_def
  set sc := ∑ j ∈ Finset.range (B + 1), ((c j : ℕ) : ℝ) with eval2_homogeneous_scaling_compatible_embedding_lifting
  have hconst : ((weighted_partial_sum_computable_height_bounds_2 c (finrank ℚ F) k : ℕ) : ℝ) =
      sc * (30 * ((B : ℕ) : ℝ) ^ 6) + 1 := by
    simp only [weighted_partial_sum_computable_height_bounds_2, eval2_homogeneous_scaling_compatible_embedding_lifting, b_def]
    push_cast
    ring
  rw [hconst]
  set R := 1 + poly_height f + Real.log |(discr F : ℝ)| + sum_log_abs_norm_valuation_height_bounds_5 S
  have hR : 1 ≤ R := by
    have := coefficient_height_measure_nonneg f
    have := discriminant_log_nonneg_valuation_height_bounds_5 F
    have := nonneg_valuation_height_bounds_5_2 S
    linarith
  have hC : 0 ≤ sc * (30 * ((B : ℕ) : ℝ) ^ 6) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  rcases eq_or_ne y 0 with rfl | hy
  · have bounded_integral_power_and_root : aeval x f = 0 := by
      have m_ge_three : 3 ≤ m := hm
      rw [coe_aeval_eq_eval, ← hxy, zero_pow (by omega)]
    have h := height_of_algebraic_integer_bound_valuation_height_bounds_5 (L := F) h_nat_degree_bound bounded_integral_power_and_root
    have : ht x ≤ R := by linarith [Real.log_two_lt_d9, discriminant_log_nonneg_valuation_height_bounds_5 F, nonneg_valuation_height_bounds_5_2 S]
    nlinarith
  · obtain ⟨D, hD, hb⟩ := height_bound_perfect_power discriminant_bound_for_field_adjoin (c := fun j => ((c j : ℕ) : ℝ)) hc' hk h_nat_degree_bound
      total_coeff_degree hsq hint S hm hx hy hxy
    rw [Nat.abs_cast] at hb
    have h_entropy_bound_4 : ((c D : ℕ) : ℝ) ≤ sc :=
      Finset.single_le_sum (f := fun j => ((c j : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hD))
    have t_pow_bound : 0 ≤ 30 * ((B : ℕ) : ℝ) ^ 6 * R := by
      have : (0 : ℝ) ≤ R := by linarith
      positivity
    calc ht x ≤ ((c D : ℕ) : ℝ) * (30 * ((B : ℕ) : ℝ) ^ 6 * R) := hb
      _ ≤ sc * (30 * ((B : ℕ) : ℝ) ^ 6 * R) := mul_le_mul_of_nonneg_right h_entropy_bound_4 t_pow_bound
      _ ≤ _ := by nlinarith

end computable_height_bounds_2
