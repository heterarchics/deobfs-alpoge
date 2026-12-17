module
public import Proofs.height_bound_predicates
public import Proofs.valuation_height_bounds_15
public import Proofs.height_discriminant_bounds_2

@[expose] public section

namespace computable_height_bounds_2

open diophantine_approximation_height_bounds valuation_height_bounds_4 Polynomial

def bound_expr (c : ℕ → ℕ) (k H : ℕ) : ℕ :=
  let N := H ^ (k + 1)
  let R := (k + 1) * N + 1
  let P := 1 + 2 * R + 12 * k ^ 12 * R + 2 * H + 4 * ((k + 1) * (2 ^ k * N + k * R + 1))
  3 * k ^ 2 + 2 * ((k + 1) * H + k * ((∑ j ∈ Finset.range (k ^ 2 + 1), c j) * P))

theorem bound_expr_monotone_2 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (k H : ℕ) :
    bound_expr c k H ≤ bound_expr c' k H := by
  unfold bound_expr
  have : ∑ j ∈ Finset.range (k ^ 2 + 1), c j ≤ ∑ j ∈ Finset.range (k ^ 2 + 1), c' j :=
    Finset.sum_le_sum fun j _ => h j
  dsimp only
  gcongr

theorem bound_expr_computable {c : ℕ → ℕ} (hc : Computable c) :
    Computable₂ (bound_expr c) := by
  have add : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun a => f a + g a :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun a => f a * g a :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have pow : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun a => f a ^ g a :=
    fun hf hg => (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
  have card_le_pow_self : ∀ n : ℕ, Computable fun _ : ℕ × ℕ => n := fun n => Computable.const n
  have hs : Computable fun n : ℕ => ∑ j ∈ Finset.range n, c j := by
    refine (Computable.nat_rec (f := id) (g := fun _ => 0)
      (h := fun _ (p : ℕ × ℕ) => p.2 + c p.1) Computable.id (Computable.const 0)
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hc.comp (Computable.fst.comp Computable.snd))).to₂).of_eq fun n => ?_
    induction n with
    | zero => simp
    | succ n ih => simp [Finset.sum_range_succ, ← ih]
  have hk : Computable fun a : ℕ × ℕ => a.1 := Computable.fst
  have hH : Computable fun a : ℕ × ℕ => a.2 := Computable.snd
  have hN := pow hH (add hk (card_le_pow_self 1))
  have hR := add (mul (add hk (card_le_pow_self 1)) hN) (card_le_pow_self 1)
  have hP := add (add (add (add (card_le_pow_self 1) (mul (card_le_pow_self 2) hR)) (mul (mul (card_le_pow_self 12) (pow hk (card_le_pow_self 12))) hR))
    (mul (card_le_pow_self 2) hH)) (mul (card_le_pow_self 4) (mul (add hk (card_le_pow_self 1)) (add (add (mul (pow (card_le_pow_self 2) hk) hN)
      (mul hk hR)) (card_le_pow_self 1))))
  have hS : Computable fun a : ℕ × ℕ => ∑ j ∈ Finset.range (a.1 ^ 2 + 1), c j :=
    hs.comp (add (pow hk (card_le_pow_self 2)) (card_le_pow_self 1))
  exact (add (mul (card_le_pow_self 3) (pow hk (card_le_pow_self 2))) (mul (card_le_pow_self 2) (add (mul (add hk (card_le_pow_self 1)) hH)
    (mul hk (mul hS hP))))).of_eq fun a => rfl


open NumberField IsDedekindDomain Module WithZero

section Local

variable {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))

private theorem valuation_integral_element_bounded {z : L} (hz : IsIntegral ℤ z) :
    v.valuation L z ≤ 1 :=
  v.valuation_le_one (K := L) (⟨z, hz⟩ : 𝓞 L)

private theorem valuation_bounded_by_one_valuation_height_bounds_5 (n : ℤ) : v.valuation L (n : L) ≤ 1 := by
  simpa using v.valuation_le_one (K := L) (n : 𝓞 L)

private theorem valuation_polynomial_eval_bounded_computable_height_bounds_2 {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1)
    {z : L} (hz : v.valuation L z ≤ 1) : v.valuation L (p.eval z) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp i) (pow_le_one' hz _)

private theorem taylor_eval_valuation_identity {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1)
    {e z : L} (he : v.valuation L e ≤ 1)
    (hd : v.valuation L ((taylor e p).coeff (p.rootMultiplicity e)) = 1)
    (h_pos_im : v.valuation L (z - e) < 1) :
    v.valuation L (p.eval z) = v.valuation L (z - e) ^ p.rootMultiplicity e := by
  have pred_trace : (taylor e p).natTrailingDegree = p.rootMultiplicity e := by
    rw [taylor_apply, rootMultiplicity_eq_natTrailingDegree]
  set r := p.rootMultiplicity e
  set q := taylor e p
  set t := z - e
  have hq : ∀ i, v.valuation L (q.coeff i) ≤ 1 := fun i => by
    rw [taylor_coeff]
    refine valuation_polynomial_eval_bounded_computable_height_bounds_2 v (fun n => ?_) he
    rw [hasseDeriv_coeff, map_mul]
    exact mul_le_one' (by simpa using valuation_bounded_by_one_valuation_height_bounds_5 v ((n + i).choose i : ℤ)) (hp _)
  obtain ⟨Q, hQ⟩ : X ^ r ∣ q := by
    rw [X_pow_dvd_iff]
    intro d hd
    exact coeff_eq_zero_of_lt_natTrailingDegree (pred_trace ▸ hd)
  have one_minus_eps_commutes_with_ad : ∀ i, Q.coeff i = q.coeff (i + r) := fun i => by
    rw [hQ, coeff_X_pow_mul', ite_eq_left_iff.2 (fun h => absurd (Nat.le_add_left r i) h),
      Nat.add_sub_cancel]
  have h0 : Q.coeff 0 = q.coeff r := by rw [one_minus_eps_commutes_with_ad, zero_add]
  have hx : p.eval z = t ^ r * Q.eval t := by
    rw [show p.eval z = q.eval t by rw [taylor_eval, sub_add_cancel], hQ, eval_mul, eval_pow,
      eval_X]
  have e2 : Q.eval t = t * (divX Q).eval t + Q.coeff 0 := by
    conv_lhs => rw [← X_mul_divX_add Q]
    rw [eval_add, eval_mul, eval_X, eval_C]
  have hr : v.valuation L ((divX Q).eval t) ≤ 1 :=
    valuation_polynomial_eval_bounded_computable_height_bounds_2 v (fun i => by rw [coeff_divX, one_minus_eps_commutes_with_ad]; exact hq _) h_pos_im.le
  have hlt : v.valuation L (t * (divX Q).eval t) < v.valuation L (Q.coeff 0) := by
    rw [h0, hd, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) h_pos_im
  rw [hx, map_mul, map_pow, e2, Valuation.map_add_eq_of_lt_right _ hlt, h0, hd, mul_one]

private theorem valuation_factorization_constraint {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1)
    {e z a y : L} {j m : ℕ} (he : v.valuation L e ≤ 1) (hz : v.valuation L z ≤ 1)
    (ha : v.valuation L a = 1)
    (hd : v.valuation L ((taylor e p).coeff (p.rootMultiplicity e)) = 1) (hy : y ≠ 0)
    (h_pos_im : z ≠ e) (hpz : p.eval z = a ^ j * y ^ m) :
    ∃ α β : ℤ, v.valuation L (z - e) = exp α ∧ (p.rootMultiplicity e : ℤ) * α = m * β := by
  have hy0 : v.valuation L y ≠ 0 := by simpa using hy
  have norm_nonneg_z : v.valuation L (z - e) ≠ 0 := by simpa using sub_ne_zero.2 h_pos_im
  rcases (Valuation.map_sub_le _ hz he).lt_or_eq with hlt | heq
  · refine ⟨log (v.valuation L (z - e)), log (v.valuation L y), (exp_log norm_nonneg_z).symm, ?_⟩
    have key := taylor_eval_valuation_identity v hp he hd hlt
    rw [hpz, map_mul, map_pow, map_pow, ha, one_pow, one_mul] at key
    rw [← exp_log hy0, ← exp_log norm_nonneg_z, ← exp_nsmul, ← exp_nsmul] at key
    have := exp_injective key
    simp only [nsmul_eq_mul] at this
    linarith
  · exact ⟨0, 0, by rw [heq, exp_zero], by simp⟩

private theorem valuation_power_condition_on_complement {S : Finset (HeightOneSpectrum (𝓞 L))} {r : ℕ} {z : L}
    (h : ∀ v ∉ S, ∃ t : ℤ, v.valuation L z = exp ((r : ℤ) * t)) : rth_power_unit_outside_set S r z := by
  intro v boolean_component_weight
  obtain ⟨t, ht⟩ := h v boolean_component_weight
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer L
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    exact absurd hπ.symm (by simp)
  refine ⟨π ^ (-t), zpow_ne_zero _ pi_ne_zero_2, ?_⟩
  rw [map_div₀, map_pow, map_zpow₀, hπ, ht, ← exp_zsmul, ← exp_nsmul, div_eq_one_iff_eq
    (by simp)]
  congr 1
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

end Local

private theorem divisibility_from_linear_relation {k K m : ℕ} {α β : ℤ} (hk : k ∣ K) (hm : 0 < m)
    (h : (k : ℤ) * α = m * β) : ((m / Nat.gcd m K : ℕ) : ℤ) ∣ α := by
  have hg : 0 < Nat.gcd m K := Nat.gcd_pos_of_pos_left _ hm
  have hcop : IsCoprime ((m / Nat.gcd m K : ℕ) : ℤ) ((K / Nat.gcd m K : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.coprime_div_gcd_div_gcd hg)
  obtain ⟨j, hj⟩ := hk
  have minpoly_nat_degree_ne_zero : (m : ℤ) ∣ (K : ℤ) * α := ⟨j * β, by rw [hj]; push_cast; linear_combination j * h⟩
  have hm' : (m : ℤ) = ((m / Nat.gcd m K : ℕ) : ℤ) * (Nat.gcd m K : ℤ) := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left m K)).symm
  have hK' : (K : ℤ) = ((K / Nat.gcd m K : ℕ) : ℤ) * (Nat.gcd m K : ℤ) := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right m K)).symm
  have hg0 : ((Nat.gcd m K : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [hm', hK', mul_right_comm] at minpoly_nat_degree_ne_zero
  exact hcop.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_right hg0).1 minpoly_nat_degree_ne_zero)

section measure_minkowski_constructions

variable {L : Type} [Field L] [NumberField L]

private theorem height_sum_bound_computable_height_bounds_2_3 {ι : Type} (s : Finset ι) (g : ι → L) :
    ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [height_add_le_log2_add_height_bound_algebraic_independence (g a) (∑ i ∈ s, g i)]

private theorem height_bound_for_integers {z : ℤ} {N : ℕ} (h : |z| ≤ N) : ht (z : L) ≤ N := by
  rw [height_int_le_natAbs_mul_log2]
  have h1 : max |(z : ℝ)| 1 ≤ max (N : ℝ) 1 :=
    max_le_max (by rw [← Int.cast_abs]; exact_mod_cast h) le_rfl
  have hN := (N.cast_nonneg : (0 : ℝ) ≤ N)
  calc Real.log (max |(z : ℝ)| 1) ≤ Real.log (max (N : ℝ) 1) :=
        Real.log_le_log (by positivity) h1
    _ ≤ max (N : ℝ) 1 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ ≤ N := by rw [sub_le_iff_le_add]; exact max_le (by linarith) (by linarith)

private theorem taylor_coeff_height_bound {g : ℤ[X]} {k N : ℕ} {R : ℝ} (hgk : g.natDegree ≤ k)
    (h_g_le_n : ∀ i, |g.coeff i| ≤ N) {e : L} (he : ht e ≤ R) (j : ℕ) :
    ht ((taylor e (g.map (algebraMap ℤ L))).coeff j) ≤ (k + 1) * (2 ^ k * N + k * R + 1) := by
  set p := g.map (algebraMap ℤ L)
  have hR : 0 ≤ R := (height_elem_nonneg e).trans he
  have hlt : (hasseDeriv j p).natDegree < k + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le p j).trans (Nat.sub_le_of_le_add
      ((natDegree_map_le).trans (hgk.trans (Nat.le_add_right _ _)))))
  rw [taylor_coeff, eval_eq_sum_range' hlt]
  refine (height_sum_bound_computable_height_bounds_2_3 _ _).trans ?_
  have log_height_bound : ∀ i ∈ Finset.range (k + 1),
      ht ((hasseDeriv j p).coeff i * e ^ i) + Real.log 2 ≤ 2 ^ k * N + k * R + 1 := by
    intro i hi
    have hik : (i : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc : (hasseDeriv j p).coeff i = (((i + j).choose j * g.coeff (i + j) : ℤ) : L) := by
      rw [hasseDeriv_coeff, coeff_map]
      push_cast
      rfl
    have hb : |((i + j).choose j * g.coeff (i + j) : ℤ)| ≤ ((2 ^ k * N : ℕ) : ℤ) := by
      rcases eq_or_ne (g.coeff (i + j)) 0 with h0 | h0
      · rw [h0, mul_zero, abs_zero]; positivity
      · have hij : i + j ≤ k := (le_natDegree_of_ne_zero h0).trans hgk
        have hch : (i + j).choose j ≤ 2 ^ k :=
          (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hij)
        rw [abs_mul, Nat.abs_cast]
        push_cast
        exact mul_le_mul (by exact_mod_cast hch) (h_g_le_n _) (abs_nonneg _) (by positivity)
    have h1 := height_mul_le_add_height_bound_algebraic_independence ((hasseDeriv j p).coeff i) (e ^ i)
    rw [ht_pow, hc] at h1
    have h2 := height_bound_for_integers (L := L) hb
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h2
    rw [hc]
    have h3 : (i : ℝ) * ht e ≤ k * R := mul_le_mul hik he (height_elem_nonneg e) (by positivity)
    linarith [Real.log_two_lt_d9]
  refine (Finset.sum_le_sum log_height_bound).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  rfl

end measure_minkowski_constructions

section Field

private theorem discriminant_log_nonneg_valuation_height_bounds_5 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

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
  have h4 : 2 * B * (B : ℝ) ^ 2 * ((B * B + 1) * H₁ + 1) ≤
      2 * B * (B : ℝ) ^ 2 * (3 * B ^ 2 * H₁) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

private theorem integral_normalization_coeff_bound {f : ℤ[X]} {k H : ℕ} (hf : f ≠ 0)
    (hk : f.natDegree ≤ k) (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (i : ℕ) :
    |(integralNormalization f).coeff i| ≤ ((H ^ (k + 1) : ℕ) : ℤ) := by
  have one_le_h : (1 : ℤ) ≤ H := (Int.one_le_abs (leadingCoeff_ne_zero.2 hf)).trans (hH _)
  push_cast
  by_cases hi : i = f.natDegree
  · rw [hi, integralNormalization_coeff_natDegree hf, abs_one]
    exact one_le_pow₀ one_le_h
  · rw [integralNormalization_coeff_ne_natDegree hi, abs_mul, abs_pow]
    calc |f.coeff i| * |f.leadingCoeff| ^ (f.natDegree - 1 - i)
        ≤ (H : ℤ) * (H : ℤ) ^ (f.natDegree - 1 - i) :=
          mul_le_mul (hH i) (pow_le_pow_left₀ (abs_nonneg _) (hH _) _) (by positivity)
            (by positivity)
      _ = (H : ℤ) ^ (f.natDegree - 1 - i + 1) := by ring
      _ ≤ (H : ℤ) ^ (k + 1) := pow_le_pow_right₀ one_le_h (by omega)

private def log_height_bound_constant (k H : ℕ) : ℕ :=
  1 + 2 * ((k + 1) * H ^ (k + 1) + 1) + 12 * k ^ 12 * ((k + 1) * H ^ (k + 1) + 1) + 2 * H +
    4 * ((k + 1) * (2 ^ k * H ^ (k + 1) + k * ((k + 1) * H ^ (k + 1) + 1) + 1))

private theorem log_x_upper_bound {c : ℕ → ℕ} (hc : uniform_bound_property_b_def c) {k H : ℕ}
    {f : ℤ[X]} (hk : f.natDegree ≤ k) (hH : ∀ i, |f.coeff i| ≤ (H : ℤ))
    (hf : 2 ≤ (f.rootSet ℂ).ncard) {x y : ℤ} {m : ℕ} (hm : 3 * k ^ 2 ≤ m) (hy : 2 ≤ |y|)
    (hxy : f.eval x = y ^ m) :
    Real.log (max |(x : ℝ)| 1) ≤
      (((∑ j ∈ Finset.range (k ^ 2 + 1), c j) * log_height_bound_constant k H : ℕ) : ℝ) := by
  classical
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨z₁, z₂, hz₁, hz₂, kernel_nonzero⟩ := (Set.one_lt_ncard_iff (rootSet_finite f ℂ)).1 hf
  rw [mem_rootSet] at hz₁ hz₂
  have ha0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 rational_in_zmultiples_implies_zero
  have hom_component_ne_zero : |f.leadingCoeff| ≤ (H : ℤ) := hH _
  have hn1 : 1 ≤ f.natDegree :=
    natDegree_pos_of_aeval_root rational_in_zmultiples_implies_zero hz₁.2 (fun t ht => by simpa using ht)
  have from_membership : 1 ≤ k := hn1.trans hk
  obtain ⟨g, hg⟩ : ∃ g, g = integralNormalization f := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_integralNormalization rational_in_zmultiples_implies_zero
  have h_nat_degree_le_p : g.natDegree = f.natDegree := hg ▸ natDegree_eq_of_degree_eq degree_integralNormalization
  obtain ⟨N, hN⟩ : ∃ N, N = H ^ (k + 1) := ⟨_, rfl⟩
  have h_g_le_n : ∀ i, |g.coeff i| ≤ (N : ℤ) := fun i => by
    rw [hg, hN]; exact integral_normalization_coeff_bound rational_in_zmultiples_implies_zero hk hH i
  have hw : ∀ z : ℂ, aeval z f = 0 → aeval ((f.leadingCoeff : ℂ) * z) g = 0 := fun z hz => by
    rw [hg]; simpa using integralNormalization_aeval_eq_zero hz (fun t ht => by simpa using ht)
  have monic_map : (g.map (algebraMap ℤ ℚ)).Monic := hgm.map _
  have h_nat_deg : (g.map (algebraMap ℤ ℚ)).natDegree = f.natDegree := by
    rw [hgm.natDegree_map, h_nat_degree_le_p]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (k + 1) * N + 1 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hR]; have := (N.cast_nonneg : (0 : ℝ) ≤ N); nlinarith
  have h_poly_height_bound : poly_height (g.map (algebraMap ℤ ℚ)) + Real.log 2 ≤ R := by
    have h1 : poly_height (g.map (algebraMap ℤ ℚ)) ≤ (k + 1) * N := by
      unfold poly_height
      refine (Finset.sum_le_sum (g := fun _ => (N : ℝ)) fun i _ => ?_).trans ?_
      · rw [coeff_map, eq_intCast]
        exact height_bound_for_integers (h_g_le_n i)
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h_nat_deg]
        have : ((f.natDegree + 1 : ℕ) : ℝ) ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hk
        exact mul_le_mul_of_nonneg_right this (N.cast_nonneg)
    rw [hR]
    linarith [Real.log_two_lt_d9]
  have gamma_matrix_eval_zero : ∀ {K : Type} [Field K] [NumberField K] {ρ : K}, aeval ρ g = 0 → ht ρ ≤ R :=
    fun hρ => (height_of_algebraic_integer_bound_valuation_height_bounds_5 monic_map (by rwa [aeval_map_algebraMap])).trans h_poly_height_bound

  obtain ⟨L₁, _, _, inst₁, ρ₁, h_psi_prop_4, adjoin_reduction_fn, hn₁⟩ :=
    root_in_number_field_extension (F := ℚ) (f := g.map (algebraMap ℤ ℚ)) (by omega)
  obtain rfl : inst₁ = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨P₁, hP₁⟩ : ∃ P₁, P₁ = (g.map (algebraMap ℤ ℚ)).map (algebraMap ℚ L₁) := ⟨_, rfl⟩
  have h_p1_ne_zero : P₁ ≠ 0 := hP₁ ▸ (monic_map.map _).ne_zero
  obtain ⟨g', hg'⟩ : ∃ g', g' = P₁ /ₘ (X - C ρ₁) ^ P₁.rootMultiplicity ρ₁ := ⟨_, rfl⟩
  have hfac : (X - C ρ₁) ^ P₁.rootMultiplicity ρ₁ * g' = P₁ :=
    hg' ▸ pow_mul_divByMonic_rootMultiplicity_eq P₁ ρ₁
  have h_eval_ne_zero_3 : g'.eval ρ₁ ≠ 0 := hg' ▸ eval_divByMonic_pow_rootMultiplicity_ne_zero ρ₁ h_p1_ne_zero
  have g_deg_le_f_deg : g'.natDegree ≤ f.natDegree := by
    rw [hg', natDegree_divByMonic _ ((monic_X_sub_C ρ₁).pow _), hP₁, (monic_map).natDegree_map,
      h_nat_deg]
    omega
  have g_prime_degree_pos : 0 < g'.natDegree := by
    by_contra h0
    obtain ⟨σ⟩ := (inferInstance : Nonempty (L₁ →+* ℂ))
    have hC := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
    have h_hg_at_zero : g' ≠ 0 := by
      rintro h
      rw [h, mul_zero] at hfac
      exact h_p1_ne_zero hfac.symm
    have h_derivation_in : σ (g'.coeff 0) ≠ 0 := by
      rw [_root_.map_ne_zero]
      intro h
      apply h_hg_at_zero
      rw [hC, h, C_0]
    have key : ∀ w : ℂ, aeval w g = 0 → w = σ ρ₁ := by
      intro w hw
      have h := congrArg (eval₂ σ w) hfac
      rw [hP₁, eval₂_map, eval₂_map,
        show (σ.comp (algebraMap ℚ L₁)).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ from
          RingHom.ext_int _ _, ← aeval_def, hw, hC, eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X,
        eval₂_C, eval₂_C] at h
      exact sub_eq_zero.1 (pow_eq_zero_iff'.1 ((mul_eq_zero.1 h).resolve_right h_derivation_in)).1
    exact kernel_nonzero (mul_left_cancel₀ (Int.cast_ne_zero.2 ha0 : (f.leadingCoeff : ℂ) ≠ 0)
      ((key _ (hw _ hz₁.2)).trans (key _ (hw _ hz₂.2)).symm))
  obtain ⟨L, _, _, _, ρ₂, rho_two_exists, h_root_in_extension, hn₂⟩ := root_in_number_field_extension (F := L₁) g_prime_degree_pos
  have : IsScalarTower ℚ L₁ L := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ L), eq_ratCast (algebraMap ℚ L₁), map_ratCast]
  obtain ⟨E₁, h_approx_condition⟩ : ∃ E₁, E₁ = algebraMap L₁ L ρ₁ := ⟨_, rfl⟩
  have h_aeval_zero_5 : aeval E₁ g = 0 := by
    rw [h_approx_condition, aeval_algebraMap_apply, ← aeval_map_algebraMap ℚ, h_psi_prop_4, map_zero]
  have h_aeval_zero_3 : aeval ρ₂ g = 0 := by
    rw [← aeval_map_algebraMap ℚ, ← aeval_map_algebraMap L₁, ← hP₁, ← hfac, map_mul, rho_two_exists,
      mul_zero]
  have right_ne_zero : E₁ ≠ ρ₂ := by
    intro h
    apply h_eval_ne_zero_3
    have h' : aeval E₁ g' = 0 := h ▸ rho_two_exists
    rw [h_approx_condition, aeval_algebraMap_apply, coe_aeval_eq_eval] at h'
    exact (map_eq_zero _).mp h'
  have tower_degree_lower_bound : finrank ℚ L ≤ k ^ 2 := by
    rw [← Module.finrank_mul_finrank ℚ L₁ L, sq]
    exact Nat.mul_le_mul ((hn₁.trans h_nat_deg.le).trans hk) (hn₂.trans (g_deg_le_f_deg.trans hk))
  have h_is_integral_13 : IsIntegral ℤ E₁ := ⟨g, hgm, h_aeval_zero_5⟩
  have is_integral_rho2 : IsIntegral ℤ ρ₂ := ⟨g, hgm, h_aeval_zero_3⟩
  have h_ht_bound_2 : ht E₁ ≤ R := gamma_matrix_eval_zero h_aeval_zero_5
  have h_ht_le_r : ht ρ₂ ≤ R := gamma_matrix_eval_zero h_aeval_zero_3
  have hB1 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ from_membership
  have h_orthogonal_3 : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have h_discr_log_bound : Real.log |(discr L₁ : ℝ)| ≤ 6 * ((k ^ 2 : ℕ) : ℝ) ^ 5 * R := by
    have h := real_inequality_simplification_computable_height_bounds_2 (B := k ^ 2) (n := finrank ℚ L₁) (iterated_shift_composition := finrank ℚ ℚ) (((hn₁.trans h_nat_deg.le).trans hk).trans h_orthogonal_3)
      (by rw [Module.finrank_self]; exact hB1) hB1 (discriminant_log_nonneg_valuation_height_bounds_5 ℚ) (height_elem_nonneg _)
      (gamma_matrix_eval_zero (by rw [← aeval_map_algebraMap ℚ]; exact h_psi_prop_4)) hR1 (discriminant_bound_for_field_adjoin ℚ L₁ ρ₁ adjoin_reduction_fn)
    simpa [NumberField.discr_rat] using h
  have hDL : Real.log |(discr L : ℝ)| ≤ 12 * (k : ℝ) ^ 12 * R := by
    have h := real_inequality_simplification_computable_height_bounds_2 (B := k ^ 2) (n := finrank L₁ L) (iterated_shift_composition := finrank ℚ L₁) ((hn₂.trans (g_deg_le_f_deg.trans hk)).trans h_orthogonal_3)
      ((hn₁.trans h_nat_deg.le).trans (hk.trans h_orthogonal_3)) hB1 (discriminant_log_nonneg_valuation_height_bounds_5 L₁) (height_elem_nonneg _)
      h_ht_le_r hR1 (discriminant_bound_for_field_adjoin L₁ L ρ₂ h_root_in_extension)
    have hB : (1 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hB1
    have h5 : ((k ^ 2 : ℕ) : ℝ) ^ 5 * R ≤ ((k ^ 2 : ℕ) : ℝ) ^ 6 * R :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by norm_num)) (by linarith)
    have reduction_coordinate_height_dichotomy : ((k ^ 2 : ℕ) : ℝ) ^ 6 = (k : ℝ) ^ 12 := by push_cast; ring
    have h7 := mul_le_mul_of_nonneg_left h_discr_log_bound (by positivity : (0 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ))
    nlinarith

  obtain ⟨p, hp⟩ : ∃ p, p = g.map (algebraMap ℤ L) := ⟨_, rfl⟩
  have hp0 : p ≠ 0 := hp ▸ (hgm.map _).ne_zero
  have hpdeg : p.natDegree = f.natDegree := by rw [hp, hgm.natDegree_map, h_nat_degree_le_p]
  have h_selector_def : ∀ (v : HeightOneSpectrum (𝓞 L)) i, v.valuation L (p.coeff i) ≤ 1 := fun v i => by
    rw [hp, coeff_map, eq_intCast]
    exact valuation_bounded_by_one_valuation_height_bounds_5 v _
  have hr_le : ∀ e : L, p.rootMultiplicity e ≤ k := fun e => by
    rw [← count_roots]
    exact ((Multiset.count_le_card _ _).trans (card_roots' p)).trans (hpdeg.le.trans hk)
  have hr_pos : ∀ e : L, aeval e g = 0 → 0 < p.rootMultiplicity e := fun e he =>
    (rootMultiplicity_pos hp0).2 (by rw [IsRoot, hp, eval_map_algebraMap, he])
  have valuation_subring_integral_2 : ∀ e : L, (taylor e p).coeff (p.rootMultiplicity e) ≠ 0 := fun e => by
    have h : (taylor e p).coeff (p.rootMultiplicity e) = (taylor e p).trailingCoeff := by
      rw [trailingCoeff, taylor_apply, rootMultiplicity_eq_natTrailingDegree]
    rw [h, trailingCoeff_nonzero_iff_nonzero, Ne, taylor_eq_zero]
    exact hp0
  have height_product_bound : ∀ {e : L}, ht e ≤ R →
      ht ((taylor e p).coeff (p.rootMultiplicity e)) ≤ (k + 1) * (2 ^ k * N + k * R + 1) :=
    fun he => hp ▸ taylor_coeff_height_bound (h_nat_degree_le_p.le.trans hk) h_g_le_n he _
  set a : L := ((f.leadingCoeff : ℤ) : L) with ha
  have a_ne_zero : a ≠ 0 := Int.cast_ne_zero.2 ha0
  set T₁ := (taylor E₁ p).coeff (p.rootMultiplicity E₁)
  set T₂ := (taylor ρ₂ p).coeff (p.rootMultiplicity ρ₂)
  set S := support_finset a ∪ support_finset T₁ ∪ support_finset T₂ with hS
  have haS : ∀ v ∉ S, v.valuation L a = 1 := fun v boolean_component_weight => not_not.1 fun h =>
    boolean_component_weight (Finset.mem_union_left _ (Finset.mem_union_left _ ((mem_support_iff_valuation_ne_one a_ne_zero).2 h)))
  have h_valuation_one : ∀ v ∉ S, v.valuation L T₁ = 1 := fun v boolean_component_weight => not_not.1 fun h =>
    boolean_component_weight (Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_support_iff_valuation_ne_one (valuation_subring_integral_2 E₁)).2 h)))
  have h_valuation_eq_one_3 : ∀ v ∉ S, v.valuation L T₂ = 1 := fun v boolean_component_weight => not_not.1 fun h =>
    boolean_component_weight (Finset.mem_union_right _ ((mem_support_iff_valuation_ne_one (valuation_subring_integral_2 ρ₂)).2 h))
  have w_omega_bound : sum_log_abs_norm_valuation_height_bounds_5 S ≤ 2 * H + 4 * ((k + 1) * (2 ^ k * N + k * R + 1)) := by
    have reduction_coordinate_height_dichotomy : ht a ≤ H := height_bound_for_integers hom_component_ne_zero
    linarith [union_le_x (support_finset a ∪ support_finset T₁) (support_finset T₂),
      union_le_x (support_finset a) (support_finset T₁), support_sum_le_two_height a,
      support_sum_le_two_height T₁, support_sum_le_two_height T₂, height_product_bound h_ht_bound_2, height_product_bound h_ht_le_r]
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hm0 : 0 < m := by nlinarith
  set z : L := ((f.leadingCoeff * x : ℤ) : L) with hz
  have hpz : p.eval z = a ^ (f.natDegree - 1) * ((y : ℤ) : L) ^ m := by
    have h := integralNormalization_eval₂_leadingCoeff_mul hn1 (algebraMap ℤ L) (x : L)
    rw [← hg, ← eval_map, ← hp, ← eval_map, eval_intCast_map, Int.cast_id, hxy] at h
    rw [hz, Int.cast_mul, ← eq_intCast (algebraMap ℤ L) f.leadingCoeff, h, eq_intCast,
      eq_intCast, Int.cast_pow]
  have eval_ne_zero_2 : p.eval z ≠ 0 := by
    rw [hpz]
    exact mul_ne_zero (pow_ne_zero _ a_ne_zero) (pow_ne_zero _ (Int.cast_ne_zero.2 hy0))
  have h_bound_26 : ∀ e : L, aeval e g = 0 → z ≠ e := fun e he h =>
    eval_ne_zero_2 (by rw [h, hp, eval_map_algebraMap, he])

  set K := p.rootMultiplicity E₁ * p.rootMultiplicity ρ₂
  have hK : 0 < K := Nat.mul_pos (hr_pos _ h_aeval_zero_5) (hr_pos _ h_aeval_zero_3)
  have h_cubic_identity : 3 ≤ m / Nat.gcd m K := by
    have h_field_le : K ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul (hr_le _) (hr_le _)
    have h1 : 3 ≤ m / K := (Nat.le_div_iff_mul_le hK).2 (by nlinarith)
    exact h1.trans (Nat.div_le_div_left (Nat.gcd_le_right _ hK) (Nat.gcd_pos_of_pos_left _ hm0))
  have house_pow_le_pow_house : ∀ e : L, aeval e g = 0 → IsIntegral ℤ e → p.rootMultiplicity e ∣ K →
      (∀ v ∉ S, v.valuation L ((taylor e p).coeff (p.rootMultiplicity e)) = 1) →
      rth_power_unit_outside_set S (m / Nat.gcd m K) (z - e) := by
    intro e he h_level_bound_3 hdvd hT
    apply valuation_power_condition_on_complement
    intro v boolean_component_weight
    obtain ⟨α, β, hα, hαβ⟩ := valuation_factorization_constraint v (h_selector_def v) (valuation_integral_element_bounded v h_level_bound_3)
      (by rw [hz]; exact valuation_bounded_by_one_valuation_height_bounds_5 v _) (haS v boolean_component_weight) (hT v boolean_component_weight)
      (Int.cast_ne_zero.2 hy0) (h_bound_26 e he) hpz
    obtain ⟨t, rfl⟩ := divisibility_from_linear_relation hdvd hm0 hαβ
    exact ⟨t, hα⟩
  have htwo := hc (finrank ℚ L) L rfl S (m / Nat.gcd m K) E₁ ρ₂ z h_cubic_identity h_is_integral_13 is_integral_rho2 right_ne_zero
    (fun v _ => by rw [hz]; exact valuation_bounded_by_one_valuation_height_bounds_5 v _) (h_bound_26 _ h_aeval_zero_5) (h_bound_26 _ h_aeval_zero_3)
    (house_pow_le_pow_house E₁ h_aeval_zero_5 h_is_integral_13 (dvd_mul_right _ _) h_valuation_one) (house_pow_le_pow_house ρ₂ h_aeval_zero_3 is_integral_rho2 (dvd_mul_left _ _) h_valuation_eq_one_3)
  have hxz : Real.log (max |(x : ℝ)| 1) ≤ ht z := by
    rw [hz, height_int_le_natAbs_mul_log2]
    refine Real.log_le_log (by positivity) (max_le_max ?_ le_rfl)
    push_cast
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs ha0)
  have hcd : (c (finrank ℚ L) : ℝ) ≤ ((∑ j ∈ Finset.range (k ^ 2 + 1), c j : ℕ) : ℝ) := by
    exact_mod_cast Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le tower_degree_lower_bound))
  have h_log_height_nonneg_2 : 0 ≤ 1 + ht E₁ + ht ρ₂ + Real.log |(discr L : ℝ)| + sum_log_abs_norm_valuation_height_bounds_5 S := by
    linarith [nonneg_valuation_height_bounds_5_2 S, discriminant_log_nonneg_valuation_height_bounds_5 L, height_elem_nonneg E₁, height_elem_nonneg ρ₂]
  have hQ : 1 + ht E₁ + ht ρ₂ + Real.log |(discr L : ℝ)| + sum_log_abs_norm_valuation_height_bounds_5 S ≤
      (log_height_bound_constant k H : ℝ) := by
    have hW : (log_height_bound_constant k H : ℝ) = 1 + 2 * R + 12 * (k : ℝ) ^ 12 * R + 2 * H +
        4 * ((k + 1) * (2 ^ k * N + k * R + 1)) := by
      rw [hR, hN]
      unfold log_height_bound_constant
      push_cast
      ring
    rw [hW]
    linarith
  calc Real.log (max |(x : ℝ)| 1) ≤ ht z := hxz
    _ ≤ _ := htwo
    _ ≤ ((∑ j ∈ Finset.range (k ^ 2 + 1), c j : ℕ) : ℝ) * (log_height_bound_constant k H : ℝ) :=
      mul_le_mul hcd hQ h_log_height_nonneg_2 (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring

end Field

theorem transformed_sequence_satisfies_property {c : ℕ → ℕ} (hc : uniform_bound_property_b_def c) :
    uniform_polynomial_power_bound_function (bound_expr c) := by
  intro k H f hk hH hf x y m hy hxy
  show m ≤ 3 * k ^ 2 + 2 * ((k + 1) * H +
    k * ((∑ j ∈ Finset.range (k ^ 2 + 1), c j) * log_height_bound_constant k H))
  rcases lt_or_ge m (3 * k ^ 2) with hm | hm
  · omega
  have nonvanishing_log_representation := log_x_upper_bound hc hk hH hf hm hy hxy
  set W := (∑ j ∈ Finset.range (k ^ 2 + 1), c j) * log_height_bound_constant k H
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by rintro rfl; simp at hf
  have one_le_h : (1 : ℝ) ≤ H := by
    exact_mod_cast (Int.one_le_abs (leadingCoeff_ne_zero.2 rational_in_zmultiples_implies_zero)).trans (hH _)
  set X := max |(x : ℝ)| 1
  have hX1 : 1 ≤ X := le_max_right _ _
  have hfx : |((f.eval x : ℤ) : ℝ)| ≤ (k + 1) * H * X ^ k := by
    rw [eval_eq_sum_range, Int.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have log_height_bound : ∀ i ∈ Finset.range (f.natDegree + 1),
        |((f.coeff i * x ^ i : ℤ) : ℝ)| ≤ H * X ^ k := by
      intro i hi
      have hi' : i ≤ k := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hk
      push_cast
      rw [abs_mul, abs_pow]
      calc |(f.coeff i : ℝ)| * |(x : ℝ)| ^ i ≤ H * X ^ i :=
            mul_le_mul (by rw [← Int.cast_abs]; exact_mod_cast hH i)
              (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _) (by positivity)
              (by positivity)
        _ ≤ H * X ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 hi') (by positivity)
    refine (Finset.sum_le_sum log_height_bound).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 : ((f.natDegree + 1 : ℕ) : ℝ) ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hk
    calc ((f.natDegree + 1 : ℕ) : ℝ) * (H * X ^ k) ≤ (k + 1) * (H * X ^ k) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have module_hom : (2 : ℝ) ^ m ≤ |((f.eval x : ℤ) : ℝ)| := by
    rw [hxy]
    push_cast
    rw [abs_pow]
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hy) m
  have hpos : (0 : ℝ) < (k + 1) * H := by positivity
  have h_log_decomposition : (m : ℝ) * Real.log 2 ≤ Real.log ((k + 1) * H) + k * Real.log X := by
    rw [← Real.log_pow, ← Real.log_pow, ← Real.log_mul hpos.ne' (by positivity)]
    exact Real.log_le_log (by positivity) ((module_hom.trans hfx).trans_eq (by ring))
  have l_ne_one : Real.log ((k + 1) * H) ≤ (k + 1) * H :=
    (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  have linear_le_tower : (k : ℝ) * Real.log X ≤ k * W := mul_le_mul_of_nonneg_left nonvanishing_log_representation (Nat.cast_nonneg _)
  have half_r_s_eq : (m : ℝ) * (1 / 2) ≤ m * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg _)
  have : (m : ℝ) ≤ ((3 * k ^ 2 + 2 * ((k + 1) * H + k * W) : ℕ) : ℝ) := by
    push_cast
    have := sq_nonneg (k : ℝ)
    linarith
  exact_mod_cast this

end computable_height_bounds_2
