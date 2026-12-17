import Proofs.seminorm_closure_implications

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds

variable {L : Type} [Field L]

private def hahn_series_neg_degree_bounded (d : ℤ) (c : L⸨X⸩) : Prop := ∀ n, c.coeff n ≠ 0 → -d ≤ n ∧ n ≤ 0

private lemma hahn_neg_deg_bounded_zero (d : ℤ) : hahn_series_neg_degree_bounded d (0 : L⸨X⸩) := by
  intro n hn
  simp at hn

private lemma hahn_series_neg_degree_bounded.add {d : ℤ} {c c' : L⸨X⸩} (h : hahn_series_neg_degree_bounded d c) (h' : hahn_series_neg_degree_bounded d c') :
    hahn_series_neg_degree_bounded d (c + c') := by
  intro n hn
  rw [HahnSeries.coeff_add] at hn
  by_cases h1 : c.coeff n = 0
  · rw [h1, zero_add] at hn
    exact h' n hn
  · exact h n h1

private lemma hahn_series_neg_degree_bounded.neg_mem_2 {d : ℤ} {c : L⸨X⸩} (h : hahn_series_neg_degree_bounded d c) : hahn_series_neg_degree_bounded d (-c) := by
  intro n hn
  rw [HahnSeries.coeff_neg, neg_ne_zero] at hn
  exact h n hn

private lemma hahn_series_neg_degree_bounded.mono {d d' : ℤ} (hd : d ≤ d') {c : L⸨X⸩} (h : hahn_series_neg_degree_bounded d c) :
    hahn_series_neg_degree_bounded d' c := by
  intro n hn
  obtain ⟨h1, h2⟩ := h n hn
  exact ⟨by linarith, h2⟩

private lemma hahn_series_neg_degree_bounded.mul {d d' : ℤ} {c c' : L⸨X⸩} (h : hahn_series_neg_degree_bounded d c) (h' : hahn_series_neg_degree_bounded d' c') :
    hahn_series_neg_degree_bounded (d + d') (c * c') := by
  intro n hn
  obtain ⟨p, hp, q, hq, hpq⟩ := HahnSeries.support_mul_subset ((HahnSeries.mem_support _ _).2 hn)
  obtain ⟨hp1, hp2⟩ := h p hp
  obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := h' q hq
  subst hpq
  constructor <;> linarith

private lemma hahn_series_neg_degree_bounded.smul (r : L) {d : ℤ} {c : L⸨X⸩} (h : hahn_series_neg_degree_bounded d c) :
    hahn_series_neg_degree_bounded d (r • c) := by
  intro n hn
  rw [HahnSeries.coeff_smul, smul_eq_mul] at hn
  exact h n (right_ne_zero_of_mul hn)

private lemma hahn_single_neg_deg_bounded (k : ℕ) (r : L) :
    hahn_series_neg_degree_bounded k (HahnSeries.single (-(k : ℤ)) r : L⸨X⸩) := by
  intro n hn
  rw [HahnSeries.coeff_single] at hn
  split_ifs at hn with h
  · subst h
    constructor <;> simp
  · exact absurd rfl hn

private lemma hahn_one_neg_deg_bounded : hahn_series_neg_degree_bounded 0 (1 : L⸨X⸩) := by
  intro n hn
  rw [HahnSeries.coeff_one] at hn
  split_ifs at hn with h
  · subst h
    simp
  · exact absurd rfl hn

private def hahn_series_weighted_decomposition {ι : Type} [Fintype ι] (m : ι → L⸨X⸩) (w : ι → ℕ) (d : ℤ) (z : L⸨X⸩) :
    Prop :=
  ∃ c : ι → L⸨X⸩, z = ∑ i, c i * m i ∧ ∀ i, hahn_series_neg_degree_bounded (d - w i) (c i)

private def weight_multiplicative_hahn_series_coefficient_bounds {ι : Type} [Fintype ι] (m : ι → L⸨X⸩) (w : ι → ℕ) : Prop :=
  ∀ i j, hahn_series_weighted_decomposition m w (w i + w j) (m i * m j)

section Span

variable {ι : Type} [Fintype ι] {m : ι → L⸨X⸩} {w : ι → ℕ}

private lemma weight_zero_of_zero_hahn_series_coefficient_bounds (d : ℤ) : hahn_series_weighted_decomposition m w d 0 := by
  exact ⟨0, by simp, fun _ => hahn_neg_deg_bounded_zero _⟩

private lemma hahn_series_weighted_decomposition.add {d : ℤ} {z z' : L⸨X⸩} (h : hahn_series_weighted_decomposition m w d z)
    (h' : hahn_series_weighted_decomposition m w d z') : hahn_series_weighted_decomposition m w d (z + z') := by
  obtain ⟨c, rfl, hc⟩ := h
  obtain ⟨c', rfl, hc'⟩ := h'
  exact ⟨c + c', by simp [add_mul, Finset.sum_add_distrib], fun i => (hc i).add (hc' i)⟩

private lemma hahn_series_weighted_decomposition.neg_mem_2 {d : ℤ} {z : L⸨X⸩} (h : hahn_series_weighted_decomposition m w d z) :
    hahn_series_weighted_decomposition m w d (-z) := by
  obtain ⟨c, rfl, hc⟩ := h
  exact ⟨-c, by simp [Finset.sum_neg_distrib], fun i => (hc i).neg_mem_2⟩

private lemma hahn_series_weighted_decomposition.sub_2 {d : ℤ} {z z' : L⸨X⸩} (h : hahn_series_weighted_decomposition m w d z)
    (h' : hahn_series_weighted_decomposition m w d z') : hahn_series_weighted_decomposition m w d (z - z') := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg_mem_2

private lemma hahn_series_weighted_decomposition.mono {d d' : ℤ} (hd : d ≤ d') {z : L⸨X⸩} (h : hahn_series_weighted_decomposition m w d z) :
    hahn_series_weighted_decomposition m w d' z := by
  obtain ⟨c, hz, hc⟩ := h
  exact ⟨c, hz, fun i => (hc i).mono (by linarith)⟩

private lemma hahn_series_weighted_decomposition.smul (r : L) {d : ℤ} {z : L⸨X⸩} (h : hahn_series_weighted_decomposition m w d z) :
    hahn_series_weighted_decomposition m w d (r • z) := by
  obtain ⟨c, rfl, hc⟩ := h
  refine ⟨r • c, ?_, fun i => (hc i).smul r⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Pi.smul_apply, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc]

private lemma hahn_series_weighted_decomposition.growth_bound_finset_sum {κ : Type} (s : Finset κ) {d : ℤ} (z : κ → L⸨X⸩)
    (h : ∀ k ∈ s, hahn_series_weighted_decomposition m w d (z k)) : hahn_series_weighted_decomposition m w d (∑ k ∈ s, z k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weight_zero_of_zero_hahn_series_coefficient_bounds d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private lemma hahn_series_weighted_decomposition.weight_mul_by_valued {a d : ℤ} {p z : L⸨X⸩} (hp : hahn_series_neg_degree_bounded a p)
    (hz : hahn_series_weighted_decomposition m w d z) : hahn_series_weighted_decomposition m w (a + d) (p * z) := by
  obtain ⟨c, rfl, hc⟩ := hz
  refine ⟨fun i => p * c i, by simp [Finset.mul_sum, mul_assoc], fun i => ?_⟩
  have := hp.mul (hc i)
  rwa [← add_sub_assoc] at this

private lemma weight_of_generator (i : ι) : hahn_series_weighted_decomposition m w (w i) (m i) := by
  classical
  refine ⟨Pi.single i 1, by simp [Pi.single_apply], fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    simpa using hahn_one_neg_deg_bounded
  · rw [Pi.single_eq_of_ne hj]
    exact hahn_neg_deg_bounded_zero _

private lemma hahn_series_weighted_decomposition.mul (hm : weight_multiplicative_hahn_series_coefficient_bounds m w) {d d' : ℤ} {z z' : L⸨X⸩}
    (hz : hahn_series_weighted_decomposition m w d z) (hz' : hahn_series_weighted_decomposition m w d' z') :
    hahn_series_weighted_decomposition m w (d + d') (z * z') := by
  obtain ⟨c, rfl, hc⟩ := hz
  obtain ⟨c', rfl, hc'⟩ := hz'
  rw [Finset.sum_mul_sum]
  refine hahn_series_weighted_decomposition.growth_bound_finset_sum _ _ fun i _ => hahn_series_weighted_decomposition.growth_bound_finset_sum _ _ fun j _ => ?_
  have h := hahn_series_weighted_decomposition.weight_mul_by_valued ((hc i).mul (hc' j)) (hm i j)
  have e : c i * m i * (c' j * m j) = c i * c' j * (m i * m j) := by ring
  rw [e]
  exact h.mono (by linarith)

private lemma hahn_series_weighted_decomposition.pow (hm : weight_multiplicative_hahn_series_coefficient_bounds m w) (h1 : hahn_series_weighted_decomposition m w 0 1)
    {d : ℤ} {z : L⸨X⸩} (hz : hahn_series_weighted_decomposition m w d z) (n : ℕ) :
    hahn_series_weighted_decomposition m w (n * d) (z ^ n) := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    exact (hahn_series_weighted_decomposition.mul hm ih hz).mono (by push_cast; linarith)

end Span

private structure WeightedValuationData (L : Type) [Field L] where
  ι : Type
  [fintype : Fintype ι]
  m : ι → L⸨X⸩
  w : ι → ℕ
  weight_mult_prop : weight_multiplicative_hahn_series_coefficient_bounds m w
  one_mem : hahn_series_weighted_decomposition m w 0 1

attribute [local instance] WeightedValuationData.fintype

private def WeightedValuationData.weight_predicate (F : WeightedValuationData L) (d : ℤ) (z : L⸨X⸩) : Prop :=
  hahn_series_weighted_decomposition F.m F.w d z

private lemma exists_trivial_weighted_valuation :
    ∃ F : WeightedValuationData L, Fintype.card F.ι = 1 ∧
      ∀ k : ℕ, F.weight_predicate k (HahnSeries.single (-(k : ℤ)) 1 : L⸨X⸩) := by
  have h1 : hahn_series_weighted_decomposition (fun _ : Unit => (1 : L⸨X⸩)) (fun _ => 0) 0 1 :=
    ⟨fun _ => 1, by simp, fun _ => by simpa using hahn_one_neg_deg_bounded⟩
  refine ⟨WeightedValuationData.mk Unit (fun _ => 1) (fun _ => 0) (fun _ _ => by simpa using h1) h1,
    by simp, fun k => ?_⟩
  exact ⟨fun _ => HahnSeries.single (-(k : ℤ)) 1, by simp, fun _ => by simpa using hahn_single_neg_deg_bounded k 1⟩

private lemma hahn_series_weighted_decomposition.map_finset_sum_mul {ι κ : Type} [Fintype ι] {m : ι → L⸨X⸩} {w : ι → ℕ} (s : Finset κ)
    {d : ℤ} (e : κ → ℤ) (c y : κ → L⸨X⸩) (hc : ∀ k ∈ s, hahn_series_neg_degree_bounded (d - e k) (c k))
    (hy : ∀ k ∈ s, hahn_series_weighted_decomposition m w (e k) (y k)) : hahn_series_weighted_decomposition m w d (∑ k ∈ s, c k * y k) := by
  refine hahn_series_weighted_decomposition.growth_bound_finset_sum s (fun k => c k * y k) fun k hk => ?_
  have := (hy k hk).weight_mul_by_valued (hc k hk)
  rwa [sub_add_cancel] at this

private def scaled_monomial_term {ι : Type} (m : ι → L⸨X⸩) (v : L⸨X⸩) (a : ℕ) (p : ι × Fin a) : L⸨X⸩ :=
  m p.1 * v ^ (p.2 : ℕ)

private def shifted_weight_hahn_series_coefficient_bounds {ι : Type} (w : ι → ℕ) (a b : ℕ) (p : ι × Fin a) : ℕ := w p.1 + p.2 * b

section Adjoin

variable {ι : Type} [Fintype ι] {m : ι → L⸨X⸩} {w : ι → ℕ} {a b : ℕ} {v : L⸨X⸩}

private lemma hahn_series_weighted_decomposition.weight_shift_single_power {d : ℤ} {z : L⸨X⸩} (hz : hahn_series_weighted_decomposition m w d z) {k : ℕ}
    (hk : k < a) :
    hahn_series_weighted_decomposition (scaled_monomial_term m v a) (shifted_weight_hahn_series_coefficient_bounds w a b) (d + k * b) (z * v ^ k) := by
  obtain ⟨c, rfl, hc⟩ := hz
  have hsum : (∑ i, c i * m i) * v ^ k = ∑ i, c i * scaled_monomial_term m v a (i, ⟨k, hk⟩) := by
    rw [Finset.sum_mul]
    simp only [scaled_monomial_term, mul_assoc]
  rw [hsum]
  refine hahn_series_weighted_decomposition.map_finset_sum_mul _ (fun i => ((shifted_weight_hahn_series_coefficient_bounds w a b (i, ⟨k, hk⟩) : ℕ) : ℤ)) c
    (fun i => scaled_monomial_term m v a (i, ⟨k, hk⟩)) (fun i _ => (hc i).mono (le_of_eq ?_))
    (fun i _ => weight_of_generator _)
  simp only [shifted_weight_hahn_series_coefficient_bounds]
  push_cast
  ring

private lemma hahn_series_weighted_decomposition.weight_preservation_base (ha : 0 < a) {d : ℤ} {z : L⸨X⸩} (hz : hahn_series_weighted_decomposition m w d z) :
    hahn_series_weighted_decomposition (scaled_monomial_term m v a) (shifted_weight_hahn_series_coefficient_bounds w a b) d z := by
  simpa using hz.weight_shift_single_power (v := v) (b := b) ha

private lemma hahn_series_weighted_decomposition.weight_product_rule_hahn_series_coefficient_bounds (hm : weight_multiplicative_hahn_series_coefficient_bounds m w) {d d' : ℤ} {p z : L⸨X⸩}
    (hp : hahn_series_weighted_decomposition m w d p) (hz : hahn_series_weighted_decomposition (scaled_monomial_term m v a) (shifted_weight_hahn_series_coefficient_bounds w a b) d' z) :
    hahn_series_weighted_decomposition (scaled_monomial_term m v a) (shifted_weight_hahn_series_coefficient_bounds w a b) (d + d') (p * z) := by
  obtain ⟨c, rfl, hc⟩ := hz
  rw [Finset.mul_sum]
  have log_height_bound : ∀ q : ι × Fin a,
      p * (c q * scaled_monomial_term m v a q) = c q * ((p * m q.1) * v ^ (q.2 : ℕ)) := by
    intro q
    simp only [scaled_monomial_term]
    ring
  simp only [log_height_bound]
  refine hahn_series_weighted_decomposition.map_finset_sum_mul _ (fun q => d + ((shifted_weight_hahn_series_coefficient_bounds w a b q : ℕ) : ℤ)) c
    (fun q => (p * m q.1) * v ^ (q.2 : ℕ)) (fun q _ => (hc q).mono (le_of_eq (by ring))) (fun q _ => ?_)
  have h1 := (hahn_series_weighted_decomposition.mul hm hp (weight_of_generator q.1)).weight_shift_single_power (v := v) (b := b) q.2.2
  refine h1.mono (le_of_eq ?_)
  simp only [shifted_weight_hahn_series_coefficient_bounds]
  push_cast
  ring

private lemma weight_of_v_power_a (hm : weight_multiplicative_hahn_series_coefficient_bounds m w) (h1 : hahn_series_weighted_decomposition m w 0 1) (ha : 0 < a)
    {u : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : hahn_series_weighted_decomposition m w a u)
    (hP : bivariate_vanishing_with_weighted_degree_bound a b u v P) :
    hahn_series_weighted_decomposition (scaled_monomial_term m v a) (shifted_weight_hahn_series_coefficient_bounds w a b) (a * b) (v ^ a) := by
  obtain ⟨hP0, hP1⟩ := hP
  set G := P - X 1 ^ a + X 0 ^ b with hG
  have frame_derivative_formula : v ^ a = u ^ b - aeval ![u, v] G := by
    have hPG : P = G + X 1 ^ a - X 0 ^ b := by rw [hG]; ring
    rw [hPG] at hP0
    simp only [map_add, map_sub, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hP0
    linear_combination hP0
  rw [frame_derivative_formula]
  refine hahn_series_weighted_decomposition.sub_2 ?_ ?_
  · have := (hahn_series_weighted_decomposition.pow hm h1 hu b).weight_preservation_base (v := v) (b := b) ha
    exact this.mono (le_of_eq (by ring))
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine hahn_series_weighted_decomposition.growth_bound_finset_sum _ _ fun n hn => ?_
    have hw := hP1 n hn
    have hn1 : n 1 < a := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_left _ _) hw)
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [LaurentSeries.algebraMap_apply L, HahnSeries.C_mul_eq_smul]
    have := (hahn_series_weighted_decomposition.pow hm h1 hu (n 0)).weight_shift_single_power (v := v) (b := b) hn1
    refine hahn_series_weighted_decomposition.smul _ (this.mono ?_)
    exact_mod_cast hw.le

private lemma hahn_series_weighted_decomposition.weight_shift_by_one_v (hm : weight_multiplicative_hahn_series_coefficient_bounds m w) (h1 : hahn_series_weighted_decomposition m w 0 1)
    (ha : 0 < a) {u : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : hahn_series_weighted_decomposition m w a u)
    (hP : bivariate_vanishing_with_weighted_degree_bound a b u v P) {d : ℤ} {z : L⸨X⸩}
    (hz : hahn_series_weighted_decomposition (scaled_monomial_term m v a) (shifted_weight_hahn_series_coefficient_bounds w a b) d z) :
    hahn_series_weighted_decomposition (scaled_monomial_term m v a) (shifted_weight_hahn_series_coefficient_bounds w a b) (d + b) (v * z) := by
  have hva := weight_of_v_power_a hm h1 ha hu hP
  obtain ⟨c, rfl, hc⟩ := hz
  rw [Finset.mul_sum]
  have log_height_bound : ∀ q : ι × Fin a,
      v * (c q * scaled_monomial_term m v a q) = c q * (m q.1 * v ^ ((q.2 : ℕ) + 1)) := by
    intro q
    simp only [scaled_monomial_term]
    ring
  simp only [log_height_bound]
  refine hahn_series_weighted_decomposition.map_finset_sum_mul _ (fun q => ((shifted_weight_hahn_series_coefficient_bounds w a b q : ℕ) : ℤ) + b) c
    (fun q => m q.1 * v ^ ((q.2 : ℕ) + 1)) (fun q _ => (hc q).mono (le_of_eq (by ring))) (fun q _ => ?_)
  obtain ⟨i, k, hk⟩ := q
  rcases Nat.lt_or_ge (k + 1) a with hk' | hk'
  · have := weight_of_generator (m := scaled_monomial_term m v a) (w := shifted_weight_hahn_series_coefficient_bounds w a b) (i, ⟨k + 1, hk'⟩)
    refine (this.mono (le_of_eq ?_) : _)
    simp only [shifted_weight_hahn_series_coefficient_bounds]
    push_cast
    ring
  · have hka : k + 1 = a := by omega
    have := hahn_series_weighted_decomposition.weight_product_rule_hahn_series_coefficient_bounds     hm (weight_of_generator i) hva
    show hahn_series_weighted_decomposition _ _ _ (m       i * v ^ (k + 1))
    rw [hka]
    refine this.mono (le_of_eq ?_)
    simp only [shifted_weight_hahn_series_coefficient_bounds]
    rw [← hka]
    push_cast
    ring

private lemma hahn_series_weighted_decomposition.weight_shift_by_n_v (hm : weight_multiplicative_hahn_series_coefficient_bounds m w) (h1 : hahn_series_weighted_decomposition m w 0 1)
    (ha : 0 < a) {u : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : hahn_series_weighted_decomposition m w a u)
    (hP : bivariate_vanishing_with_weighted_degree_bound a b u v P) (n : ℕ) {d : ℤ} {z : L⸨X⸩}
    (hz : hahn_series_weighted_decomposition (scaled_monomial_term m v a) (shifted_weight_hahn_series_coefficient_bounds w a b) d z) :
    hahn_series_weighted_decomposition (scaled_monomial_term m v a) (shifted_weight_hahn_series_coefficient_bounds w a b) (d + n * b) (v ^ n * z) := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    have := hahn_series_weighted_decomposition.weight_shift_by_one_v hm h1 ha hu hP ih
    rw [pow_succ', mul_assoc]
    refine this.mono (le_of_eq ?_)
    push_cast
    ring

end Adjoin

private lemma WeightedValuationData.filter_extension_exists_hahn_series_coefficient_bounds (F : WeightedValuationData L) {a b : ℕ} (ha : 0 < a)
    {u v : L⸨X⸩} {P : MvPolynomial (Fin 2) L} (hu : F.weight_predicate a u) (hP : bivariate_vanishing_with_weighted_degree_bound a b u v P) :
    ∃ F' : WeightedValuationData L, Fintype.card F'.ι = Fintype.card F.ι * a ∧
      (∀ d z, F.weight_predicate d z → F'.weight_predicate d z) ∧ F'.weight_predicate b v := by
  refine ⟨@WeightedValuationData.mk L _ (F.ι × Fin a) inferInstance (scaled_monomial_term F.m v a)
    (shifted_weight_hahn_series_coefficient_bounds F.w a b) ?_ ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, k, hk⟩ ⟨j, l, hl⟩
    have h := hahn_series_weighted_decomposition.weight_shift_by_n_v F.weight_mult_prop F.one_mem ha hu hP l
      ((F.weight_mult_prop i j).weight_shift_single_power (v := v) (b := b) hk)
    have he : scaled_monomial_term F.m v a (i, ⟨k, hk⟩) * scaled_monomial_term F.m v a (j, ⟨l, hl⟩) =
        v ^ l * (F.m i * F.m j * v ^ k) := by
      simp only [scaled_monomial_term]
      ring
    rw [he]
    refine h.mono (le_of_eq ?_)
    simp only [shifted_weight_hahn_series_coefficient_bounds]
    push_cast
    ring
  · exact F.one_mem.weight_preservation_base ha
  · simp [Fintype.card_prod, Fintype.card_fin]
  · intro d z hz
    exact hahn_series_weighted_decomposition.weight_preservation_base ha hz
  · have := hahn_series_weighted_decomposition.weight_shift_by_one_v F.weight_mult_prop F.one_mem ha hu hP (F.one_mem.weight_preservation_base ha)
    show hahn_series_weighted_decomposition _ _ _ _
    simpa using this

private lemma partial_filter_construction {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations L g) (hg : 0 < g) (hC : C.chain_structure) :
    ∀ n ≤ 2 * g, ∃ F : WeightedValuationData L, Fintype.card F.ι ≤ (2 * g) ^ (n + 1) ∧
      F.weight_predicate (2 * g : ℕ) (C.f (2 * g)) ∧ F.weight_predicate (2 * g + 1 : ℕ) (C.f (2 * g + 1)) ∧
      ∀ h < n, F.weight_predicate (2 * g + 1 : ℕ) (C.f (2 * g + 1) + C.f h) := by
  have ha : 0 < 2 * g := by omega
  have hb : 0 < 2 * g + 1 := by omega
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨F₀, h_card_bound_51, sieve_exists⟩ := exists_trivial_weighted_valuation (L := L)
    have hu : F₀.weight_predicate (2 * g : ℕ) (C.f (2 * g)) := by
      rw [hC.base.2.2]
      exact sieve_exists (2 * g)
    obtain ⟨P, hP⟩ := (hC.chain (2 * g) ⟨le_rfl, by omega⟩).2
    obtain ⟨F, hcard, hsub, frame_derivative_formula⟩ := F₀.filter_extension_exists_hahn_series_coefficient_bounds ha hu hP
    refine ⟨F, ?_, hsub _ _ hu, frame_derivative_formula, fun h hh => absurd hh (Nat.not_lt_zero _)⟩
    rw [hcard, h_card_bound_51]
    simp
  | succ n ih =>
    intro hn
    obtain ⟨F, hcard, hu, hy, ideal_restriction_norm_bound⟩ := ih (by omega)
    obtain ⟨P, hP⟩ := (hC.low n (by omega)).2
    obtain ⟨F', h_antidiag_card_bound, hsub, frame_derivative_formula⟩ := F.filter_extension_exists_hahn_series_coefficient_bounds ha hu hP
    refine ⟨F', ?_, hsub _ _ hu, hsub _ _ hy, fun h hh => ?_⟩
    · rw [h_antidiag_card_bound, pow_succ]
      exact Nat.mul_le_mul_right _ hcard
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hh with hh | rfl
      · exact hsub _ _ (ideal_restriction_norm_bound h hh)
      · exact frame_derivative_formula

private lemma extended_filter_construction {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations L g) (hg : 0 < g) (hC : C.chain_structure) :
    ∀ n ≤ 2 * g, ∃ F : WeightedValuationData L, Fintype.card F.ι ≤ (2 * g) ^ (2 * g + 1) * (4 * g) ^ n ∧
      F.weight_predicate (2 * g : ℕ) (C.f (2 * g)) ∧ (∀ h < 2 * g, F.weight_predicate (2 * g + 1 : ℕ) (C.f (2 * g + 1) + C.f h)) ∧
      ∀ j, 2 * g + 1 ≤ j → j ≤ 2 * g + 1 + n → F.weight_predicate j (C.f j) := by
  have ideal_restriction_norm_bound := partial_filter_construction C hg hC (2 * g) le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨F, hcard, hu, hy, hl⟩ := ideal_restriction_norm_bound
    refine ⟨F, by simpa using hcard, hu, hl, fun j hj hj' => ?_⟩
    obtain rfl : j = 2 * g + 1 := by omega
    exact hy
  | succ n ih =>
    intro hn
    obtain ⟨F, hcard, hu, hl, hc⟩ := ih (by omega)
    have hj : 2 * g + 1 + n ∈ Set.Icc (2 * g) (4 * g) := ⟨by omega, by omega⟩
    obtain ⟨P, hP⟩ := (hC.chain _ hj).2
    obtain ⟨F', h_antidiag_card_bound, hsub, frame_derivative_formula⟩ :=
      F.filter_extension_exists_hahn_series_coefficient_bounds (by omega) (hc (2 * g + 1 + n) (by omega) le_rfl) hP
    refine ⟨F', ?_, hsub _ _ hu, fun h hh => hsub _ _ (hl h hh), fun j hj1 hj2 => ?_⟩
    · rw [h_antidiag_card_bound, pow_succ (4 * g) n, ← mul_assoc]
      exact Nat.mul_le_mul hcard (by omega)
    · rcases Nat.lt_or_ge j (2 * g + 1 + n + 1) with h | h
      · exact hsub _ _ (hc j hj1 (by omega))
      · obtain rfl : j = 2 * g + 1 + n + 1 := by omega
        exact frame_derivative_formula

private lemma full_filter_existence {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations L g) (hg : 0 < g) (hC : C.chain_structure) :
    ∃ F : WeightedValuationData L, Fintype.card F.ι ≤ (4 * g) ^ (4 * g + 1) ∧
      ∀ l ≤ 8 * g + 2, F.weight_predicate (4 * g + 1 + 2 * g * l : ℕ) (C.f l) := by
  obtain ⟨F, hcard, hu, hl, hc⟩ := extended_filter_construction C hg hC (2 * g) le_rfl
  have hle : ∀ d, d ≤ 4 * g + 1 → ∀ l, ((d : ℕ) : ℤ) ≤ ((4 * g + 1 + 2 * g * l : ℕ) : ℤ) :=
    fun d hd l => Nat.cast_le.2 (le_trans hd (Nat.le_add_right _ _))
  have key : ∀ l, F.weight_predicate (4 * g + 1 + 2 * g * l : ℕ) (C.f l) := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
    by_cases h1 : l < 2 * g
    · have := hahn_series_weighted_decomposition.sub_2 (hl l h1) (hc (2 * g + 1) le_rfl (by omega))
      rw [add_sub_cancel_left] at this
      exact hahn_series_weighted_decomposition.mono (hle _ (by omega) l) this
    by_cases h2 : l = 2 * g
    · subst h2
      exact hahn_series_weighted_decomposition.mono (hle _ (by omega) _) hu
    by_cases h3 : l ≤ 4 * g + 1
    · exact hahn_series_weighted_decomposition.mono (hle _ h3 l) (hc l (by omega) (by omega))
    rw [hC.high l (by omega)]
    have H_product_rule : F.weight_predicate (4 * g + 1 + 2 * g * l : ℕ) (C.f (2 * g) * C.f (l - 2 * g)) := by
      refine hahn_series_weighted_decomposition.mono ?_ (hahn_series_weighted_decomposition.mul F.weight_mult_prop hu (ih _ (by omega)))
      have h4 : 2 * g * (l - 2 * g) + 2 * g ≤ 2 * g * l := by
        rw [← mul_add_one]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [← Nat.cast_add]
      exact Nat.cast_le.2 (by omega)
    refine hahn_series_weighted_decomposition.sub_2 H_product_rule (hahn_series_weighted_decomposition.growth_bound_finset_sum _ _ fun k hk => hahn_series_weighted_decomposition.smul _ ?_)
    have hk' : k < l := Finset.mem_range.1 hk
    refine hahn_series_weighted_decomposition.mono (Nat.cast_le.2 ?_) (ih k hk')
    have : 2 * g * k ≤ 2 * g * l := Nat.mul_le_mul_left _ hk'.le
    omega
  refine ⟨F, ?_, fun l _ => key l⟩
  calc Fintype.card F.ι ≤ (2 * g) ^ (2 * g + 1) * (4 * g) ^ (2 * g) := hcard
    _ ≤ (4 * g) ^ (2 * g + 1) * (4 * g) ^ (2 * g) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (4 * g) ^ (4 * g + 1) := by
      rw [← pow_add]
      congr 1
      omega

private lemma exponential_bound_inequality_hahn_series_coefficient_bounds {g N : ℕ} (hN : N ≤ (4 * g) ^ (4 * g + 1)) :
    N * (4 * g + 2) ^ 2 ≤ ex (ex (4 * g)) := by
  have hE : ∀ k, 1 ≤ k → k ≤ 4 * g + 2 → (4 * g + 2) ^ k ≤ ex (4 * g) := fun k hk hk' => by
    unfold ex
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : N ≤ ex (4 * g) :=
    hN.trans ((Nat.pow_le_pow_left (by omega) _).trans (hE _ (by omega) (by omega)))
  have h2 : (4 * g + 2) ^ 2 ≤ ex (4 * g) := hE 2 (by omega) (by omega)
  calc N * (4 * g + 2) ^ 2 ≤ ex (4 * g) * ex (4 * g) := Nat.mul_le_mul h1 h2
    _ ≤ (ex (4 * g) + 2) ^ 2 := by nlinarith
    _ ≤ ex (ex (4 * g)) := by
      unfold ex
      exact Nat.pow_le_pow_right (by omega) (by omega)

theorem size_bound_implies_iterated_bound_hahn_series_coefficient_bounds_2 : size_depth_complexity_upper_bounds := by
  intro house_zero_eq_zero_house_function_and_theta_polynomials L _ g C hg hC i hi j hj
  obtain ⟨F, hcard, hf⟩ := full_filter_existence C hg hC
  have h_prod_bound : F.weight_predicate ((4 * g + 2) ^ 2 : ℕ) (C.epsilon_index i j) := by
    unfold step_function_structure_matrix_step_filtration_foundations.epsilon_index
    refine hahn_series_weighted_decomposition.sub_2 ?_ (hahn_series_weighted_decomposition.growth_bound_finset_sum _ _ fun l hl => hahn_series_weighted_decomposition.smul _ ?_)
    · refine hahn_series_weighted_decomposition.mono ?_ (hahn_series_weighted_decomposition.mul F.weight_mult_prop (hf i (by omega)) (hf j (by omega)))
      push_cast
      nlinarith
    · have hl' : l ≤ 8 * g + 2 := by simp at hl; omega
      refine hahn_series_weighted_decomposition.mono ?_ (hf      l hl')
      push_cast
      nlinarith
  have hmul : ∀ k, hahn_series_weighted_decomposition F.m F.w (F.w k + (4 * g + 2) ^ 2 : ℕ) (C.epsilon_index i j * F.m k) := by
    intro k
    refine hahn_series_weighted_decomposition.mono ?_ (hahn_series_weighted_decomposition.mul F.weight_mult_prop h_prod_bound (weight_of_generator k))
    push_cast
    omega
  choose A hA auxiliary_result using hmul
  have kernel_nonzero : ∃ k, F.m k ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    obtain ⟨c, hc, -⟩ := F.one_mem
    simp [hcon] at hc
  have key := house_zero_eq_zero_house_function_and_theta_polynomials L F.ι F.m F.w (C.epsilon_index i j) ((4 * g + 2) ^ 2) (Matrix.of A) kernel_nonzero
    (fun k => by simpa using hA k) (fun k l n hn => by
      have := auxiliary_result k l n (by simpa using hn)
      push_cast at this ⊢
      omega)
  calc (C.epsilon_index i j).order ≤ (Fintype.card F.ι * (4 * g + 2) ^ 2 : ℕ) := by exact_mod_cast key
    _ ≤ (ex (ex (4 * g)) : ℕ) := by exact_mod_cast exponential_bound_inequality_hahn_series_coefficient_bounds hcard

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
