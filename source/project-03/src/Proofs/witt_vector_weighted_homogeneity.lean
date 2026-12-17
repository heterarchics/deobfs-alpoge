module
public import Proofs.witt_product_decomposition_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.witt_filtration_weight
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section h_section_28
variable (p : ℕ) [Fact p.Prime]

def witt_weight_fn (b : Fin 2) : Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p ^ x.2 else 0

theorem weighted_homogeneous_mul_pow {σ : Type} (w : σ → ℕ) (f : MvPolynomial σ ℤ) (e i m : ℕ) (hi : i ≤ m)
    (hf : IsWeightedHomogeneous w f (e * p ^ i)) :
    IsWeightedHomogeneous w (C ((p : ℤ) ^ i) * f ^ p ^ (m - i)) (e * p ^ m) := by
  have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul (hf.pow (p ^ (m - i)))
  convert h using 1
  rw [smul_eq_mul, zero_add, ← mul_assoc, mul_comm (p ^ (m - i)) e, mul_assoc, ← pow_add, Nat.sub_add_cancel hi]

theorem weighted_homogeneous_sum_range {σ : Type} (w : σ → ℕ) (f : ℕ → MvPolynomial σ ℤ) (e m : ℕ)
    (hf : ∀ i ≤ m, IsWeightedHomogeneous w (f i) (e * p ^ i)) :
    IsWeightedHomogeneous w (∑ i ∈ Finset.range (m + 1), C ((p : ℤ) ^ i) * f i ^ p ^ (m - i)) (e * p ^ m) := by
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact weighted_homogeneous_mul_pow p w (f i) e i m hi' (hf i hi')

theorem witt_poly_rename_weighted_homogeneous (b c : Fin 2) (m : ℕ) :
    IsWeightedHomogeneous (witt_weight_fn p b) (rename (Prod.mk c) (wittPolynomial p ℤ m))
      ((if c = b then 1 else 0) * p ^ m) := by
  have h := weighted_homogeneous_sum_range p (witt_weight_fn p b) (fun i => X (c, i)) (if c = b then 1 else 0) m
    (fun i _ => by
      convert isWeightedHomogeneous_X ℤ (witt_weight_fn p b) (c, i) using 1
      simp only [witt_weight_fn]
      split_ifs <;> simp)
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow]

theorem wittMul_weighted_homog_witt_vector_weight_filtration_2 (b : Fin 2) (m : ℕ) :
    IsWeightedHomogeneous (witt_weight_fn p b) (WittVector.wittMul p m) (p ^ m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have log_height_div := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) m
  conv at log_height_div => lhs; rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, Finset.sum_range_succ]
  simp only [map_mul, bind₁_C_right, bind₁_X_right, map_pow, Nat.sub_self, pow_zero, pow_one] at log_height_div
  have hA := witt_poly_rename_weighted_homogeneous p b 0 m
  have hB := witt_poly_rename_weighted_homogeneous p b 1 m
  have hAB : IsWeightedHomogeneous (witt_weight_fn p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ m) * rename (Prod.mk 1) (wittPolynomial p ℤ m)) (p ^ m) := by
    convert hA.mul hB using 1
    fin_cases b <;> simp
  have hS : IsWeightedHomogeneous (witt_weight_fn p b)
      (∑ i ∈ Finset.range m, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (m - i)) (p ^ m) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := weighted_homogeneous_mul_pow p (witt_weight_fn p b) (WittVector.wittMul p i) 1 i m hi'.le
      (by rw [one_mul]; exact ih i hi')
    rwa [one_mul] at this
  have hT : IsWeightedHomogeneous (witt_weight_fn p b) (C ((p : ℤ) ^ m) * WittVector.wittMul p m) (p ^ m) := by
    have heq : C ((p : ℤ) ^ m) * WittVector.wittMul p m =
        rename (Prod.mk 0) (wittPolynomial p ℤ m) * rename (Prod.mk 1) (wittPolynomial p ℤ m) -
          ∑ i ∈ Finset.range m, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (m - i) := by
      rw [← log_height_div]
      simp [WittVector.wittMul]
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hAB hS
  intro a ha
  apply hT
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) ha

theorem witt_mul_support_weight_sum_witt_mul_weight_and_filtration {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ} (ha : a ∈ (WittVector.wittMul p j).support) :
    ∑ x ∈ a.support, a x * witt_weight_fn p 0 x = p ^ j := by
  have h := wittMul_weighted_homog_witt_vector_weight_filtration_2 p 0 j (mem_support_iff.mp ha)
  rw [Finsupp.weight_apply, Finsupp.sum] at h
  simpa only [smul_eq_mul] using h

theorem witt_mul_coefficient_bound {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ} (ha : a ∈ (WittVector.wittMul p j).support) {i : ℕ}
    (hi : a (0, i) ≠ 0) : a (0, i) * p ^ i ≤ p ^ j := by
  rw [← witt_mul_support_weight_sum_witt_mul_weight_and_filtration p ha]
  have hmem : ((0 : Fin 2), i) ∈ a.support := Finsupp.mem_support_iff.mpr hi
  have := Finset.single_le_sum (f := fun x => a x * witt_weight_fn p 0 x) (fun _ _ => Nat.zero_le _) hmem
  simpa [witt_weight_fn] using this

theorem pow_le_pow_iff_le_witt_mul_weight_and_filtration {i j : ℕ} (h : p ^ i ≤ p ^ j) : i ≤ j := by
  by_contra hij
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 : p ^ (j + 1) ≤ p ^ i := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 0 < p ^ j := pow_pos (by omega) j
  have h5 : p ^ j < p ^ (j + 1) := by rw [pow_succ]; nlinarith
  omega

end h_section_28

section Product
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

def witt_mul_bad_support (p : ℕ) [Fact p.Prime] (j : ℕ) : Finset (Fin 2 × ℕ →₀ ℕ) :=
  (WittVector.wittMul p j).support.filter fun a => a (0, j) = 0

def witt_coeff_aux_eval (l U : WittVector p S) (a : Fin 2 × ℕ →₀ ℕ) (c : ℤ) : S :=
  aeval (Function.uncurry ![l.coeff, U.coeff]) (monomial a c)

theorem witt_coeff_aux_factor {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ} (ha : a ∈ (WittVector.wittMul p j).support)
    (hj : a (0, j) ≠ 0) (c : ℤ) (l l' U : WittVector p S) :
    witt_coeff_aux_eval l U a c = l.coeff j * witt_coeff_aux_eval l' U (a - Finsupp.single (0, j) 1) c := by
  have hp := (Fact.out : p.Prime).two_le
  have hpj : 0 < p ^ j := pow_pos (by omega) j
  have hle := witt_mul_coefficient_bound p ha hj
  have h1 : a (0, j) = 1 := by
    have : a (0, j) * p ^ j ≤ 1 * p ^ j := by rw [one_mul]; exact hle
    have := Nat.le_of_mul_le_mul_right this hpj
    omega
  have h0 : ∀ i, i ≠ j → a (0, i) = 0 := by
    intro i hij
    by_contra hi
    have hsub : ({((0 : Fin 2), j), (0, i)} : Finset (Fin 2 × ℕ)) ⊆ a.support := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finsupp.mem_support_iff.mpr hj
      · exact Finsupp.mem_support_iff.mpr hi
    have kernel_nonzero : ((0 : Fin 2), j) ≠ (0, i) := fun h => hij (congrArg Prod.snd h).symm
    have := Finset.sum_le_sum_of_subset (f := fun x => a x * witt_weight_fn p 0 x) hsub
    rw [Finset.sum_pair kernel_nonzero, witt_mul_support_weight_sum_witt_mul_weight_and_filtration p ha] at this
    simp only [witt_weight_fn, if_true, h1, one_mul] at this
    have : 1 ≤ a (0, i) * p ^ i := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hi (pow_pos (by omega) i).ne')
    omega
  have hsplit : a = Finsupp.single (0, j) 1 + (a - Finsupp.single (0, j) 1) := by
    ext x
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  have h_nat_degree_bound_3 : monomial a c = X ((0 : Fin 2), j) * monomial (a - Finsupp.single (0, j) 1) c := by
    rw [X, monomial_mul, one_mul, ← hsplit]
  rw [witt_coeff_aux_eval, witt_coeff_aux_eval, h_nat_degree_bound_3, map_mul, aeval_X, aeval_monomial, aeval_monomial]
  congr 1
  refine congrArg _ (Finsupp.prod_congr fun x hx => ?_)
  obtain ⟨b, i⟩ := x
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases hb with rfl | rfl
  · exfalso
    rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply] at hx
    by_cases hij : i = j
    · subst hij; simp [h1] at hx
    · rw [h0 i hij] at hx; simp at hx
  · rfl

theorem witt_coeff_aux_vanishes {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ} (ha : a ∈ (WittVector.wittMul p j).support)
    (hj : a (0, j) = 0) (c : ℤ) (l U : WittVector p S) (hl : ∀ i < j, l.coeff i = 0) : witt_coeff_aux_eval l U a c = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ a.support, x.1 = 0 := by
    by_contra h
    push_neg at h
    have hw := witt_mul_support_weight_sum_witt_mul_weight_and_filtration p ha
    rw [Finset.sum_eq_zero (fun x hx => by simp [witt_weight_fn, h x hx])] at hw
    exact (pow_pos (by omega : 0 < p) j).ne' hw.symm
  obtain ⟨b, i⟩ := x
  simp only at hx0
  subst hx0
  have hai : a (0, i) ≠ 0 := Finsupp.mem_support_iff.mp hx
  have hpi : p ^ i ≤ a (0, i) * p ^ i := by
    simpa using Nat.mul_le_mul_right (p ^ i) (Nat.one_le_iff_ne_zero.mpr hai)
  have hij : i ≤ j := pow_le_pow_iff_le_witt_mul_weight_and_filtration p (le_trans hpi (witt_mul_coefficient_bound p ha hai))
  have hij' : i < j := lt_of_le_of_ne hij (fun h => hai (h ▸ hj))
  rw [witt_coeff_aux_eval, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero hx, mul_zero]
  show l.coeff i ^ a (0, i) = 0
  rw [hl i hij', zero_pow hai]

theorem verschiebung_iterated_one_coeff (j i : ℕ) :
    ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1).coeff i = if i = j then 1 else 0 := by
  induction j generalizing i with
  | zero =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have h1 := WittVector.one_coeff_eq_of_pos (p := p) (R := S) i hi
      simp [h1, hi.ne']
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases i with _ | i
    · simp [WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ, ih]
      simp

theorem verschiebung_iterated_one_mul_coeff [CharP S p] (j : ℕ) (U : WittVector p S) :
    ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1 * U).coeff j = U.coeff 0 ^ p ^ j := by
  induction j generalizing U with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← WittVector.verschiebung_mul_frobenius, WittVector.verschiebung_coeff_succ,
      ih, WittVector.coeff_frobenius_charP, ← pow_mul, ← pow_succ']

theorem witt_mul_coeff_decomposition [CharP S p] (l U : WittVector p S) (j : ℕ) :
    (l * U).coeff j = l.coeff j * U.coeff 0 ^ p ^ j +
      ∑ a ∈ witt_mul_bad_support p j, witt_coeff_aux_eval l U a ((WittVector.wittMul p j).coeff a) := by
  classical
  set c : S := ∑ a ∈ (WittVector.wittMul p j).support.filter (fun a => ¬ a (0, j) = 0),
    witt_coeff_aux_eval 0 U (a - Finsupp.single (0, j) 1) ((WittVector.wittMul p j).coeff a) with hc
  have key : ∀ l' : WittVector p S, (l' * U).coeff j = l'.coeff j * c +
      ∑ a ∈ witt_mul_bad_support p j, witt_coeff_aux_eval l' U a ((WittVector.wittMul p j).coeff a) := by
    intro l'
    rw [WittVector.mul_coeff, WittVector.peval]
    conv_lhs => rw [MvPolynomial.as_sum (WittVector.wittMul p j), map_sum,
      ← Finset.sum_filter_add_sum_filter_not _ (fun a => a (0, j) = 0)]
    rw [add_comm, hc, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a ha => ?_) rfl
    rw [Finset.mem_filter] at ha
    exact witt_coeff_aux_factor ha.1 ha.2 _ l' 0 U
  have h0 : ∑ a ∈ witt_mul_bad_support p j, witt_coeff_aux_eval ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1)
      U a ((WittVector.wittMul p j).coeff a) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [witt_mul_bad_support, Finset.mem_filter] at ha
    exact witt_coeff_aux_vanishes ha.1 ha.2 _ _ U
      (fun i hi => by rw [verschiebung_iterated_one_coeff, if_neg hi.ne])
  have hV := key ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1)
  rw [h0, add_zero, verschiebung_iterated_one_mul_coeff, verschiebung_iterated_one_coeff, if_pos rfl, one_mul] at hV
  rw [key l, ← hV]

end Product

section Ideal
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {n : ℕ}

def weight_fn (p n : ℕ) (a : grid_index_type (fun _ : Unit => n)) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : Unit => n) => p ^ v.1.2) a

def witt_monomial_prod (n : ℕ) (f : WittVector p S) (a : grid_index_type (fun _ : Unit => n)) : S := a.prod fun v e => f.coeff v.1.2 ^ e

def witt_filtration_ideal (n : ℕ) (f : WittVector p S) (w : ℕ) : Ideal S :=
  Submodule.span S {r | ∃ a, w ≤ weight_fn p n a ∧ r = witt_monomial_prod n f a}

theorem witt_weight_additive (a b : grid_index_type (fun _ : Unit => n)) :
    weight_fn p n (a + b) = weight_fn p n a + weight_fn p n b := by
  unfold weight_fn; exact map_add _ a b

theorem witt_weight_single (v : tree_node_tree_pullback_submodule (fun _ : Unit => n)) (e : ℕ) :
    weight_fn p n (Finsupp.single v e) = e * p ^ v.1.2 := by
  unfold weight_fn
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul]

theorem witt_monomial_prod_multiplicative (f : WittVector p S) (a b : grid_index_type (fun _ : Unit => n)) :
    witt_monomial_prod n f (a + b) = witt_monomial_prod n f a * witt_monomial_prod n f b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem witt_monomial_prod_zero (f : WittVector p S) : witt_monomial_prod n f 0 = 1 := Finsupp.prod_zero_index

theorem witt_monomial_prod_single (f : WittVector p S) (v : tree_node_tree_pullback_submodule (fun _ : Unit => n)) (e : ℕ) :
    witt_monomial_prod n f (Finsupp.single v e) = f.coeff v.1.2 ^ e :=
  Finsupp.prod_single_index (pow_zero _)

theorem witt_filtration_zero_contains_all (f : WittVector p S) (x : S) : x ∈ witt_filtration_ideal (p := p) n f 0 := by
  have h1 : (1 : S) ∈ witt_filtration_ideal (p := p) n f 0 := Submodule.subset_span ⟨0, Nat.zero_le _, (witt_monomial_prod_zero f).symm⟩
  simpa using Ideal.mul_mem_left _ x h1

theorem witt_filtration_antitone (f : WittVector p S) {w w' : ℕ} (h : w ≤ w') :
    witt_filtration_ideal (p := p) n f w' ≤ witt_filtration_ideal n f w :=
  Submodule.span_mono fun _ ⟨a, ha, hr⟩ => ⟨a, le_trans h ha, hr⟩

theorem coeff_pow_mem_truncation_ideal (f : WittVector p S) {j : ℕ} (hj : j < n) (e : ℕ) :
    f.coeff j ^ e ∈ witt_filtration_ideal (p := p) n f (e * p ^ j) :=
  Submodule.subset_span ⟨Finsupp.single ⟨((), j), hj⟩ e, (witt_weight_single (p := p) ⟨((), j), hj⟩ e).ge,
    (witt_monomial_prod_single f ⟨((), j), hj⟩ e).symm⟩

theorem truncation_ideal_mul (f : WittVector p S) {w w' : ℕ} {x y : S} (hx : x ∈ witt_filtration_ideal (p := p) n f w)
    (hy : y ∈ witt_filtration_ideal (p := p) n f w') : x * y ∈ witt_filtration_ideal (p := p) n f (w + w') := by
  refine Submodule.span_induction (p := fun x _ => x * y ∈ witt_filtration_ideal (p := p) n f (w + w')) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩
    refine Submodule.span_induction (p := fun y _ => witt_monomial_prod n f a * y ∈ witt_filtration_ideal (p := p) n f (w + w'))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨a + b, by rw [witt_weight_additive]; omega, (witt_monomial_prod_multiplicative f a b).symm⟩
    · simp
    · intro y z _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
    · intro r y _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h
  · simp
  · intro x z _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
  · intro r x _ h; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r h

theorem truncation_ideal_pow (f : WittVector p S) {w : ℕ} {x : S} (hx : x ∈ witt_filtration_ideal (p := p) n f w) (k : ℕ) :
    x ^ k ∈ witt_filtration_ideal (p := p) n f (k * w) := by
  induction k with
  | zero => rw [zero_mul]; exact witt_filtration_zero_contains_all f _
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact truncation_ideal_mul f ih hx

theorem truncation_ideal_finset_prod {ι : Type} (f : WittVector p S) (s : Finset ι) (g : ι → S) (w : ι → ℕ)
    (h : ∀ i ∈ s, g i ∈ witt_filtration_ideal (p := p) n f (w i)) : ∏ i ∈ s, g i ∈ witt_filtration_ideal (p := p) n f (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_filtration_zero_contains_all (p := p) (n := n) f 1
  | insert c s hc ih =>
    rw [Finset.prod_insert hc, Finset.sum_insert hc]
    exact truncation_ideal_mul f (h c (Finset.mem_insert_self c s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ghost_component_norm_scaling (hn : 1 ≤ n) (a : grid_index_type (fun _ : Unit => n)) :
    field_extension_degree p (1 : Unit → ℝ) a * (p : ℝ) ^ (n - 1) = (weight_fn p n a : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold field_extension_degree weight_fn
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [monomial_weight, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.add_sub_cancel]
  field_simp
  ring

theorem ghost_truncation_ideal_eq {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} (hn : 1 ≤ n) (f : WittVector p (computable_with_exp_bound K dep))
    (t : ℕ) : ideal_from_witt_eval p K dep n f t = witt_filtration_ideal n f (t * p ^ (n - 1)) := by
  classical
  have hpos : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have total_coeff_degree : ∀ a : grid_index_type (fun _ : Unit => n), (t : ℝ) ≤ field_extension_degree p 1 a ↔ t * p ^ (n - 1) ≤ weight_fn p n a := by
    intro a
    have h := ghost_component_norm_scaling (p := p) hn a
    constructor
    · intro ht
      have := mul_le_mul_of_nonneg_right ht hpos.le
      rw [h] at this
      exact_mod_cast this
    · intro hw
      by_contra hlt
      push_neg at hlt
      have := mul_lt_mul_of_pos_right hlt hpos
      rw [h] at this
      have hw' : ((t * p ^ (n - 1) : ℕ) : ℝ) ≤ weight_fn p n a := by exact_mod_cast hw
      push_cast at hw'
      linarith
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ a : grid_index_type (fun _ : Unit => n), ev K (fun _ : Unit => n) (fun _ => f) (monomial a 1) = witt_monomial_prod n f a := by
    intro a
    rw [ev, aeval_monomial, map_one, one_mul]
    rfl
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    intro r hr
    obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.mp hr
    rw [AlgHom.toLinearMap_apply]
    have hP' : P ∈ Submodule.span K ((fun a => monomial a (1 : K)) '' {a | (t : ℝ) ≤ field_extension_degree p 1 a}) := by
      rw [← restrictSupport_eq_span]; exact hP
    refine Submodule.span_induction (p := fun P _ => ev K (fun _ : Unit => n) (fun _ => f) P ∈ witt_filtration_ideal n f
      (t * p ^ (n - 1))) ?_ ?_ ?_ ?_ hP'
    · rintro _ ⟨a, ha, rfl⟩
      rw [homogeneous_form_eval_diophantine_approximation_main_2]
      exact Submodule.subset_span ⟨a, (total_coeff_degree a).mp ha, rfl⟩
    · simp
    · intro x y _ _ h1 h2; rw [map_add]; exact add_mem h1 h2
    · intro c x _ h; rw [map_smul]; exact Submodule.smul_of_tower_mem _ c h
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    refine Ideal.subset_span (Submodule.mem_map.mpr ⟨monomial a 1, ?_, ?_⟩)
    · show monomial a 1 ∈ restrictSupport K {a | (t : ℝ) ≤ field_extension_degree p 1 a}
      rw [restrictSupport_eq_span]
      exact Submodule.subset_span ⟨a, (total_coeff_degree a).mpr ha, rfl⟩
    · rw [AlgHom.toLinearMap_apply, homogeneous_form_eval_diophantine_approximation_main_2]

end Ideal

section Transfer
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [CharP S p] {n : ℕ}

theorem coeff_zero_pow_mul_coeff_mem (l U : WittVector p S) {j : ℕ} (hj : j < n) :
    U.coeff 0 ^ ((j + 1) * p ^ j) * l.coeff j ∈ witt_filtration_ideal n (l * U) (p ^ j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hF : (l * U).coeff j ∈ witt_filtration_ideal n (l * U) (p ^ j) := by
    simpa using coeff_pow_mem_truncation_ideal (l * U) hj 1
  have ideal_restriction_norm_bound : ∀ a ∈ witt_mul_bad_support p j, U.coeff 0 ^ (j * p ^ j) *
      witt_coeff_aux_eval l U a ((WittVector.wittMul p j).coeff a) ∈ witt_filtration_ideal n (l * U) (p ^ j) := by
    intro a ha
    rw [witt_mul_bad_support, Finset.mem_filter] at ha
    have hw := witt_mul_support_weight_sum_witt_mul_weight_and_filtration p ha.1
    have hu : U.coeff 0 ^ (j * p ^ j) = ∏ x ∈ a.support, (U.coeff 0 ^ (j * witt_weight_fn p 0 x)) ^ a x := by
      rw [← hw, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← pow_mul]
      congr 1
      ring
    rw [witt_coeff_aux_eval, aeval_monomial, Finsupp.prod, hu, mul_left_comm, ← Finset.prod_mul_distrib]
    refine Ideal.mul_mem_left _ _ ?_
    have hmem := truncation_ideal_finset_prod (n := n) (l * U) a.support
      (fun x => (U.coeff 0 ^ (j * witt_weight_fn p 0 x)) ^ a x * Function.uncurry ![l.coeff, U.coeff] x ^ a x)
      (fun x => a x * witt_weight_fn p 0 x) fun x hx => ?_
    · rwa [hw] at hmem
    rw [← mul_pow]
    refine truncation_ideal_pow _ ?_ (a x)
    obtain ⟨b, i⟩ := x
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb with rfl | rfl
    · have hai : a (0, i) ≠ 0 := Finsupp.mem_support_iff.mp hx
      have hpi : p ^ i ≤ a (0, i) * p ^ i := by
        simpa using Nat.mul_le_mul_right (p ^ i) (Nat.one_le_iff_ne_zero.mpr hai)
      have hij : i ≤ j := pow_le_pow_iff_le_witt_mul_weight_and_filtration p (le_trans hpi (witt_mul_coefficient_bound p ha.1 hai))
      have hij' : i < j := lt_of_le_of_ne hij (fun h => hai (h ▸ ha.2))
      have hasFDeriv_re_of_hasDerivAt : U.coeff 0 ^ (j * witt_weight_fn p 0 (0, i)) * Function.uncurry ![l.coeff, U.coeff] (0, i) =
          U.coeff 0 ^ ((j - (i + 1)) * p ^ i) * (U.coeff 0 ^ ((i + 1) * p ^ i) * l.coeff i) := by
        rw [← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel hij']
        simp [witt_weight_fn]
      rw [hasFDeriv_re_of_hasDerivAt, show witt_weight_fn p 0 (0, i) = p ^ i by simp [witt_weight_fn]]
      exact Ideal.mul_mem_left _ _ (ih i hij' (lt_trans hij' hj))
    · exact witt_filtration_zero_contains_all _ _
  have heq : U.coeff 0 ^ ((j + 1) * p ^ j) * l.coeff j = U.coeff 0 ^ (j * p ^ j) * (l * U).coeff j -
      ∑ a ∈ witt_mul_bad_support p j, U.coeff 0 ^ (j * p ^ j) * witt_coeff_aux_eval l U a ((WittVector.wittMul p j).coeff a) := by
    rw [witt_mul_coeff_decomposition l U j, ← Finset.mul_sum, add_one_mul, pow_add]
    ring
  rw [heq]
  exact sub_mem (Ideal.mul_mem_left _ _ hF) (Ideal.sum_mem _ ideal_restriction_norm_bound)

theorem ghost_component_bounded_interval (hn : 1 ≤ n) (w : ℕ) :
    ∀ k (a : grid_index_type (fun _ : Unit => n)), weight_fn p n a = k → w ≤ k →
      ∃ b ≤ a, w ≤ weight_fn p n b ∧ weight_fn p n b < w + p ^ (n - 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a hk hw
  by_cases hlt : k < w + p ^ (n - 1)
  · exact ⟨a, le_rfl, hk ▸ hw, hk ▸ hlt⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hN : 0 < p ^ (n - 1) := pow_pos hp _
  have ha : a ≠ 0 := by
    rintro rfl
    have : weight_fn p n (0 : grid_index_type (fun _ : Unit => n)) = 0 := by unfold weight_fn; exact map_zero _
    omega
  obtain ⟨v, boolean_component_weight⟩ := Finsupp.support_nonempty_iff.mpr ha
  have hle : Finsupp.single v 1 ≤ a := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp boolean_component_weight))
  have hsplit : weight_fn p n a = weight_fn p n (a - Finsupp.single v 1) + p ^ v.1.2 := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle]
    rw [witt_weight_additive, witt_weight_single, one_mul]
  have hv1 : p ^ v.1.2 ≤ p ^ (n - 1) := Nat.pow_le_pow_right hp (by have h := v.2; change v.1.2 < n at h; omega)
  have cons_le_sum_pairs : 0 < p ^ v.1.2 := pow_pos hp _
  obtain ⟨b, hb, hb1, hb2⟩ := ih _ (by omega) (a - Finsupp.single v 1) rfl (by omega)
  exact ⟨b, le_trans hb tsub_le_self, hb1, hb2⟩

theorem truncation_ideal_mul_coeff_zero_pow (hn : 1 ≤ n) (l U : WittVector p S) (t : ℕ) {Q : S}
    (hQ : Q ∈ witt_filtration_ideal n l (t * p ^ (n - 1))) :
    U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * Q ∈ witt_filtration_ideal n (l * U) (t * p ^ (n - 1)) := by
  have hypothesis_name : ∀ i, i < n → U.coeff 0 ^ (n * p ^ i) * l.coeff i ∈ witt_filtration_ideal n (l * U) (p ^ i) := by
    intro i hi
    have h := coeff_zero_pow_mul_coeff_mem l U hi
    have : U.coeff 0 ^ (n * p ^ i) * l.coeff i =
        U.coeff 0 ^ ((n - (i + 1)) * p ^ i) * (U.coeff 0 ^ ((i + 1) * p ^ i) * l.coeff i) := by
      rw [← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel (by omega : i + 1 ≤ n)]
    rw [this]
    exact Ideal.mul_mem_left _ _ h
  have h_nat_degree_bound_3 : ∀ b : grid_index_type (fun _ : Unit => n),
      U.coeff 0 ^ (n * weight_fn p n b) * witt_monomial_prod n l b ∈ witt_filtration_ideal n (l * U) (weight_fn p n b) := by
    intro b
    have hw : weight_fn p n b = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
      unfold weight_fn
      rw [Finsupp.weight_apply, Finsupp.sum]
      simp only [smul_eq_mul]
    have hm := truncation_ideal_finset_prod (n := n) (l * U) b.support
      (fun v => (U.coeff 0 ^ (n * p ^ v.1.2) * l.coeff v.1.2) ^ b v) (fun v => b v * p ^ v.1.2)
      fun v _ => truncation_ideal_pow _ (hypothesis_name v.1.2 v.2) (b v)
    rw [← hw] at hm
    convert hm using 1
    rw [witt_monomial_prod, Finsupp.prod, hw, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [mul_pow, ← pow_mul]
    congr 2
    ring
  refine Submodule.span_induction
    (p := fun x _ => U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * x ∈ witt_filtration_ideal n (l * U) (t * p ^ (n - 1)))
    ?_ ?_ ?_ ?_ hQ
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hb1, hb2⟩ := ghost_component_bounded_interval (p := p) hn _ _ a rfl ha
    have hab : witt_monomial_prod n l a = witt_monomial_prod n l b * witt_monomial_prod n l (a - b) := by
      rw [← witt_monomial_prod_multiplicative, add_tsub_cancel_of_le hb]
    have h_growth_bound_11 : weight_fn p n b ≤ p ^ (n - 1) * (t + 1) := by
      have : p ^ (n - 1) * (t + 1) = t * p ^ (n - 1) + p ^ (n - 1) := by ring
      rw [this]; exact hb2.le
    have exp_nilpotent_intertiner : n * weight_fn p n b ≤ n * p ^ (n - 1) * (t + 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left n h_growth_bound_11
    have : U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * witt_monomial_prod n l a =
        (U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1) - n * weight_fn p n b) * witt_monomial_prod n l (a - b)) *
          (U.coeff 0 ^ (n * weight_fn p n b) * witt_monomial_prod n l b) := by
      rw [hab]
      calc _ = U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1) - n * weight_fn p n b + n * weight_fn p n b) *
            (witt_monomial_prod n l b * witt_monomial_prod n l (a - b)) := by rw [Nat.sub_add_cancel exp_nilpotent_intertiner]
        _ = _ := by rw [pow_add]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (witt_filtration_antitone _ hb1 (h_nat_degree_bound_3 b))
  · simp
  · intro x y _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
  · intro r x _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h

end Transfer

end bounded_height_framework.diophantine_approximation_bounds_2.witt_filtration_weight
