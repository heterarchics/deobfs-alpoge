import Proofs.witt_poly_homogeneity

noncomputable section

namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality.witt_filtration_weight
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Ideal
variable {p : ℕ} {S : Type} [CommRing S] {n : ℕ}

def vertex_weight_fn (p n : ℕ) (a : grid_index_type (fun _ : Unit => n)) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : Unit => n) => p ^ v.1.2) a

def witt_coefficient_weighted_product (n : ℕ) (f : WittVector p S) (a : grid_index_type (fun _ : Unit => n)) : S :=
    a.prod fun v e => f.coeff v.1.2 ^ e

def witt_filtration_ideal (n : ℕ) (f : WittVector p S) (w : ℕ) : Ideal S :=
  Submodule.span S {r | ∃ a, w ≤ vertex_weight_fn p n a ∧ r = witt_coefficient_weighted_product n f a}

theorem witt_weight_additive (a b : grid_index_type (fun _ : Unit => n)) :
    vertex_weight_fn p n (a + b) = vertex_weight_fn p n a + vertex_weight_fn p n b := by
  unfold vertex_weight_fn; exact map_add _ a b

theorem witt_weight_single (v : tree_node_tree_pullback_submodule (fun _ : Unit => n)) (e : ℕ) :
    vertex_weight_fn p n (Finsupp.single v e) = e * p ^ v.1.2 := by
  unfold vertex_weight_fn
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul]

theorem witt_monomial_prod_multiplicative (f : WittVector p S) (a b : grid_index_type (fun _ : Unit => n)) :
    witt_coefficient_weighted_product n f (a + b) = witt_coefficient_weighted_product n f a * witt_coefficient_weighted_product n f b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem witt_monomial_prod_zero (f : WittVector p S) : witt_coefficient_weighted_product n f 0 = 1 := Finsupp.prod_zero_index

theorem witt_monomial_prod_single (f : WittVector p S) (v : tree_node_tree_pullback_submodule (fun _ : Unit => n)) (e : ℕ) :
    witt_coefficient_weighted_product n f (Finsupp.single v e) = f.coeff v.1.2 ^ e :=
  Finsupp.prod_single_index (pow_zero _)

theorem zero_weight_membership_witt_filtration_weight (f : WittVector p S) (x : S) : x ∈ witt_filtration_ideal (p := p) n f 0 := by
  have h1 : (1 : S) ∈ witt_filtration_ideal (p := p) n f 0 :=
      Submodule.subset_span ⟨0, Nat.zero_le _, (witt_monomial_prod_zero f).symm⟩
  simpa using Ideal.mul_mem_left _ x h1

theorem witt_filtration_antitone (f : WittVector p S) {w w' : ℕ} (h : w ≤ w') :
    witt_filtration_ideal (p := p) n f w' ≤ witt_filtration_ideal n f w :=
  Submodule.span_mono fun _ ⟨a, ha, hr⟩ => ⟨a, le_trans h ha, hr⟩

theorem coeff_power_weight_membership (f : WittVector p S) {j : ℕ} (hj : j < n) (e : ℕ) :
    f.coeff j ^ e ∈ witt_filtration_ideal (p := p) n f (e * p ^ j) :=
  Submodule.subset_span
      ⟨Finsupp.single ⟨((), j), hj⟩ e, (witt_weight_single (p := p) ⟨((), j), hj⟩ e).ge,
    (witt_monomial_prod_single f ⟨((), j), hj⟩ e).symm⟩

theorem weight_product_closure (f : WittVector p S) {w w' : ℕ} {x y : S} (hx : x ∈ witt_filtration_ideal (p := p) n f w)
    (hy : y ∈ witt_filtration_ideal (p := p) n f w') : x * y ∈ witt_filtration_ideal (p := p) n f (w + w') := by
  refine Submodule.span_induction (p := fun x _ => x * y ∈ witt_filtration_ideal (p := p) n f (w + w')) ?_ ?_
      ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩
    refine Submodule.span_induction
        (p := fun y _ => witt_coefficient_weighted_product n f a * y ∈ witt_filtration_ideal (p := p) n f (w + w'))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨a + b, by rw [witt_weight_additive]; omega, (witt_monomial_prod_multiplicative f a b).symm⟩
    · simp
    · intro y z _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
    · intro r y _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h
  · simp
  · intro x z _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
  · intro r x _ h; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r h

theorem weight_power_closure (f : WittVector p S) {w : ℕ} {x : S} (hx : x ∈ witt_filtration_ideal (p := p) n f w)
    (k : ℕ) :
    x ^ k ∈ witt_filtration_ideal (p := p) n f (k * w) := by
  induction k with
  | zero => rw [zero_mul]; exact zero_weight_membership_witt_filtration_weight f _
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact weight_product_closure f ih hx

theorem weight_finset_product {ι : Type} (f : WittVector p S) (s : Finset ι) (g : ι → S) (w : ι → ℕ)
    (h : ∀ i ∈ s, g i ∈ witt_filtration_ideal (p := p) n f (w i)) : ∏ i ∈ s, g i ∈ witt_filtration_ideal (p := p) n f
        (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_weight_membership_witt_filtration_weight (p := p) (n := n) f 1
  | insert c s hc ih =>
    rw [Finset.prod_insert hc, Finset.sum_insert hc]
    exact weight_product_closure f (h c (Finset.mem_insert_self c s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable [Fact p.Prime]

theorem weight_formula_witt_filtration_weight (hn : 1 ≤ n) (a : grid_index_type (fun _ : Unit => n)) :
    field_extension_degree p (1 : Unit → ℝ) a * (p : ℝ) ^ (n - 1) = (vertex_weight_fn p n a : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold field_extension_degree vertex_weight_fn
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul,
      Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only
      [monomial_weight, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.add_sub_cancel]
  field_simp
  ring

theorem witt_polynomial_weight_coincidence {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} (hn : 1 ≤ n)
    (f : WittVector p (computable_with_exp_bound K dep))
    (t : ℕ) : ideal_from_witt_vector_evaluation p K dep n f t = witt_filtration_ideal n f (t * p ^ (n - 1)) := by
  classical
  have hpos : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have total_coeff_degree : ∀ a : grid_index_type (fun _ : Unit => n), (t : ℝ) ≤ field_extension_degree p 1 a ↔ t * p ^
      (n - 1) ≤ vertex_weight_fn p n a := by
    intro a
    have h := weight_formula_witt_filtration_weight (p := p) hn a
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
      have hw' : ((t * p ^ (n - 1) : ℕ) : ℝ) ≤ vertex_weight_fn p n a := by exact_mod_cast hw
      push_cast at hw'
      linarith
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ a : grid_index_type (fun _ : Unit => n), ev K (fun _ : Unit => n) (fun _ => f)
      (monomial a 1) = witt_coefficient_weighted_product n f a := by
    intro a
    rw [ev, aeval_monomial, map_one, one_mul]
    rfl
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    intro r hr
    obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.mp hr
    rw [AlgHom.toLinearMap_apply]
    have hP' : P ∈ Submodule.span K
        ((fun a => monomial a (1 : K)) '' {a | (t : ℝ) ≤ field_extension_degree p 1 a}) := by
      rw [← restrictSupport_eq_span]; exact hP
    refine Submodule.span_induction
        (p := fun P _ => ev K (fun _ : Unit => n) (fun _ => f) P ∈ witt_filtration_ideal n f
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

theorem coeff_zero_power_coefficient_weight (l U : WittVector p S) {j : ℕ} (hj : j < n) :
    U.coeff 0 ^ ((j + 1) * p ^ j) * l.coeff j ∈ witt_filtration_ideal n (l * U) (p ^ j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hF : (l * U).coeff j ∈ witt_filtration_ideal n (l * U) (p ^ j) := by
    simpa using coeff_power_weight_membership (l * U) hj 1
  have ideal_restriction_norm_bound : ∀ a ∈ witt_mul_bad_support p j, U.coeff 0 ^ (j * p ^ j) *
      witt_coeff_aux_eval l U a ((WittVector.wittMul p j).coeff a) ∈ witt_filtration_ideal n (l * U) (p ^ j) := by
    intro a ha
    rw [witt_mul_bad_support, Finset.mem_filter] at ha
    have hw := witt_mul_support_weight_sum_witt_mul_weight_and_filtration p ha.1
    have hu : U.coeff 0 ^ (j * p ^ j) = ∏ x ∈ a.support,
        (U.coeff 0 ^ (j * witt_weight_fn p 0 x)) ^ a x := by
      rw [← hw, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← pow_mul]
      congr 1
      ring
    rw [witt_coeff_aux_eval, aeval_monomial, Finsupp.prod, hu, mul_left_comm, ← Finset.prod_mul_distrib]
    refine Ideal.mul_mem_left _ _ ?_
    have hmem := weight_finset_product (n := n) (l * U) a.support
      (fun x => (U.coeff 0 ^ (j * witt_weight_fn p 0 x)) ^ a x
          * Function.uncurry ![l.coeff, U.coeff] x ^ a x)
      (fun x => a x * witt_weight_fn p 0 x) fun x hx => ?_
    · rwa [hw] at hmem
    rw [← mul_pow]
    refine weight_power_closure _ ?_ (a x)
    obtain ⟨b, i⟩ := x
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb with rfl | rfl
    · have hai : a (0, i) ≠ 0 := Finsupp.mem_support_iff.mp hx
      have hpi : p ^ i ≤ a (0, i) * p ^ i := by
        simpa using Nat.mul_le_mul_right (p ^ i) (Nat.one_le_iff_ne_zero.mpr hai)
      have hij : i ≤ j := pow_le_pow_iff_le_witt_mul_weight_and_filtration p (le_trans hpi (witt_mul_support_bound p ha.1 hai))
      have hij' : i < j := lt_of_le_of_ne hij (fun h => hai (h ▸ ha.2))
      have hasFDeriv_re_of_hasDerivAt : U.coeff 0 ^ (j * witt_weight_fn p 0 (0, i)) * Function.uncurry ![l.coeff, U.coeff]
          (0, i) =
          U.coeff 0 ^ ((j - (i + 1)) * p ^ i) * (U.coeff 0 ^ ((i + 1) * p ^ i) * l.coeff i) := by
        rw [← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel hij']
        simp [witt_weight_fn]
      rw [hasFDeriv_re_of_hasDerivAt, show witt_weight_fn p 0 (0, i) = p ^ i by simp [witt_weight_fn]]
      exact Ideal.mul_mem_left _ _ (ih i hij' (lt_trans hij' hj))
    · exact zero_weight_membership_witt_filtration_weight _ _
  have heq : U.coeff 0 ^ ((j + 1) * p ^ j) * l.coeff j = U.coeff 0 ^ (j * p ^ j) * (l * U).coeff j -
      ∑ a ∈ witt_mul_bad_support p j, U.coeff 0 ^ (j * p ^ j) * witt_coeff_aux_eval l U a
          ((WittVector.wittMul p j).coeff a) := by
    rw [witt_vector_mul_coeff_formula l U j, ← Finset.mul_sum, add_one_mul, pow_add]
    ring
  rw [heq]
  exact sub_mem (Ideal.mul_mem_left _ _ hF) (Ideal.sum_mem _ ideal_restriction_norm_bound)

theorem weight_interval_existence (hn : 1 ≤ n) (w : ℕ) :
    ∀ k (a : grid_index_type (fun _ : Unit => n)), vertex_weight_fn p n a = k → w ≤ k →
      ∃ b ≤ a, w ≤ vertex_weight_fn p n b ∧ vertex_weight_fn p n b < w + p ^ (n - 1) := by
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
    have : vertex_weight_fn p n (0 : grid_index_type (fun _ : Unit => n)) = 0 :=
        by unfold vertex_weight_fn; exact map_zero _
    omega
  obtain ⟨v, boolean_component_weight⟩ := Finsupp.support_nonempty_iff.mpr ha
  have hle : Finsupp.single v 1 ≤ a := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp boolean_component_weight))
  have hsplit : vertex_weight_fn p n a = vertex_weight_fn p n (a - Finsupp.single v 1) + p ^ v.1.2 := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle]
    rw [witt_weight_additive, witt_weight_single, one_mul]
  have hv1 : p ^ v.1.2 ≤ p ^ (n - 1) := Nat.pow_le_pow_right hp
      (by have h := v.2; change v.1.2 < n at h; omega)
  have cons_le_sum_pairs : 0 < p ^ v.1.2 := pow_pos hp _
  obtain ⟨b, hb, hb1, hb2⟩ := ih _ (by omega) (a - Finsupp.single v 1) rfl (by omega)
  exact ⟨b, le_trans hb tsub_le_self, hb1, hb2⟩

theorem product_weight_bound_with_coeff_zero (hn : 1 ≤ n) (l U : WittVector p S) (t : ℕ) {Q : S}
    (hQ : Q ∈ witt_filtration_ideal n l (t * p ^ (n - 1))) :
    U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * Q ∈ witt_filtration_ideal n (l * U) (t * p ^ (n - 1)) := by
  have hypothesis_name : ∀ i, i < n → U.coeff 0 ^ (n * p ^ i) * l.coeff i ∈ witt_filtration_ideal n (l * U) (p ^ i) := by
    intro i hi
    have h := coeff_zero_power_coefficient_weight l U hi
    have : U.coeff 0 ^ (n * p ^ i) * l.coeff i =
        U.coeff 0 ^ ((n - (i + 1)) * p ^ i) * (U.coeff 0 ^ ((i + 1) * p ^ i) * l.coeff i) := by
      rw [← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel (by omega : i + 1 ≤ n)]
    rw [this]
    exact Ideal.mul_mem_left _ _ h
  have h_nat_degree_bound : ∀ b : grid_index_type (fun _ : Unit => n),
      U.coeff 0 ^ (n * vertex_weight_fn p n b) * witt_coefficient_weighted_product n l b ∈ witt_filtration_ideal n (l * U)
          (vertex_weight_fn p n b) := by
    intro b
    have hw : vertex_weight_fn p n b = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
      unfold vertex_weight_fn
      rw [Finsupp.weight_apply, Finsupp.sum]
      simp only [smul_eq_mul]
    have hm := weight_finset_product (n := n) (l * U) b.support
      (fun v => (U.coeff 0 ^ (n * p ^ v.1.2) * l.coeff v.1.2) ^ b v) (fun v => b v * p ^ v.1.2)
      fun v _ => weight_power_closure _ (hypothesis_name v.1.2 v.2) (b v)
    rw [← hw] at hm
    convert hm using 1
    rw [witt_coefficient_weighted_product, Finsupp.prod, hw, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [mul_pow, ← pow_mul]
    congr 2
    ring
  refine Submodule.span_induction
    (p := fun x _ => U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * x ∈ witt_filtration_ideal n (l * U)
        (t * p ^ (n - 1)))
    ?_ ?_ ?_ ?_ hQ
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hb1, hb2⟩ := weight_interval_existence (p := p) hn _ _ a rfl ha
    have hab : witt_coefficient_weighted_product n l a = witt_coefficient_weighted_product n l b * witt_coefficient_weighted_product n l (a - b) := by
      rw [← witt_monomial_prod_multiplicative, add_tsub_cancel_of_le hb]
    have h_growth_bound_5 : vertex_weight_fn p n b ≤ p ^ (n - 1) * (t + 1) := by
      have : p ^ (n - 1) * (t + 1) = t * p ^ (n - 1) + p ^ (n - 1) := by ring
      rw [this]; exact hb2.le
    have exp_nilpotent_intertiner : n * vertex_weight_fn p n b ≤ n * p ^ (n - 1) * (t + 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left n h_growth_bound_5
    have : U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * witt_coefficient_weighted_product n l a =
        (U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1) - n * vertex_weight_fn p n b) * witt_coefficient_weighted_product n l (a - b)) *
          (U.coeff 0 ^ (n * vertex_weight_fn p n b) * witt_coefficient_weighted_product n l b) := by
      rw [hab]
      calc _ = U.coeff 0 ^
          (n * p ^ (n - 1) * (t + 1) - n * vertex_weight_fn p n b + n * vertex_weight_fn p n b) *
            (witt_coefficient_weighted_product n l b * witt_coefficient_weighted_product n l (a - b)) := by rw [Nat.sub_add_cancel exp_nilpotent_intertiner]
        _ = _ := by rw [pow_add]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (witt_filtration_antitone _ hb1 (h_nat_degree_bound b))
  · simp
  · intro x y _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
  · intro r x _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h

end Transfer

end multivariate_polynomial_homogeneous.liouville_witt_cardinality.witt_filtration_weight

end
