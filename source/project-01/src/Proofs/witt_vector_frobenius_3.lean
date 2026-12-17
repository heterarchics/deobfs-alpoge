module
public import Proofs.witt_vector_products
public import Proofs.witt_vector_ghost
public import Proofs.graded_algebra_additive_relation

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {A : Type} [CommRing A]

def family_restrict_to_inr (l : ι) (k : ℕ) (h : k < dep l) : tree_node_tree_pullback_submodule dep := ⟨(l, k), h⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem coeff_of_X (l : ι) {k : ℕ} (h : k < dep l) : (teichm_ller_lift p dep A l).coeff k = X (family_restrict_to_inr l k h) := dite_eq_left h

omit [Fintype ι] [DecidableEq ι] in
theorem product_of_weier_elements_is_weier {α : Type} (s : Finset α) {T : α → computable_with_exp_bound A dep} (h : ∀ i ∈ s, multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p (T i)) :
    multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p (∏ i ∈ s, T i) where
  zero := by
    rw [map_prod]
    exact Finset.prod_eq_one fun i hi => (h i hi).zero
  add S _ _ x y := by
    simp only [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => (h i hi).add S x y

omit [Fact p.Prime] in
theorem witt_congruence_coeff {n : ℕ} {ξ η : WittVector p A} (h : ∀ k < n, ξ.coeff k = η.coeff k) (ν : A) :
    witt_vector_product_expression c n ξ ν = witt_vector_product_expression c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

omit [Fintype ι] [DecidableEq ι] in
theorem frobenius_iterated_coeff_in_char_p (hp : (p : A) = 0) (l : ι) (i : ℕ) {k : ℕ} (hk : k < dep l) :
    (valuation_ring_structure.iterated_frobenius (fun _ => i) (teichm_ller_lift p dep A) l).coeff k = X (family_restrict_to_inr l k hk) ^ p ^ i := by
  have hp' : (p : computable_with_exp_bound A dep) = 0 := by rw [← map_natCast (C : A →+* computable_with_exp_bound A dep), hp, map_zero]
  rw [valuation_ring_structure.iterated_frobenius, frobenius_iterate_coefficient hp', coeff_of_X l hk]

omit [Fintype ι] [DecidableEq ι] in
theorem weier_element_commutes_with_algebra_map {S : Type} [CommRing S] [Algebra A S] (φ : computable_with_exp_bound A dep →ₐ[A] S) (l : ι) (i : ℕ) (ν : A) :
    φ (factorization_into_roots p dep c l i ν) = witt_vector_product_expression c (dep l)
      (WittVector.map (φ : computable_with_exp_bound A dep →+* S) (valuation_ring_structure.iterated_frobenius (fun _ => i) (teichm_ller_lift p dep A) l)) (algebraMap A S ν) := by
  have := witt_product_commutes_with_ring_hom c (dep l) (φ : computable_with_exp_bound A dep →+* S) (valuation_ring_structure.iterated_frobenius (fun _ => i) (teichm_ller_lift p dep A) l) (C ν)
  rw [RingHom.coe_coe, MvPolynomial.algHom_C] at this
  exact this

omit [Fintype ι] [DecidableEq ι] in
theorem weier_element_evaluation_formula (hp : (p : A) = 0) (z : ι → ℤ) (l : ι) (i : ℕ) (ν : A) :
    ev A dep (int_to_witt_vector p A z) (factorization_into_roots p dep c l i ν) = witt_vector_product_expression c (dep l) (z l : WittVector p A) ν := by
  rw [weier_element_commutes_with_algebra_map]
  refine witt_congruence_coeff (fun k hk => ?_) ν
  rw [WittVector.map_coeff, frobenius_iterated_coeff_in_char_p hp l i hk, RingHom.coe_coe, map_pow, ev_X_eq,
    ← frobenius_iterate_coefficient hp]
  exact congrArg (·.coeff k) (frobenius_fixes_integers_witt_vector_filtration_construction_2 (p := p) (S := A) (z l) i)

theorem aeval_single_var_coeff_eq_mv_coeff {σ : Type} [DecidableEq σ] (v : σ) (e : ℕ) (Q : MvPolynomial σ A) :
    (aeval (fun u => if u = v then (Polynomial.X : Polynomial A) else 0) Q).coeff e =
      Q.coeff (Finsupp.single v e) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => simp [h, h']
  | monomial a r =>
    rw [aeval_monomial, coeff_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    by_cases ha : ∃ u, u ≠ v ∧ a u ≠ 0
    · obtain ⟨u, hu, hau⟩ := ha
      have hz : (a.prod fun i k => (if i = v then (Polynomial.X : Polynomial A) else 0) ^ k) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hau) (by simp [hu, hau])
      rw [hz, ite_eq_right, Polynomial.coeff_zero, mul_zero]
      rintro rfl
      exact hau (Finsupp.single_eq_of_ne hu)
    · have hs : a = Finsupp.single v (a v) := by
        ext u
        by_cases hu : u = v
        · simp [hu]
        · rw [Finsupp.single_eq_of_ne hu]
          by_contra h
          exact ha ⟨u, hu, h⟩
      rw [hs, Finsupp.prod_single_index (by simp), ite_eq_left rfl, Polynomial.coeff_X_pow]
      simp [(Finsupp.single_injective v).eq_iff, eq_comm]

omit [Fintype ι] in
theorem coeff_single_of_construction (hc : additive_polynomial_condition p c) (hp : (p : A) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) (ν : A) :
    (factorization_into_roots p dep c l i ν).coeff (Finsupp.single (family_restrict_to_inr l 0 hl) (p ^ i)) = ν := by
  rw [← aeval_single_var_coeff_eq_mv_coeff, weier_element_commutes_with_algebra_map, ghost_single_coeff_expansion hc.zero hl]
  · rw [WittVector.map_coeff, frobenius_iterated_coeff_in_char_p hp l i hl, RingHom.coe_coe, map_pow (aeval _), aeval_X, ite_eq_left rfl,
      Polynomial.finsetSum_coeff, Finset.sum_eq_single 1]
    · simp [hc.one]
    · intro s _ hs
      have : p ^ i ≠ p ^ i * s := fun e => hs (Nat.eq_of_mul_eq_mul_left
        (Nat.pos_of_ne_zero (prime_power_nonzero_witt_vector_filtration_construction_2 (p := p) i)) (e.symm.trans (mul_one _).symm))
      rw [Polynomial.algebraMap_eq, mul_pow, ← pow_mul, ← map_pow, ← map_pow, Polynomial.coeff_natCast_mul,
        Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_right this, zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.one_lt_pow hl.ne' (Fact.out : p.Prime).one_lt)) h
  · intro k hk
    rw [WittVector.map_coeff]
    by_cases hk' : k < dep l
    · have : family_restrict_to_inr l k hk' ≠ family_restrict_to_inr l 0 hl := fun e => hk (congrArg (·.1.2) e)
      rw [frobenius_iterated_coeff_in_char_p hp l i hk', RingHom.coe_coe, map_pow, aeval_X, ite_eq_right this, zero_pow (prime_power_nonzero_witt_vector_filtration_construction_2 i)]
    · have hp' : (p : computable_with_exp_bound A dep) = 0 := by rw [← map_natCast (C : A →+* computable_with_exp_bound A dep), hp, map_zero]
      have h0 : (teichm_ller_lift p dep A l).coeff k =   0 := dite_eq_right hk'
      rw [valuation_ring_structure.iterated_frobenius, frobenius_iterate_coefficient              hp', h0, zero_pow (prime_power_nonzero_witt_vector_filtration_construction_2 i), map_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem map_additive_on_ideal (I J : spanning_communicator_condition dep) : iterated_power_tower_bounded_height_finiteness p (I + J) = iterated_power_tower_bounded_height_finiteness p I + iterated_power_tower_bounded_height_finiteness p J := funext fun _ => map_add _ _ _

omit [Fact p.Prime] [Fintype ι] in
theorem weight_zero_is_zero : iterated_power_tower_bounded_height_finiteness p (0 : spanning_communicator_condition dep) = 0 := funext fun _ => map_zero _

omit [Fact p.Prime] [Fintype ι] in
theorem map_single_ideal (v : tree_node_tree_pullback_submodule dep) (e : ℕ) : iterated_power_tower_bounded_height_finiteness p (Finsupp.single v e) = Pi.single v.1.1 (p ^ v.1.2 * e) := by
  funext l
  simp only [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_single, Pi.single_apply, smul_eq_mul, eq_comm (a := l)]
  split_ifs <;> simp [mul_comm]

omit [Fact p.Prime] [Fintype ι] in
theorem map_single_generator_ideal {l : ι} (hl : 0 < dep l) (e : ℕ) : iterated_power_tower_bounded_height_finiteness p (Finsupp.single (family_restrict_to_inr l 0 hl) e) = Pi.single l e := by
  simpa [family_restrict_to_inr] using map_single_ideal (p := p) (family_restrict_to_inr l 0 hl) e

omit [Fintype ι] in
theorem map_nonzero_ideal {I : spanning_communicator_condition dep} (hI : I ≠ 0) : iterated_power_tower_bounded_height_finiteness p I ≠ 0 := by
  obtain ⟨v, ratio_le_sum_cross⟩ := Finsupp.ne_iff.1 hI
  intro h
  rw [← Finsupp.single_add_erase v I, map_additive_on_ideal, map_single_ideal] at h
  have := congrFun h v.1.1
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, add_eq_zero, mul_eq_zero] at this
  exact this.1.elim (prime_power_nonzero_witt_vector_filtration_construction_2 _) ratio_le_sum_cross

section adjusted_value
variable {K W : Type} [CommRing K] [Algebra K A] [AddCommMonoid W] {F : smooth_nonvanishing_theta_structure K A W} {R R' : (ι → ℕ) → W → Prop}

omit [Fact p.Prime] [Fintype ι] in
theorem compose_valuation_with_map (hR : additive_relation R) : additive_relation fun I : spanning_communicator_condition dep => R (iterated_power_tower_bounded_height_finiteness p I) :=
  ⟨by rw [weight_zero_is_zero]; exact hR.zero, fun a b w w' h h' => by rw [map_additive_on_ideal]; exact hR.add _ _ _ _ h h'⟩

theorem teichmuller_coeff_in_hom (hp : (p : A) = 0) (hR : additive_relation R) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l (p ^ i)))) : F.filtration_data_structure_module_map_teichmuller (fun I => R (iterated_power_tower_bounded_height_finiteness p I)) (factorization_into_roots p dep c l i ν) := by
  intro I
  by_cases hI : (factorization_into_roots p dep c l i ν).coeff I = 0
  · rw [hI]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := witt_coeff_structure c hp l i ν I hI
  have := F.graded_algebra_nat_mul_absorbs (F.graded_algebra_pow hR hν s) z
  rwa [← Pi.single_smul, smul_eq_mul, mul_comm s, ← hs, ← hz] at this

theorem coeff_diff_in_filter_two_terms (hc : additive_polynomial_condition p c) (hp : (p : A) = 0) (hR : additive_relation R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w')) {l l' : ι} (hl : 0 < dep l)
    (i : ℕ) {i' : ℕ} {ν : A} (hν : ν ∈ F.G (R (Pi.single l' (p ^ i')))) :
    (factorization_into_roots p dep c l' i' ν).coeff (Finsupp.single (family_restrict_to_inr l 0 hl) (p ^ i)) - (if l' = l ∧ i' = i then ν else 0) ∈
      F.G (R' (Pi.single l (p ^ i))) := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [coeff_single_of_construction hc hp, sub_self]
    exact zero_mem _
  rw [sub_zero]
  by_cases hI : (factorization_into_roots p dep c l' i' ν).coeff (Finsupp.single (family_restrict_to_inr l 0 hl) (p ^ i)) = 0
  · rw [hI]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := witt_coeff_structure c hp l' i' ν _ hI
  rw [map_single_generator_ideal] at hs
  have hll : l' = l := by
    by_contra kernel_nonzero
    have := congrFun hs l
    rw [Pi.single_eq_same, Pi.single_eq_of_ne' kernel_nonzero] at this
    exact prime_power_nonzero_witt_vector_filtration_construction_2 i this
  subst hll
  have hi : p ^ i = p ^ i' * s := by simpa using congrFun hs l'
  have kernel_nonzero : ∀ n : ℕ, n ≠ 0 → (Pi.single l' n : ι → ℕ) ≠ 0 := fun n hn e => hn (by simpa using congrFun e l')
  obtain _ | _ | s := s
  · exact absurd hi (prime_power_nonzero_witt_vector_filtration_construction_2 i)
  · refine absurd ⟨rfl, ?_⟩ h
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le (by simpa using hi)).symm
  · rw [hz, hi, pow_succ, mul_add, mul_one, Pi.single_add]
    refine F.graded_algebra_nat_mul_absorbs (F.mul (fun w w' => hR' _ _ w w' (kernel_nonzero _ ?_) (kernel_nonzero _ (prime_power_nonzero_witt_vector_filtration_construction_2 _))) ?_ hν) z
    · exact mul_ne_zero (prime_power_nonzero_witt_vector_filtration_construction_2 _) s.succ_ne_zero
    · have := F.graded_algebra_pow hR hν (s + 1)
      rwa [← Pi.single_smul, smul_eq_mul, mul_comm] at this

theorem coeff_diff_in_filter_product (hc : additive_polynomial_condition p c) (hp : (p : A) = 0) (hR : additive_relation R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w')) {α : Type} (s : Finset α)
    {L : α → ι} {e : α → ℕ} {ν : α → A} (hν : ∀ a ∈ s, ν a ∈ F.G (R (Pi.single (L a) (p ^ e a))))
    (hn : ∀ a ∈ s, ν a ^ p ^ dep (L a) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) :
    (∏ a ∈ s, factorization_into_roots p dep c (L a) (e a) (ν a)).coeff (Finsupp.single (family_restrict_to_inr l 0 hl) (p ^ i)) -
      ∑ a ∈ s, (if L a = l ∧ e a = i then ν a else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  have h1 := smooth_nonvanishing_theta_structure.filtration_data_structure_module_map_teichmuller.coeff_finset_prod_cross_terms_in_finer_filtration (P' := fun I => R' (iterated_power_tower_bounded_height_finiteness p I)) (compose_valuation_with_map hR)
    (fun I J w w' hI left_kernel_of_one_minus_eps h h' => by rw [map_additive_on_ideal]; exact hR' _ _ _ _ (map_nonzero_ideal hI) (map_nonzero_ideal left_kernel_of_one_minus_eps) h h') s
    (fun a ha => teichmuller_coeff_in_hom (c := c) hp hR (hν a ha)) (fun a ha => (witt_is_witt_element hc hp _ _ (hn a ha)).zero)
    (I := Finsupp.single (family_restrict_to_inr l 0 hl) (p ^ i)) (by simpa using prime_power_nonzero_witt_vector_filtration_construction_2 (p := p) i)
  have h2 := Submodule.sum_mem _ fun a (ha : a ∈ s) => coeff_diff_in_filter_two_terms hc hp hR hR' hl i (hν a ha)
  rw [map_single_generator_ideal] at h1
  rw [Finset.sum_sub_distrib] at h2
  simpa using add_mem h1 h2
end adjusted_value

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
