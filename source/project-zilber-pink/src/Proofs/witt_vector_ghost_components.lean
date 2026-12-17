module
public import Proofs.witt_graded_element
public import Proofs.witt_char_poly_properties
public import Proofs.graded_submodule_system

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {A : Type} [CommRing A]

def extract_pl_or_u (l : ι) (k : ℕ) (h : k < dep l) : tree_node_tree_pullback_submodule dep := ⟨(l, k), h⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem coeff_of_ghost_component (l : ι) {k : ℕ} (h : k < dep l) : (teichm_ller_lift p dep A l).coeff k = X (extract_pl_or_u l k h) := by
  simp [teichm_ller_lift, extract_pl_or_u, h]

omit [Fintype ι] [DecidableEq ι] in
theorem is_integral_prod_witt_vector_filtration_construction {α : Type} (s : Finset α) {T : α → main_hypotheses_bundle_automorphic_transfer_framework_2 A dep} (h : ∀ i ∈ s, multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p (T i)) :
    multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p (∏ i ∈ s, T i) := by
  refine ⟨by rw [map_prod]; exact Finset.prod_eq_one fun i hi => (h i hi).zero, fun S _ _ x y => ?_⟩
  rw [map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => (h i hi).add S x y

omit [Fact p.Prime] in
theorem witt_congruence_coeff {n : ℕ} {ξ η : WittVector p A} (h : ∀ k < n, ξ.coeff k = η.coeff k) (ν : A) :
    witt_vector_product_expression c n ξ ν = witt_vector_product_expression c n η ν := by
  unfold witt_vector_product_expression; exact Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

omit [Fintype ι] [DecidableEq ι] in
private theorem p_zero_implies_ghost_p_zero (hp : (p : A) = 0) : (p : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) = 0 := by
  simpa only [map_natCast, map_zero] using congrArg (C : A →+* main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) hp

omit [Fintype ι] [DecidableEq ι] in
theorem coeff_of_when_p_zero (hp : (p : A) = 0) (l : ι) (i : ℕ) {k : ℕ} (hk : k < dep l) :
    (triplet_structure.main_conclusion_under_induction (fun _ => i) (teichm_ller_lift p dep A) l).coeff k = X (extract_pl_or_u l k hk) ^ p ^ i := by
  simp only [triplet_structure.main_conclusion_under_induction]; rw [iterated_frobenius_coefficient (p_zero_implies_ghost_p_zero hp), coeff_of_ghost_component l hk]

omit [Fintype ι] [DecidableEq ι] in
theorem alg_hom_commutes_with_witt_poly {S : Type} [CommRing S] [Algebra A S] (φ : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep →ₐ[A] S) (l : ι) (i : ℕ)
    (ν : A) : φ (bounded_factorial_instance p dep c l i ν) = witt_vector_product_expression c (dep l)
      (WittVector.map (φ : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep →+* S) (triplet_structure.main_conclusion_under_induction (fun _ => i) (teichm_ller_lift p dep A) l))
      (algebraMap A S ν) := by
  unfold bounded_factorial_instance; rw [← algHom_C φ ν]; exact witt_vector_operation_commutes_with_ring_hom c (dep l) (φ : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep →+* S) _ (C ν)

omit [Fintype ι] [DecidableEq ι] in
theorem evaluation_of_witt_ghost (hp : (p : A) = 0) (z : ι → ℤ) (l : ι) (i : ℕ) (ν : A) :
    ev A dep (int_to_witt_vector p A z) (bounded_factorial_instance p dep c l i ν) = witt_vector_product_expression c (dep l) (z l : WittVector p A) ν := by
  rw [alg_hom_commutes_with_witt_poly, Algebra.algebraMap_self, RingHom.id_apply]
  refine witt_congruence_coeff (fun k hk => ?_) ν
  have hz := congrArg (·.coeff k) (frobenius_fixes_integers_witt_vector_filtration_construction_3 (p := p) (S := A) (z l) i)
  simp only [iterated_frobenius_coefficient hp] at hz
  rwa [WittVector.map_coeff, coeff_of_when_p_zero hp l i hk, RingHom.coe_coe, map_pow, ev_coeff]

theorem aeval_single_var_coeff_witt_vector_filtration_construction {σ : Type} [DecidableEq σ] (v : σ) (e : ℕ) (Q : MvPolynomial σ A) :
    (aeval (fun u => if u = v then (Polynomial.X : Polynomial A) else 0) Q).coeff e =
      Q.coeff (Finsupp.single v e) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => simp [h, h']
  | monomial a r =>
    rw [aeval_monomial, coeff_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    by_cases ha : ∀ u, u ≠ v → a u = 0
    · obtain ⟨n, rfl⟩ : ∃ n, a = Finsupp.single v n := ⟨a v, Finsupp.ext fun u => if hu : u = v
        then by rw [hu, Finsupp.single_eq_same] else by rw [ha u hu, Finsupp.single_eq_of_ne hu]⟩
      rw [Finsupp.prod_single_index (by simp), if_pos rfl, Polynomial.coeff_X_pow]
      simp only [(Finsupp.single_injective v).eq_iff, eq_comm (a := e)]; split_ifs <;> simp
    push_neg at ha; obtain ⟨u, hu, hau⟩ := ha
    have h0 : (a.prod fun w k => (if w = v then (Polynomial.X : Polynomial A) else 0) ^ k) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hau)
        (by beta_reduce; rw [if_neg hu, zero_pow hau])
    rw [h0, Polynomial.coeff_zero, mul_zero,
      if_neg fun h => hau (by rw [h, Finsupp.single_eq_of_ne hu])]

omit [Fintype ι] in
theorem coeff_of_witt_frobenius_at_single (hc : witt_vector_multiplicative_function p c) (hp : (p : A) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ)
    (ν : A) : (bounded_factorial_instance p dep c l i ν).coeff (Finsupp.single (extract_pl_or_u l 0 hl) (p ^ i)) = ν := by
  rw [← aeval_single_var_coeff_witt_vector_filtration_construction, alg_hom_commutes_with_witt_poly, witt_char_poly_single_coeff_expansion hc.zero hl]
  · rw [WittVector.map_coeff, coeff_of_when_p_zero hp l i hl, RingHom.coe_coe, map_pow (aeval _),
      aeval_X, if_pos rfl, pow_zero, pow_one, Polynomial.algebraMap_eq, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single 1]
    · rw [hc.one, Nat.cast_one, one_mul, pow_one, mul_comm, Polynomial.coeff_C_mul_X_pow,
        if_pos rfl]
    · refine fun s _ hs => ?_
      rw [mul_pow, ← pow_mul, ← Polynomial.C_pow, mul_comm (Polynomial.X ^ (p ^ i * s)),
        Polynomial.coeff_natCast_mul, Polynomial.coeff_C_mul_X_pow, if_neg fun h => hs ?_, mul_zero]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (prime_power_nonzero_witt_vector_filtration_construction_3 i))
        (h.symm.trans (mul_one _).symm)
    · simp [Nat.one_lt_pow hl.ne' (Fact.out : p.Prime).one_lt]
  intro k hk; rw [WittVector.map_coeff]
  rcases lt_or_ge k (dep l) with hk' | hk'
  · rw [coeff_of_when_p_zero hp l i hk', RingHom.coe_coe, map_pow (aeval _), aeval_X,
      if_neg fun e => hk (congrArg (fun v : tree_node_tree_pullback_submodule dep => v.1.2) e), zero_pow (prime_power_nonzero_witt_vector_filtration_construction_3 i)]
  have h0 : (teichm_ller_lift p dep A l).coeff k = 0 := by simp [teichm_ller_lift, not_lt.2 hk']
  simp only [triplet_structure.main_conclusion_under_induction]
  rw [iterated_frobenius_coefficient (p_zero_implies_ghost_p_zero hp), h0, zero_pow (prime_power_nonzero_witt_vector_filtration_construction_3 i), map_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem map_additivity_witt_vector_filtration_construction (I J : spanning_communicator_condition dep) : iterated_power_tower_bounded_height_finiteness p (I + J) = iterated_power_tower_bounded_height_finiteness p I + iterated_power_tower_bounded_height_finiteness p J := funext fun l => by simp [iterated_power_tower_bounded_height_finiteness]

omit [Fact p.Prime] [Fintype ι] in
theorem map_zero_witt_vector_filtration_construction : iterated_power_tower_bounded_height_finiteness p (0 : spanning_communicator_condition dep) = 0 := funext fun l => by simp [iterated_power_tower_bounded_height_finiteness]

omit [Fact p.Prime] [Fintype ι] in
theorem finsupp_map_single (v : tree_node_tree_pullback_submodule dep) (e : ℕ) :
    iterated_power_tower_bounded_height_finiteness p (Finsupp.single v e) = Pi.single v.1.1 (p ^ v.1.2 * e) := by
  ext l; rw [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_single, smul_eq_mul]
  by_cases h : v.1.1 = l
  · subst h; rw [if_pos rfl, Pi.single_eq_same, mul_comm]
  · rw [if_neg h, mul_zero, Pi.single_eq_of_ne' h]

omit [Fact p.Prime] [Fintype ι] in
theorem map_single_basis {l : ι} (hl : 0 < dep l) (e : ℕ) :
    iterated_power_tower_bounded_height_finiteness p (Finsupp.single (extract_pl_or_u l 0 hl) e) = Pi.single l e := by
  rw [finsupp_map_single]; exact congrArg (Pi.single l) (by simp [extract_pl_or_u])

omit [Fintype ι] in
theorem map_nonzero {I : spanning_communicator_condition dep} (hI : I ≠ 0) : iterated_power_tower_bounded_height_finiteness p I ≠ 0 := by
  obtain ⟨v, boolean_component_weight⟩ := Finsupp.support_nonempty_iff.2 hI; intro h
  have key := congrFun (map_additivity_witt_vector_filtration_construction (p := p) (Finsupp.single v (I v)) (I.erase v)) v.1.1
  rw [Finsupp.single_add_erase, h, finsupp_map_single, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at key
  exact Finsupp.mem_support_iff.1 boolean_component_weight
    ((mul_eq_zero.1 (add_eq_zero.1 key.symm).1).resolve_left (prime_power_nonzero_witt_vector_filtration_construction_3 _))

omit [Fintype ι] in
private theorem pi_single_ne_zero_witt_vector_filtration_construction {l : ι} {n : ℕ} (hn : n ≠ 0) : (Pi.single l n : ι → ℕ) ≠ 0 :=
  fun e => hn (by simpa using congrFun e l)

section adjusted_value
variable {K W : Type} [CommRing K] [Algebra K A] [AddCommMonoid W] {F : compatible_family_truncated_gauge_approximation K A W}
  {R R' : (ι → ℕ) → W → Prop}

omit [Fact p.Prime] [Fintype ι] in
theorem multiplicative_composition_witt_vector_filtration_construction (hR : additive_relation R) : additive_relation fun I : spanning_communicator_condition dep => R (iterated_power_tower_bounded_height_finiteness p I) :=
  ⟨by simpa only [map_zero_witt_vector_filtration_construction] using hR.zero,
    fun a b w w' h h' => by simpa only [map_additivity_witt_vector_filtration_construction] using hR.add _ _ _ _ h h'⟩

theorem is_witt_vector_of (hp : (p : A) = 0) (hR : additive_relation R) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l (p ^ i)))) :
    F.growth_data_exponential_sum_lattice_energy (fun I => R (iterated_power_tower_bounded_height_finiteness p I)) (bounded_factorial_instance p dep c l i ν) := by
  intro I
  by_cases h0 : (bounded_factorial_instance p dep c l i ν).coeff I = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := coeff_structure_of c hp l i ν I h0; show _ ∈ F.G (R (iterated_power_tower_bounded_height_finiteness p I))
  rw [hz, hs, mul_comm (p ^ i), ← smul_eq_mul s, Pi.single_smul]
  exact F.integer_scalar_preserves_graded (F.pow_mem_closed hR hν s) z

theorem coeff_subtraction_single (hc : witt_vector_multiplicative_function p c) (hp : (p : A) = 0) (hR : additive_relation R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w'))
    {l l' : ι} (hl : 0 < dep l) (i : ℕ) {i' : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l' (p ^ i')))) :
    (bounded_factorial_instance p dep c l' i' ν).coeff (Finsupp.single (extract_pl_or_u l 0 hl) (p ^ i)) -
      (if l' = l ∧ i' = i then ν else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rw [coeff_of_witt_frobenius_at_single hc hp, sub_self]; exact zero_mem _
  rw [sub_zero]
  by_cases h0 : (bounded_factorial_instance p dep c l' i' ν).coeff (Finsupp.single (extract_pl_or_u l 0 hl) (p ^ i)) = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := coeff_structure_of c hp l' i' ν _ h0; rw [map_single_basis] at hs
  have hll : l' = l := by
    by_contra kernel_nonzero; have h1 := congrFun hs l
    rw [Pi.single_eq_same, Pi.single_eq_of_ne' kernel_nonzero] at h1; exact prime_power_nonzero_witt_vector_filtration_construction_3 i h1
  subst hll
  have hi : p ^ i = p ^ i' * s := by
    have h1 := congrFun hs l'; rwa [Pi.single_eq_same, Pi.single_eq_same] at h1
  rw [hz]; rcases s with _ | _ | t
  · exact absurd (hi.trans (mul_zero _)) (prime_power_nonzero_witt_vector_filtration_construction_3 i)
  · exact (h ⟨rfl, (Nat.pow_right_injective (Fact.out : p.Prime).two_le
      (hi.trans (mul_one _))).symm⟩).elim
  have house_pow_le_pow_house : ν ^ (t + 1) ∈ F.G (R (Pi.single l' (p ^ i' * (t + 1)))) := by
    have h1 := F.pow_mem_closed hR hν (t + 1); rwa [← Pi.single_smul, smul_eq_mul, mul_comm] at h1
  rw [hi, mul_add, mul_one, Pi.single_add, pow_succ]
  exact F.integer_scalar_preserves_graded (F.mul (fun w w' => hR' _ _ w w' (pi_single_ne_zero_witt_vector_filtration_construction (mul_ne_zero
    (prime_power_nonzero_witt_vector_filtration_construction_3 _) t.succ_ne_zero)) (pi_single_ne_zero_witt_vector_filtration_construction (prime_power_nonzero_witt_vector_filtration_construction_3 _))) house_pow_le_pow_house hν) z

theorem coeff_subtraction_product (hc : witt_vector_multiplicative_function p c) (hp : (p : A) = 0) (hR : additive_relation R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w'))
    {α : Type} (s : Finset α) {L : α → ι} {e : α → ℕ} {ν : α → A}
    (hν : ∀ a ∈ s, ν a ∈ F.G (R (Pi.single (L a) (p ^ e a))))
    (hn : ∀ a ∈ s, ν a ^ p ^ dep (L a) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) :
    (∏ a ∈ s, bounded_factorial_instance p dep c (L a) (e a) (ν a)).coeff (Finsupp.single (extract_pl_or_u l 0 hl) (p ^ i)) -
      ∑ a ∈ s, (if L a = l ∧ e a = i then ν a else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  have h_linear_map := Submodule.sum_mem _ fun a (ha : a ∈ s) => coeff_subtraction_single hc hp hR hR' hl i (hν a ha)
  rw [Finset.sum_sub_distrib] at h_linear_map
  have H_product_rule := compatible_family_truncated_gauge_approximation.growth_data_exponential_sum_lattice_energy.coeff_finset_prod_minus_sum_in_filtration (P' := fun I => R' (iterated_power_tower_bounded_height_finiteness p I)) (multiplicative_composition_witt_vector_filtration_construction hR)
    (fun _ _ _ _ hI left_kernel_of_one_minus_eps => by rw [map_additivity_witt_vector_filtration_construction]; exact hR' _ _ _ _ (map_nonzero hI) (map_nonzero left_kernel_of_one_minus_eps))
    s (fun a ha => is_witt_vector_of (c := c) hp hR (hν a ha))
    (fun a ha => (satisfies_graded_ideal_witt_constructions hc hp _ _ (hn a ha)).zero)
    (I := Finsupp.single (extract_pl_or_u l 0 hl) (p ^ i)) (Finsupp.single_ne_zero.2 (prime_power_nonzero_witt_vector_filtration_construction_3 i))
  rw [map_single_basis] at H_product_rule
  convert add_mem H_product_rule h_linear_map using 1; ring
end adjusted_value

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
