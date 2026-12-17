module
public import Proofs.witt_vector_products
public import Proofs.dual_coefficient_annihilator

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichmuller_coefficient_annihilator
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
  {A : Type} [CommRing A] [Algebra K A] {T : computable_with_exp_bound A dep} {ν : ι → ℕ → A} {c : ℕ → ℕ}

variable (K dep) in
def gen (ν : ι → ℕ → A) : computable_with_exp_bound K dep →ₐ[K] A := aeval fun β => ν β.1.1 (reversed_filtration β).1.2

omit [Fintype ι] [DecidableEq ι] in
theorem gen_on_variable (β : tree_node_tree_pullback_submodule dep) : gen dep K ν (X β) = ν β.1.1 (reversed_filtration β).1.2 := aeval_X _ _

omit [Fintype ι] in
theorem one_in_weight_zero_teichmuller_coefficient_annihilator (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T) : (1 : A) ∈ divided_power_coefficient_submodule p K T 0 :=
  Submodule.subset_span ⟨0, weight_zero_is_zero, h.zero.symm⟩

theorem power_in_scaled_weight (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T) {x : A} {w : ι → ℕ} (hx : x ∈ divided_power_coefficient_submodule p K T w) (s : ℕ) :
    x ^ s ∈ divided_power_coefficient_submodule p K T (s • w) := by
  induction s with
  | zero => simpa using one_in_weight_zero_teichmuller_coefficient_annihilator h
  | succ s ih => rw [pow_succ, succ_nsmul]; exact h.mul_mem_weierstrass_pow K ih hx

theorem monomial_in_weight_piece (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T) (hν : ∀ l i, ν l i ∈ divided_power_coefficient_submodule p K T (Pi.single l (p ^ i))) (a : spanning_communicator_condition dep) :
    gen dep K ν (monomial a 1) ∈ divided_power_coefficient_submodule p K T (digit_sequence_via_map_domain p a) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [weight2_zero_is_zero, monomial_zero', map_one, map_one]
    exact one_in_weight_zero_teichmuller_coefficient_annihilator h
  | add a b ha hb =>
    rw [weight_additive_teichmuller_coefficient_annihilator, ← one_mul (1 : K), ← monomial_mul_monomial, map_mul]
    exact h.mul_mem_weierstrass_pow K ha hb
  | single v s =>
    rw [weight2_single_finsupp, ← X_pow_eq_monomial, map_pow, gen_on_variable, mul_comm, ← smul_eq_mul, Pi.single_smul]
    exact power_in_scaled_weight h (hν _ _) s

variable (p K dep ν) in
def hom (w : ι → ℕ) : Submodule K A := (restrictSupport K {a : spanning_communicator_condition dep | digit_sequence_via_map_domain p a = w}).map (gen dep K ν).toLinearMap

omit [Fact p.Prime] [Fintype ι] in
theorem monomial_in_hom_submodule (a : spanning_communicator_condition dep) : gen dep K ν (monomial a 1) ∈ hom p dep K ν (digit_sequence_via_map_domain p a) :=
  ⟨monomial a 1, (monomial_mem_restrictSupport K).2 (Or.inl rfl), rfl⟩

omit [Fact p.Prime] [Fintype ι] in
theorem one_mem_hom_zero_teichmuller_coefficient_annihilator_2 : (1 : A) ∈ hom p dep K ν 0 := by
  have := monomial_in_hom_submodule (p := p) (K := K) (ν := ν) (0 : spanning_communicator_condition dep)
  rwa [weight2_zero_is_zero, monomial_zero', map_one, map_one] at this

omit [Fact p.Prime] [Fintype ι] in
theorem mul_mem_hom_add_teichmuller_coefficient_annihilator_2 {w w' : ι → ℕ} {x y : A} (hx : x ∈ hom p dep K ν w) (hy : y ∈ hom p dep K ν w') :
    x * y ∈ hom p dep K ν (w + w') := by
  obtain ⟨Q, hQ, rfl⟩ := hx
  obtain ⟨R, hR, rfl⟩ := hy
  refine ⟨Q * R, fun a ha => ?_, map_mul (gen dep K ν) Q R⟩
  obtain ⟨b, hb, b', hb', rfl⟩ := support_mul_decomposition ha
  rw [Set.mem_ofPred_eq, weight_additive_teichmuller_coefficient_annihilator, show digit_sequence_via_map_domain p b = w from hQ hb, show digit_sequence_via_map_domain p b' = w' from hR hb']

omit [Fact p.Prime] [Fintype ι] in
theorem pow_nu_mem_hom (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i s : ℕ) :
    ν l i ^ s ∈ hom p dep K ν (Pi.single l (p ^ i * s)) := by
  by_cases hi : i < dep l
  · have key : ∀ v : tree_node_tree_pullback_submodule dep, ν v.1.1 v.1.2 ^ s ∈ hom p dep K ν (Pi.single v.1.1 (p ^ v.1.2 * s)) := fun v => by
      have := monomial_in_hom_submodule (p := p) (K := K) (ν := ν) (Finsupp.single (reversed_filtration v) s)
      rwa [weight2_single_finsupp, ← X_pow_eq_monomial, map_pow, gen_on_variable, dep_pair_involution] at this
    exact key ⟨(l, i), hi⟩
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa using one_mem_hom_zero_teichmuller_coefficient_annihilator_2
    · rw [hν l i (not_lt.1 hi), zero_pow hs.ne']
      exact Submodule.zero_mem _

variable (p K ν) in
def filtration_data_structure_module_map_teichmuller (P : computable_with_exp_bound A dep) : Prop := ∀ I, P.coeff I ∈ hom p dep K ν (iterated_power_tower_bounded_height_finiteness p I)

omit [Fact p.Prime] [Fintype ι] in
theorem one_coeffs_in_hom : filtration_data_structure_module_map_teichmuller p K ν (1 : computable_with_exp_bound A dep) := by
  intro I
  rw [coeff_one]
  split_ifs with h
  · rw [← h, weight_zero_is_zero]
    exact one_mem_hom_zero_teichmuller_coefficient_annihilator_2
  · exact Submodule.zero_mem _

omit [Fact p.Prime] [Fintype ι] in
theorem filtration_data_structure_module_map_teichmuller.mul {P R : computable_with_exp_bound A dep} (hP : filtration_data_structure_module_map_teichmuller p K ν P) (hR : filtration_data_structure_module_map_teichmuller p K ν R) : filtration_data_structure_module_map_teichmuller p K ν (P * R) := by
  intro I
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, map_additive_on_ideal]
  exact mul_mem_hom_add_teichmuller_coefficient_annihilator_2 (hP _) (hR _)

theorem teichmuller_coeff_in_hom (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i : ℕ) :
    filtration_data_structure_module_map_teichmuller p K ν (factorization_into_roots p dep c l i (ν l i)) := by
  intro I
  by_cases hI : (factorization_into_roots p dep c l i (ν l i)).coeff I = 0
  · rw [hI]
    exact Submodule.zero_mem _
  · obtain ⟨s, z, hs, hz⟩ := witt_coeff_structure c hp l i _ I hI
    rw [hs, hz, ← nsmul_eq_mul]
    exact nsmul_mem (pow_nu_mem_hom hν l i s) z

theorem witt_bound_product (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (M : ℕ) :
    filtration_data_structure_module_map_teichmuller p K ν (∏ l, ∏ i ∈ Finset.range M, factorization_into_roots p dep c l i (ν l i)) :=
  Finset.prod_induction _ _ (fun _ _ => filtration_data_structure_module_map_teichmuller.mul) one_coeffs_in_hom fun l _ =>
    Finset.prod_induction _ _ (fun _ _ => filtration_data_structure_module_map_teichmuller.mul) one_coeffs_in_hom fun i _ => teichmuller_coeff_in_hom hp hν l i

theorem ghost_component_zero_of_one (hc : c 0 = 1) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) : witt_vector_product_expression c n ξ 0 = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine Finset.prod_eq_one fun k _ => ?_
  rw [zero_pow (pow_pos hp k).ne', mul_zero, Finset.sum_eq_single 0]
  · simp [hc]
  · intro i _ hi
    rw [zero_pow hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (pow_pos hp n)) h

omit [Fact p.Prime] in
theorem witt_congruence_coeff {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} (h : ∀ k < n, ξ.coeff k = η.coeff k)
    (x : S) : witt_vector_product_expression c n ξ x = witt_vector_product_expression c n η x :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

theorem frobenius_iterated_coeff {S : Type} [CommRing S] [CharP S p] (i : ℕ) (ξ : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

omit [Fintype ι] [DecidableEq ι] in
theorem eval_teichmuller_ghost [CharP A p] (z : ι → ℤ) (l : ι) (i : ℕ) (x : A) :
    ev A dep (int_to_witt_vector p A z) (factorization_into_roots p dep c l i x) = witt_vector_product_expression c (dep l) (int_to_witt_vector p A z l) x := by
  have hx : (ev A dep (int_to_witt_vector p A z) : computable_with_exp_bound A dep →+* A) (C x) = x := (ev A dep (int_to_witt_vector p A z)).commutes x
  refine (witt_product_commutes_with_ring_hom c _ (ev A dep (int_to_witt_vector p A z) : computable_with_exp_bound A dep →+* A) _ _).trans ?_
  rw [hx]
  refine witt_congruence_coeff (fun k hk => ?_) x
  have hz : (⇑(WittVector.frobenius (p := p) (R := A)))^[i] (int_to_witt_vector p A z l) = int_to_witt_vector p A z l :=
    Function.iterate_fixed (map_intCast _ _) i
  rw [WittVector.map_coeff, valuation_ring_structure.iterated_frobenius, frobenius_iterated_coeff, map_pow, ← hz, frobenius_iterated_coeff]
  congr 1
  rw [teichm_ller_lift, WittVector.coeff_mk, dite_eq_left hk]
  exact ev_X_eq _ _

omit [DecidableEq ι] in
theorem prod_reindex_range {R : Type} [CommMonoid R] (g : ι → ℕ → R) (hg : ∀ l i, dep l ≤ i → g l i = 1) {M : ℕ}
    (hM : ∀ l, dep l ≤ M) : ∏ β : tree_node_tree_pullback_submodule dep, g β.1.1 (reversed_filtration β).1.2 = ∏ l, ∏ i ∈ Finset.range M, g l i := by
  classical
  have h1 : ∏ β : tree_node_tree_pullback_submodule dep, g β.1.1 (reversed_filtration β).1.2 = ∏ β : tree_node_tree_pullback_submodule dep, g β.1.1 β.1.2 :=
    Fintype.prod_equiv (Function.Involutive.toPerm reversed_filtration dep_pair_involution) _ _ fun _ => rfl
  rw [h1, ← Finset.prod_product', ← Finset.prod_image (s := Finset.univ) (g := fun β : tree_node_tree_pullback_submodule dep => β.1)
    (f := fun v : ι × ℕ => g v.1 v.2) fun _ _ _ _ h => Subtype.ext h]
  refine Finset.prod_subset (fun v ratio_le_sum_cross => ?_) fun v _ ratio_le_sum_cross => hg _ _ (not_lt.1 fun h => ratio_le_sum_cross ?_)
  · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 ratio_le_sum_cross
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (β.2.trans_le (hM _))⟩
  · exact Finset.mem_image.2 ⟨⟨v, h⟩, Finset.mem_univ _, rfl⟩

omit [DecidableEq ι] in
theorem gen_eq_eval_prod_teichmuller [CharP K p] (hc : c 0 = 1) (hν : ∀ l i, dep l ≤ i → ν l i = 0) {M : ℕ} (hM : ∀ l, dep l ≤ M)
    (z : ι → ℤ) : gen dep K ν (product_expansion_from_integer_weights p dep c K z) =
      ev A dep (int_to_witt_vector p A z) (∏ l, ∏ i ∈ Finset.range M, factorization_into_roots p dep c l i (ν l i)) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  simp only [map_prod, eval_teichmuller_ghost]
  rw [← prod_reindex_range (fun l i => witt_vector_product_expression c (dep l) (int_to_witt_vector p A z l) (ν l i)) (fun l i hi => by rw [hν l i hi, ghost_component_zero_of_one hc]) hM,
    product_expansion_from_integer_weights, map_prod]
  refine Finset.prod_congr rfl fun β _ => (witt_product_commutes_with_ring_hom c _ (gen dep K ν : computable_with_exp_bound K dep →+* A) _ _).trans ?_
  rw [RingHom.coe_coe, gen_on_variable, ← valuation_ring_structure.witt_map_teichmuller_graded_ideal_witt_constructions (gen dep K ν : computable_with_exp_bound K dep →+* A)]
  rfl

omit [DecidableEq ι] in
theorem constant_coeff_generic_eq_one (hc : c 0 = 1) (z : ι → ℤ) : constantCoeff (product_expansion_from_integer_weights p dep c K z) = 1 := by
  rw [product_expansion_from_integer_weights, map_prod]
  exact Finset.prod_eq_one fun β _ => by rw [witt_product_commutes_with_ring_hom, constantCoeff_X, ghost_component_zero_of_one hc]

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichmuller_coefficient_annihilator
