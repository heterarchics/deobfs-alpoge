module
public import Proofs.witt_graded_element
public import Proofs.dual_coefficient_annihilator

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichmuller_coefficient_annihilator
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type}
  [Field K] {A : Type} [CommRing A] [Algebra K A] {T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep} {ν : ι → ℕ → A} {c : ℕ → ℕ}

variable (K dep) in
def gen (ν : ι → ℕ → A) : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →ₐ[K] A := aeval fun β => ν β.1.1 (reversed_projection β).1.2

omit [Fintype ι] [DecidableEq ι] in
theorem gen_on_X_eq_coeff (β : tree_node_tree_pullback_submodule dep) : gen dep K ν (X β) = ν β.1.1 (reversed_projection β).1.2 := by
  rw [gen, aeval_X]

omit [Fintype ι] in
theorem one_mem_weight_component (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T) : (1 : A) ∈ coefficient_submodule p K T 0 := by
  rw [← h.zero]
  exact Submodule.subset_span ⟨0, map_zero_witt_vector_filtration_construction, rfl⟩

theorem pow_mem_scaled_weight (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T) {x : A} {w : ι → ℕ} (hx : x ∈ coefficient_submodule p K T w) (s : ℕ) :
    x ^ s ∈ coefficient_submodule p K T (s • w) := by
  induction s with
  | zero => rw [pow_zero, zero_smul]; exact one_mem_weight_component h
  | succ s ih => simpa only [pow_succ, succ_nsmul] using h.mul_mem_weierstrass_pow K ih hx

theorem gen_monomial_mem_weight (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T) (hν : ∀ l i, ν l i ∈ coefficient_submodule p K T (Pi.single l (p ^ i)))
    (a : spanning_communicator_condition dep) : gen dep K ν (monomial a 1) ∈ coefficient_submodule p K T (exists_val_separator p a) := by
  induction a using Finsupp.induction with
  | zero => simpa only [zero_teichmuller_coefficient_annihilator_3, monomial_zero', map_one] using one_mem_weight_component h
  | single_add v s a _ _ ih =>
    rw [monomial_single_add, map_mul, map_pow, gen_on_X_eq_coeff, additive_teichmuller_coefficient_annihilator_3, single_teichmuller_coefficient_annihilator_3, mul_comm _ s,
      ← smul_eq_mul s, Pi.single_smul]
    exact h.mul_mem_weierstrass_pow K (pow_mem_scaled_weight h (hν _ _) s) ih

variable (p K dep ν) in
def hom (w : ι → ℕ) : Submodule K A :=
  (restrictSupport K {a : spanning_communicator_condition dep | exists_val_separator p a = w}).map (gen dep K ν).toLinearMap

omit [Fact p.Prime] [Fintype ι] in
theorem gen_monomial_mem_hom (a : spanning_communicator_condition dep) : gen dep K ν (monomial a 1) ∈ hom p dep K ν (exists_val_separator p a) :=
  Submodule.mem_map_of_mem ((monomial_mem_restrictSupport K).2 (Or.inl rfl))

omit [Fact p.Prime] [Fintype ι] in
theorem one_mem_hom_zero_teichmuller_coefficient_annihilator_3 : (1 : A) ∈ hom p dep K ν 0 := by
  simpa only [zero_teichmuller_coefficient_annihilator_3, monomial_zero', map_one] using
    gen_monomial_mem_hom (p := p) (K := K) (ν := ν) (0 : spanning_communicator_condition dep)

omit [Fact p.Prime] [Fintype ι] in
theorem mul_mem_hom_add_teichmuller_coefficient_annihilator_3 {w w' : ι → ℕ} {x y : A} (hx : x ∈ hom p dep K ν w)
    (hy : y ∈ hom p dep K ν w') : x * y ∈ hom p dep K ν (w + w') := by
  rcases hx with ⟨Q, hQ, rfl⟩
  rcases hy with ⟨R, hR, rfl⟩
  refine ⟨Q * R, fun a ha => ?_, map_mul (gen dep K ν) Q R⟩
  obtain ⟨b, hb, b', hb', rfl⟩ := product_support_decomposition_graded_ideal_witt_constructions ha
  exact (additive_teichmuller_coefficient_annihilator_3 b b').trans (congrArg₂ (· + ·) (hQ hb) (hR hb'))

omit [Fact p.Prime] [Fintype ι] in
theorem pow_mem_hom (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i s : ℕ) :
    ν l i ^ s ∈ hom p dep K ν (Pi.single l (p ^ i * s)) := by
  rcases lt_or_ge i (dep l) with hi | hi
  · obtain ⟨v, boolean_component_weight⟩ : ∃ v : tree_node_tree_pullback_submodule dep, v.1 = (l, i) := ⟨⟨(l, i), hi⟩, rfl⟩
    have := gen_monomial_mem_hom (p := p) (K := K) (ν := ν) (Finsupp.single (reversed_projection v) s)
    rw [single_teichmuller_coefficient_annihilator_3, decrement_second_component_involutive, ← X_pow_eq_monomial, map_pow, gen_on_X_eq_coeff, decrement_second_component_involutive] at this
    rwa [show (reversed_projection v).1.1 = l from congrArg Prod.fst boolean_component_weight,
      show v.1.2 = i from congrArg Prod.snd boolean_component_weight] at this
  · cases s with
    | zero => simpa using one_mem_hom_zero_teichmuller_coefficient_annihilator_3
    | succ s => simp [hν l i hi]

variable (p K ν) in
def growth_data_exponential_sum_lattice_energy (P : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) : Prop := ∀ I, P.coeff I ∈ hom p dep K ν (iterated_power_tower_bounded_height_finiteness p I)

omit [Fact p.Prime] [Fintype ι] in
theorem is_witt_vector_one : growth_data_exponential_sum_lattice_energy p K ν (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) := fun I => by
  rcases eq_or_ne I 0 with rfl | hI
  · simpa [map_zero_witt_vector_filtration_construction] using one_mem_hom_zero_teichmuller_coefficient_annihilator_3
  · simp [coeff_one, Ne.symm hI]

omit [Fact p.Prime] [Fintype ι] in
theorem growth_data_exponential_sum_lattice_energy.mul {P R : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep} (hP : growth_data_exponential_sum_lattice_energy p K ν P) (hR : growth_data_exponential_sum_lattice_energy p K ν R) :
    growth_data_exponential_sum_lattice_energy p K ν (P * R) := fun I => by
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  have := mul_mem_hom_add_teichmuller_coefficient_annihilator_3 (hP q.1) (hR q.2)
  rwa [← map_additivity_witt_vector_filtration_construction, Finset.HasAntidiagonal.mem_antidiagonal.1 hq] at this

theorem is_witt_vector_of (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i : ℕ) :
    growth_data_exponential_sum_lattice_energy p K ν (bounded_factorial_instance p dep c l i (ν l i)) := fun I => by
  rcases eq_or_ne ((bounded_factorial_instance p dep c l i (ν l i)).coeff I) 0 with hI | hI
  · simp only [hI, Submodule.zero_mem]
  obtain ⟨s, z, hs, hz⟩ := coeff_structure_of c hp l i _ I hI
  simpa only [hs, hz, ← nsmul_eq_mul] using nsmul_mem (pow_mem_hom hν l i s) z

theorem is_witt_vector_prod (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (M : ℕ) :
    growth_data_exponential_sum_lattice_energy p K ν (∏ l, ∏ i ∈ Finset.range M, bounded_factorial_instance p dep c l i (ν l i)) := by
  refine Finset.prod_induction _ (growth_data_exponential_sum_lattice_energy p K ν) (fun _ _ => growth_data_exponential_sum_lattice_energy.mul) is_witt_vector_one fun l _ => ?_
  exact Finset.prod_induction _ _ (fun _ _ => growth_data_exponential_sum_lattice_energy.mul) is_witt_vector_one fun i _ => is_witt_vector_of hp hν l i

theorem coeff_zero_of_witt_vector (hc : c 0 = 1) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) :
    witt_vector_product_expression c n ξ 0 = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine Finset.prod_eq_one fun k _ => ?_
  rw [zero_pow (pow_pos hp k).ne', mul_zero, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.2 (pow_pos hp n)) fun i _ hi => by rw [zero_pow hi, mul_zero]]
  simp [hc]

omit [Fact p.Prime] in
theorem witt_congruence_coeff {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S}
    (h : ∀ k < n, ξ.coeff k = η.coeff k) (x : S) : witt_vector_product_expression c n ξ x = witt_vector_product_expression c n η x :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

theorem frobenius_iterate_coeff_teichmuller_coefficient_annihilator {S : Type} [CommRing S] [CharP S p] (i : ℕ) (ξ : WittVector p S)
    (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  induction i generalizing ξ with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih, WittVector.coeff_frobenius_charP, ← pow_mul, pow_succ']

omit [Fintype ι] [DecidableEq ι] in
theorem eval_of_witt_product [CharP A p] (z : ι → ℤ) (l : ι) (i : ℕ) (x : A) :
    ev A dep (int_to_witt_vector p A z) (bounded_factorial_instance p dep c l i x) = witt_vector_product_expression c (dep l) (int_to_witt_vector p A z l) x := by
  have hfix (k : ℕ) : (int_to_witt_vector p A z l).coeff k ^ p ^ i = (int_to_witt_vector p A z l).coeff k := by
    rw [← frobenius_iterate_coeff_teichmuller_coefficient_annihilator, show (⇑(WittVector.frobenius (p := p) (R := A)))^[i] (int_to_witt_vector p A z l)
      = int_to_witt_vector p A z l from Function.iterate_fixed (map_intCast _ _) i]
  have hC : (ev A dep (int_to_witt_vector p A z) : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep →+* A) (C x) = x := (ev A dep (int_to_witt_vector p A z)).commutes x
  refine (witt_vector_operation_commutes_with_ring_hom c _ (ev A dep (int_to_witt_vector p A z) : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep →+* A) _ _).trans ?_
  rw [hC]
  refine witt_congruence_coeff (fun k hk => ?_) x
  have hX : (ev A dep (int_to_witt_vector p A z) : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep →+* A) (X ⟨(l, k), hk⟩) = (int_to_witt_vector p A z l).coeff k :=
    ev_coeff _ _
  rw [WittVector.map_coeff, triplet_structure.main_conclusion_under_induction, frobenius_iterate_coeff_teichmuller_coefficient_annihilator, map_pow, teichm_ller_lift, WittVector.coeff_mk,
    dite_eq_left hk, hX, hfix]

omit [DecidableEq ι] in
theorem reindex_double_product {R : Type} [CommMonoid R] (g : ι → ℕ → R) (hg : ∀ l i, dep l ≤ i → g l i = 1)
    {M : ℕ} (hM : ∀ l, dep l ≤ M) :
    ∏ β : tree_node_tree_pullback_submodule dep, g β.1.1 (reversed_projection β).1.2 = ∏ l, ∏ i ∈ Finset.range M, g l i := by
  calc ∏ β : tree_node_tree_pullback_submodule dep, g β.1.1 (reversed_projection β).1.2 = ∏ β : tree_node_tree_pullback_submodule dep, g β.1.1 β.1.2 :=
        Fintype.prod_equiv (Function.Involutive.toPerm reversed_projection decrement_second_component_involutive) _ _ fun _ => rfl
    _ = ∏ v ∈ (Finset.univ ×ˢ Finset.range M).filter (fun v : ι × ℕ => v.2 < dep v.1), g v.1 v.2 :=
        (Finset.prod_subtype (F := (inferInstance : Fintype (tree_node_tree_pullback_submodule dep))) _
          (fun v => by simpa using fun h => h.trans_le (hM v.1)) fun v : ι × ℕ => g v.1 v.2).symm
    _ = ∏ l, ∏ i ∈ Finset.range M, g l i := by
        rw [Finset.prod_filter_of_ne (f := fun v : ι × ℕ => g v.1 v.2)
          fun v _ boolean_component_weight => not_le.1 fun h => boolean_component_weight (hg _ _ h), Finset.prod_product']

omit [DecidableEq ι] in
theorem gen_of_witt_construction [CharP K p] (hc : c 0 = 1) (hν : ∀ l i, dep l ≤ i → ν l i = 0) {M : ℕ}
    (hM : ∀ l, dep l ≤ M) (z : ι → ℤ) : gen dep K ν (product_expansion_from_integer_weights p dep c K z) =
      ev A dep (int_to_witt_vector p A z) (∏ l, ∏ i ∈ Finset.range M, bounded_factorial_instance p dep c l i (ν l i)) := by
  nontriviality A
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  simp only [map_prod, eval_of_witt_product]
  refine Eq.trans ?_ (reindex_double_product (fun l i => witt_vector_product_expression c (dep l) (int_to_witt_vector p A z l) (ν l i))
    (fun l i hi => by rw [hν l i hi, coeff_zero_of_witt_vector hc]) hM)
  rw [product_expansion_from_integer_weights, map_prod]
  refine Finset.prod_congr rfl fun β _ => (witt_vector_operation_commutes_with_ring_hom c _ (gen dep K ν : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →+* A) _ _).trans ?_
  have existence_special_eigenvector := congrFun (triplet_structure.map_teichmuller_2 (p := p) (gen dep K ν : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →+* A) z) β.1.1
  rw [RingHom.coe_coe, gen_on_X_eq_coeff]
  exact congrArg (fun ξ => witt_vector_product_expression c (dep β.1.1) ξ (ν β.1.1 (reversed_projection β).1.2)) existence_special_eigenvector

omit [DecidableEq ι] in
theorem constant_coeff_of_witt_construction (hc : c 0 = 1) (z : ι → ℤ) : constantCoeff (product_expansion_from_integer_weights p dep c K z) = 1 := by
  simp only [product_expansion_from_integer_weights, map_prod, witt_vector_operation_commutes_with_ring_hom, constantCoeff_X, coeff_zero_of_witt_vector hc, Finset.prod_const_one]

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichmuller_coefficient_annihilator
