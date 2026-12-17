module
public import Proofs.divided_power_submodule
public import Proofs.witt_vector_additive_poly
import Proofs.frobenius_witt_coefficients
import Proofs.graded_weight_frobenius

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p dep) in
def factorization_into_roots (c : ℕ → ℕ) {A : Type} [CommRing A] (l : ι) (i : ℕ) (ν : A) : computable_with_exp_bound A dep :=
  witt_vector_product_expression c (dep l) (valuation_ring_structure.iterated_frobenius (fun _ => i) (teichm_ller_lift p dep A) l) (C ν)

section witt_vector_product_expression
variable {c : ℕ → ℕ} {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} {ν : S}

omit [Fact p.Prime] in
private theorem witt_congruence_coeff (h : ∀ k < n, ξ.coeff k = η.coeff k) : witt_vector_product_expression c n ξ ν = witt_vector_product_expression c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

private theorem witt_sum_zero_pow (hc : c 0 = 1) (n : ℕ) : ∑ i ∈ Finset.range (p ^ n), (c i : S) * 0 ^ i = 1 := by
  rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [zero_pow hi, mul_zero])
    fun h => absurd (Finset.mem_range.2 (Nat.pow_pos (Fact.out : p.Prime).pos)) h, hc]
  simp

private theorem witt_nilpotent_trivial (hc : c 0 = 1) (h : ∀ k, ξ.coeff k * ν ^ p ^ k = 0) : witt_vector_product_expression c n ξ ν = 1 :=
  Finset.prod_eq_one fun k _ => by rw [h k, witt_sum_zero_pow hc]

private theorem witt_nilpotent_power_one (hc : c 0 = 1) (hp : (p : S) = 0) (hν : ν ^ p ^ n = 0) : witt_vector_product_expression c n ξ ν ^ p ^ n = 1 := by
  have h : ν ∣ witt_vector_product_expression c n ξ ν - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, witt_product_commutes_with_ring_hom,
      witt_nilpotent_trivial hc, sub_self]
    intro k
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ν),
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', mul_zero]
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) 1 (ν * u) n
  rw [eq_add_of_sub_eq' hu, hr, mul_pow, hν, hp]
  simp

end witt_vector_product_expression

section fac
variable {c : ℕ → ℕ} {A : Type} [CommRing A]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem ghost_coeff_X (l : ι) (k : ℕ) (h : k < dep l) : (teichm_ller_lift p dep A l).coeff k = X (graded_submonoid_weight_frobenius.G_base_variable l k h) :=
  graded_submonoid_weight_frobenius.coeff_of_X (graded_submonoid_weight_frobenius.G_base_variable l k h)

omit [Fintype ι] [DecidableEq ι] in
private theorem eval_witt_element (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) {S : Type} [CommRing S] [Algebra A S]
    (z : valuation_ring_structure p ι S) :
    ev A dep z (factorization_into_roots p dep c l i ν) = witt_vector_product_expression c (dep l) (valuation_ring_structure.iterated_frobenius (fun _ => i) z l) (algebraMap A S ν) := by
  have h := witt_product_commutes_with_ring_hom c (dep l) (ev A dep z : computable_with_exp_bound A dep →+* S) (valuation_ring_structure.iterated_frobenius (fun _ => i) (teichm_ller_lift p dep A) l) (C ν)
  have hC : (ev A dep z : computable_with_exp_bound A dep →+* S) (C ν) = algebraMap A S ν := (ev A dep z).commutes ν
  rw [hC] at h
  refine h.trans (witt_congruence_coeff fun k hk => ?_)
  rw [WittVector.map_coeff, graded_submonoid_weight_frobenius.multi_witt_frobenius_coeff (graded_submonoid_weight_frobenius.map_zero_of_eq_zero hp _), graded_submonoid_weight_frobenius.multi_witt_frobenius_coeff (graded_submonoid_weight_frobenius.map_zero_of_eq_zero hp _),
    map_pow, ghost_coeff_X l k hk, RingHom.coe_coe, ev_X_eq]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem witt_element_product_formula (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    factorization_into_roots p dep c l i ν = ∏ k : Fin (dep l), ∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (graded_submonoid_weight_frobenius.G_base_variable l k k.2) (p ^ i * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) := by
  rw [factorization_into_roots, witt_vector_product_expression, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [graded_submonoid_weight_frobenius.multi_witt_frobenius_coeff (graded_submonoid_weight_frobenius.map_zero_of_eq_zero hp _), ghost_coeff_X l k k.2, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_natCast]
  ring

omit [Fintype ι] in
private theorem witt_element_graded_membership {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A] {Φ : (ι → ℕ) → σ}
    [SetLike.GradedMonoid Φ] (hp : (p : A) = 0) {l : ι} {i : ℕ} {ν : A} (hν : ν ∈ Φ (Pi.single l (p ^ i))) :
    factorization_into_roots p dep c l i ν ∈ graded_submonoid_weight_frobenius.structure_sigma_decomposition_and_lattice p dep Φ := by
  rw [witt_element_product_formula hp]
  refine prod_mem fun k _ => sum_mem fun j _ => graded_submonoid_weight_frobenius.monomial_mem_graded_subring ?_
  have e : iterated_power_tower_bounded_height_finiteness p (Finsupp.single (graded_submonoid_weight_frobenius.G_base_variable l k k.2) (p ^ i * j)) =
      (p ^ (k : ℕ) * j) • (Pi.single l (p ^ i) : ι → ℕ) := by
    rw [graded_submonoid_weight_frobenius.weight_map_single_of_pair, ← Pi.single_smul, smul_eq_mul]
    congr 1
    ring
  rw [e, ← nsmul_eq_mul, ← pow_mul]
  exact nsmul_mem (SetLike.pow_mem_graded _ hν) _

omit [Fintype ι] [DecidableEq ι] in
private theorem witt_nilpotent_power (hc : c 0 = 1) (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A} (hν : ν ^ p ^ dep l = 0) :
    factorization_into_roots p dep c l i ν ^ p ^ dep l = 1 :=
  witt_nilpotent_power_one hc (graded_submonoid_weight_frobenius.map_zero_of_eq_zero hp _) (by rw [← map_pow, hν, map_zero])

omit [Fintype ι] [DecidableEq ι] in
private theorem expand_witt_increment (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    expand p (factorization_into_roots p dep c l i ν) = factorization_into_roots p dep c l (i + 1) ν := by
  rw [← ev_teichmuller_id (p := p) (expand p _), ← graded_submonoid_weight_frobenius.eval_expand_eq_eval hp, eval_witt_element hp]
  rfl

omit [Fintype ι] in
private theorem witt_coeff_single (hc : additive_polynomial_condition p c) (hp : (p : A) = 0) (l : ι) (ν : A) (v : tree_node_tree_pullback_submodule dep) :
    (factorization_into_roots p dep c l 0 ν).coeff (Finsupp.single v 1) = if v.1.1 = l then ν ^ p ^ v.1.2 else 0 := by
  have hconst : ∀ k : Fin (dep l), constantCoeff (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (graded_submonoid_weight_frobenius.G_base_variable l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j)) = 1 := fun k => by
    rw [map_sum, ← witt_sum_zero_pow (p := p) hc.zero (dep l)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [constantCoeff_monomial, hj]
  have h_linear_map : ∀ k : Fin (dep l), (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (graded_submonoid_weight_frobenius.G_base_variable l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) : computable_with_exp_bound A dep).coeff
        (Finsupp.single v 1) = if graded_submonoid_weight_frobenius.G_base_variable l k k.2 = v then ν ^ p ^ (k : ℕ) else 0 := fun k => by
    have h1 : 1 ∈ Finset.range (p ^ dep l) :=
      Finset.mem_range.2 (Nat.one_lt_pow k.pos.ne' (Fact.out : p.Prime).one_lt)
    rw [coeff_sum, Finset.sum_eq_single_of_mem 1 h1]
    · simp [coeff_monomial, hc.one, Finsupp.single_left_inj]
    · intro j _ hj
      simp [coeff_monomial, Finsupp.single_eq_single_iff, hj]
  rw [witt_element_product_formula hp, graded_submonoid_weight_frobenius.coeff_single_one_prod v _ fun k _ => hconst k, Finset.sum_congr rfl fun k _ => h_linear_map k]
  obtain ⟨⟨l', k'⟩, ratio_le_sum_cross⟩ := v
  split_ifs with h
  · obtain rfl : l' = l := h
    rw [Finset.sum_eq_single_of_mem ⟨k', ratio_le_sum_cross⟩ (Finset.mem_univ _)]
    · exact ite_eq_left rfl
    · exact fun k _ hk => ite_eq_right fun e => hk (Fin.ext (congrArg (fun u : tree_node_tree_pullback_submodule dep => u.1.2) e))
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right fun e => h (congrArg (fun u : tree_node_tree_pullback_submodule dep => u.1.1) e).symm

end fac

theorem witt_is_witt_element {c : ℕ → ℕ} (hc : additive_polynomial_condition p c) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A}
    (hν : ν ^ p ^ dep l = 0) : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p (factorization_into_roots p dep c l i ν) := by
  refine ⟨?_, fun S _ _ x y => ?_⟩
  · rw [← ev_preserves_zero (p := p), eval_witt_element hp]
    refine witt_nilpotent_trivial hc.zero fun k => ?_
    rw [graded_submonoid_weight_frobenius.multi_witt_frobenius_coeff hp, Pi.zero_apply, WittVector.zero_coeff,
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', zero_mul]
  · rw [eval_witt_element hp, eval_witt_element hp, eval_witt_element hp, graded_submonoid_weight_frobenius.ghost_component_additive, Pi.add_apply]
    exact hc.add S (graded_submonoid_weight_frobenius.map_zero_of_eq_zero hp S) _ _ (by rw [← map_pow, hν, map_zero]) _ _

theorem witt_coeff_structure (c : ℕ → ℕ) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) (I : spanning_communicator_condition dep)
    (hI : (factorization_into_roots p dep c l i ν).coeff I ≠ 0) :
    ∃ s z : ℕ, iterated_power_tower_bounded_height_finiteness p I = Pi.single l (p ^ i * s) ∧ (factorization_into_roots p dep c l i ν).coeff I = z * ν ^ s := by
  have hν : ν ∈ graded_submonoid_weight_frobenius.add_submonoid_of_weight_and_element (Pi.single l (p ^ i)) ν (Pi.single l (p ^ i)) :=
    AddSubmonoid.subset_closure ⟨1, (one_smul _ _).symm, (pow_one _).symm⟩
  have h0 : (Pi.single l (p ^ i) : ι → ℕ) ≠ 0 :=
    Pi.single_ne_zero_iff.2 (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  obtain ⟨s, z, hs, hz⟩ := graded_submonoid_weight_frobenius.mem_add_submonoid_factorization h0 (witt_element_graded_membership hp hν I) hI
  exact ⟨s, z, by rw [hs, ← Pi.single_smul, smul_eq_mul, mul_comm], hz⟩

theorem multiplicative_evaluation_structure_graded_ideal_witt_constructions_2.witt_expand_preimage {A : Type} [CommRing A] (hp : (p : A) = 0) {T : computable_with_exp_bound A dep} (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T)
    (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) : ∃ T' : computable_with_exp_bound A dep, multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T' ∧ expand p T' = T :=
  graded_submonoid_weight_frobenius.witt_expand_preimage hp h h1

private theorem multiplicative_evaluation_structure_graded_ideal_witt_constructions_2.witt_decomposition_graded_ideal_witt_constructions {c : ℕ → ℕ} (hc : additive_polynomial_condition p c) (K : Type) [CommRing K] {A : Type} [CommRing A]
    [Algebra K A] (hp : (p : A) = 0) {T : computable_with_exp_bound A dep} (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T) :
    ∃ (ν : ι → A) (T' : computable_with_exp_bound A dep), (∀ l, ν l ∈ divided_power_coefficient_submodule p K T (Pi.single l (p ^ 0))) ∧ (∀ l, ν l ^ p ^ dep l = 0) ∧
      multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T' ∧ (∀ I, T'.coeff I ∈ divided_power_coefficient_submodule p K T (p • iterated_power_tower_bounded_height_finiteness p I)) ∧
      T = expand p T' * ∏ l, factorization_into_roots p dep c l 0 (ν l) := by
  have := graded_submonoid_weight_frobenius.graded_monoid_instance K h
  let ν : ι → A := fun l => if h0 : 0 < dep l then T.coeff (Finsupp.single (graded_submonoid_weight_frobenius.G_base_variable l 0 h0) 1) else 0
  have hmem : ∀ l, ν l ∈ divided_power_coefficient_submodule p K T (Pi.single l (p ^ 0)) := fun l => by
    simp only [ν]
    split_ifs with h0
    · have := graded_submonoid_weight_frobenius.coeff_mem_graded_set (p := p) K T (Finsupp.single (graded_submonoid_weight_frobenius.G_base_variable l 0 h0) 1)
      rwa [graded_submonoid_weight_frobenius.weight_map_single_of_pair, one_mul] at this
    · exact zero_mem _
  have hnil : ∀ l, ν l ^ p ^ dep l = 0 := fun l => by
    simp only [ν]
    split_ifs with h0
    · exact graded_submonoid_weight_frobenius.coeff_single_nilpotent hp h l h0
    · exact zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  have hfac : ∀ l, multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p (factorization_into_roots p dep c l 0 (ν l)) := fun l => witt_is_witt_element hc hp l 0 (hnil l)
  set G : computable_with_exp_bound A dep := ∏ l, factorization_into_roots p dep c l 0 (ν l) with hG
  have h_coeff_match : ∀ v, G.coeff (Finsupp.single v 1) = T.coeff (Finsupp.single v 1) := fun v => by
    have h0 : 0 < dep v.1.1 := Nat.zero_lt_of_lt v.2
    rw [hG, graded_submonoid_weight_frobenius.coeff_single_one_prod v _ fun l _ => (hfac l).zero,
      Finset.sum_congr rfl fun l _ => witt_coeff_single hc hp l (ν l) v, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ _)]
    simp only [ν, dite_eq_left h0]
    exact (graded_submonoid_weight_frobenius.coeff_single_power_relation hp h v.1.1 h0 v.1.2 v.2).symm
  have wronskian_valuation_bounds : constantCoeff G = 1 := by rw [hG, map_prod, Finset.prod_eq_one fun l _ => (hfac l).zero]
  let H : computable_with_exp_bound A dep := ∏ l, factorization_into_roots p dep c l 0 (ν l) ^ (p ^ dep l - 1)
  have hHG : H * G = 1 := by
    rw [hG, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun l _ => ?_
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pow_pos (Fact.out : p.Prime).pos), witt_nilpotent_power hc.zero hp l 0 (hnil l)]
  have hT : T * H * G = T := by rw [mul_assoc, hHG, mul_one]
  have mult_eval_graded_ideal : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p (T * H) :=
    (graded_submonoid_weight_frobenius.gauss_sum_vanishing_gauss_sum_quadratic_forms p dep A).mul_mem h (prod_mem fun l _ => pow_mem (graded_submonoid_weight_frobenius.mem_tame_submonoid_iff.2 (hfac l)) _)
  have hiso : T * H ∈ graded_submonoid_weight_frobenius.structure_sigma_decomposition_and_lattice p dep (divided_power_coefficient_submodule p K T) :=
    (graded_submonoid_weight_frobenius.structure_sigma_decomposition_and_lattice p dep _).mul_mem (graded_submonoid_weight_frobenius.coeff_mem_graded_set K T) (prod_mem fun l _ => pow_mem (witt_element_graded_membership hp (hmem l)) _)
  have h_linear_map : ∀ v, (T * H).coeff (Finsupp.single v 1) = 0 := fun v => by
    have := graded_submonoid_weight_frobenius.coeff_single_one_mul_graded_submonoid_weight_frobenius v (T * H) G
    rw [hT, wronskian_valuation_bounds, mult_eval_graded_ideal.zero, mul_one, one_mul, h_coeff_match] at this
    exact left_eq_add.1 (this.trans (add_comm _ _))
  obtain ⟨T', hT', e⟩ := mult_eval_graded_ideal.witt_expand_preimage hp h_linear_map
  refine ⟨ν, T', hmem, hnil, hT', fun I => ?_, by rw [e, hT]⟩
  rw [← coeff_expand_smul p (Fact.out : p.Prime).ne_zero, e, ← graded_submonoid_weight_frobenius.weight_map_smul]
  exact hiso _

theorem multiplicative_evaluation_structure_graded_ideal_witt_constructions_2.gen_from_step_converse {c : ℕ → ℕ} (hc : additive_polynomial_condition p c) (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A]
    [Algebra K A] {T : computable_with_exp_bound A dep} (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T) (M : ℕ) (hM : ∀ I l, p ^ M ≤ iterated_power_tower_bounded_height_finiteness p I l → T.coeff I = 0) :
    ∃ ν : ι → ℕ → A, (∀ l i, ν l i ∈ divided_power_coefficient_submodule p K T (Pi.single l (p ^ i))) ∧ (∀ l i, ν l i ^ p ^ dep l = 0) ∧
      T = ∏ l, ∏ i ∈ Finset.range M, factorization_into_roots p dep c l i (ν l i) := by
  have hp : (p : A) = 0 := graded_submonoid_weight_frobenius.map_zero_of_eq_zero (CharP.cast_eq_zero K p) A
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  induction M generalizing T with
  | zero =>
    refine ⟨0, fun _ _ => zero_mem _, fun l _ => zero_pow (Nat.pow_pos hp0).ne', ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
    ext I
    rw [coeff_one]
    split_ifs with hI
    · exact hI ▸ h.zero
    · obtain ⟨l, hl⟩ := graded_submonoid_weight_frobenius.weight_map_nonzero_support hp0 (Ne.symm hI)
      exact hM I l (by rwa [pow_zero])
  | succ M ih =>
    obtain ⟨w_measure, T', hmem, hnil, hT', hcoeff, e⟩ := h.witt_decomposition_graded_ideal_witt_constructions hc K hp
    have hle : ∀ w, divided_power_coefficient_submodule p K T' w ≤ divided_power_coefficient_submodule p K T (p • w) := fun w => Submodule.span_le.2 <| by
      rintro _ ⟨I, rfl, rfl⟩
      exact hcoeff I
    have hM' : ∀ I l, p ^ M ≤ iterated_power_tower_bounded_height_finiteness p I l → T'.coeff I = 0 := fun I l hl => by
      have : divided_power_coefficient_submodule p K T (p • iterated_power_tower_bounded_height_finiteness p I) ≤ ⊥ := Submodule.span_le.2 <| by
        rintro _ ⟨J, left_kernel_of_one_minus_eps, rfl⟩
        refine hM J l ?_
        rw [left_kernel_of_one_minus_eps, pow_succ', Pi.smul_apply, smul_eq_mul]
        exact Nat.mul_le_mul_left p hl
      exact this (hcoeff I)
    obtain ⟨ν, hν, h_eq_2, e'⟩ := ih hT' hM'
    refine ⟨fun l i => Nat.casesOn i (w_measure l) (ν l), fun l i => ?_, fun l i => ?_, ?_⟩
    · cases i with
      | zero => exact hmem l
      | succ i =>
        have := hle _ (hν l i)
        rwa [← Pi.single_smul, smul_eq_mul, ← pow_succ'] at this
    · cases i with
      | zero => exact hnil l
      | succ i => exact h_eq_2 l i
    · rw [e, e', map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [Finset.prod_range_succ', map_prod, Finset.prod_congr rfl fun i _ => expand_witt_increment hp l i (ν l i)]
      rfl

variable (p dep) in
def product_expansion_from_integer_weights (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ) : computable_with_exp_bound K dep :=
  ∏ β : tree_node_tree_pullback_submodule dep, witt_vector_product_expression c (dep β.1.1) (int_to_witt_vector p (computable_with_exp_bound K dep) z β.1.1) (X β)

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
