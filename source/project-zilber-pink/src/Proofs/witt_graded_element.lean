module
public import Proofs.graded_witt_derivations
public import Proofs.witt_vector_multiplicative
import Proofs.iterated_frobenius_witt
import Proofs.graded_weight_map

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial graded_submonoid_weight_frobenius

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p dep) in
def bounded_factorial_instance (c : ℕ → ℕ) {A : Type} [CommRing A] (l : ι) (i : ℕ) (ν : A) : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep :=
  witt_vector_product_expression c (dep l) (triplet_structure.main_conclusion_under_induction (fun _ => i) (teichm_ller_lift p dep A) l) (C ν)

section witt_vector_product_expression
variable {c : ℕ → ℕ} {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} {ν : S}

omit [Fact p.Prime] in
private theorem witt_congruence_coeff (h : ∀ k < n, ξ.coeff k = η.coeff k) : witt_vector_product_expression c n ξ ν = witt_vector_product_expression c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

private theorem p_adic_exp_trivial_one (hc : c 0 = 1) (h : ∀ k, ξ.coeff k * ν ^ p ^ k = 0) :
    witt_vector_product_expression c n ξ ν = 1 := by
  refine Finset.prod_eq_one fun k _ => ?_
  rw [h k, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (pow_pos (Fact.out : p.Prime).pos n))]
  · simp [hc]
  · intro i _ hi
    rw [zero_pow hi, mul_zero]

private theorem p_adic_exp_nilpotent_one (hc : c 0 = 1) (hp : (p : S) = 0) (hν : ν ^ p ^ n = 0) :
    witt_vector_product_expression c n ξ ν ^ p ^ n = 1 := by
  nontriviality S
  have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  have : ExpChar S p := ExpChar.prime Fact.out
  have e := witt_vector_operation_commutes_with_ring_hom c n (iterateFrobenius S p n) ξ ν
  rw [iterateFrobenius_def, iterateFrobenius_def, hν] at e
  rw [e]
  exact p_adic_exp_trivial_one hc fun k => by simp [(Fact.out : p.Prime).ne_zero]

end witt_vector_product_expression

section fac
variable {c : ℕ → ℕ} {A : Type} [CommRing A]

omit [Fintype ι] [DecidableEq ι] in
private theorem coeff_of_when_p_zero (hp : (p : A) = 0) (l : ι) (i k : ℕ) (h : k < dep l) :
    (triplet_structure.main_conclusion_under_induction (fun _ => i) (teichm_ller_lift p dep A) l).coeff k = X (projection_2 l k h) ^ p ^ i := by
  rw [multi_frobenius_coeff_char_p (char_p_preserved_under_algebra_map hp _), coeff_of_ghost_component (p := p) ⟨(l, k), h⟩]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem eval_of_x (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) {S : Type} [CommRing S]
    [Algebra A S] (z : triplet_structure p ι S) :
    ev A dep z (bounded_factorial_instance p dep c l i ν) =
      witt_vector_product_expression c (dep l) (triplet_structure.main_conclusion_under_induction (fun _ => i) z l) (algebraMap A S ν) := by
  refine (witt_vector_operation_commutes_with_ring_hom c (dep l) (ev A dep z : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep →+* S) _ (C ν)).trans ?_
  rw [RingHom.coe_coe, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  refine witt_congruence_coeff fun k hk => ?_
  rw [WittVector.map_coeff, coeff_of_when_p_zero hp l i k hk, multi_frobenius_coeff_char_p (char_p_preserved_under_algebra_map hp S), map_pow,
    RingHom.coe_coe, ev_coeff]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem as_product_of_sums (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    bounded_factorial_instance p dep c l i ν = ∏ k : Fin (dep l), ∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (projection_2 l k k.2) (p ^ i * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) := by
  rw [bounded_factorial_instance, witt_vector_product_expression, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_of_when_p_zero hp l i k k.2, monomial_eq, Finsupp.prod_single_index (by simp)]
  simp only [map_mul, map_pow, map_natCast]
  ring

omit [Fintype ι] in
private theorem mem_graded_submonoid {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A] {Φ : (ι → ℕ) → σ}
    [SetLike.GradedMonoid Φ] (hp : (p : A) = 0) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ Φ (Pi.single l (p ^ i))) : bounded_factorial_instance p dep c l i ν ∈ graded_submonoid_weight_frobenius.matroid_isomorphism p dep Φ := by
  rw [as_product_of_sums hp]
  refine prod_mem fun k _ => sum_mem fun j _ => monomial_mem_graded_subsemiring ?_
  rw [weight_map_single_indexed, ← nsmul_eq_mul, ← pow_mul]
  convert nsmul_mem (SetLike.pow_mem_graded (p ^ (k : ℕ) * j) hν) (c j) using 2
  rw [← Pi.single_smul', smul_eq_mul]
  ring_nf

omit [Fintype ι] [DecidableEq ι] in
private theorem pow_is_one (hc : c 0 = 1) (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A}
    (hν : ν ^ p ^ dep l = 0) : bounded_factorial_instance p dep c l i ν ^ p ^ dep l = 1 :=
  p_adic_exp_nilpotent_one hc (char_p_preserved_under_algebra_map hp _) (by rw [← map_pow, hν, map_zero])

omit [Fintype ι] [DecidableEq ι] in
private theorem expand_2 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    expand p (bounded_factorial_instance p dep c l i ν) = bounded_factorial_instance p dep c l (i + 1) ν := by
  refine (witt_vector_operation_commutes_with_ring_hom c (dep l) (expand p : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep →ₐ[A] main_hypotheses_bundle_automorphic_transfer_framework_2 A dep).toRingHom _ (C ν)).trans ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expand_C]
  refine witt_congruence_coeff fun k hk => ?_
  rw [WittVector.map_coeff, coeff_of_when_p_zero hp l i k hk, coeff_of_when_p_zero hp l (i + 1) k hk,
    RingHom.coe_coe, map_pow, expand_X]
  ring

omit [Fintype ι] in
private theorem coeff_single_of (hc : witt_vector_multiplicative_function p c) (hp : (p : A) = 0) (l : ι) (ν : A) (v : tree_node_tree_pullback_submodule dep) :
    (bounded_factorial_instance p dep c l 0 ν).coeff (Finsupp.single v 1) = if v.1.1 = l then ν ^ p ^ v.1.2 else 0 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  rw [as_product_of_sums hp, coeff_single_prod_expansion]
  · have key : ∀ k : Fin (dep l), (∑ j ∈ Finset.range (p ^ dep l),
        monomial (Finsupp.single (projection_2 l k k.2) (p ^ 0 * j)) ((c j : A) * (ν ^ p ^ (k : ℕ)) ^ j) :
          main_hypotheses_bundle_automorphic_transfer_framework_2 A dep).coeff (Finsupp.single v 1) = if projection_2 l k k.2 = v then ν ^ p ^ (k : ℕ) else 0 :=
      fun k => by
      rw [coeff_sum, Finset.sum_eq_single_of_mem 1]
      · by_cases boolean_component_weight : projection_2 l k k.2 = v
        · subst boolean_component_weight
          simp [hc.one]
        · rw [if_neg boolean_component_weight, coeff_monomial, if_neg]
          rwa [pow_zero, one_mul, Finsupp.single_left_inj one_ne_zero]
      · exact Finset.mem_range.2 (one_lt_pow₀ hp1 (by have := k.2; omega))
      · intro j _ hj
        rw [coeff_monomial, if_neg]
        rw [pow_zero, one_mul, Finsupp.single_eq_single_iff]
        rintro (⟨-, h⟩ | ⟨-, h⟩) <;> omega
    simp only [key]
    split_ifs with h
    · rw [Fintype.sum_eq_single ⟨v.1.2, h ▸ v.2⟩, if_pos]
      · exact Subtype.ext (Prod.ext h.symm rfl)
      · intro k hk
        rw [if_neg]
        rintro rfl
        exact hk rfl
    · refine Finset.sum_eq_zero fun k _ => if_neg ?_
      rintro rfl
      exact h rfl
  · intro k _
    rw [map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (pow_pos (by omega) _))]
    · simp [hc.zero]
    · intro j _ hj
      rw [constantCoeff_monomial, if_neg]
      simpa using hj

end fac

theorem satisfies_graded_ideal_witt_constructions {c : ℕ → ℕ} (hc : witt_vector_multiplicative_function p c) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι)
    (i : ℕ) {ν : A} (hν : ν ^ p ^ dep l = 0) : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p (bounded_factorial_instance p dep c l i ν) where
  zero := by
    rw [← cong_app_zero (p := p), eval_of_x hp]
    refine p_adic_exp_trivial_one hc.zero fun k => ?_
    simp [multi_frobenius_coeff_char_p hp, (Fact.out : p.Prime).ne_zero]
  add S _ _ x y := by
    rw [eval_of_x hp, eval_of_x hp, eval_of_x hp, multi_frobenius_is_additive]
    exact hc.add S (char_p_preserved_under_algebra_map hp S) (dep l) _ (by rw [← map_pow, hν, map_zero]) _ _

theorem coeff_structure_of (c : ℕ → ℕ) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A)
    (I : spanning_communicator_condition dep) (hI : (bounded_factorial_instance p dep c l i ν).coeff I ≠ 0) :
    ∃ s z : ℕ, iterated_power_tower_bounded_height_finiteness p I = Pi.single l (p ^ i * s) ∧ (bounded_factorial_instance p dep c l i ν).coeff I = z * ν ^ s := by
  have h₀ : (Pi.single l (p ^ i) : ι → ℕ) ≠ 0 := fun h =>
    pow_ne_zero i (Fact.out : p.Prime).ne_zero (by simpa using congrFun h l)
  have hν : ν ∈ add_submonoid_of_weight_and_element (Pi.single l (p ^ i)) ν (Pi.single l (p ^ i)) :=
    AddSubmonoid.subset_closure ⟨1, (one_smul _ _).symm, (pow_one ν).symm⟩
  obtain ⟨s, z, hs, hz⟩ := valuation_element_power_form h₀ (mem_graded_submonoid (c := c) hp hν I) hI
  exact ⟨s, z, by rw [hs, ← Pi.single_smul', smul_eq_mul, mul_comm], hz⟩

theorem multiplicative_evaluation_structure_graded_ideal_witt_constructions_3.witt_expand_preimage {A : Type} [CommRing A] (hp : (p : A) = 0) {T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep} (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T)
    (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) : ∃ T' : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep, multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T' ∧ expand p T' = T :=
  graded_submonoid_weight_frobenius.witt_expand_preimage hp h h1

private theorem multiplicative_evaluation_structure_graded_ideal_witt_constructions_3.factorization_existence_graded_ideal_witt_constructions {c : ℕ → ℕ} (hc : witt_vector_multiplicative_function p c) (K : Type) [CommRing K] {A : Type}
    [CommRing A] [Algebra K A] (hp : (p : A) = 0) {T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep} (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T) :
    ∃ (ν : ι → A) (T' : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep), (∀ l, ν l ∈ coefficient_submodule p K T (Pi.single l (p ^ 0))) ∧
      (∀ l, ν l ^ p ^ dep l = 0) ∧ multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T' ∧ (∀ I, T'.coeff I ∈ coefficient_submodule p K T (p • iterated_power_tower_bounded_height_finiteness p I)) ∧
      T = expand p T' * ∏ l, bounded_factorial_instance p dep c l 0 (ν l) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have := tame_graded_monoid (p := p) K h
  set ν : ι → A := fun l => if h0 : 0 < dep l then T.coeff (Finsupp.single (projection_2 l 0 h0) 1) else 0
    with hν
  have h_one_le_nu : ∀ l, ν l ∈ coefficient_submodule p K T (Pi.single l (p ^ 0)) := fun l => by
    by_cases h0 : 0 < dep l
    · have hm := coeff_mem_graded_set (p := p) K T (Finsupp.single (projection_2 l 0 h0) 1)
      rw [weight_map_single_indexed, one_mul] at hm
      simpa only [hν, dif_pos h0] using hm
    · simpa only [hν, dif_neg h0] using zero_mem _
  have h_nu_bound_3 : ∀ l, ν l ^ p ^ dep l = 0 := fun l => by
    by_cases h0 : 0 < dep l
    · simpa only [hν, dif_pos h0] using tame_coeff_frobenius_vanishing hp h l h0
    · simp [hν, dif_neg h0, hp0]
  set F := ∏ l, bounded_factorial_instance p dep c l 0 (ν l) with h_squared_norm_bound
  have hfac : ∀ l, multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p (bounded_factorial_instance p dep c l 0 (ν l)) := fun l => satisfies_graded_ideal_witt_constructions hc hp l 0 (h_nu_bound_3 l)
  have hF : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p F := (mem_tame_submonoid_iff).1 (prod_mem fun l _ => (mem_tame_submonoid_iff).2 (hfac l))
  set e := p ^ ∑ l, dep l
  have factorization_eq_2 : F ^ e = 1 := by
    rw [h_squared_norm_bound, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun l _ => ?_
    obtain ⟨m, hm⟩ : p ^ dep l ∣ e :=
      pow_dvd_pow p (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
    rw [hm, pow_mul, pow_is_one hc.zero hp l 0 (h_nu_bound_3 l), one_pow]
  set U := T * F ^ (e - 1) with h_set_def_2
  have hU : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p U :=
    (mem_tame_submonoid_iff).1 (MulMemClass.mul_mem ((mem_tame_submonoid_iff).2 h) (pow_mem ((mem_tame_submonoid_iff).2 hF) _))
  have u_ne_zero_2 : U * F = T := by
    rw [h_set_def_2, mul_assoc, ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hp0)), factorization_eq_2, mul_one]
  have extension_defect : ∀ v, U.coeff (Finsupp.single v 1) = 0 := fun v => by
    have h0 : 0 < dep v.1.1 := by have := v.2; omega
    have boolean_component_weight := congrArg (fun Q => Q.coeff (Finsupp.single v 1)) u_ne_zero_2
    rw [coeff_single_mul_expansion, hF.zero, hU.zero, mul_one, one_mul, h_squared_norm_bound,
      coeff_single_prod_expansion v _ fun l _ => (hfac l).zero] at boolean_component_weight
    simp only [coeff_single_of hc hp, Finset.sum_ite_eq, Finset.mem_univ, if_true, hν, dif_pos h0,
      ← tame_coeff_frobenius_power hp h v.1.1 h0 v.1.2 v.2] at boolean_component_weight
    change U.coeff (Finsupp.single v 1) + T.coeff (Finsupp.single v 1) = _ at boolean_component_weight
    linear_combination boolean_component_weight
  obtain ⟨T', hT', exp_nilpotent_intertiner⟩ := graded_submonoid_weight_frobenius.witt_expand_preimage hp hU extension_defect
  have h_matroid_mem : T ∈ matroid_isomorphism p dep (coefficient_submodule p K T) := fun I => coeff_mem_graded_set K T I
  have h_matroid_member : F ∈ matroid_isomorphism p dep (coefficient_submodule p K T) := prod_mem fun l _ => mem_graded_submonoid hp (h_one_le_nu l)
  refine ⟨ν, T', h_one_le_nu, h_nu_bound_3, hT', fun I => ?_, by rw [exp_nilpotent_intertiner, u_ne_zero_2]⟩
  rw [← coeff_expand_smul (p := p) (hp := hp0), exp_nilpotent_intertiner, ← weight_map_nsmul]
  exact MulMemClass.mul_mem h_matroid_mem (pow_mem h_matroid_member _) (p • I)

theorem multiplicative_evaluation_structure_graded_ideal_witt_constructions_3.bounded_factorization {c : ℕ → ℕ} (hc : witt_vector_multiplicative_function p c) (K : Type) [Field K] [CharP K p] {A : Type}
    [CommRing A] [Algebra K A] {T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep} (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T) (M : ℕ)
    (hM : ∀ I l, p ^ M ≤ iterated_power_tower_bounded_height_finiteness p I l → T.coeff I = 0) :
    ∃ ν : ι → ℕ → A, (∀ l i, ν l i ∈ coefficient_submodule p K T (Pi.single l (p ^ i))) ∧
      (∀ l i, ν l i ^ p ^ dep l = 0) ∧ T = ∏ l, ∏ i ∈ Finset.range M, bounded_factorial_instance p dep c l i (ν l i) := by
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction M generalizing T with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ => zero_mem _, fun _ _ => zero_pow (pow_ne_zero _ hp0), ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
    ext I
    rw [coeff_one]
    split_ifs with hI
    · exact hI ▸ h.zero
    · obtain ⟨l, hl⟩ := weight_map_nonzero_exists (Fact.out : p.Prime).pos (Ne.symm hI)
      exact hM I l (by rwa [pow_zero])
  | succ M ih =>
    obtain ⟨w_measure, T', error_nonzero, h_graded_component, hT', hcoeff, h_t_filter_eq⟩ := h.factorization_existence_graded_ideal_witt_constructions hc K hp
    have hcp : ∀ w, coefficient_submodule p K T' w ≤ coefficient_submodule p K T (p • w) := fun w =>
      Submodule.span_le.2 fun x ⟨I, hI, hx⟩ => hx ▸ hI ▸ hcoeff I
    have hM' : ∀ I l, p ^ M ≤ iterated_power_tower_bounded_height_finiteness p I l → T'.coeff I = 0 := fun I l hl => by
      have hbot : coefficient_submodule p K T (p • iterated_power_tower_bounded_height_finiteness p I) = ⊥ := by
        refine Submodule.span_eq_bot.2 ?_
        rintro _ ⟨J, left_kernel_of_one_minus_eps, rfl⟩
        refine hM J l ?_
        rw [left_kernel_of_one_minus_eps, Pi.smul_apply, smul_eq_mul, pow_succ, mul_comm]
        exact Nat.mul_le_mul_left p hl
      exact (Submodule.mem_bot K).1 (hbot ▸ hcoeff I)
    obtain ⟨ν', hν', h_first_obtained, ih_remainder⟩ := ih hT' hM'
    refine ⟨fun l i => Nat.casesOn (motive := fun _ => A) i (w_measure l) (ν' l), fun l i => ?_,
      fun l i => ?_, ?_⟩
    · cases i with
      | zero => exact error_nonzero l
      | succ i =>
        have hm := hcp _ (hν' l i)
        rwa [← Pi.single_smul', smul_eq_mul, ← pow_succ'] at hm
    · cases i with
      | zero => exact h_graded_component l
      | succ i => exact h_first_obtained l i
    · rw [h_t_filter_eq, ih_remainder, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [map_prod, Finset.prod_range_succ']
      simp only [expand_2 hp]
      rfl

variable (p dep) in
def product_expansion_from_integer_weights (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ) : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep :=
  ∏ β : tree_node_tree_pullback_submodule dep, witt_vector_product_expression c (dep β.1.1) (int_to_witt_vector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) z β.1.1) (X β)

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
