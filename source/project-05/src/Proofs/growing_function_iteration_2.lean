module
public import Proofs.transcendence_setup
public import Proofs.finite_place_valuation_2
public import Proofs.mv_polynomial_l1_norm_2
public import Proofs.height_integrality_etale

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace place_transfer_via_polynomial

section Bounds
variable {G G' : ℕ → ℕ}

theorem grow_gt_id (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (grow_gt_id hG _).le

theorem iterate_growth_bound_growing_function_iteration_bounds (hG : good_function_structure_probabilistic_independence_bounds G) (b n : ℕ) : b + n ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := grow_gt_id hG (G^[n] b)
    omega

theorem two_pow_leq_growth (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 2 ^ b ≤ G b :=
  calc 2 ^ b ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem factorial_leq_growth (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b.factorial ≤ G b :=
  calc b.factorial ≤ b ^ b := Nat.factorial_le_pow b
    _ ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem iterate_bound_under_domination (left_kernel_of_one_minus_eps : level_relation 1 G G') (g : ℕ) {n : ℕ} (hn : n ≤ 99) : G^[n] g ≤ G' g := by
  have h2 : G^[n] g ≤ G^[G^[99] g] g :=
    iterate_monotone_teichmuller_lift_construction_3 left_kernel_of_one_minus_eps.1 g (by have := iterate_growth_bound_growing_function_iteration_bounds left_kernel_of_one_minus_eps.1 g 99; omega)
  have h3 : iterated_99_composition G g ≤ G' g := by simpa using left_kernel_of_one_minus_eps.2 g
  exact h2.trans h3

def iterated_factorial_bound (G : ℕ → ℕ) (g : ℕ) : ℕ := (2 ^ G^[5] g).factorial

theorem iterated_bound_dominated (left_kernel_of_one_minus_eps : level_relation 1 G G') (g : ℕ) : iterated_factorial_bound G g ≤ G' g := by
  have hG := left_kernel_of_one_minus_eps.1
  calc iterated_factorial_bound G g ≤ G (2 ^ G^[5] g) := factorial_leq_growth hG _
    _ ≤ G (G (G^[5] g)) := hG.1 (two_pow_leq_growth hG _)
    _ = G^[7] g := by simp only [Function.iterate_succ_apply']
    _ ≤ G' g := iterate_bound_under_domination left_kernel_of_one_minus_eps g (by norm_num)

end Bounds

section bivariate_eval_subalgebra
variable {α K L : Type} [Field K] [Field L]

lemma mv_poly_clear_denominators (S : Finset α) (q : MvPolynomial (α ⊕ α) ℤ) :
    ∃ (n : ℕ) (q' : MvPolynomial α ℤ), ∀ (M : Type) [Field M] (v : α → M),
      (∀ i, i ∈ S ↔ v i ≠ 0) →
        aeval (Sum.elim v fun i => (v i)⁻¹) q * (∏ i ∈ S, v i) ^ n = aeval v q' := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun M _ v _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨n₁, p', hp'⟩ := hp
    obtain ⟨n₂, q', hq'⟩ := hq
    refine ⟨n₁ + n₂, p' * (∏ i ∈ S, X i) ^ n₂ + q' * (∏ i ∈ S, X i) ^ n₁, fun M _ v boolean_component_weight => ?_⟩
    simp only [map_add, map_mul, map_pow, map_prod, aeval_X, ← hp' M v boolean_component_weight, ← hq' M v boolean_component_weight]
    ring
  | mul_X p a hp =>
    obtain ⟨n, p', hp'⟩ := hp
    cases a with
    | inl i =>
      exact ⟨n, p' * X i, fun M _ v boolean_component_weight => by
        simp only [map_mul, aeval_X, Sum.elim_inl, ← hp' M v boolean_component_weight]; ring⟩
    | inr i =>
      by_cases hi : i ∈ S
      · refine ⟨n + 1, p' * ∏ j ∈ S.erase i, X j, fun M _ v boolean_component_weight => ?_⟩
        have h0 : v i ≠ 0 := (boolean_component_weight i).1 hi
        simp only [map_mul, map_prod, aeval_X, Sum.elim_inr, ← hp' M v boolean_component_weight, ← Finset.mul_prod_erase S v hi]
        field_simp
        ring
      · refine ⟨0, 0, fun M _ v boolean_component_weight => ?_⟩
        have h0 : v i = 0 := by
          by_contra h
          exact hi ((boolean_component_weight i).2 h)
        simp [h0]

def extend_to_inverse (v : α → L) : α ⊕ α → L := Sum.elim v fun a => (v a)⁻¹

lemma approximation_preserved_under_inverse_extension [Finite α] {ξ : α → K} {x : α → L} (h : structure_equivalence_under_substitution ξ x)
    (hx : ∀ i, ξ i ≠ 0 ↔ x i ≠ 0) : structure_equivalence_under_substitution (extend_to_inverse ξ) (extend_to_inverse x) := by
  classical
  have := Fintype.ofFinite α
  intro q hq
  obtain ⟨n, q', hq'⟩ := mv_poly_clear_denominators (Finset.univ.filter fun i => ξ i ≠ 0) q
  have h1 := hq' K ξ fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 := hq' L x fun i => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx i
  rw [extend_to_inverse] at hq
  rw [hq, zero_mul] at h1
  have h3 := h q' h1.symm
  rw [← h2] at h3
  rw [extend_to_inverse]
  refine (mul_eq_zero.mp h3).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i hi => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact (hx i).1 hi

end bivariate_eval_subalgebra

variable {r N : ℕ}

abbrev index_type_with_optional (r N : ℕ) := Option (Fin N) × Fin (r + 1)

abbrev evaluation_term_type (r N : ℕ) := Option (Fin (r + 1) ⊕ (Fin N × Fin (r + 1)))

def ratio_def (a b : index_type_with_optional r N) : MvPolynomial (index_type_with_optional r N ⊕ index_type_with_optional r N) ℤ := X (.inl a) * X (.inr b)

@[simp] lemma aeval_ratio_variable {M : Type} [Field M] (v : index_type_with_optional r N → M) (a b : index_type_with_optional r N) :
    aeval (extend_to_inverse v) (ratio_def a b) = v a * (v b)⁻¹ := by
  simp [ratio_def, extend_to_inverse]

def active_index_set {K : Type} [Field K] (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (ξ : index_type_with_optional r N → K) :
    Set (Fin N × Fin (r + 1)) :=
  {k | Λ k.2 = ∅ ∧ ξ (some k.1, k.2) ≠ 0}

open Classical in
def chain_polynomial (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1)) (ch : Fin N × Fin (r + 1) → Fin (r + 1))
    (i : Fin N × Fin (r + 1)) : evaluation_term_type r N → MvPolynomial (index_type_with_optional r N ⊕ index_type_with_optional r N) ℤ
  | none => ratio_def (some i.1, i.2) (some i.1, ch i)
  | some (.inl l) => ratio_def (none, l) (none, o)
  | some (.inr k) =>
    if k ∈ S then ratio_def (some k.1, k.2) (some k.1, ch k) * ratio_def (some i.1, ch i) (some i.1, i.2) else 1

theorem inverse_in_adjoin_integral_element {K : Type} [Field K] [CharZero K] (Λ : Fin (r + 1) → Finset (Fin (r + 1)))
    (ξ : index_type_with_optional r N → K)
    (H : ∀ O : ValuationSubring K, (∀ c : ℚ, (c : K) ∈ O) → minimal_at_v Λ O (fun l => ξ (none, l)) →
      ∃ j, minimal_at_v Λ O fun l => ξ (some j, l))
    {o : Fin (r + 1)} {ch : Fin N × Fin (r + 1) → Fin (r + 1)} {i : Fin N × Fin (r + 1)} (ho : Λ o = ∅)
    (h_inr_eq_one : ξ (none, o) ≠ 0) (hi : i ∈ active_index_set Λ ξ) (hch : ∀ k ∈ active_index_set Λ ξ, ξ (some k.1, ch k) ≠ 0) :
    (aeval (extend_to_inverse ξ) (chain_polynomial (active_index_set Λ ξ) o ch i none))⁻¹ ∈
      Algebra.adjoin ℚ (Set.range fun b => aeval (extend_to_inverse ξ) (chain_polynomial (active_index_set Λ ξ) o ch i b)) := by
  classical
  set S := active_index_set Λ ξ
  set z : evaluation_term_type r N → K := fun b => aeval (extend_to_inverse ξ) (chain_polynomial S o ch i b)
  set A := Algebra.adjoin ℚ (Set.range z)
  have h_z_in_analytic : ∀ b, z b ∈ A := fun b => Algebra.subset_adjoin ⟨b, rfl⟩
  have hu : z none = ξ (some i.1, i.2) * (ξ (some i.1, ch i))⁻¹ := by simp [z, chain_polynomial]
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : ξ (some i.1, i.2) ≠ 0 := hi.2
  have hc0 : ξ (some i.1, ch i) ≠ 0 := hch i hi
  have hu0 : z none ≠ 0 := by rw [hu]; exact mul_ne_zero kernel_preservation_bounded_height_polynomials_and_eigenform_exi (inv_ne_zero hc0)
  by_contra hnot
  let f : A.toSubring := ⟨z none, h_z_in_analytic none⟩
  have hI : Ideal.span {f} ≠ ⊤ := by
    intro htop
    obtain ⟨v, boolean_component_weight⟩ := (Ideal.span_singleton_eq_top.mp htop).exists_right_inv
    apply hnot
    have h1 : z none * (v : K) = 1 := congrArg Subtype.val boolean_component_weight
    rw [inv_eq_of_mul_eq_one_right h1]
    exact v.2
  obtain ⟨V, mem_v_all, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hQ : ∀ c : ℚ, (c : K) ∈ V := fun c => by
    have := mem_v_all (Subalgebra.algebraMap_mem A c)
    simpa using this
  have hint : minimal_at_v Λ V (fun l => ξ (none, l)) := by
    refine ⟨o, ho, h_inr_eq_one, fun l => ?_⟩
    have := mem_v_all (h_z_in_analytic (some (.inl l)))
    simpa [z, chain_polynomial, div_eq_mul_inv] using this
  obtain ⟨j, o', ho', kernel_nonzero, cubic_diophantine_bound_for_helper_fn⟩ := H V hQ hint
  have hk : (j, o') ∈ S := ⟨ho', kernel_nonzero⟩
  have h_pair_elim : ξ (some j, ch (j, o')) ≠ 0 := hch _ hk
  have h1 : z (some (.inr (j, o'))) ∈ V := mem_v_all (h_z_in_analytic _)
  have h2 : ξ (some j, ch (j, o')) / ξ (some j, o') ∈ V := cubic_diophantine_bound_for_helper_fn _
  have h3 : (z none)⁻¹ ∈ V := by
    have e : (z none)⁻¹ = z (some (.inr (j, o'))) * (ξ (some j, ch (j, o')) / ξ (some j, o')) := by
      rw [hu]
      simp only [z, chain_polynomial, if_pos hk, map_mul, aeval_ratio_variable]
      field_simp
    rw [e]
    exact mul_mem h1 h2
  have hlt : V.valuation (z none) < 1 := (V.mem_nonunits_iff).1 (hV ⟨f, Ideal.subset_span rfl, rfl⟩)
  have hle := (V.valuation_le_one_iff _).mpr h3
  have h5 := congrArg V.valuation (mul_inv_cancel₀ hu0)
  rw [map_mul, map_one] at h5
  exact lt_irrefl _ (h5 ▸ (mul_le_of_le_one_right' hle).trans_lt hlt)

theorem clear_denominators_polynomial {G : ℕ → ℕ} (h_closed_bound : size_bound_class.entropy_admissibility G) {E : alg_indep_data_algebraic_independence_bounding} {g : ℕ} (hτ : Fintype.card E.τ ≤ g)
    (hy : ∀ l, bounded_dependence_with_constant g E.y (E.y l)) {q : E.K} (hq : q ∈ (⊥ : IntermediateField ℚ E.K))
    (hs : bounded_dependence_with_constant g E.y q) : ∃ n : ℤ, (((2 ^ G g).factorial : ℕ) : E.K) * q = n := by
  classical
  obtain ⟨a, b, -, hb, corollary_Q, hab⟩ := h_closed_bound.2.2.2.2.1 E g E.τ E.y q ⟨hτ, hτ, hy⟩ hs ((bot_le : (⊥ : IntermediateField ℚ E.K) ≤ gen E.y) hq)
  obtain ⟨q₀, rfl⟩ := IntermediateField.mem_bot.mp hq
  have coefficients_realizable_as_mvpolynomials : C q₀ * map (algebraMap ℤ ℚ) b - map (algebraMap ℤ ℚ) a = 0 := by
    apply E.indep
    simp only [map_sub, map_mul, aeval_C, aeval_map_algebraMap, map_zero]
    rw [mul_comm, hab, sub_self]
  have hb' : b ≠ 0 := fun h => corollary_Q (by simp [h])
  obtain ⟨β, hβ⟩ := (MvPolynomial.ne_zero_iff).mp hb'
  have hcoeff : (b.coeff β : ℚ) * q₀ = a.coeff β := by
    have := MvPolynomial.eq_zero_iff.mp coefficients_realizable_as_mvpolynomials β
    simp only [coeff_sub, coeff_C_mul, coeff_map, algebraMap_int_eq, eq_intCast] at this
    linear_combination this
  have hle : (b.coeff β).natAbs ≤ 2 ^ G g :=
    (Finset.single_le_sum (f := fun a => (b.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_support_iff.mpr hβ)).trans hb.2
  have hdvd : (b.coeff β).natAbs ∣ (2 ^ G g).factorial :=
    Nat.dvd_factorial (Int.natAbs_pos.mpr hβ) hle
  obtain ⟨e, he⟩ := Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr hdvd)
  refine ⟨e * a.coeff β, ?_⟩
  have coroot_commutes_with_other_e : (((2 ^ G g).factorial : ℕ) : E.K) = ((b.coeff β * e : ℤ) : E.K) := by exact_mod_cast he
  rw [coroot_commutes_with_other_e]
  have hc : ((b.coeff β : ℤ) : E.K) * ((q₀ : ℚ) : E.K) = ((a.coeff β : ℤ) : E.K) := by
    have := congrArg (algebraMap ℚ E.K) hcoeff
    simpa using this
  simp only [Int.cast_mul, eq_ratCast] at hc ⊢
  calc (b.coeff β : E.K) * e * q₀ = e * ((b.coeff β : E.K) * q₀) := by ring
    _ = e * a.coeff β := by rw [hc]

theorem clear_denominations_multivariate {ι K : Type} [Field K] [CharZero K] {L : IntermediateField ℚ K} (p : MvPolynomial ι L)
    (D : ℕ) (hp : ∀ a, ∃ n : ℤ, (D : K) * (p.coeff a : K) = n) :
    ∃ p' : MvPolynomial ι ℤ, ∀ z : ι → K, aeval z p' = D * aeval z p := by
  classical
  choose n hn using hp
  refine ⟨∑ a ∈ p.support, monomial a (n a), fun z => ?_⟩
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum, algebraMap_int_eq, eq_intCast, ← hn]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [IntermediateField.algebraMap_apply]
  ring

variable {G : ℕ → ℕ}

theorem ratio_bounded_height (hA : size_bound_class.inverse_and_integer_relation_preservation G) (hG : good_function_structure_probabilistic_independence_bounds G) {E : alg_indep_data_algebraic_independence_bounding} {g : ℕ} {ξ : index_type_with_optional r N → E.K}
    (hF : ∀ v, bounded_dependence_with_constant g E.y (ξ v)) (a b : index_type_with_optional r N) : bounded_dependence_with_constant (G (G g)) E.y (ξ a * (ξ b)⁻¹) :=
  (hA E (G g) _ _ ((hF a).mono (grow_gt_id hG g).le) (size_bound_class.inverse_and_integer_relation_preservation.mem_inv_x hA (hF b))).2.1

theorem chain_polynomial_bounded_height (hA : size_bound_class.inverse_and_integer_relation_preservation G) (hG : good_function_structure_probabilistic_independence_bounds G) {E : alg_indep_data_algebraic_independence_bounding} {g : ℕ} {ξ : index_type_with_optional r N → E.K}
    (hF : ∀ v, bounded_dependence_with_constant g E.y (ξ v)) (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1))
    (ch : Fin N × Fin (r + 1) → Fin (r + 1)) (i : Fin N × Fin (r + 1)) (b : evaluation_term_type r N) :
    bounded_dependence_with_constant (G (G (G g))) E.y (aeval (extend_to_inverse ξ) (chain_polynomial S o ch i b)) := by
  classical
  rcases b with _ | (l | k)
  · simpa [chain_polynomial] using (ratio_bounded_height hA hG hF _ _).mono (grow_gt_id hG _).le
  · simpa [chain_polynomial] using (ratio_bounded_height hA hG hF _ _).mono (grow_gt_id hG _).le
  · by_cases hk : k ∈ S
    · simpa [chain_polynomial, hk] using (hA E _ _ _ (ratio_bounded_height hA hG hF (some k.1, k.2) (some k.1, ch k))
        (ratio_bounded_height hA hG hF (some i.1, ch i) (some i.1, i.2))).2.1
    · have h1 := size_bound_class.inverse_and_integer_relation_preservation.valuation_int_cast hA (hF (none, 0)) 1 (by simp [Nat.one_le_two_pow])
      have h2 : bounded_dependence_with_constant (G (G (G g))) E.y ((1 : ℤ) : E.K) :=
        h1.mono ((grow_gt_id hG _).le.trans (grow_gt_id hG _).le)
      simpa [chain_polynomial, hk] using h2

theorem algebraic_element_satisfies_polynomial (h_closed_bound : size_bound_class.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) {E : alg_indep_data_algebraic_independence_bounding} {g : ℕ}
    {ξ : index_type_with_optional r N → E.K} (hF : E.good_tuple_structure_truncated_gauge_approximation g ξ) (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1))
    (ch : Fin N × Fin (r + 1) → Fin (r + 1)) (i : Fin N × Fin (r + 1))
    (hu0 : aeval (extend_to_inverse ξ) (chain_polynomial S o ch i none) ≠ 0)
    (hmem : (aeval (extend_to_inverse ξ) (chain_polynomial S o ch i none))⁻¹ ∈
      Algebra.adjoin ℚ (Set.range fun b => aeval (extend_to_inverse ξ) (chain_polynomial S o ch i b))) :
    ∃ P : MvPolynomial (evaluation_term_type r N) ℤ, (iterated_factorial_bound G g : E.K) =
      aeval (extend_to_inverse ξ) (chain_polynomial S o ch i none) *
        aeval (fun b => aeval (extend_to_inverse ξ) (chain_polynomial S o ch i b)) P := by
  classical
  set z : evaluation_term_type r N → E.K := fun b => aeval (extend_to_inverse ξ) (chain_polynomial S o ch i b)
  set u := z none
  have hA := h_closed_bound.height_closed_under_ring_ops
  set g₁ := G (G (G g))
  have hgg : g < G g := grow_gt_id hG g
  have hg₁ : G g ≤ g₁ := (grow_gt_id hG _).le.trans (grow_gt_id hG _).le
  have hsize : ∀ b, bounded_dependence_with_constant g₁ E.y (z b) := chain_polynomial_bounded_height hA hG hF.2.2 S o ch i
  have hρ : bounded_dependence_with_constant g₁ E.y u⁻¹ := by
    have := (ratio_bounded_height hA hG hF.2.2 (some i.1, ch i) (some i.1, i.2)).mono (grow_gt_id hG (G (G g))).le
    convert this using 1
    simp [u, z, chain_polynomial]
  let c : Empty → E.K := fun e => e.elim
  have hc : E.good_tuple_structure_truncated_gauge_approximation g₁ c := ⟨hF.1.trans (hgg.le.trans hg₁), by simp, fun e => e.elim⟩
  have hcard : Fintype.card (evaluation_term_type r N) ≤ g₁ := by
    have h1 : Fintype.card (evaluation_term_type r N) = Fintype.card (index_type_with_optional r N) + 1 := by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
    have := hF.2.1
    omega
  have h_factorization : E.good_tuple_structure_truncated_gauge_approximation g₁ z := ⟨hF.1.trans (hgg.le.trans hg₁), hcard, hsize⟩
  have hint : IsIntegral (Algebra.adjoin (gen c) (Set.range z)) u⁻¹ := by
    have hle : Algebra.adjoin ℚ (Set.range z) ≤
        (Algebra.adjoin (gen c) (Set.range z)).restrictScalars ℚ :=
      Algebra.adjoin_le Algebra.subset_adjoin
    have h2 := isIntegral_algebraMap (R := Algebra.adjoin (gen c) (Set.range z)) (A := E.K)
      (x := ⟨u⁻¹, hle hmem⟩)
    exact h2
  obtain ⟨W, h_nat_degree_bound, -, w_continuous_on, hW⟩ := h_closed_bound.to_function_integral E g₁ Empty (evaluation_term_type r N) c z u⁻¹ hc h_factorization hρ hint
  have hbot : gen c = ⊥ := by rw [gen, Set.range_eq_empty, IntermediateField.adjoin_empty]
  have hy : ∀ l, bounded_dependence_with_constant (G g₁) E.y (E.y l) := fun l =>
    ((hA E g (ξ (none, 0)) (ξ (none, 0)) (hF.2.2 _) (hF.2.2 _)).2.2.2.2.1 l).mono (hG.1 (hgg.le.trans hg₁))
  have hτ : Fintype.card E.τ ≤ G g₁ := hF.1.trans (hgg.le.trans (hg₁.trans (grow_gt_id hG _).le))
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ k a, ∃ n : ℤ, (iterated_factorial_bound G g : E.K) * ((W.coeff k).coeff a : E.K) = n := by
    intro k a
    have tau_maps_into_o : ((W.coeff k).coeff a : E.K) ∈ (⊥ : IntermediateField ℚ E.K) := hbot ▸ ((W.coeff k).coeff a).2
    exact clear_denominators_polynomial h_closed_bound hτ hy tau_maps_into_o ((w_continuous_on k).2 a)
  choose field_reduction_and_iterate_bounds h_degree_bound_10 using fun k => clear_denominations_multivariate (W.coeff k) (iterated_factorial_bound G g) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat k)
  set m := W.natDegree
  refine ⟨-(∑ k ∈ Finset.range m, field_reduction_and_iterate_bounds k * X none ^ (m - 1 - k)), ?_⟩
  have hsum : ∑ k ∈ Finset.range (m + 1), aeval z (W.coeff k) * u⁻¹ ^ k = 0 := by
    rw [Polynomial.eval₂_eq_sum_range] at hW
    simpa using hW
  have hmul : ∑ k ∈ Finset.range (m + 1), aeval z (W.coeff k) * u ^ (m - k) = 0 := by
    have := congrArg (· * u ^ m) hsum
    simp only [Finset.sum_mul, zero_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k hk => ?_
    have final_assembly_result : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e : u ^ m = u ^ (m - k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel final_assembly_result]
    have h_eval_ne_zero_9 : u ≠ 0 := hu0
    rw [e, inv_pow]
    field_simp
  have hlast : aeval z (W.coeff m) = 1 := by
    rw [show W.coeff m = 1 from h_nat_degree_bound.coeff_natDegree, map_one]
  rw [Finset.sum_range_succ, hlast, Nat.sub_self, pow_zero, mul_one] at hmul
  simp only [map_neg, map_sum, map_mul, map_pow, aeval_X, h_degree_bound_10]
  have log_height_bound : ∀ k ∈ Finset.range m, u * ((iterated_factorial_bound G g : E.K) * aeval z (W.coeff k) * z none ^ (m - 1 - k)) =
      (iterated_factorial_bound G g : E.K) * (aeval z (W.coeff k) * u ^ (m - k)) := by
    intro k hk
    have final_assembly_result : m - k = (m - 1 - k) + 1 := by have := Finset.mem_range.mp hk; omega
    rw [final_assembly_result, pow_succ]
    ring
  rw [mul_neg, Finset.mul_sum, Finset.sum_congr rfl log_height_bound, ← Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range m, aeval z (W.coeff k) * u ^ (m - k) = -1 := by linear_combination hmul
  rw [h1]
  ring

theorem finite_place_aeval_le_one {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (P : MvPolynomial ι ℤ) (v : ι → F) (boolean_component_weight : ∀ b, w (v b) ≤ 1) : w (aeval v P) ≤ 1 := by
  have := MvPolynomial.eval₂_mem (s := (number_theoretic_property_implies_schwarz_lemma.support_poslog_finite_2.valuation_subring_of_finite_place_finite_place_valuation_subrings_and_evaluation_bounds w).toSubring)
    (f := algebraMap ℤ F) (p := P) (v := v) (fun a _ => by rw [eq_intCast]; exact intCast_mem _ _) boolean_component_weight
  exact this

end place_transfer_via_polynomial

open place_transfer_via_polynomial in
theorem base_change_step_bound_holds : step_base_bound := by
  classical
  intro G G' left_kernel_of_one_minus_eps hT E g r N Λ ξ hF H
  have hG := left_kernel_of_one_minus_eps.1
  have h_closed_bound : size_bound_class.entropy_admissibility G := hT.1
  set Z := Finset.univ.filter fun v : index_type_with_optional r N => ξ v ≠ 0 with morphism_evaluation_at_points
  have h_g_dominates : g ≤ G' g := by simpa using iterate_bound_under_domination left_kernel_of_one_minus_eps g (n := 0) (by norm_num)
  refine ⟨∏ v ∈ Z, X v, iterated_factorial_bound G g, ?_, ?_, Nat.factorial_pos _, iterated_bound_dominated left_kernel_of_one_minus_eps g, ?_⟩
  · have hb := bounded_height_number_field_structure.finset_prod_x Z (fun v => (X v : MvPolynomial (index_type_with_optional r N) ℤ)) (g := 1) (fun v _ => poly_variable_degree_bound v)
    refine hb.mono ?_
    have : Z.card ≤ g := (Finset.card_filter_le _ _).trans (by simpa using hF.2.1)
    omega
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun v boolean_component_weight => by simpa [morphism_evaluation_at_points] using boolean_component_weight
  · intro F _ _ x hs hxh w hw hint
    have hxv : ∀ v, ξ v ≠ 0 ↔ x v ≠ 0 := by
      intro v
      constructor
      · intro boolean_component_weight
        rw [map_prod] at hxh
        simpa using Finset.prod_ne_zero_iff.mp hxh v (by simp [morphism_evaluation_at_points, boolean_component_weight])
      · intro hxv boolean_component_weight
        exact hxv (by simpa using hs (X v) (by simpa using boolean_component_weight))
    obtain ⟨o, ho, hxo, hl⟩ := hint
    by_contra hno
    push_neg at hno
    have nonzero_on_nonempty : ∀ k : Fin N × Fin (r + 1), Λ k.2 = ∅ → x (some k.1, k.2) ≠ 0 →
        ∃ l, w (x (some k.1, k.2)) < w (x (some k.1, l)) := by
      intro k hk kernel_nonzero
      by_contra h
      push_neg at h
      exact hno k.1 ⟨k.2, hk, kernel_nonzero, h⟩
    choose! ch hch using nonzero_on_nonempty
    have h_inr_eq_one : ξ (none, o) ≠ 0 := (hxv _).2 hxo
    set S := active_index_set Λ ξ with hS
    have filtered_set_2 : ∀ k ∈ S, Λ k.2 = ∅ ∧ x (some k.1, k.2) ≠ 0 := fun k hk => ⟨hk.1, (hxv _).1 hk.2⟩
    have hpos : ∀ a : F, a ≠ 0 → 0 < w a := fun a ha =>
      lt_of_le_of_ne (apply_nonneg w _) (Ne.symm ((map_ne_zero w).mpr ha))
    have h_aeval_ne_zero_15 : ∀ k ∈ S, x (some k.1, ch k) ≠ 0 := by
      intro k hk h0
      have := hch k (filtered_set_2 k hk).1 (filtered_set_2 k hk).2
      rw [h0, map_zero] at this
      exact absurd this (not_lt.mpr (apply_nonneg w _))
    have h_pred_trace_2 : ∀ k ∈ S, ξ (some k.1, ch k) ≠ 0 := fun k hk => (hxv _).2 (h_aeval_ne_zero_15 k hk)
    obtain ⟨j₀, orthogonal_pair_l, h_basic_proj, h_t0_bound, -⟩ := H ⊤ (fun _ => trivial) ⟨o, ho, h_inr_eq_one, fun _ => trivial⟩
    set T := Finset.univ.filter fun k => k ∈ S with hT
    have type_nonempty : T.Nonempty := ⟨(j₀, orthogonal_pair_l), by simp [hT, hS, active_index_set, h_basic_proj, h_t0_bound]⟩
    obtain ⟨i, h_mem_subring, hmax⟩ :=
      T.exists_max_image (fun k => w (x (some k.1, k.2) / x (some k.1, ch k))) type_nonempty
    have hi : i ∈ S := by simpa [hT] using h_mem_subring
    have hmem := inverse_in_adjoin_integral_element Λ ξ H ho h_inr_eq_one hi h_pred_trace_2
    have hu0 : aeval (extend_to_inverse ξ) (chain_polynomial S o ch i none) ≠ 0 := by
      simpa [chain_polynomial] using ⟨hi.2, h_pred_trace_2 i hi⟩
    obtain ⟨P, hP⟩ := algebraic_element_satisfies_polynomial h_closed_bound hG hF S o ch i hu0 hmem
    set Q : MvPolynomial (evaluation_term_type r N) ℤ := C ((iterated_factorial_bound G g : ℕ) : ℤ) - X none * P with q_zero_eq
    have hQ : aeval (extend_to_inverse ξ) (bind₁ (chain_polynomial S o ch i) Q) = 0 := by
      rw [aeval_bind₁]
      simp only [q_zero_eq, map_sub, map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast, Int.cast_natCast, map_natCast]
      rw [← hP, sub_self]
    have hQx := approximation_preserved_under_inverse_extension hs hxv _ hQ
    rw [aeval_bind₁] at hQx
    simp only [q_zero_eq, map_sub, map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast, Int.cast_natCast, map_natCast,
      sub_eq_zero] at hQx
    set z' : evaluation_term_type r N → F := fun b => aeval (extend_to_inverse x) (chain_polynomial S o ch i b) with hz'
    have hxi : x (some i.1, i.2) ≠ 0 := (filtered_set_2 i hi).2
    have x_ne_zero_x : x (some i.1, ch i) ≠ 0 := h_aeval_ne_zero_15 i hi
    have product_lt_exp : w (z' none) < 1 := by
      have e : z' none = x (some i.1, i.2) / x (some i.1, ch i) := by simp [hz', chain_polynomial, div_eq_mul_inv]
      rw [e, map_div₀]
      exact (div_lt_one (hpos _ x_ne_zero_x)).mpr (hch i (filtered_set_2 i hi).1 hxi)
    have coordinate_satisfies_H : ∀ b, w (z' b) ≤ 1 := by
      rintro (_ | (l | k))
      · exact product_lt_exp.le
      · have e : z' (some (.inl l)) = x (none, l) / x (none, o) := by simp [hz', chain_polynomial, div_eq_mul_inv]
        rw [e, map_div₀]
        exact div_le_one_of_le₀ (hl l) (apply_nonneg w _)
      · by_cases hk : k ∈ S
        · have e : z' (some (.inr k)) =
              (x (some k.1, k.2) / x (some k.1, ch k)) / (x (some i.1, i.2) / x (some i.1, ch i)) := by
            simp only [hz', chain_polynomial, if_pos hk, map_mul, aeval_ratio_variable]
            field_simp
          rw [e, map_div₀]
          exact div_le_one_of_le₀ (hmax k (by simpa [hT] using hk)) (apply_nonneg w _)
        · simp [hz', chain_polynomial, hk]
    have h_subset_span := finite_place_aeval_le_one w P z' coordinate_satisfies_H
    have hlt : w (iterated_factorial_bound G g : F) < 1 := by
      rw [hQx, map_mul]
      exact (mul_le_of_le_one_right (apply_nonneg w _) h_subset_span).trans_lt product_lt_exp
    rw [hw] at hlt
    exact lt_irrefl _ hlt

end valuation_height_bounds_4.derivation_height_main
