import Proofs.algebraic_transfer_localization
import Proofs.ackermann_valuation_transfer

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace fast_growing_bounds_algebraic.C.bounded_by_s_class
open Matrix MvPolynomial K K.P tower_exp_and_integral_bounds
variable {c : Sc} {τ τ' ι U U' : Type} [Fintype τ] [Fintype τ'] [CommRing U] [CommRing U'] {υ : τ → U} {a b : U} {i j k R : ℕ}

attribute [local irreducible] nat_poly_bound_growth_bound_predicates
omit [Fintype τ] in
theorem imaginary_part_posSemidef_bound {f : MvPolynomial τ ℤ} (p : analytic_path_structure R f) (l : 2 ≤ R) (t : τ) : analytic_path_structure (nat_poly_bound_growth_bound_predicates^[4] R) (pderiv t f) := by
  classical
  refine ⟨le_trans (Finset.sup_le fun m h => le_trans ?_ (le_totalDegree (s := m + Finsupp.single t 1)
    (mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv f m ▸ mem_support_iff.1 h))))) (p.1.trans (R_le_iterated_F 4 _)), fun m => ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]
    exact Nat.le_add_right _ _
  rw [coeff_pderiv]
  by_cases o : m + Finsupp.single t 1 ∈ f.support
  · have := (monomial_le_degreeOf t o).trans ((degreeOf_le_totalDegree f t).trans p.1)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    exact set_closed_under_mul_representation_galois_scaled_hom (p.2 _) (alpha_k_is_integer (K := ℤ) (c := m t + 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega)) l
  · rw [notMem_support_iff.1 o, zero_mul]; exact zero_bounded_tower_exp_and_integral_bounds ((by omega : 1 ≤ R).trans (R_le_iterated_F 4 _))
class OpSubgroupStructure (c : Sc) (υ : τ → U) (a : U) (j : outParam ℕ) : Prop where
  n : Fintype.card τ ≤ c.tower_10_pow_100 j
  h : ∃ f : MvPolynomial τ ℤ, analytic_path_structure (c.tower_10_pow_100 j) f ∧ a = aeval υ f
namespace OpSubgroupStructure
theorem up (h : OpSubgroupStructure c υ a i) (l : i ≤ j := by omega) : OpSubgroupStructure c υ a j := ⟨h.n.trans (c.up l), h.h.imp fun _ q => ⟨mv_poly_height_bound_mono q.1 (c.up l), q.2⟩⟩
theorem of_exists_and_bound (k : ℕ) [h : OpSubgroupStructure c υ a j] (l : j ≤ k := by decide) : OpSubgroupStructure c υ a k := h.up l
theorem projection_2 [h : sc_reaches_class c (Fintype.card τ) k] (t : τ) : OpSubgroupStructure c υ (υ t) k := ⟨h.le, X t, variable_satisfies (iterate_R_ge_two (c.f_preserves_bound k)) t, (aeval_X _ _).symm⟩
section
variable [sc_reaches_class c (Fintype.card τ) k]
instance int {z : ℤ} [h : sc_reaches_class c z.natAbs i] : OpSubgroupStructure c υ (z : U) (max k i) := ⟨count_in_set c _ _, C z, constant_polynomial_valuation (alpha_k_is_integer (K := ℤ)
  ((Int.natCast_natAbs z).ge.trans (Int.ofNat_le.2 (count_in_set c _ _))) (iterate_R_ge_two (c.f_preserves_bound _))), by simp⟩
instance lift_compat_map_eq {n : ℕ} [h : sc_reaches_class c n i] : OpSubgroupStructure c υ (n : U) (max k i) := Int.cast_natCast (R := U) n ▸ int (z := n) (h := h)
instance integrable_zero_2 : OpSubgroupStructure c υ (0 : U) (max k 0) := Nat.cast_zero (R := U) ▸ lift_compat_map_eq (h := ⟨Nat.zero_le _⟩)
instance one_2 : OpSubgroupStructure c υ (1 : U) (max k 0) := Nat.cast_one (R := U) ▸ lift_compat_map_eq (h := ⟨iterate_R_ge_two c.tower_one_lower_bound⟩)
instance iterated_power_tower_bounded_height_finiteness : OpSubgroupStructure c υ (2 : U) (max k 0) := lift_compat_map_eq (n := 2) (h := ⟨iterate_R_ge_two c.tower_one_lower_bound⟩)
variable {t : Finset ι} {f : ι → U} [sc_reaches_class c t.card i]
theorem height_sum_le_bounded_arithmetic_instances_3 (h : ∀ x ∈ t, OpSubgroupStructure c υ (f x) j) : OpSubgroupStructure c υ (∑ x ∈ t, f x) (max k (max i j) + 1) := by
  choose! g p e using fun x q => ((h x q).up (j := max k (max i j))).h
  exact ⟨count_in_set c _ _, ∑ x ∈ t, g x, mv_poly_height_bound_mono (valuation_finsum (count_in_set c _ _) p) (c.approx_star _ 4), by rw [map_sum]; exact Finset.sum_congr rfl e⟩
theorem height_prod_le (h : ∀ x ∈ t, OpSubgroupStructure c υ (f x) j) : OpSubgroupStructure c υ (∏ x ∈ t, f x) (max k (max i j) + 1) := by
  choose! g p e using fun x q => ((h x q).up (j := max k (max i j))).h
  exact ⟨count_in_set c _ _, ∏ x ∈ t, g x, mv_poly_height_bound_mono (product_card_bound_analytic_combinatorics (count_in_set c _ _) (count_in_set c _ _) p) (c.approx_star _ 8), by rw [map_prod]; exact Finset.prod_congr rfl e⟩
instance [h : ∀ x, OpSubgroupStructure c υ (f x) j] : OpSubgroupStructure c υ (∑ x ∈ t, f x) (max k (max i j) + 1) := height_sum_le_bounded_arithmetic_instances_3 fun x _ => h x
instance [h : ∀ x, OpSubgroupStructure c υ (f x) j] : OpSubgroupStructure c υ (∏ x ∈ t, f x) (max k (max i j) + 1) := height_prod_le fun x _ => h x
end
section
variable [h : OpSubgroupStructure c υ a i] [h' : OpSubgroupStructure c υ b j]
instance ite_bound {p : Prop} {_ : Decidable p} : OpSubgroupStructure c υ (if p then a else b) (max i j) := by split_ifs; exacts [h.up, h'.up]
instance add : OpSubgroupStructure c υ (a + b) (max i j + 1) := by
  have : sc_reaches_class c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : OpSubgroupStructure c υ (∑ x : Bool, if x then a else b) _).up
instance mul : OpSubgroupStructure c υ (a * b) (max i j + 1) := by
  have : sc_reaches_class c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : OpSubgroupStructure c υ (∏ x : Bool, if x then a else b) _).up
omit h' in
instance neg_2 : OpSubgroupStructure c υ (-a) (i + 1) := by
  have : sc_reaches_class c (Fintype.card τ) i := ⟨h.n⟩
  have : sc_reaches_class c (-1 : ℤ).natAbs 0 := ⟨iterate_R_ge_two c.tower_one_lower_bound (k := 1)⟩
  simpa using (inferInstance : OpSubgroupStructure c υ ((-1 : ℤ) * a) _).up
omit h' in
instance pow {n : ℕ} [sc_reaches_class c n j] : OpSubgroupStructure c υ (a ^ n) (max i j + 1) := by
  have : sc_reaches_class c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : OpSubgroupStructure c υ (∏ _ ∈ Finset.range n, a) _).up
instance sub_2 : OpSubgroupStructure c υ (a - b) (max i (j + 1) + 1) := (sub_eq_add_neg a b).symm ▸ inferInstance
end
section
variable [sc_reaches_class c (Fintype.card τ) k] {n : ℕ} [sc_reaches_class c n i] {M : Matrix (Fin n) (Fin n) U} [h : ∀ p q, OpSubgroupStructure c υ (M p q) j]
instance det : OpSubgroupStructure c υ M.det (max k (max i j) + 3) := by
  have : sc_reaches_class c (Fintype.card (Equiv.Perm (Fin n))) (i + 1) := sc_reaches_class.congr_pred Fintype.card_perm
  have (e : ℤˣ) : sc_reaches_class c (e : ℤ).natAbs 0 := ⟨(Int.units_natAbs e).trans_le (iterate_R_ge_two c.tower_one_lower_bound)⟩
  rw [det_apply']
  exact up inferInstance
instance val_adjugate {p q} : OpSubgroupStructure c υ (M.adjugate p q) (max k (max i j) + 3) := by
  have (u v : Fin n) : OpSubgroupStructure c υ (M.updateRow q (Pi.single p 1) u v) (max k j) := by
    rw [updateRow_apply, Pi.single_apply]; exact up inferInstance
  rw [adjugate_apply]
  exact up inferInstance
end
variable {x : τ' → U'} {a' : U'} (ψ : U' →+* U) [n : sc_reaches_class c (Fintype.card τ) j] (h : OpSubgroupStructure c x a' j) (h' : ∀ t, OpSubgroupStructure c υ (ψ (x t)) j)
include h h'
theorem ev : OpSubgroupStructure c υ (ψ a') (j + 1) := by
  obtain ⟨f, p, rfl⟩ := h.h
  choose g q e using fun t => (h' t).h
  refine ⟨count_in_set c _ _, bind₁ g f, mv_poly_height_bound_mono (valuation_bind n.le h.n (iterate_R_ge_two (c.f_preserves_bound j)) q p) (c.approx_star _ 28), ?_⟩
  rw [aeval_bind₁, ← funext e]
  exact comp_aeval_apply x ψ.toIntAlgHom f
theorem shift_deriv (d : Derivation ℤ U U) (hd : ∀ t, OpSubgroupStructure c υ (d (ψ (x t))) j) : OpSubgroupStructure c υ (d (ψ a')) (j + 4) := by
  classical
  obtain ⟨f, p, rfl⟩ := h.h
  have e (f : MvPolynomial τ' ℤ) : d (ψ (aeval x f)) = ∑ t, ψ (aeval x (pderiv t f)) * d (ψ (x t)) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q u v => simp only [map_add, u, v, add_mul, Finset.sum_add_distrib]
    | mul_X p i u =>
      simp only [map_mul, map_add, aeval_X, Derivation.leibniz, u, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
        mul_assoc, pderiv_X, Pi.single_apply]
      simp [apply_ite]
  have (t : τ') : OpSubgroupStructure c υ (ψ (aeval x (pderiv t f))) (j + 1 + 1) := ev ψ (n := ⟨count_in_set c _ _⟩) ⟨h.n.trans c.up, _,
    mv_poly_height_bound_mono (imaginary_part_posSemidef_bound p (iterate_R_ge_two (c.f_preserves_bound j)) t) (c.approx_star _ 4), rfl⟩ fun t => (h' t).up
  have : sc_reaches_class c (Fintype.card τ') j := ⟨h.n⟩
  rw [e]
  exact up inferInstance
omit n h h'
theorem weight_function_sieve_bilinear_intersection_axioms [n : sc_reaches_class c (Fintype.card τ) j] [sc_reaches_class c R 0] {f : MvPolynomial τ ℤ} (h : spectral_gap_data R f) : OpSubgroupStructure c υ (aeval υ f) j :=
  ⟨n.le, f, ⟨h.1.trans (count_in_set c _ _), fun m => alpha_k_is_integer (K := ℤ) ((h.2 m).trans (Int.ofNat_le.2 (count_in_set c _ _))) (iterate_R_ge_two (c.f_preserves_bound _))⟩, rfl⟩
theorem submodule_of_sub (h : OpSubgroupStructure c υ a j) : bounded_by_iterated (c.tower_10_pow_100 (j + 1)) υ a := h.h.imp fun f q => ⟨⟨q.1.1.trans c.up, fun m => by
  have := (holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (algebraic_element_preserved_forward (Int.castRingHom ℂ) (q.1.2 m))).1
  rw [eq_intCast, Complex.norm_intCast] at this
  exact le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (count_in_set c (c.tower_10_pow_100 j + 1) _))⟩, q.2⟩
theorem toC (h : OpSubgroupStructure c υ a j) : ∃ f : MvPolynomial τ ℂ, analytic_path_structure (c.tower_10_pow_100 j) f ∧ ∀ ψ : U →+* ℂ, ψ a = eval (ψ ∘ υ) f := by
  obtain ⟨f, p, rfl⟩ := h.h
  exact ⟨f.map (Int.castRingHom ℂ), ⟨(Finset.sup_mono (support_map_subset _ _)).trans p.1, fun m => by
    rw [coeff_map]; exact algebraic_element_preserved_forward _ (p.2 m)⟩, fun ψ => (comp_aeval_apply υ ψ.toIntAlgHom f).trans (eval₂_eq_eval_map _ _ _)⟩
end OpSubgroupStructure

theorem scaled_product_sum (witt_ideal : lie_ideal_nerette_bound) {α : Type} [derivation_basis_structure ℂ α] (g : growth_param_conditions R) (n : to_lex_ordering ℂ α ≤ R) (n' : Fintype.card τ ≤ R) {S : α × (τ → ℂ) → Prop} (h : complex_invariance R S)
    {a : α} {b : MvPolynomial τ ℂ} (index_three : b ≠ 0) (hb : ∀ x, eval x b ≠ 0 → S (a, x)) :
    ∃ x : τ → ℕ, (∀ t, x t ≤ A 4 R) ∧ S (a, Nat.cast ∘ x) := by
  classical
  by_contra! o
  have e := ((witt_ideal α τ R (¬S ·) a g n n' fun _ _ _ _ e k u => k (h _ _ _ _ (equiv_symm_derivation_property_equivalence e) u)).2 _ (Set.mem_insert _ _)).1
  refine index_three ((Ideal.span_le (I := ⊥)).2 (fun f q => eq_zero_of_eval_zero_at_prod_finset f
    (fun _ => (Finset.range (A 4 R + 1)).image Nat.cast) (fun t => ?_) fun x u => ?_) (e.le fun x u => by_contra fun v => u (hb x v)))
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree f t).trans q.2)
  · choose y v w using fun t => Finset.mem_image.1 (u t)
    obtain rfl : Nat.cast ∘ y = x := funext w
    exact q.1 _ (o y fun t => Finset.mem_range_succ_iff.1 (v t))
theorem localization_away_preserves_condition (witt_ideal : lie_ideal_nerette_bound) (g : growth_param_conditions R) (h : valuation_subring_compatibility_p_adic_valuation_galois_3 R υ) {e : U} (he : IsIdempotentElem e) :
    valuation_subring_compatibility_p_adic_valuation_galois_3 (A 20 R) (algebraMap U (Localization.Away e) ∘ υ) := by
  classical
  obtain ⟨n, top, col_dot_symm⟩ := h
  have l := bound_A_monotone 10 R
  refine ⟨n.trans (bound_A_monotone _ _), by
    rw [Set.range_comp, ← RingHom.map_closure, top, ← RingHom.range_eq_map, RingHom.range_eq_top]
    exact IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem e he, ?_⟩
  obtain ⟨H, rfl⟩ : ∃ H : MvPolynomial τ ℤ, aeval υ H = e := (Subring.closure_le (t := (aeval (R := ℤ) υ).toRingHom.range)).2
    (Set.range_subset_iff.2 fun t => ⟨X t, aeval_X _ _⟩) (top.ge trivial)
  have v (x : U →+* ℂ) : aeval (x ∘ υ) (H.map (algebraMap ℤ ℂ)) = x (aeval υ H) :=
    (aeval_map_algebraMap ℂ _ _).trans (comp_aeval_apply υ x.toIntAlgHom H).symm
  generalize H.map (algebraMap ℤ ℂ) = G, aeval υ H = e at v he ⊢
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z : (τ → ℂ) → Prop, Z = fun ξ => ∃ x : U →+* ℂ, ξ = x ∘ υ := ⟨_, rfl⟩
  have centralizing_element_in_base_change : complex_invariance (A 10 R) fun p : Unit × (τ → ℂ) => Z p.2 := by
    have : sc_reaches_class (sc_from_ack_two g) (Fintype.card τ) 0 := ⟨n⟩
    have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two g) (one_point_weighted_sum_probabilistic_independence_bounds ▸ col_dot_symm : complex_invariance R Z)).comp
    exact bounded_equivalence_monotone (sc_from_ack_two g) 10
  subst one_point_weighted_sum_probabilistic_independence_bounds
  rintro _ _ _ ξ E ⟨y, rfl⟩
  let x := y.comp (algebraMap U _)
  have x1 : x e = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit ((IsLocalization.Away.algebraMap_isUnit e).map y)).1 (he.map x)
  obtain ⟨x', rfl⟩ := approx_relation_monotone_approximation_and_algebraic_transfer col_dot_symm (bound_A_monotone 20 R) _ _ _ _ E ⟨x, rfl⟩
  have := RingHom.ker_isPrime (aeval (R := ℂ) (x ∘ υ))
  obtain ⟨q, q_bracket_bound, pm_identity⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal ℂ {ξ | ∃ x : U →+* ℂ, ξ = x ∘ υ})
    (J := RingHom.ker (aeval (R := ℂ) (x ∘ υ))) fun f u => u _ ⟨x, rfl⟩
  have z := approx_relation_monotone_approximation_and_algebraic_transfer (zero_locus_finiteness_bound ((g.trans l).trans (bound_A_monotone 9 _)) ((n.trans l).trans (bound_A_monotone 9 _)) (((witt_ideal Unit τ _ _ () (g.trans l) (Nat.zero_le _)
    (n.trans l) centralizing_element_in_base_change).2 q (.inr q_bracket_bound)).2 (·.elim))) (le_refl (A 20 R)) _ _ _ _ E pm_identity
  have c0_prime_bound : x' e = 1 := by
    refine ((q_bracket_bound.1.1.mem_or_mem (q_bracket_bound.1.2 (show G * (G - 1) ∈ _ from ?_))).elim (fun u => absurd ((v x).symm.trans (pm_identity u)) (by simp [x1]))
      fun u => by simpa only [map_sub, map_one, v, sub_eq_zero] using z _ u)
    rintro _ ⟨w, rfl⟩
    rw [map_mul, map_sub, map_one, v, mul_sub, mul_one, ← map_mul, he, sub_self]
  exact ⟨IsLocalization.Away.lift e (c0_prime_bound ▸ isUnit_one), funext fun t => (IsLocalization.Away.lift_eq _ _ _).symm⟩

end fast_growing_bounds_algebraic.C.bounded_by_s_class
