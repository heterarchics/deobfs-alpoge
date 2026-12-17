import Proofs.poly_height_bounds_2
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace hilbert_function_degree_bounds.B
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.height_bound_framework_2 bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain Z
open bounded_height_framework_2.V (pointed_stalk_hom)
open Fintype (card)
namespace Z
theorem algebraic_dependence_singleton {τ A : Type} [CommRing A] (t : τ → A) (i : τ) : bounded_dependence_with_constant 2 t (t i) :=
  ⟨X none - X (some i), sub_ne_zero.2 (X_injective.ne (by simp)), height_of_sub (height_of_variable_algebraic_adjoin_dependence _) (height_of_variable_algebraic_adjoin_dependence _), by simp⟩
theorem algebraic_dependence_ring_hom_map {τ A B : Type} [Finite τ] [CommRing A] [CommRing B] (f : A →+* B) {g} {t : τ → A} {a} (h : bounded_dependence_with_constant g t a) :
    bounded_dependence_with_constant g (f ∘ t) (f a) := let ⟨H, a, b, c⟩ := h; ⟨H, a, b, by rw [← option_elim_composition, ← eval_analytic_at, c, map_zero]⟩
variable {F K ι π : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Fintype ι] [Fintype π] {S : Finset ι} {g G : ℕ}
theorem lift (x₀ : ι ⊕ π → F) (ρ : ι → MvPolynomial (Option S) ℤ)
    (r : ∀ i, aeval (fun o : Option S => o.elim (x₀ (.inl i)) fun t : S => x₀ (.inl t)) (ρ i) = 0)
    (d : ∀ i, aeval (fun o : Option S => o.elim (x₀ (.inl i)) fun t : S => x₀ (.inl t)) (pderiv none (ρ i)) ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (x : ι ⊕ π → K) (z : pointed_stalk_hom K F), local_chart_data_spectral_sl2_analytic z ∧ (∀ i, x i ∈ z.A ∧ z.val (x i) = x₀ i) ∧
      (∀ i ∉ S, aeval (fun o : Option S => o.elim (x (.inl i)) fun t : S => x (.inl t)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ (x ∘ Sum.map (Subtype.val : S → ι) id) := by
  classical
  have pointwise_subset_of_family_eq : ∀ (p : Empty → F) (f : Option S → ι ⊕ π) P, subst p (rename (.inr ∘ f) P) = aeval (fun o => X (f o)) P :=
    fun p f P => aeval_rename _ _ _
  obtain ⟨K, _, inst, x, z, lc, -, v, s, i, -⟩ := is_hilbert_function_degree_bounds_4 ℚ F Empty (ι ⊕ π) ⟨⊤, (Rat.castHom F).comp (Subring.subtype _)⟩ Empty.elim
    (S.disjSum Finset.univ) (Sum.elim (fun i => rename (.inr ∘ fun o : Option S => .inl (o.elim i Subtype.val)) (ρ i)) 0) x₀
    (fun k => k.elim) Subfield.closure_univ (by
      refine ⟨?_, fun v p q => funext fun i => if m : i ∈ S.disjSum Finset.univ then p i m else ?_⟩
      · rintro (i | i) m
        · simp only [Sum.elim_inl, pointwise_subset_of_family_eq, aeval_compose_map]
          exact (congrArg (aeval · (ρ i)) (option_elim_composition (x₀ ∘ .inl) i Subtype.val)).trans (r i)
        · simp at m
      · rcases i with i | i
        · have := q _ m
          simp only [Sum.elim_inl, pointwise_subset_of_family_eq] at this
          exact etale_away_jacobian_determinant S x₀ v i _ (d i) p this
        · simp at m)
  have := algebraRat.charZero K
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  refine ⟨K, _, this, x, z, lc, v, fun i m => ?_, i.comp (fun t : S ⊕ π => ⟨Sum.map Subtype.val id t, by rcases t with t | t <;> simp⟩)
    fun _ _ h => Subtype.val_injective.sumMap Function.injective_id (congrArg Subtype.val h)⟩
  have := s (.inl i) (by simpa using m)
  simp only [Sum.elim_inl, aeval_rename] at this
  exact (congrArg (aeval · (ρ i)) (option_elim_composition (x ∘ .inl) i Subtype.val)).symm.trans this
theorem dependent_element_in_valuation_ring {x : ι → K} {x₀ : ι → F} {z : pointed_stalk_hom K F} (lc : local_chart_data_spectral_sl2_analytic z) (v : ∀ i, x i ∈ z.A ∧ z.val (x i) = x₀ i) {ε : π → ι}
    (automorphic_form_data : smooth_nonvanishing_theta_structure G (x ∘ ε) x) (e : ¬ has_small_degree_annihilator (T 8 G) (x₀ ∘ ε)) {a} (h : bounded_rational_expression G x a) : a ∈ z.A := by
  obtain ⟨p, q, -, bilinear_pair_product_sum, n, o⟩ := h
  let x' : ι → z.A := fun i => ⟨x i, (v i).1⟩
  have A_j_le_F : ∀ P : MvPolynomial ι ℤ, ((aeval x' P : z.A) : K) = aeval x P := fun P => eval_analytic_at z.A.subtype x' P
  have family_restrict_to_inl : ∀ a : z.A, z.val a = z.φ a := fun a => dif_pos a.2
  obtain ⟨μ, m0, lower_half_digit, membership_predicate_from_set_family⟩ := adjoin_algebraic_of_algebraically_independent K _ _ G _ x (aeval x q) automorphic_form_data ⟨q, 1, bilinear_pair_product_sum, box_power, by simp, by simp⟩
  rw [← inv_mul_cancel_left₀ n a, o, ← A_j_le_F p]
  rw [← A_j_le_F q] at n membership_predicate_from_set_family ⊢
  refine mul_mem (lc _ (aeval x' q).2 fun h => e ?_) (aeval x' p).2
  obtain ⟨j, ring_int_embedding, index_encoding⟩ := ring_hom_vanishing_coefficient z.φ (t := x' ∘ ε) m0 n membership_predicate_from_set_family ((family_restrict_to_inl _).symm.trans h)
  exact ⟨_, ring_int_embedding, height_of_coeff_via_option_equiv lower_half_digit j, by rwa [show x₀ ∘ ε = z.φ ∘ x' ∘ ε from funext fun t => (v _).2.symm.trans (family_restrict_to_inl (x' _))]⟩
theorem push {L : Type} [Field L] (φ : K →+* L) (z : pointed_stalk_hom K F) : ∃ z' : pointed_stalk_hom L F, ∀ a ∈ z.A, φ a ∈ z'.A ∧ z'.val (φ a) = z.val a := by
  refine ⟨⟨z.A.map φ, z.φ.comp (z.A.equivMapOfInjective φ φ.injective).symm.toRingHom⟩, fun a m => ⟨⟨a, m, rfl⟩, ?_⟩⟩
  unfold pointed_stalk_hom.val
  rw [dif_pos ⟨a, m, rfl⟩, dif_pos m]
  exact congrArg z.φ ((z.A.equivMapOfInjective φ φ.injective).symm_apply_apply ⟨a, m⟩)
theorem fg_implies_finite_span {x : ι ⊕ π → K} (i : AlgebraicIndependent ℚ (x ∘ Sum.map (Subtype.val : S → ι) id)) (c : 2 * (card ι + card π) ≤ g) (l : 2 ≤ g)
    (A : ∀ i, bounded_dependence_with_constant g (fun t : S => x (.inl t)) (x (.inl i))) : smooth_nonvanishing_theta_structure g (x ∘ Sum.map (Subtype.val : S → ι) id) x := by
  have : card S ≤ card ι := Fintype.card_le_of_injective _ Subtype.val_injective
  refine ⟨i, by rw [Fintype.card_sum, Fintype.card_sum]; omega, ?_⟩
  rintro (i | p)
  · obtain ⟨H, a, b, c⟩ := A i
    exact precompose_injective (f := Option.map .inl) (Option.map_injective Sum.inl_injective)
      ⟨H, a, b, .trans (congrArg (aeval · H) (funext (by rintro (_ | _) <;> rfl))) c⟩ le_rfl
  · exact monotone_upper_algebraic_adjoin_dependence (algebraic_dependence_singleton (x ∘ Sum.map (Subtype.val : S → ι) id) (.inr p)) l
end Z
theorem single_element_approximation_implies_adjoin_divisibility (small_norm_equiv : single_element_polynomial_approximation_polynomial_vanishing_height_bounds) : exists_reduction_family := by
  intro F ι π _ _ _ _ c S y k G hk hG a e
  classical
  have khatri_rao_transpose := shifted_iterate_le_self 2 k
  have block_count_from_fintype : 65536 ≤ T 2 k := shifted_iterate_satisfies_predicate 2 k
  choose ρ b r d using fun i => small_norm_equiv F S _ (c i) k (fun h => e (precompose_injective Sum.inl_injective h (T_lower_bound_via_x 10))) (a i)
  obtain ⟨K, _, _, x, z, lc, v, s, i⟩ := lift (Sum.elim c y) ρ r d
  have E : ∀ {A : Type} (x : ι ⊕ π → A), Sum.elim (fun t : S => (x ∘ .inl) t) (x ∘ .inr) = x ∘ Sum.map (Subtype.val : S → ι) id :=
    fun x => funext (by rintro (_ | _) <;> rfl)
  have h2 : 2 ^ k ≤ T 1 k := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have A : ∀ i, bounded_dependence_with_constant (T 2 k) (fun t : S => x (.inl t)) (x (.inl i)) := fun i => if m : i ∈ S then
    monotone_upper_algebraic_adjoin_dependence (algebraic_dependence_singleton (fun t : S => x (.inl t)) ⟨i, m⟩) (by omega) else ⟨ρ i, fun o => d i (by simp [o]),
      monotone_in_degree_log_derivative_valuation_pairs_2 (b i) (T_inequality_via_sum_indices 1 1 (Le.mul (j := 0) (.le_of_le_R h2) (.le_of_le_R (shifted_iterate_le_self 1 k)))), s i m⟩
  obtain ⟨L, _, _, _, φ, -⟩ := orbit_set_is_closed K
  obtain ⟨z', hz⟩ := push φ z
  have mem_zero_locus_iff := fun i => (hz _ (v i).1).2.trans (v i).2
  refine ⟨⟨L, (φ ∘ x) ∘ .inl, (φ ∘ x) ∘ .inr, z', ?_, fun i => algebraic_dependence_ring_hom_map φ (A i),
    ⟨fun i => mem_zero_locus_iff (.inl i), fun p => mem_zero_locus_iff (.inr p)⟩, ?_⟩⟩ <;> rw [Sum.elim_comp_inl_inr]
  · rw [E]
    exact fg_implies_finite_span (algebraic_independence_preserved_under_hom φ i) (by omega) (by omega) fun i => algebraic_dependence_ring_hom_map φ (A i)
  · rintro a ⟨p, q, bp, bilinear_pair_product_sum, n, o⟩
    rw [← eval_analytic_at, ← eval_analytic_at] at o
    rw [← eval_analytic_at] at n
    rw [← inv_mul_cancel_left₀ n a, o, ← map_inv₀, ← map_mul]
    rw [map_ne_zero] at n
    exact (hz _ (dependent_element_in_valuation_ring lc v (fg_implies_finite_span i (by omega) (by omega) fun i => monotone_upper_algebraic_adjoin_dependence (A i) hG)
      (fun h => e (monotone_upper_algebraic_adjoin_dependence ((E (Sum.elim c y)).symm ▸ h :) (shifted_iterate_monotone (by omega) le_rfl))) ⟨p, q, bp, bilinear_pair_product_sum, n, mul_inv_cancel_left₀ n _⟩)).1

end hilbert_function_degree_bounds.B
