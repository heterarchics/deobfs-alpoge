import Proofs.bounded_integral_element_2
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.approximation_integrality
open Finset
open Module (finrank)

variable {A B E : ℝ} {x y : ℂ} {κ κ' : Type}
theorem denominable_element.mul (h : denominable_element A x) (k : denominable_element B y) : denominable_element (A * B) (x * y) := by
  obtain ⟨d, d0, d1, d2⟩ := h
  obtain ⟨e, e0, e1, e2⟩ := k
  exact ⟨d * e, mul_ne_zero d0 e0, d1.mul e1, mul_mul_mul_comm d x e y ▸ d2.mul e2⟩
theorem denominable_element.add (h : denominable_element A x) (k : denominable_element B y) : denominable_element (A * B * 2) (x + y) := by
  obtain ⟨d, d0, d1, d2⟩ := h
  obtain ⟨e, e0, e1, e2⟩ := k
  refine ⟨d * e, mul_ne_zero d0 e0, (d1.mul e1).mono (by linarith [(d1.mul e1).q_nonneg]), ?_⟩
  convert (d2.mul e1).add (d1.mul e2) using 1 <;> ring
theorem denominable_element.action_preserves_membership (h : denominable_element A x) : denominable_element A x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | x0
  · rwa [inv_zero]
  obtain ⟨d, d0, d1, d2⟩ := h
  exact ⟨d * x, mul_ne_zero d0 x0, d2, by rwa [mul_inv_cancel_right₀ x0]⟩
theorem denominable_element.integrality_transfer_through_injective_map (h : denominable_element A x) : IsIntegral ℚ x := by
  obtain ⟨d, d0, d1, d2⟩ := h
  exact inv_mul_cancel_left₀ d0 x ▸ (d1.1.tower_top (A := ℚ)).inv.mul d2.1.tower_top
theorem nat_cast_p_adic_norm_le_one (h : 2 ≤ E) (c : ℕ) : (c : ℝ) ≤ E ^ c :=
  (by exact_mod_cast Nat.lt_two_pow_self.le : _ ≤ (2 : ℝ) ^ _).trans (by gcongr)
theorem Z.int (h : 2 ≤ E) (z : ℤ) {c : ℕ} (l : z.natAbs ≤ c) : Z (E ^ c) z := ⟨isIntegral_algebraMap (x := z), fun σ => by
  rw [map_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]; exact (Nat.cast_le.2 l).trans (nat_cast_p_adic_norm_le_one h c)⟩
theorem denominable_element.up (h : 2 ≤ E) {a b : ℕ} (l : a ≤ b) (k : denominable_element (E ^ a) x) : denominable_element (E ^ b) x := k.mono (pow_le_pow_right₀ (by linarith) l)

theorem to_mvpolynomial (g : MvPolynomial κ ℚ) : ∃ c : ℕ, ∀ (E : ℝ) (x : κ → ℂ), 2 ≤ E → (∀ i, denominable_element E (x i)) → denominable_element (E ^ c) (MvPolynomial.aeval x g) := by
  induction g using MvPolynomial.induction_on with
  | C q => exact ⟨q.den + q.num.natAbs, fun E x h _ => ⟨(q.den : ℤ), by simp, .int h _ (Nat.le_add_right _ _), by
      convert Z.int h q.num (Nat.le_add_left _ _)
      rw [MvPolynomial.aeval_C, eq_ratCast]; exact_mod_cast q.den_mul_eq_num⟩⟩
  | add _ _ a b =>
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    exact ⟨a + b + 1, fun E x h k => by
      rw [map_add, pow_succ, pow_add]; exact ((ha E x h k).add (hb E x h k)).mono (by gcongr)⟩
  | mul_X _ i a => exact a.elim fun a ha => ⟨a + 1, fun E x h k => by
      rw [map_mul, MvPolynomial.aeval_X, pow_succ]; exact (ha E x h k).mul (k i)⟩

def lead_condition : Prop := ∀ (B : ℝ) (F : Polynomial ℂ) (a : ℂ), F ≠ 0 → F.eval a = 0 → (∀ j, Z B (F.coeff j)) → denominable_element (2 * B) a

theorem scaling_factor_existence (lead : lead_condition) {P : Polynomial (MvPolynomial κ ℚ)} (m : P.Monic) : ∃ c : ℕ, ∀ (E : ℝ) (x : κ → ℂ) (w : ℂ), 2 ≤ E →
    (∀ i, denominable_element E (x i)) → P.eval₂ (MvPolynomial.aeval x).toRingHom w = 0 → denominable_element (E ^ c) w := by
  choose c hc using fun j => to_mvpolynomial (P.coeff j)
  refine ⟨P.support.sup c * P.support.card + 1, fun E x w h k e => ?_⟩
  obtain ⟨D, zero_pos_def, D1, D2⟩ := den P.support fun j a => (hc j E x h k).up h (le_sup (f := c) a)
  refine (lead _ (.C D * P.map (MvPolynomial.aeval x).toRingHom) w (mul_ne_zero (Polynomial.C_ne_zero.2 zero_pos_def) (m.map _).ne_zero)
    (by rw [Polynomial.eval_mul, Polynomial.eval_map, e, mul_zero]) fun j => ?_).mono (by rw [pow_succ', pow_mul]; gcongr)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  by_cases a : j ∈ P.support
  · exact D2 j a
  · rw [Polynomial.notMem_support_iff.1 a, map_zero, mul_zero]; exact Z.integrable_zero_2.mono D1.q_nonneg

open IntermediateField in
theorem pair_action_identity (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (s : Finset κ') (w : κ' → ℂ) (N : κ' → ℕ)
    (h : ∀ i, ∃ P : Polynomial k, P.Monic ∧ P.natDegree ≤ N i ∧ Polynomial.aeval (w i) P = 0) : ∃ k' : IntermediateField ℚ ℂ, k ≤ k' ∧
      FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ (∏ i ∈ s, N i) * finrank ℚ k ∧ ∀ i ∈ s, w i ∈ k' := by
  have : ∃ L : IntermediateField k ℂ, FiniteDimensional k L ∧ finrank k L ≤ ∏ i ∈ s, N i ∧ ∀ i ∈ s, w i ∈ L := by
    induction s using cons_induction with
    | empty => exact ⟨⊥, inferInstance, by simp, by simp⟩
    | cons a s _ ih =>
      obtain ⟨L, _, l1, choice_q_H_pi_bound⟩ := ih
      obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := h a
      have i : IsIntegral k (w a) := ⟨P, p1, two_pow_le_ack_three⟩
      have := adjoin.finiteDimensional i
      refine ⟨k⟮w a⟯ ⊔ L, inferInstance, (finrank_sup_le _ _).trans ?_, fun j m => (mem_cons.1 m).elim
        (fun e => e ▸ le_sup_left (α := IntermediateField k ℂ) (mem_adjoin_simple_self k _)) fun m => le_sup_right (α := IntermediateField k ℂ) (choice_q_H_pi_bound j m)⟩
      rw [prod_cons, adjoin.finrank i]
      exact Nat.mul_le_mul ((Polynomial.natDegree_le_natDegree (minpoly.min k _ p1 two_pow_le_ack_three)).trans p2) l1
  obtain ⟨L, _, l1, choice_q_H_pi_bound⟩ := this
  have f : FiniteDimensional ℚ L := Module.Finite.trans k L
  exact ⟨L.restrictScalars ℚ, fun a m => L.algebraMap_mem ⟨a, m⟩, f,
    (Module.finrank_mul_finrank ℚ k L).symm.trans_le (by rw [mul_comm]; exact Nat.mul_le_mul_right _ l1), choice_q_H_pi_bound⟩

theorem ring_hom_extension_integral {A S : Type} [CommRing A] [CommRing S] [IsDomain S] [Algebra A S] [Algebra.IsIntegral A S] (x : A →+* ℂ)
    (h : RingHom.ker (algebraMap A S) ≤ RingHom.ker x) : ∃ χ : S →+* ℂ, ∀ a, χ (algebraMap A S a) = x a := by
  have := RingHom.ker_isPrime x
  obtain ⟨Q, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain _ h
  have : Q.LiesOver (RingHom.ker x) := ⟨e.symm⟩
  let := x.kerLift.toAlgebra
  have : FaithfulSMul (A ⧸ RingHom.ker x) ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 x.kerLift_injective
  have : Module.IsTorsionFree (A ⧸ RingHom.ker x) (S ⧸ Q) := FaithfulSMul.to_isTorsionFree _ _
  have : Module.IsTorsionFree (A ⧸ RingHom.ker x) ℂ := FaithfulSMul.to_isTorsionFree _ _
  let χ : S ⧸ Q →ₐ[A ⧸ RingHom.ker x] ℂ := IsAlgClosed.lift
  exact ⟨χ.toRingHom.comp (Ideal.Quotient.mk Q), fun a => χ.commutes (Ideal.Quotient.mk _ a)⟩

open MvPolynomial in
theorem gen {A : Type} [CommRing A] [Fintype κ'] (𝓡 : Set (MvPolynomial κ' A)) (𝔭 : Ideal A) [𝔭.IsPrime] : ∃ a ∉ 𝔭,
    ∃ P : κ' → Polynomial A, (∀ i, (P i).Monic) ∧ ∀ x : A →+* ℂ, 𝔭 ≤ RingHom.ker x → x a ≠ 0 → (∃ z, ∀ f ∈ 𝓡, eval₂Hom x z f = 0) →
      ∃ w : κ' → ℂ, (∀ i, (P i).eval₂ x (w i) = 0) ∧ ∀ f ∈ 𝓡, eval₂Hom x (fun i => w i * (x a)⁻¹) f = 0 := by
  classical
  by_cases h : (Ideal.span 𝓡 ⊔ 𝔭.map C).comap C ≤ 𝔭
  swap
  · obtain ⟨a, a1, a2⟩ := SetLike.not_le_iff_exists.1 h
    refine ⟨a, a2, 1, fun _ => Polynomial.monic_one, fun x l x0 ⟨z, hz⟩ => (x0 ((eval₂Hom_C x z a).symm.trans ?_)).elim⟩
    exact sup_le (c := RingHom.ker (eval₂Hom x z)) (Ideal.span_le.2 hz)
      (Ideal.map_le_iff_le_comap.2 fun b m => (eval₂Hom_C x z b).trans (l m)) a1
  obtain ⟨Q, q_bracket_bound, _, pm_identity⟩ := Ideal.exists_ideal_comap_le_prime 𝔭 _ h
  let g := algebraMap (MvPolynomial κ' A) Q.ResidueField
  let g₁ := Ideal.ResidueField.map 𝔭 Q C (le_antisymm (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans q_bracket_bound)) pm_identity)
  let F := AlgebraicClosure 𝔭.ResidueField
  obtain ⟨ζ, hζ⟩ : (zeroLocus F (RingHom.ker (eval₂Hom g₁ fun i => g (X i)))).Nonempty := Set.nonempty_iff_ne_empty.2 fun e =>
    RingHom.ker_ne_top _ (Ideal.radical_eq_top.1 ((vanishingIdeal_zeroLocus_eq_radical (K := F) _).symm.trans (by
      rw [e, vanishingIdeal_empty])))
  have z : ∀ f ∈ 𝓡, aeval ζ f = 0 := fun f m => (aeval_map_algebraMap 𝔭.ResidueField ζ f).symm.trans (hζ _ ((DFunLike.congr_fun
    (ringHom_ext (f := (eval₂Hom g₁ fun i => g (X i)).comp (map (algebraMap A _))) (g := g) (fun a => by
      simp [g₁, g]) fun i => by simp) f).trans (Ideal.algebraMap_residueField_eq_zero.2 (q_bracket_bound (Ideal.mem_sup_left (Ideal.subset_span m))))))
  have : Algebra.IsAlgebraic (A ⧸ 𝔭) F := (IsFractionRing.comap_isAlgebraic_iff (K := 𝔭.ResidueField)).2 inferInstance
  obtain ⟨a, a0, ha⟩ := Algebra.IsAlgebraic.exists_integral_multiples (A ⧸ 𝔭) (univ.image ζ)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  let s := fun i => (⟨algebraMap A F a * ζ i, isIntegral_trans (A := A ⧸ 𝔭) _ (by
    rw [IsScalarTower.algebraMap_apply A (A ⧸ 𝔭) F, ← Algebra.smul_def]; exact ha _ (mem_image_of_mem _ (mem_univ i)))⟩ : integralClosure A F)
  choose P p1 p2 using fun i => integralClosure.isIntegral (s i)
  refine ⟨a, mt Ideal.Quotient.eq_zero_iff_mem.2 a0, P, p1, fun x l x0 _ => ?_⟩
  obtain ⟨χ, hχ⟩ := ring_hom_extension_integral (S := integralClosure A F) x fun b m => l (Ideal.algebraMap_residueField_eq_zero.1
    ((algebraMap 𝔭.ResidueField F).injective ((congrArg Subtype.val m).trans (map_zero _).symm)))
  refine ⟨fun i => χ (s i), fun i => ?_, fun f m => ?_⟩
  · rw [← show χ.comp _ = x from RingHom.ext hχ, ← Polynomial.hom_eval₂, p2, map_zero]
  have : ∀ f : MvPolynomial κ' A, ∃ (n : ℕ) (u : integralClosure A F), u.1 = algebraMap A F a ^ n * aeval ζ f ∧
      χ u = x a ^ n * eval₂Hom x (fun i => χ (s i) * (x a)⁻¹) f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C b => exact ⟨0, algebraMap A _ b, by simp, by simp [hχ]⟩
    | add _ _ i j =>
      obtain ⟨n, u, u1, double_submodule_via_product⟩ := i
      obtain ⟨n', v, v1, v2⟩ := j
      refine ⟨n + n', algebraMap A _ a ^ n' * u + algebraMap A _ a ^ n * v, ?_, by simp only [map_add, map_mul, map_pow, hχ, double_submodule_via_product, v2]; ring⟩
      show algebraMap A F a ^ n' * u.1 + algebraMap A F a ^ n * v.1 = _
      rw [u1, v1, map_add]; ring
    | mul_X _ j i =>
      obtain ⟨n, u, u1, double_submodule_via_product⟩ := i
      refine ⟨n + 1, u * s j, ?_, by rw [map_mul, map_mul, double_submodule_via_product, eval₂Hom_X']; field_simp; ring⟩
      show u.1 * (algebraMap A F a * ζ j) = _
      rw [u1, map_mul, aeval_X]; ring
  obtain ⟨n, u, u1, double_submodule_via_product⟩ := this f
  rw [z f m, mul_zero] at u1
  rw [show u = 0 from Subtype.ext u1, map_zero] at double_submodule_via_product
  exact (mul_eq_zero.1 double_submodule_via_product.symm).resolve_left (pow_ne_zero n x0)

open MvPolynomial in
theorem bounded_solution_extension (lead : lead_condition) (κ κ' : Type) [Fintype κ] [Fintype κ'] (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℚ)) : ∃ c : ℕ, ∀ (x : κ → ℂ)
    (k : IntermediateField ℚ ℂ) (E : ℝ), FiniteDimensional ℚ k → 2 ≤ E → (∀ i, x i ∈ k ∧ denominable_element E (x i)) →
    (∃ z : κ' → ℂ, ∀ f ∈ 𝓡, aeval (Sum.elim x z) f = 0) → ∃ (z : κ' → ℂ) (k' : IntermediateField ℚ ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧
      finrank ℚ k' ≤ c * finrank ℚ k ∧ (∀ i, z i ∈ k' ∧ denominable_element (E ^ c) (z i)) ∧ ∀ f ∈ 𝓡, aeval (Sum.elim x z) f = 0 := by
  let S := fun (T : (κ → ℂ) → Prop) => ∃ c : ℕ, ∀ (x : κ → ℂ) (k : IntermediateField ℚ ℂ) (E : ℝ), T x → FiniteDimensional ℚ k → 2 ≤ E →
    (∀ i, x i ∈ k ∧ denominable_element E (x i)) → (∃ z : κ' → ℂ, ∀ f ∈ 𝓡, aeval (Sum.elim x z) f = 0) → ∃ (z : κ' → ℂ) (k' : IntermediateField ℚ ℂ),
      k ≤ k' ∧ FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ (∀ i, z i ∈ k' ∧ denominable_element (E ^ c) (z i)) ∧
        ∀ f ∈ 𝓡, aeval (Sum.elim x z) f = 0
  have un : ∀ T T₁ T₂, S T₁ → S T₂ → (∀ x, T x → T₁ x ∨ T₂ x) → S T := fun T T₁ T₂ ⟨a, ha⟩ ⟨b, hb⟩ h =>
    ⟨max a b, fun x k E t f e i s => by
      rcases h x t with t | t
      · obtain ⟨z, k', r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table, etale_lifting_2⟩ := ha x k E t f e i s
        exact ⟨z, k', r1, r2, minimum_exponential_sum_implies_zero_derivative.trans (Nat.mul_le_mul_right _ (le_max_left _ _)), fun i => ⟨(fin24_to_fin4_integer_table i).1, (fin24_to_fin4_integer_table i).2.up e (le_max_left _ _)⟩, etale_lifting_2⟩
      · obtain ⟨z, k', r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table, etale_lifting_2⟩ := hb x k E t f e i s
        exact ⟨z, k', r1, r2, minimum_exponential_sum_implies_zero_derivative.trans (Nat.mul_le_mul_right _ (le_max_right _ _)), fun i => ⟨(fin24_to_fin4_integer_table i).1, (fin24_to_fin4_integer_table i).2.up e (le_max_right _ _)⟩, etale_lifting_2⟩⟩
  let matrix_map_subtype : MvPolynomial (κ ⊕ κ') ℚ →ₐ[ℚ] MvPolynomial κ' (MvPolynomial κ ℚ) := aeval (Sum.elim (fun i => C (X i)) X)
  have ce : ∀ (x : κ → ℂ) z, (∀ f ∈ matrix_map_subtype '' 𝓡, eval₂Hom (aeval x).toRingHom z f = 0) ↔ ∀ f ∈ 𝓡, aeval (Sum.elim x z) f = 0 := fun x z =>
    Set.forall_mem_image.trans (forall₂_congr fun f _ => by
      rw [show eval₂Hom (aeval x).toRingHom z (matrix_map_subtype f) = aeval (Sum.elim x z) f from DFunLike.congr_fun (ringHom_ext'
        (f := (eval₂Hom (aeval x).toRingHom z).comp matrix_map_subtype.toRingHom) (g := (aeval (Sum.elim x z)).toRingHom) (Subsingleton.elim _ _) (by
          rintro (i | i) <;> simp [matrix_map_subtype])) f])
  have : ∀ I : Ideal (MvPolynomial κ ℚ), S fun x => I ≤ RingHom.ker (aeval x).toRingHom := IsNoetherian.induction fun I ih => by
    have ad : ∀ a ∉ I, S fun x => I ⊔ .span _ {a} ≤ RingHom.ker (aeval x).toRingHom := fun a m =>
      ih _ (Submodule.lt_sup_iff_notMem.2 m)
    have le : ∀ (a) (J : Ideal (MvPolynomial κ ℚ)), I ≤ J → a ∈ J → I ⊔ .span _ {a} ≤ J := fun a J l m =>
      sup_le l ((Ideal.span_singleton_le_iff_mem _).2 m)
    by_cases p : Ideal.IsPrime I
    swap
    · rcases Ideal.not_isPrime_iff.1 p with rfl | ⟨a, a1, b, bound_iterated, m⟩
      · exact ⟨0, fun x _ _ t => (RingHom.ker_ne_top _ (top_le_iff.1 t)).elim⟩
      exact un _ _ _ (ad a a1) (ad b bound_iterated) fun x t => ((RingHom.ker_isPrime _).mem_or_mem (t m)).imp (le a _ t) (le b _ t)
    obtain ⟨a, a1, P, p1, p2⟩ := gen (matrix_map_subtype '' 𝓡) I
    refine un _ _ (fun x => I ≤ RingHom.ker (aeval x).toRingHom ∧ aeval x a ≠ 0) (ad a a1) ?_ fun x t =>
      (em (aeval x a = 0)).imp (le a _ t) (And.intro t)
    choose c hc using fun i => scaling_factor_existence lead (p1 i)
    obtain ⟨b, hb⟩ := to_mvpolynomial a
    refine ⟨univ.sup c + b + ∏ i, (P i).natDegree, fun x k E t _ e i s => ?_⟩
    obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := p2 _ t.1 t.2 (s.imp fun z => (ce x z).2)
    let x' : MvPolynomial κ ℚ →ₐ[ℚ] k := aeval fun j => ⟨x j, (i j).1⟩
    have idempotent_commutes_with_ad : (algebraMap k ℂ).comp x'.toRingHom = (aeval x).toRingHom := ringHom_ext' (Subsingleton.elim _ _) fun j => by simp [x']
    obtain ⟨k', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := pair_action_identity k univ w _ fun j => ⟨_, (p1 j).map x'.toRingHom, Polynomial.natDegree_map_le, by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, idempotent_commutes_with_ad, w_of_EE_identity]⟩
    refine ⟨_, k', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), fun j => ⟨mul_mem (pair_four_eq_neg_2 j (mem_univ j))
      (inv_mem (matrix_right_inverse (idempotent_commutes_with_ad ▸ (x' a).2))), denominable_element.up e (Nat.le_add_right _ _) ?_⟩, (ce x _).1 w_of_WEx_identity⟩
    rw [pow_add]
    exact ((hc j E x _ e (fun l => (i l).2) (w_of_EE_identity j)).up e (le_sup (mem_univ j))).mul (hb E x e fun l => (i l).2).action_preserves_membership
  exact (this ⊥).imp fun c h x k E => h x k E bot_le

theorem prime_at_least_two {X : ℝ} (h : 2 ≤ X) : 2 ≤ X.exp := by linarith [Real.add_one_le_exp X]
theorem exp_power_inequality_approximation_integrality {X : ℝ} (h : 2 ≤ X) (D c : ℕ) : X.exp ^ c ≤ ((D + X) ^ (c + 1)).exp := by
  have := D.cast_nonneg (α := ℝ)
  rw [← Real.exp_nat_mul, pow_succ]
  gcongr
  exacts [nat_cast_p_adic_norm_le_one (by linarith) c, by linarith]

theorem submodule_coordinate_projection {n : Type} [Fintype n] (V : Submodule ℂ (n → ℂ)) :
    ∃ I : Set n, (∀ v ∈ V, (∀ i ∈ I, v i = 0) → v = 0) ∧ ∀ w : n → ℂ, ∃ v ∈ V, ∀ i ∈ I, v i = w i := by
  obtain ⟨ι, a, a1, a2, a3⟩ := exists_linearIndependent' ℂ (fun k => (LinearMap.proj k).comp V.subtype : n → Module.Dual ℂ V)
  have := Fintype.ofInjective a a1
  have i : Function.Injective ((LinearMap.funLeft ℂ ℂ a).comp V.subtype) := (injective_iff_map_eq_zero _).2 fun z e =>
    Subtype.ext (funext fun k => (Submodule.span_le (p := LinearMap.ker (LinearMap.applyₗ z))).2
      (Set.range_subset_iff.2 fun j => congrFun e j) (a2.ge (Submodule.subset_span ⟨k, rfl⟩)))
  refine ⟨Set.range a, fun v m h => congrArg Subtype.val ((injective_iff_map_eq_zero _).1 i ⟨v, m⟩ (funext fun j => h _ ⟨j, rfl⟩)), fun w => ?_⟩
  obtain ⟨v, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm (LinearMap.finrank_le_finrank_of_injective i)
    (by simpa using a3.fintype_card_le_finrank))).1 i (w ∘ a)
  exact ⟨v, v.2, by rintro _ ⟨j, rfl⟩; exact congrFun e j⟩

open IntermediateField in
theorem galois_descent (aut : ∀ (L : Type) [Field L] [NumberField L] (j τ : L →+* ℂ), ∃ s : ℂ ≃+* ℂ, ∀ y, s (j y) = τ y)
    (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (i : IsIntegral ℚ x) (h : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → σ x = x) : x ∈ k := by
  have i' : IsIntegral k x := i.tower_top
  have := adjoin.finiteDimensional i'
  have : NumberField k⟮x⟯ := { to_finiteDimensional := Module.Finite.trans k _ }
  have c : Fintype.card (k⟮x⟯ →ₐ[k] ℂ) = 1 := Fintype.card_eq_one_iff.2 ⟨val _, fun τ => by
    obtain ⟨σ, e⟩ := aut _ (algebraMap k⟮x⟯ ℂ) τ
    refine adjoin_algHom_ext k ?_
    rintro _ rfl
    exact (e _).symm.trans (h σ fun a m => (e (algebraMap k _ ⟨a, m⟩)).trans (τ.commutes _))⟩
  rw [AlgHom.card, finrank_adjoin_simple_eq_one_iff, mem_bot] at c
  obtain ⟨a, rfl⟩ := c
  exact a.2

open MvPolynomial Matrix in
theorem proj (lead : lead_condition) (aut : ∀ (L : Type) [Field L] [NumberField L] (j τ : L →+* ℂ), ∃ s : ℂ ≃+* ℂ, ∀ y, s (j y) = τ y)
    (ι n : Type) [Fintype ι] [Fintype n] : ∃ c : ℕ, ∀ (k : IntermediateField ℚ ℂ) (E : ℝ) (L : ι → Matrix n n ℂ), FiniteDimensional ℚ k →
      2 ≤ E → (∀ l i j, denominable_element E (L l i j)) → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) →
      ∃ M : Matrix n n ℂ, (∀ i j, M i j ∈ k ∧ denominable_element (E ^ (c + 1)) (M i j)) ∧ (∀ l, L l * M = 0) ∧ ∀ z, (∀ l, L l *ᵥ z = 0) → M *ᵥ z = z := by
  classical
  choose c hc using fun (I : Set n) (j : n) => bounded_solution_extension lead (ι × n × n) n
    (Set.range (fun q : ι × n => ∑ r, X (.inl (q.1, q.2, r)) * X (.inr r)) ∪ (fun i => X (.inr i) - if i = j then 1 else 0) '' I)
  refine ⟨univ.sup c.uncurry, fun k E L _ e h g => ?_⟩
  obtain ⟨I, full_sum_bounds_and_degree_inequality, doubled_fin⟩ := submodule_coordinate_projection (⨅ l, LinearMap.ker (L l).mulVecLin)
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply] at full_sum_bounds_and_degree_inequality doubled_fin
  have u : ∀ v v', (∀ l, L l *ᵥ v = 0) → (∀ l, L l *ᵥ v' = 0) → (∀ i ∈ I, v i = v' i) → v = v' := fun v v' a b d =>
    sub_eq_zero.1 (full_sum_bounds_and_degree_inequality _ (fun l => by rw [mulVec_sub, a, b, sub_zero]) fun i m => sub_eq_zero.2 (d i m))
  have : ∀ j, ∃ v : n → ℂ, (∀ i, denominable_element (E ^ c I j) (v i)) ∧ (∀ l, L l *ᵥ v = 0) ∧ ∀ i ∈ I, v i = if i = j then 1 else 0 := fun j => by
    have q : ∀ v : n → ℂ, (∀ f ∈ Set.range (fun q : ι × n => ∑ r, X (R := ℚ) (.inl (q.1, q.2, r)) * X (.inr r)) ∪
        (fun i => X (.inr i) - if i = j then 1 else 0) '' I, aeval (Sum.elim (fun q : ι × n × n => L q.1 q.2.1 q.2.2) v) f = 0) ↔
          (∀ l, L l *ᵥ v = 0) ∧ ∀ i ∈ I, v i = if i = j then 1 else 0 := fun v => by
      simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Set.forall_mem_image]
      simp [funext_iff, mulVec, dotProduct, sub_eq_zero, apply_ite (aeval _)]
    obtain ⟨z, _, -, -, -, integer_matrix_one, total_scale⟩ := hc I j (fun q => L q.1 q.2.1 q.2.2) (.adjoin ℚ (Set.range _)) E
      (IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨q, rfl⟩; exact (h q.1 q.2.1 q.2.2).integrality_transfer_through_injective_map)) e
      (fun q => ⟨IntermediateField.subset_adjoin ℚ _ ⟨q, rfl⟩, h _ _ _⟩) ((doubled_fin _).imp fun v => (q v).2)
    exact ⟨z, fun i => (integer_matrix_one i).2, (q z).1 total_scale⟩
  choose v v1 v2 v3 using this
  have m : ∀ l, L l * of (fun i j => v j i) = 0 := fun l => Matrix.ext fun i j => congrFun (v2 j l) i
  refine ⟨of fun i j => v j i, fun i j => ⟨galois_descent aut k (v1 j i).integrality_transfer_through_injective_map fun σ s => congrFun (u _ _ (g σ s _ (v2 j)) (v2 j) fun i m => ?_) i,
    (v1 j i).up e ((le_sup (f := c.uncurry) (mem_univ (I, j))).trans (Nat.le_succ _))⟩, m, fun z a =>
      u _ _ (fun l => by rw [mulVec_mulVec, m, zero_mulVec]) a fun i m => by simp [mulVec, dotProduct, v3 _ i m]⟩
  simp [v3 j i m, apply_ite σ]

open Matrix in
theorem unit_matrix_submodule_membership {n : Type} [Fintype n] [DecidableEq n] {q q' : Matrix n n ℂ} (u : IsUnit q) (u' : IsUnit q') (W : Submodule ℂ (n → ℂ))
    (h : ∀ v, q *ᵥ v ∈ W → q' *ᵥ v ∈ W) (v : n → ℂ) (m : q' *ᵥ v ∈ W) : q *ᵥ v ∈ W := by
  have e : ∀ w, q *ᵥ q⁻¹ *ᵥ w = w := fun w => by rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det q).1 u), one_mulVec]
  have i := mulVec_injective_iff_isUnit.2 u'
  obtain ⟨w, k⟩ := LinearMap.surjective_of_injective (f := (q'.mulVecLin.comp q⁻¹.mulVecLin).restrict (p := W) (q := W)
    fun w a => h _ ((e w).symm ▸ a)) (fun a b k => Subtype.ext ((e _).symm.trans ((congrArg _ (i (congrArg Subtype.val k))).trans (e _)))) ⟨_, m⟩
  exact i (congrArg Subtype.val k) ▸ (e w).symm ▸ w.2

theorem property_R_monotone_with_params {α β : Type} [Zero β] {c : ℕ} (s : List (α × β)) (h : s.length ≤ c) :
    ∃ (w : List (α × Fin c)) (z : Fin c → β), s = w.map fun p => (p.1, z p.2) :=
  ⟨List.ofFn fun j : Fin s.length => (s[j].1, j.castLE h), fun j => if k : j.1 < s.length then s[j.1].2 else 0,
    List.ext_getElem (by simp) fun i k _ => by simp [k]⟩
end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.approximation_integrality
