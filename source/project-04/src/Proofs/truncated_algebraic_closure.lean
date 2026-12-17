import Proofs.transcendental_valuation_approx
set_option autoImplicit false

namespace transcendence_bounded_freeness.transcendental_valuation_approximation_2
open Polynomial IntermediateField
noncomputable section
variable (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ} (y : Fin n → L) {O : ValuationSubring L}

abbrev CompatibleResidueMapClass (O : ValuationSubring L) : Prop := ∀ c : k, algebraMap k L c ∈ O
def primrec_bound_function (j : ℕ) : IntermediateField k L := (algebraicClosure (adjoin k (y '' {i | i.1 < j})) L).restrictScalars k
variable {k y}
theorem membership_in_truncated_closure_iff_algebraic {j : ℕ} {a : L} : a ∈ primrec_bound_function k y j ↔ IsAlgebraic (adjoin k (y '' {i | i.1 < j})) a := mem_algebraicClosure_iff
theorem is_algebraic_preserved_under_subalgebra_extension {E E' : IntermediateField k L} (h : E ≤ E') {a : L} (b : IsAlgebraic E a) : IsAlgebraic E' a :=
  b.ringHom_of_comp_eq (inclusion h).toRingHom (RingHom.id L) (inclusion h).injective rfl
theorem higher_order_ideal_contains_lower {i j : ℕ} (h : i ≤ j) : primrec_bound_function k y i ≤ primrec_bound_function k y j := fun _ a =>
  membership_in_truncated_closure_iff_algebraic.2 (is_algebraic_preserved_under_subalgebra_extension (adjoin.mono _ _ _ (Set.image_mono fun _ b => lt_of_lt_of_le b h)) (membership_in_truncated_closure_iff_algebraic.1 a))
theorem element_in_higher_order_ideal {i : Fin n} {j : ℕ} (h : i.1 < j) : y i ∈ primrec_bound_function k y j :=
  membership_in_truncated_closure_iff_algebraic.2 (isAlgebraic_algebraMap (⟨_, subset_adjoin _ _ ⟨i, h, rfl⟩⟩ : adjoin k (y '' {i | i.1 < j})))
theorem difference_in_higher_order_ideal {i : Fin n} {j : ℕ} (h : i.1 < j) {z : L} (a : y i - z ∈ primrec_bound_function k y i) : z ∈ primrec_bound_function k y j := by
  simpa using sub_mem (element_in_higher_order_ideal h) (higher_order_ideal_contains_lower h.le a)
theorem transcendental_over_order_ideal (h : AlgebraicIndependent k y) (i : Fin n) : Transcendental (primrec_bound_function k y i) (y i) :=
  (transcendental_adjoin_iff.2 (h.transcendental_adjoin (s := {j | j.1 < i.1}) (lt_irrefl i.1))).algebraicClosure
theorem algebraic_over_order_ideal_extension (i : Fin n) {a : L} (h : a ∈ primrec_bound_function k y (i + 1)) : IsAlgebraic (primrec_bound_function k y i)⟮y i⟯ a := by
  have c := fun j : Fin n => element_in_higher_order_ideal (k := k) (y := y) (i := j) (j := i)
  replace h := membership_in_truncated_closure_iff_algebraic.1 h
  generalize primrec_bound_function k y i = E at c
  refine is_algebraic_preserved_under_subalgebra_extension (E' := E⟮y i⟯.restrictScalars k) (adjoin_le_iff.2 (Set.forall_mem_image.2 fun j b => ?_)) h
  rcases Nat.lt_succ_iff_lt_or_eq.1 b with e | e
  exacts [IntermediateField.algebraMap_mem E⟮y i⟯ ⟨_, c j e⟩, Fin.ext e ▸ mem_adjoin_simple_self E (y j)]
theorem aeval_t_in_adjoin_t {E E' : IntermediateField k L} (h : E ≤ E') {x : L} (a : x ∈ E') (p : E[X]) : aeval x p ∈ E' := by
  rw [aeval_eq_sum_range]; exact sum_mem fun i _ => mul_mem (h (p.coeff i).2) (pow_mem a _)
theorem valuation_unit_if_both_le_one {E : IntermediateField k L} (t : ∀ a ∈ E, a ∈ O) {a : L} (h : a ∈ E) (a0 : a ≠ 0) : O.valuation a = 1 :=
  le_antisymm ((O.valuation_le_one_iff _).2 (t a h)) ((inv_le_one₀ (O.valuation.pos_iff.2 a0)).1
    ((map_inv₀ _ a).ge.trans ((O.valuation_le_one_iff _).2 (t _ (inv_mem h)))))
theorem first [IsAlgClosed L] {E : IntermediateField k L} [IsAlgClosed E] (t : ∀ a ∈ E, a ∈ O) {x a : L} (h : IsAlgebraic E⟮x⟯ a)
    (u : ∀ c ∈ E, O.valuation (x - c) = 1) : a ∈ O := by
  have p : ∀ p : E[X], p ≠ 0 → O.valuation (aeval x p) = 1 := fun p p0 => alg_closed_polynomial_induction (P := fun p => O.valuation (aeval x p) = 1)
    (Q := fun _ => True) (fun a b => by simpa using valuation_unit_if_both_le_one t a.2 (by simpa using b)) (fun r p _ _ b => by simpa [b] using u r r.2) p p0
    fun _ _ => trivial
  have q : ∀ b : E⟮x⟯, O.valuation (b : L) ≤ 1 := fun b => by
    obtain ⟨P, Q, e⟩ := (mem_adjoin_simple_iff E _).1 b.2
    by_cases z : P = 0 <;> by_cases z' : Q = 0 <;> simp [e, z, z', p]
  obtain ⟨i, -, choice_alpha_exponential_bound, choice_lower_bound⟩ := option O.valuation (p := (minpoly E⟮x⟯ a⁻¹).map (algebraMap _ L)) (x := a⁻¹)
    (map_ne_zero (minpoly.ne_zero h.inv.isIntegral)) (by simp) (Set.singleton_nonempty _) fun _ e => e.ge
  refine by_contra fun m => ((choice_lower_bound _ rfl).trans_lt (pow_lt_one₀ zero_le' ?_ i.succ_ne_zero)).not_ge ?_
  · rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 m))
  rw [coeff_map] at choice_alpha_exponential_bound
  rw [coeff_map, coeff_map, ← inv_div, map_inv₀, one_le_inv₀ (O.valuation.pos_iff.2 (div_ne_zero choice_alpha_exponential_bound ((_root_.map_ne_zero _).2
    (minpoly.coeff_zero_ne_zero h.inv.isIntegral (inv_ne_zero fun z => m (z ▸ O.zero_mem))))))]
  exact q (_ / _)
def probability_x (z : Fin n → L) (j : ℕ) : L := ∏ i with i.1 < j, z i
theorem partial_product_update_step (z : Fin n → L) (i : Fin n) (w : L) : probability_x (Function.update z i w) (i + 1) = w * probability_x z i := by
  rw [probability_x, show Finset.univ.filter (fun j : Fin n => j.1 < i + 1) = insert i (Finset.univ.filter fun j : Fin n => j.1 < i.1) by
    ext j; simp [Fin.ext_iff, -Fin.val_fin_lt]; omega, Finset.prod_insert (by simp), Function.update_self]
  exact congrArg _ (Finset.prod_congr rfl fun j b => Function.update_of_ne (Fin.ne_of_lt (Finset.mem_filter.1 b).2) _ _)
theorem is_scalar_tower_map [CharZero k] [IsAlgClosed L] (hy : AlgebraicIndependent k y) (j : ℕ) : j ≤ n → ∀ O : ValuationSubring L, CompatibleResidueMapClass k O →
    (∃ a ∈ primrec_bound_function k y j, a ∉ O) → ∀ (l : ℕ) (H : Fin l → L), (∀ i, H i ∈ primrec_bound_function k y j) →
    (∀ z : Fin n → L, (∀ i : Fin n, y i - z i ∈ primrec_bound_function k y i) → ∀ i, O.valuation (H i) ≤ O.valuation (probability_x z j)) →
    ∃ (O' : ValuationSubring L) (z a : Fin n → L) (i₀ : Fin n), CompatibleResidueMapClass k O' ∧ i₀.1 < j ∧ (∀ i : Fin n, y i - z i ∈ primrec_bound_function k y i ∧ a i ∈ primrec_bound_function k y i ∧ a i ≠ 0) ∧
      ¬ (O'.valuation (z i₀) ≤ O'.valuation (a i₀) ∧ O'.valuation (a i₀) ≤ O'.valuation (z i₀)) ∧
      (∀ i : Fin n, i.1 < j → i ≠ i₀ → ValuationDivisibilityCondition (primrec_bound_function k y i) O' (z i / a i)) ∧ ∀ i, O'.valuation (H i) ≤ O'.valuation (probability_x z j) := by
  have cl : ∀ j, IsAlgClosed (primrec_bound_function k y j) := fun j => (algebraicClosure.isAlgClosure (adjoin k (y '' {i | i.1 < j})) L).isAlgClosed
  have integer_matrix_norm_bound : ∀ (i : Fin n) (z : L), y i - z ∈ primrec_bound_function k y i → z ≠ 0 := fun i z a b => transcendental_over_order_ideal hy i
    (isAlgebraic_algebraMap (⟨_, by simpa [b] using a⟩ : primrec_bound_function k y i))
  have up : ∀ (z : Fin n → L) (i : Fin n) c, c ∈ primrec_bound_function k y i → (∀ i : Fin n, y i - z i ∈ primrec_bound_function k y i) →
      ∀ j : Fin n, y j - Function.update z i (y i - c) j ∈ primrec_bound_function k y j := fun z i c a b j => by
    rcases eq_or_ne j i with rfl | e
    exacts [by simpa using a, by simpa [e] using b j]
  induction j with
  | zero =>
    rintro - O o ⟨a, b, c⟩
    rw [membership_in_truncated_closure_iff_algebraic, show y '' {i | i.1 < 0} = ∅ by simp, adjoin_empty] at b
    let _ := ((algebraMap k L).codRestrict O o).toAlgebra
    have : IsScalarTower k O L := .of_algebraMap_eq fun _ => rfl
    obtain ⟨s, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((b.restrictScalars k).isIntegral.tower_top (A := O))
    exact (c s.2).elim
  | succ j ih =>
    rintro nonzero_discriminant_implies_nonzero_entries O o ⟨a, a1, a2⟩ l H h1 h2
    obtain ⟨j, rfl⟩ : ∃ i : Fin n, i.1 = j := ⟨⟨j, nonzero_discriminant_implies_nonzero_entries⟩, rfl⟩
    have := cl j
    by_cases t : ∀ a ∈ primrec_bound_function k y j, a ∈ O
    · obtain ⟨c, c1, c2⟩ : ∃ c ∈ primrec_bound_function k y j, O.valuation (y j - c) ≠ 1 := by_contra fun u =>
        a2 (first t (algebraic_over_order_ideal_extension j a1) fun c b => by_contra fun e => u ⟨c, b, e⟩)
      have u := up y j c c1 (by simp)
      refine ⟨O, _, 1, j, o, j.1.lt_succ_self, fun i => ⟨u i, one_mem _, one_ne_zero⟩, fun z => c2 (by simpa using le_antisymm z.1 z.2),
        fun i b e => ?_, h2 _ u⟩
      have b : i.1 < j := by have := Fin.val_ne_of_ne e; omega
      refine ⟨by simpa [e] using t _ (element_in_higher_order_ideal b), fun p m => ?_⟩
      by_cases p0 : p = 0
      · simp [p0]
      rw [Function.update_of_ne e, Pi.one_apply, div_one, valuation_unit_if_both_le_one t (aeval_t_in_adjoin_t (higher_order_ideal_contains_lower b.le) (element_in_higher_order_ideal b) p) fun z => transcendental_over_order_ideal hy i ⟨p, p0, z⟩]
      exact (O.valuation_le_one_iff _).2 (t _ (higher_order_ideal_contains_lower b.le (p.coeff m).2))
    have : CharZero (primrec_bound_function k y j) := charZero_of_injective_algebraMap (algebraMap k _).injective
    have pm : ∀ z : Fin n → L, (∀ i : Fin n, y i - z i ∈ primrec_bound_function k y i) → probability_x z j ∈ primrec_bound_function k y j ∧ probability_x z j ≠ 0 := fun z b =>
      ⟨prod_mem fun i e => difference_in_higher_order_ideal (Finset.mem_filter.1 e).2 (b i), Finset.prod_ne_zero_iff.2 fun i _ => integer_matrix_norm_bound i _ (b i)⟩
    obtain ⟨l', H', s1, s2⟩ := borel_step (transcendental_over_order_ideal hy j) (fun i => algebraic_over_order_ideal_extension j (h1 i)) O
      (Z := {ζ | ∃ z : Fin n → L, (∀ i : Fin n, y i - z i ∈ primrec_bound_function k y i) ∧ probability_x z j = ζ.1}) ⟨⟨_, (pm y (by simp)).1⟩, y, by simp, rfl⟩
      (fun ⟨z, b, e⟩ => (pm z b).2 e) fun c ζ ⟨z, b, e⟩ i => (h2 _ (up z j c c.2 b) i).trans_eq (by rw [partial_product_update_step, e]; rfl)
    obtain ⟨O', z, a, i₀, o', choice_I2_lower_bound, b, choice_alpha_exponential_bound, g, e⟩ := ih j.2.le O o (by simpa using t) l' (fun i => H' i) (fun i => (H' i).2)
      fun z b => s1 ⟨_, (pm z b).1⟩ ⟨z, b, rfl⟩
    have p := pm z fun i => (b i).1
    obtain ⟨W, c, a', a0, period_matrix_col0, period_matrix_col1, weight_vector_root_height_bounds_3_3⟩ := s2 O' ⟨_, p.1⟩ (fun z => p.2 (congrArg Subtype.val z)) (fun q => (O'.valuation_le_one_iff _).2
      (by simpa using o' q)) e
    replace period_matrix_col0 : ∀ r ∈ primrec_bound_function k y j, ∀ s ∈ primrec_bound_function k y j, W.valuation r ≤ W.valuation s ↔ O'.valuation r ≤ O'.valuation s :=
      fun r p s q => period_matrix_col0 ⟨r, p⟩ ⟨s, q⟩
    have n0 : i₀ ≠ j := Fin.ne_of_lt choice_I2_lower_bound
    refine ⟨W, Function.update z j (y j - c), Function.update a j a', i₀, fun r => (W.valuation_le_one_iff _).1 (by
      simpa using (period_matrix_col0 _ (IntermediateField.algebraMap_mem _ r) 1 (one_mem _)).2 (by simpa using o' r)), choice_I2_lower_bound.trans j.1.lt_succ_self,
      fun i => ⟨up z j c c.2 (fun i => (b i).1) i, ?_⟩, ?_, fun i r s => ?_, fun i => partial_product_update_step z j _ ▸ weight_vector_root_height_bounds_3_3 i⟩
    · rcases eq_or_ne i j with rfl | r
      exacts [by simpa using a0, by simpa [r] using (b i).2]
    · rwa [Function.update_of_ne n0, Function.update_of_ne n0, period_matrix_col0 _ (difference_in_higher_order_ideal choice_I2_lower_bound (b _).1) _ (higher_order_ideal_contains_lower choice_I2_lower_bound.le (b _).2.1),
        period_matrix_col0 _ (higher_order_ideal_contains_lower choice_I2_lower_bound.le (b _).2.1) _ (difference_in_higher_order_ideal choice_I2_lower_bound (b _).1)]
    rcases eq_or_ne i j with rfl | u
    · simpa using period_matrix_col1
    have r : i.1 < j := by have := Fin.val_ne_of_ne u; omega
    rw [Function.update_of_ne u, Function.update_of_ne u]
    have q := div_mem (difference_in_higher_order_ideal r (b i).1) (higher_order_ideal_contains_lower r.le (b i).2.1)
    exact ⟨((period_matrix_col0 _ q 1 (one_mem _)).2 ((g i r s).1.trans_eq (map_one _).symm)).trans_eq (map_one _), fun p m =>
      (period_matrix_col0 _ (higher_order_ideal_contains_lower r.le (p.coeff m).2) _ (aeval_t_in_adjoin_t (higher_order_ideal_contains_lower r.le) q p)).2 ((g i r s).2 p m)⟩
theorem algebraic_independent_cons (o : CompatibleResidueMapClass k O) (u : Fin n → L) (E : Fin n → IntermediateField k L) (h : ∀ i, ValuationDivisibilityCondition (E i) O (u i) ∧ ∀ j, i < j → u j ∈ E i)
    (P : MvPolynomial (Fin n) k) (p0 : P ≠ 0) : 1 ≤ O.valuation (MvPolynomial.aeval u P) := by
  induction n with
  | zero => obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective _ P; simpa using (valuation_unit_if_both_le_one (E := (⊥ : IntermediateField k L))
      (fun _ a => (mem_bot.1 a).elim fun c e => e ▸ o c) (IntermediateField.algebraMap_mem _ c) (by simpa using p0)).ge
  | succ n ih =>
    have e := (h 0).1.2 ((MvPolynomial.finSuccEquiv k n P).map (MvPolynomial.aeval fun j => (⟨_, (h 0).2 _ j.succ_pos⟩ : E 0)).toRingHom)
      (MvPolynomial.finSuccEquiv k n P).natDegree
    refine (ih (u ∘ Fin.succ) (E ∘ Fin.succ) (fun i => ⟨(h _).1, fun j b => (h _).2 _ (Fin.succ_lt_succ_iff.2 b)⟩) _
      (leadingCoeff_ne_zero.2 ((MvPolynomial.finSuccEquiv k n).map_ne_zero_iff.2 p0))).trans (le_of_eq_of_le (congrArg _ ?_)
        (e.trans_eq (congrArg _ ?_)))
    · rw [coeff_map]; exact MvPolynomial.aeval_algebraMap_apply L (fun j => (⟨_, (h 0).2 _ j.succ_pos⟩ : E 0)) _
    clear e p0
    induction P using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.finSuccEquiv_apply]
    | add p q a b => simp only [map_add, Polynomial.map_add, a, b]
    | mul_X p i a => simp only [map_mul, Polynomial.map_mul, a]; cases i using Fin.cases <;>
        simp [MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]

end
end transcendence_bounded_freeness.transcendental_valuation_approximation_2
