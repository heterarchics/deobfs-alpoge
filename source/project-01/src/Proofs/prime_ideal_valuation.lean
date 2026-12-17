import Proofs.ideal_saturation_main_2
set_option autoImplicit false

noncomputable section
open MvPolynomial Matrix
namespace ideal_saturation_main_theorems.F.valuation_evaluation_lemmas
theorem val {B : Type} [CommRing B] [IsDomain B] (q : Ideal B) [q.IsPrime] : ∃ V : ValuationSubring (FractionRing B), ∀ b, V.valuation (algebraMap B _ b) ≤ 1 ∧ (V.valuation (algebraMap B _ b) < 1 ↔ b ∈ q) := by
  obtain ⟨V, h, l⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap (Localization.AtPrime q) (FractionRing B))
  refine ⟨V, fun b => ?_⟩
  rw [IsScalarTower.algebraMap_apply B (Localization.AtPrime q)]
  exact ⟨(V.valuation_le_one_iff _).2 (h _), (V.valuation_lt_one_iff ⟨_, h _⟩).symm.trans ((not_congr (isUnit_map_iff ((algebraMap _ (FractionRing B)).codRestrict V.toSubring h) _)).trans
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q b))⟩
variable {N : ℕ} {O : Type} [CommRing O]
theorem hom {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (ψ : O →+* L) (h : ∀ c, v (ψ c) ≤ 1) {ξ : Fin N → L} {a : Γ} (u : ∀ i, v (ξ i) ≤ a) {f : exponential_map_posdef N O} {d : ℕ}
    (p : f.IsHomogeneous d) : v (eval₂ ψ ξ f) ≤ a ^ d := by
  rw [eval₂_eq]
  refine v.map_sum_le fun α m => ?_
  rw [map_mul, map_prod, ← show α.degree = d from by_contra fun n => mem_support_iff.1 m (p.coeff_eq_zero n), Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact (mul_le_of_le_one_left' (h _)).trans (Finset.prod_le_prod fun i _ => by rw [map_pow]; exact pow_le_pow_left' (u i) _)
theorem clear (l : Fin N) (e : Fin N → ℕ) (f : Fin N → exponential_map_posdef N O) (F' : MvPolynomial (Fin N ⊕ Fin N) O) : ∃ (E : ℕ) (F : exponential_map_posdef N O), ∀ (T : Type) [CommRing T] (ψ : O →+* T) (z z' : Fin N → T),
    (∀ i, z l ^ e i * z' i = eval₂ ψ z (f i)) → z l ^ E * eval₂ ψ (Sum.elim z z') F' = eval₂ ψ z F := by
  induction F' using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun _ _ _ _ _ _ => by simp⟩
  | add p q a b =>
    obtain ⟨E, F, a⟩ := a
    obtain ⟨E', F', b⟩ := b
    exact ⟨E + E', X l ^ E' * F + X l ^ E * F', fun T _ ψ z z' h => by simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, ← a T ψ z z' h, ← b T ψ z z' h]; ring⟩
  | mul_X p i a =>
    obtain ⟨E, F, a⟩ := a
    obtain i | i := i
    · exact ⟨E, F * X i, fun T _ ψ z z' h => by simp only [eval₂_mul, eval₂_X, ← a T ψ z z' h, Sum.elim_inl]; ring⟩
    · exact ⟨E + e i, F * f i, fun T _ ψ z z' h => by simp only [eval₂_mul, eval₂_X, ← a T ψ z z' h, Sum.elim_inr, ← h]; ring⟩
theorem pointwise_subset_of_family_eq {T : Type} [CommRing T] (ψ : O →+* T) (z : Fin N → T) (γ : Matrix (Fin N) (Fin N) O) (f : exponential_map_posdef N O) : eval₂ ψ z (derivation_frame_existence.subst γ f) = eval₂ ψ (γ.map ψ *ᵥ z) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [derivation_frame_existence.subst]
  | add p q a b => simpa only [derivation_frame_existence.subst, map_add, eval₂_add] using congrArg₂ (· + ·) a b
  | mul_X p i a => simpa [derivation_frame_existence.subst, mulVec, dotProduct] using congrArg (· * ∑ j, ψ (γ i j) * z j) a
open TrivSqZeroExt in
theorem global_map {k : Type} [Field k] (φ : O →+* k) (z : Fin N → TrivSqZeroExt k k) (f : exponential_map_posdef N O) : fst (eval₂ ((inlHom k k).comp φ) z f) = eval₂ φ (fun i => fst (z i)) f ∧
    snd (eval₂ ((inlHom k k).comp φ) z f) = ∑ i, eval₂ φ (fun i => fst (z i)) (pderiv i f) * snd (z i) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => simp [a, b, add_mul, Finset.sum_add_distrib]
  | mul_X p j a => simp [a, add_mul, Finset.sum_add_distrib, Pi.single_apply, apply_ite (eval₂ φ _), mul_assoc, Finset.sum_mul, mul_comm (fst (z j))]
open TrivSqZeroExt in
theorem from_avg {J J' : Ideal (exponential_map_posdef N O)} [J'.IsPrime] (γ : Matrix (Fin N) (Fin N) O) (e : Fin N → Fin N → ℕ) (f : Fin N → Fin N → exponential_map_posdef N O) (hf : ∀ i l, (f i l).IsHomogeneous (e i l + 1))
    (h1 : ∀ p, p ∈ J ↔ derivation_frame_existence.subst γ p ∈ J') (h2 : ∀ i l, derivation_frame_existence.subst γ (X l) ^ e i l * X i - derivation_frame_existence.subst γ (f i l) ∈ J') (h3 : ∀ l, X l ∉ J) {k : Type} [Field k] (φ : O →+* k) {x : Fin N → k} (x0 : x ≠ 0)
    (hx : ∀ p ∈ J', eval₂ φ x p = 0) {n : ℕ} (sum_is_type_fn : γ.map φ *ᵥ x ≠ 0 → (∀ p ∈ J, eval₂ φ (γ.map φ *ᵥ x) p = 0) → ∃ w : Fin n → Fin N → k, LinearIndependent k w ∧
      (Submodule.span k (Set.range w) : Set (Fin N → k)) = base_to_add_hom J φ (γ.map φ *ᵥ x)) :
    ∃ w : Fin n → Fin N → k, LinearIndependent k w ∧ (Submodule.span k (Set.range w) : Set (Fin N → k)) = base_to_add_hom J' φ x := by
  have eval_composed_with_w_nonzero : ∀ (T : Type) [CommRing T] (ψ : O →+* T) (z : Fin N → T), (∀ p ∈ J', eval₂ ψ z p = 0) → (∀ p ∈ J, eval₂ ψ (γ.map ψ *ᵥ z) p = 0) ∧
      ∀ l i, (γ.map ψ *ᵥ z) l ^ e i l * z i = eval₂ ψ (γ.map ψ *ᵥ z) (f i l) := fun T _ ψ z h => ⟨fun p m => (pointwise_subset_of_family_eq ψ z γ p).symm.trans (h _ ((h1 p).1 m)), fun l i => by
    have := h _ (h2 i l)
    rwa [eval₂_sub, eval₂_mul, eval₂_pow, pointwise_subset_of_family_eq, pointwise_subset_of_family_eq, eval₂_X, eval₂_X, sub_eq_zero] at this⟩
  have gp : ∀ (T : Type) [CommRing T] (β : exponential_map_posdef N O →+* T) p, eval₂ (β.comp C) (β ∘ X) p = β p := fun T _ β p => by rw [← eval₂_comp_left, eval₂_eta]
  obtain ⟨l, hl⟩ : ∃ l, (γ.map φ *ᵥ x) l ≠ 0 := by_contra fun z => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
    have _i := RingHom.ker_isPrime (Ideal.Quotient.lift J' (eval₂Hom φ x) hx)
    obtain ⟨V, hV⟩ := val (RingHom.ker (Ideal.Quotient.lift J' (eval₂Hom φ x) hx))
    obtain ⟨β, box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ : ∃ β : exponential_map_posdef N O →+* FractionRing (exponential_map_posdef N O ⧸ J'), (∀ p, β p = 0 ↔ p ∈ J') ∧ (∀ p, V.valuation (β p) ≤ 1) ∧ ∀ p, V.valuation (β p) < 1 ↔ eval₂ φ x p = 0 :=
      ⟨(algebraMap _ _).comp (Ideal.Quotient.mk J'), fun p => (IsFractionRing.to_map_eq_zero_iff (R := exponential_map_posdef N O ⧸ J')).trans Ideal.Quotient.eq_zero_iff_mem, fun p => (hV _).1, fun p => (hV _).2⟩
    obtain ⟨l, -, u⟩ := Finset.exists_max_image Finset.univ (fun l => V.valuation ((γ.map (β.comp C) *ᵥ (β ∘ X)) l)) ⟨i, Finset.mem_univ i⟩
    have q := hom V.valuation (β.comp C) (fun c => box_scalar_multiple _) (fun i => u i (Finset.mem_univ i)) (hf i l)
    have s : (γ.map (β.comp C) *ᵥ (β ∘ X)) l = β (derivation_frame_existence.subst γ (X l)) := by rw [← gp _ β, pointwise_subset_of_family_eq, eval₂_X]
    rw [← (eval_composed_with_w_nonzero _ _ _ fun p m => (gp _ β p).trans ((box_power p).2 m)).2, map_mul, map_pow, pow_succ, s] at q
    exact hi ((eval₂_X φ x i).symm.trans ((card_le_two_pow_threshold _).1 ((le_of_mul_le_mul_left q (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 fun c => h3 l ((h1 _).2 ((box_power _).1 c)))) _)).trans_lt
      ((card_le_two_pow_threshold _).2 (by rw [pointwise_subset_of_family_eq, eval₂_X]; exact by_contra fun c => z ⟨l, c⟩)))))
  have up : ∀ (T : Type) [CommRing T] (ψ : O →+* T) (z : Fin N → T), (∀ p ∈ J, eval₂ ψ z p = 0) → IsUnit (z l) → ∃ z', (∀ p ∈ J', eval₂ ψ z' p = 0) ∧ γ.map ψ *ᵥ z' = z := fun T _ ψ z h u => by
    choose z' q using fun i => (u.pow (e i l)).dvd (a := eval₂ ψ z (f i l))
    have k : ∀ F', eval₂ ((Ideal.Quotient.mk J').comp C) (Sum.elim (γ.map ((Ideal.Quotient.mk J').comp C) *ᵥ (Ideal.Quotient.mk J' ∘ X)) (Ideal.Quotient.mk J' ∘ X)) F' = 0 →
        eval₂ ψ (Sum.elim z z') F' = 0 := fun F' c => by
      obtain ⟨E, F, a⟩ := clear l (e · l) (f · l) F'
      have := a _ _ _ _ ((eval_composed_with_w_nonzero _ _ _ fun p m => (gp _ (Ideal.Quotient.mk J') p).trans (Ideal.Quotient.eq_zero_iff_mem.2 m)).2 l)
      rw [c, mul_zero, ← pointwise_subset_of_family_eq, gp, eq_comm, Ideal.Quotient.eq_zero_iff_mem, ← h1] at this
      exact (u.pow E).mul_right_eq_zero.1 ((a T ψ z z' fun i => (q i).symm).trans (h F this))
    refine ⟨z', fun p m => (eval₂_rename _ Sum.inr _ p).symm.trans (k _ ((eval₂_rename _ _ _ p).trans ((gp _ _ p).trans (Ideal.Quotient.eq_zero_iff_mem.2 m)))), _root_.funext fun a => ?_⟩
    have := k (rename Sum.inr (derivation_frame_existence.subst γ (X a)) - X (.inl a)) (by rw [eval₂_sub, eval₂_rename, pointwise_subset_of_family_eq, eval₂_X, eval₂_X]; exact sub_self _)
    rwa [eval₂_sub, eval₂_rename, pointwise_subset_of_family_eq, eval₂_X, eval₂_X, sub_eq_zero] at this
  have tg : ∀ (I : Ideal (exponential_map_posdef N O)) (z : Fin N → TrivSqZeroExt k k), (∀ p ∈ I, eval₂ ((inlHom k k).comp φ) z p = 0) ↔
      (∀ p ∈ I, eval₂ φ (fun i => fst (z i)) p = 0) ∧ (fun i => snd (z i)) ∈ base_to_add_hom I φ fun i => fst (z i) := fun I z =>
    (forall₂_congr fun p _ => by rw [TrivSqZeroExt.ext_iff, (global_map φ z p).1, (global_map φ z p).2]; rfl).trans forall₂_and
  have m1 : ∀ (z : Fin N → TrivSqZeroExt k k), (fun i => fst ((γ.map ((inlHom k k).comp φ) *ᵥ z) i)) = γ.map φ *ᵥ fun i => fst (z i) := fun z => _root_.funext fun i => by
    simp [mulVec, dotProduct, fst_sum]
  have rho_inv_mul_eq_one : ∀ (z : Fin N → TrivSqZeroExt k k), (fun i => snd ((γ.map ((inlHom k k).comp φ) *ᵥ z) i)) = γ.map φ *ᵥ fun i => snd (z i) := fun z => _root_.funext fun i => by
    simp [mulVec, dotProduct, snd_sum]
  have inj : ∀ (T : Type) [CommRing T] (ψ : O →+* T) (z z' : Fin N → T), (∀ p ∈ J', eval₂ ψ z p = 0) → (∀ p ∈ J', eval₂ ψ z' p = 0) → γ.map ψ *ᵥ z = γ.map ψ *ᵥ z' →
      IsUnit ((γ.map ψ *ᵥ z') l) → z = z' := fun T _ ψ z z' a b c u => _root_.funext fun i => (u.pow (e i l)).mul_left_cancel (by rw [(eval_composed_with_w_nonzero T ψ z' b).2, ← c, (eval_composed_with_w_nonzero T ψ z a).2])
  obtain ⟨Z, term_one_x, total_scale⟩ : ∃ Z : (Fin N → k) → (Fin N → k) → Fin N → TrivSqZeroExt k k, (∀ a b, (fun i => fst (Z a b i)) = a) ∧ ∀ a b, (fun i => snd (Z a b i)) = b :=
    ⟨fun a b i => (a i, b i), fun _ _ => rfl, fun _ _ => rfl⟩
  have pt : ∀ v ∈ base_to_add_hom J' φ x, ∀ p ∈ J', eval₂ ((inlHom k k).comp φ) (Z x v) p = 0 := fun v m => (tg J' _).2 (by rw [term_one_x, total_scale]; exact ⟨hx, m⟩)
  obtain ⟨w, li, sp⟩ := sum_is_type_fn (fun z => hl (congrFun z l)) (eval_composed_with_w_nonzero k φ x hx).1
  have ex : ∀ j, ∃ v ∈ base_to_add_hom J' φ x, γ.map φ *ᵥ v = w j := fun j => by
    obtain ⟨z, a, b⟩ := up _ _ _ ((tg J (Z (γ.map φ *ᵥ x) (w j))).2 (by rw [term_one_x, total_scale]; exact ⟨(eval_composed_with_w_nonzero k φ x hx).1, sp.le (Submodule.subset_span ⟨j, rfl⟩)⟩))
      (isUnit_iff_isUnit_fst.2 ((congrFun (term_one_x _ _) l).trans_ne hl).isUnit)
    obtain ⟨c, d⟩ := (tg J' z).1 a
    rw [inj k φ _ x c hx (by rw [← m1, b, term_one_x]) hl.isUnit] at d
    exact ⟨_, d, by rw [← rho_inv_mul_eq_one, b, total_scale]⟩
  choose w' period_matrix_col0 period_matrix_col1 using ex
  let S : Submodule k (Fin N → k) := ⨅ p ∈ J', LinearMap.ker (dotProductBilin k k fun i => eval₂ φ x (pderiv i p))
  have nonconstant_ideal : ∀ v, v ∈ S ↔ v ∈ base_to_add_hom J' φ x := fun v => by simp only [S, Submodule.mem_iInf]; rfl
  have le : (Submodule.span k (Set.range w') : Set (Fin N → k)) ⊆ base_to_add_hom J' φ x := fun v m =>
    (nonconstant_ideal v).1 ((Submodule.span_le (p := S)).2 (Set.range_subset_iff.2 fun j => (nonconstant_ideal _).2 (period_matrix_col0 j)) m)
  refine ⟨w', .of_comp (γ.map φ).mulVecLin ((_root_.funext period_matrix_col1 : (γ.map φ).mulVecLin ∘ w' = w).symm ▸ li), le.antisymm fun v m => ?_⟩
  have t := ((tg J _).1 (eval_composed_with_w_nonzero _ _ _ (pt v m)).1).2
  rw [m1, rho_inv_mul_eq_one, term_one_x, total_scale, ← sp, ← (_root_.funext period_matrix_col1 : (γ.map φ).mulVecLin ∘ w' = w), Set.range_comp, ← Submodule.map_span] at t
  obtain ⟨v', a, b⟩ := t
  have f1 : ∀ u, (fun i => fst ((γ.map ((inlHom k k).comp φ) *ᵥ Z x u) i)) = γ.map φ *ᵥ x := fun u => by rw [m1, term_one_x]
  have f2 : (fun i => snd ((γ.map ((inlHom k k).comp φ) *ᵥ Z x v') i)) = fun i => snd ((γ.map ((inlHom k k).comp φ) *ᵥ Z x v) i) := by rw [rho_inv_mul_eq_one, rho_inv_mul_eq_one, total_scale, total_scale]; exact b
  have := inj _ _ _ _ (pt v' (le a)) (pt v m) (_root_.funext fun i => TrivSqZeroExt.ext (congrFun ((f1 v').trans (f1 v).symm) i) (congrFun f2 i))
    (isUnit_iff_isUnit_fst.2 ((congrFun (f1 v) l).trans_ne hl).isUnit)
  rwa [← total_scale x v, ← this, total_scale]
end ideal_saturation_main_theorems.F.valuation_evaluation_lemmas
