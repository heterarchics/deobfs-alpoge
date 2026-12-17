import Proofs.valuation_ring_properties_3
set_option autoImplicit false
noncomputable section
namespace transcendence_bounded_freeness.dual_pair_separation.galois_descent_valuation
open MvPolynomial Function

variable {σ k K L A B : Type} [Field k] [Field K] [Field L] [CommRing A] [CommRing B] {u : σ → K} {i : σ} {x y : K}
abbrev int_mv_polynomial_eval (v : σ → A) : MvPolynomial σ ℤ →+* A := eval₂Hom (Int.castRingHom A) v
theorem int_eval_commutes_with_ring_hom (f : A →+* B) (v : σ → A) (P : MvPolynomial σ ℤ) : f (int_mv_polynomial_eval v P) = int_mv_polynomial_eval (f ∘ v) P :=
  RingHom.congr_fun (ringHom_ext' (f := f.comp (int_mv_polynomial_eval v)) (RingHom.ext_int _ _) (by simp)) P
theorem int_eval_equals_aeval [Algebra k K] (v : σ → K) (P : MvPolynomial σ ℤ) : int_mv_polynomial_eval v P = aeval v (map (Int.castRingHom k) P) :=
  RingHom.congr_fun (ringHom_ext' (g := (aeval v : MvPolynomial σ k →ₐ[k] K).toRingHom.comp (map _)) (RingHom.ext_int _ _) (by simp)) P
theorem hom [Algebra k K] (h : AlgebraicIndependent k u) (v : σ → K) {P} (z : int_mv_polynomial_eval u P = 0) : int_mv_polynomial_eval v P = 0 := by
  rw [int_eval_equals_aeval (k := k), h.eq_zero_of_aeval_eq_zero _ ((int_eval_equals_aeval u P).symm.trans z), map_zero]
variable [DecidableEq σ]
variable (u i) in
def set_indicator_representation : Subring (K × K) where
  carrier := {x | ∃ P Q, int_mv_polynomial_eval (update u i 0) Q ≠ 0 ∧ x.1 * int_mv_polynomial_eval u Q = int_mv_polynomial_eval u P ∧ x.2 * int_mv_polynomial_eval (update u i 0) Q = int_mv_polynomial_eval (update u i 0) P}
  mul_mem' := fun ⟨P, Q, a, b, c⟩ ⟨P', Q', a', b', c'⟩ => ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero a a',
    by rw [map_mul, map_mul, ← b, ← b', Prod.fst_mul]; ring, by rw [map_mul, map_mul, ← c, ← c', Prod.snd_mul]; ring⟩
  one_mem' := ⟨1, 1, by simp⟩
  add_mem' := fun ⟨P, Q, a, b, c⟩ ⟨P', Q', a', b', c'⟩ => ⟨P * Q' + P' * Q, Q * Q', by rw [map_mul]; exact mul_ne_zero a a',
    by rw [map_add, map_mul, map_mul, map_mul, ← b, ← b', Prod.fst_add]; ring,
    by rw [map_add, map_mul, map_mul, map_mul, ← c, ← c', Prod.snd_add]; ring⟩
  zero_mem' := ⟨0, 1, by simp⟩
  neg_mem' := fun ⟨P, Q, a, b, c⟩ => ⟨-P, Q, a, by rw [map_neg, ← b, Prod.fst_neg]; ring, by rw [map_neg, ← c, Prod.snd_neg]; ring⟩
theorem floor_div_unique [Algebra k K] (h : AlgebraicIndependent k u) {y'} (a : (x, y) ∈ set_indicator_representation u i) (b : (x, y') ∈ set_indicator_representation u i) : y = y' := by
  obtain ⟨P, Q, a, b, c⟩ := sub_mem a b
  exact sub_eq_zero.1 ((mul_eq_zero.1 (c.trans (hom h _ (by simpa using b.symm)))).resolve_right a)
theorem diagonal_in_fractional_pair_subring {W : Subring ℚ} (r : W →+* K) (c : W) : (r c, r c) ∈ set_indicator_representation u i := by
  have e : r c * (c.1.den : ℤ) = c.1.num := by
    rw [← map_intCast r, ← map_mul, ← map_intCast r]; exact congrArg r (Subtype.ext (by simp))
  refine ⟨(c.1.num :), ((c.1.den : ℤ) :), ?_, ?_, ?_⟩ <;> simp only [map_intCast, e]
  intro z
  obtain ⟨a, b, t⟩ := Int.isCoprime_iff_gcd_eq_one.2 (show c.1.num.gcd c.1.den = 1 from c.1.reduced)
  have := congrArg (Int.cast (R := K)) t
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, ← e, z] at this
  simp at this
theorem fractional_pair_spreads (h : (x, y) ∈ set_indicator_representation u i) : ∃ d : K, ∀ (W L : Type) [CommRing W] [Field L] (ι : W →+* K) (r : W →+* L) (u' : σ → W) (x' y' d' : W),
    Injective ι → ι ∘ u' = u → ι x' = x → ι y' = y → ι d' = d → (r x', r y') ∈ set_indicator_representation (r ∘ u') i := by
  obtain ⟨P, Q, n, s, t⟩ := h
  refine ⟨(int_mv_polynomial_eval (update u i 0) Q)⁻¹, ?_⟩
  rintro W L _ _ ι r u x y d j rfl rfl rfl c
  have e : ∀ {B : Type} [CommRing B] (f : W →+* B) P, int_mv_polynomial_eval (update (f ∘ u) i 0) P = f (int_mv_polynomial_eval (update u i 0) P) := fun f P => by
    rw [int_eval_commutes_with_ring_hom, comp_update, map_zero]
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · rw [e]
    exact right_ne_zero_of_mul_eq_one (a := r d) (by rw [← map_mul, show d * int_mv_polynomial_eval (update u i 0) Q = 1 from
      j (by rw [map_mul, c, ← e, inv_mul_cancel₀ n, map_one]), map_one])
  · simp only [← int_eval_commutes_with_ring_hom, ← map_mul] at s ⊢
    rw [j s]
  · simp only [e, ← map_mul] at t ⊢
    rw [j t]
theorem partial_fraction_linear_extension [CharZero K] [CharZero L] (h : AlgebraicIndependent ℚ u) (M : Submodule ℚ L) (φ : L →ₗ[ℚ] K)
    (a : ∀ x ∈ M, ∃ y, (φ x, y) ∈ set_indicator_representation u i) : ∃ T : L →ₗ[ℚ] K, ∀ x ∈ M, (φ x, T x) ∈ set_indicator_representation u i := by
  choose t ht using fun x : M => a x x.2
  obtain ⟨T, e⟩ := (AddMonoidHom.mk' t fun x y => floor_div_unique h (ht _) (by simpa using add_mem (ht x) (ht y))).toRatLinearMap.exists_extend
  exact ⟨T, fun x m => (show T x = t ⟨x, m⟩ from LinearMap.congr_fun e ⟨x, m⟩) ▸ ht ⟨x, m⟩⟩
theorem derivation_like_map_membership [Fintype σ] {p : ℕ} (p0 : 0 < p) {C : K →+ K} (lin : ∀ a b, C (a ^ p * b) = a * C b)
    (mon : ∀ α : σ → Fin p, C (∏ i, u i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0) (a : (x, y) ∈ set_indicator_representation u i) : ∃ y, (C x, y) ∈ set_indicator_representation u i := by
  have c : ∀ P, C (int_mv_polynomial_eval u P) ∈ (int_mv_polynomial_eval u).range := fun P => by
    induction P using MvPolynomial.induction_on' with
    | add P Q a b => rw [map_add, map_add]; exact add_mem a b
    | monomial α n =>
      rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, eq_intCast, ← zsmul_eq_mul, map_zsmul, show ∏ j, u j ^ α j =
        (∏ j, u j ^ (α j / p)) ^ p * ∏ j, u j ^ (⟨α j % p, Nat.mod_lt _ p0⟩ : Fin p).1 by
          simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add, Nat.div_add_mod'], lin, mon]
      exact zsmul_mem (mul_mem (prod_mem fun j _ => pow_mem (RingHom.mem_range.2 ⟨X j, eval₂Hom_X' ..⟩) _) (by split_ifs <;> simp)) n
  obtain ⟨P, Q, a, b, -⟩ := a
  obtain ⟨R, e⟩ := c (P * Q ^ (p - 1))
  refine ⟨_, R, Q, a, ?_, div_mul_cancel₀ _ a⟩
  rw [e, map_mul, map_pow, ← b, mul_assoc, mul_pow_sub_one p0.ne', mul_comm, mul_comm x, lin]
theorem is_discrete_valuation_ring_of_valuation_powers [CharZero K] [Finite σ] (h : AlgebraicIndependent ℚ u) (top : Subfield.closure (Set.range u) = ⊤) (A : ValuationSubring K)
    (s : A.valuation (u i) < 1) (g : ∀ P : MvPolynomial {j // j ≠ i} ℚ, P ≠ 0 → A.valuation (aeval (fun j => u j.1) P) = 1) :
    entropy_condition A (u i) ∧ ∀ x ∈ A, ∃ y, (x, y) ∈ set_indicator_representation u i ∧ (A.valuation x < 1 → y = 0) := by
  have m : ∀ j, u j ∈ A := fun j => (A.valuation_le_one_iff _).1 (if e : j = i then e ▸ s.le else by simpa using (g _ (X_ne_zero ⟨j, e⟩)).le)
  have u0 := h.ne_zero i
  have d : ∀ P : MvPolynomial σ ℤ, X i ∣ P - int_mv_polynomial_eval (update X i 0) P := fun P => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1
    (RingHom.congr_fun (ringHom_ext' (g := (Ideal.Quotient.mk _).comp (int_mv_polynomial_eval (update X i 0))) (RingHom.ext_int _ _) fun j => by
      by_cases e : j = i <;> simp [e]) P))
  have e : ∀ P, int_mv_polynomial_eval u (int_mv_polynomial_eval (update X i 0) P) = int_mv_polynomial_eval (update u i 0) P := fun P => by
    rw [int_eval_commutes_with_ring_hom, comp_update, map_zero]; congr 3; exact funext fun j => eval₂Hom_X' ..
  have a : ∀ P, int_mv_polynomial_eval (update u i 0) P ≠ 0 → A.valuation (int_mv_polynomial_eval u P) = 1 := fun P n => by
    obtain ⟨R, r⟩ := d P
    have t : aeval (fun j : {j // j ≠ i} => u j.1) (int_mv_polynomial_eval (fun j => if e : j = i then 0 else (X ⟨j, e⟩ : MvPolynomial _ ℚ)) P) =
        int_mv_polynomial_eval (update u i 0) P := (int_eval_commutes_with_ring_hom (aeval (R := ℚ) _).toRingHom _ P).trans (by
      congr 2; exact funext fun j => by by_cases e : j = i <;> simp [e])
    have v := t ▸ g _ fun z => n (by rw [← t, z, map_zero])
    have w : int_mv_polynomial_eval u R ∈ A := (show _ = int_mv_polynomial_eval u R from int_eval_commutes_with_ring_hom A.subtype (fun j => ⟨_, m j⟩) R) ▸ Subtype.prop _
    rw [eq_add_of_sub_eq r, map_add, e, map_mul, eval₂Hom_X', Valuation.map_add_eq_of_lt_right _ ((valuation_mul_lt_one_polynomial_eval_valuation_reduction A s w).trans_eq v.symm), v]
  have f : ∀ y ∈ Subring.closure (Set.range u), y ≠ 0 → ∃ (n : ℕ) (P : _), y = u i ^ n * int_mv_polynomial_eval u P ∧ int_mv_polynomial_eval (update u i 0) P ≠ 0 := fun y c n => by
    obtain ⟨P, rfl⟩ : y ∈ (int_mv_polynomial_eval u).range := (Subring.closure_le (t := (int_mv_polynomial_eval u).range)).2 (Set.range_subset_iff.2 fun j => ⟨X j, eval₂Hom_X' ..⟩) c
    obtain ⟨l, R, r, rfl⟩ := WfDvdMonoid.max_power_factor (fun z => n (by rw [z, map_zero]) : P ≠ 0) (X_prime (i := i)).irreducible
    refine ⟨l, R, by simp, fun z => r ?_⟩
    simpa only [map_injective _ (Int.castRingHom ℚ).injective_int ((h.eq_zero_of_aeval_eq_zero _ ((int_eval_equals_aeval u _).symm.trans
      ((e R).trans z))).trans (map_zero _).symm), sub_zero] using d R
  have k : ∀ x : K, x ≠ 0 → ∃ (n : ℤ) (y : K), A.valuation (x / u i ^ n) = 1 ∧ (x / u i ^ n, y) ∈ set_indicator_representation u i := fun x n => by
    obtain ⟨y, c, z, c', rfl⟩ := Subfield.mem_closure_iff.1 (top.ge (Subfield.mem_top x))
    obtain ⟨l, P, rfl, b⟩ := f y c (div_ne_zero_iff.1 n).1
    obtain ⟨l', Q, rfl, b'⟩ := f z c' (div_ne_zero_iff.1 n).2
    have q := right_ne_zero_of_mul (div_ne_zero_iff.1 n).2
    refine ⟨l - l', int_mv_polynomial_eval (update u i 0) P / int_mv_polynomial_eval (update u i 0) Q, ?_⟩
    rw [show u i ^ l * int_mv_polynomial_eval u P / (u i ^ l' * int_mv_polynomial_eval u Q) / u i ^ (l - l' : ℤ) = int_mv_polynomial_eval u P / int_mv_polynomial_eval u Q by rw [zpow_sub₀ u0]; simp only [zpow_natCast]; field_simp]
    exact ⟨by rw [map_div₀, a P b, a Q b', div_one], P, Q, b', div_mul_cancel₀ _ q, div_mul_cancel₀ _ b'⟩
  refine ⟨⟨u0, s, fun x n => (k x n).imp fun _ ⟨_, a, _⟩ => ⟨(A.valuation_le_one_iff _).1 a.le, (A.valuation_le_one_iff _).1
    (by rw [map_inv₀, a, inv_one])⟩⟩, fun x c => ?_⟩
  obtain rfl | n := eq_or_ne x 0
  · exact ⟨0, zero_mem _, fun _ => rfl⟩
  obtain ⟨(_ | l) | l, y, a, b⟩ := k x n
  · exact ⟨y, by simpa using b, fun z => absurd (by simpa using a) z.ne⟩
  · exact ⟨0, by simpa [u0, ← zpow_natCast (u i), zpow_ne_zero] using mul_mem b (pow_mem (show (u i, 0) ∈ set_indicator_representation u i from ⟨X i, 1, by simp⟩) (l + 1)), fun _ => rfl⟩
  · refine absurd a (ne_of_lt ?_)
    rw [zpow_negSucc, div_inv_eq_mul, pow_succ, ← mul_assoc, mul_comm]
    exact valuation_mul_lt_one_polynomial_eval_valuation_reduction A s (mul_mem c (pow_mem (m i) l))
theorem shift_deriv [CharZero K] [CharZero L] [Algebra K L] (top : Subfield.closure (Set.range u) = ⊤) (D : Derivation ℚ L L)
    (h : ∀ j, D (algebraMap K L (u j)) = if i = j then 1 else 0) : ∃ D' : Derivation ℚ K K, ∀ j, D' (u j) = if i = j then 1 else 0 := by
  have inj := (algebraMap K L).injective
  choose d hd using fun x : K => show D (algebraMap K L x) ∈ (algebraMap K L).range by
    refine Subfield.closure_induction (p := fun x _ => D (algebraMap K L x) ∈ (algebraMap K L).range) ?_ (by simp) (fun a b _ _ s t => ?_)
      (fun a _ s => ?_) (fun a _ s => ?_) (fun a b _ _ s t => ?_) (top.ge (Subfield.mem_top x))
    · rintro _ ⟨j, rfl⟩
      rw [h]; split_ifs <;> simp
    · rw [map_add, map_add]; exact add_mem s t
    · rw [map_neg, map_neg]; exact neg_mem s
    · rw [map_inv₀, Derivation.leibniz_inv]; exact mul_mem ⟨-a⁻¹ ^ 2, by simp⟩ s
    · rw [map_mul, Derivation.leibniz]; exact add_mem (mul_mem ⟨a, rfl⟩ t) (mul_mem ⟨b, rfl⟩ s)
  exact ⟨.mk' (AddMonoidHom.mk' d fun a b => inj (by simp [hd])).toRatLinearMap fun a b => inj (by simp [hd]), fun j => inj (by simp [hd, h])⟩
omit [DecidableEq σ] in
theorem pair_def [CharZero L] (u : σ → L) (h : FiniteDimensional (IntermediateField.adjoin ℚ (Set.range u)) L) : ∃ (K : Type) (_ : Field K)
    (_ : CharZero K) (_ : Algebra K L) (v : σ → K), FiniteDimensional K L ∧ algebraMap K L ∘ v = u ∧ Subfield.closure (Set.range v) = ⊤ := by
  refine ⟨IntermediateField.adjoin ℚ (Set.range u), inferInstance, inferInstance, inferInstance,
    fun j => ⟨u j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩, h, rfl, eq_top_iff.2 fun ⟨x, m⟩ _ => ?_⟩
  induction m using IntermediateField.adjoin_induction with
  | mem x m => exact m.elim fun j e => Subfield.subset_closure ⟨j, Subtype.ext e⟩
  | algebraMap c => exact SubfieldClass.ratCast_mem _ c
  | add _ _ _ _ a b => exact add_mem (a trivial) (b trivial)
  | inv _ _ a => exact inv_mem (a trivial)
  | mul _ _ _ _ a b => exact mul_mem (a trivial) (b trivial)
omit [DecidableEq σ] in
theorem sum_elim_reindex [Algebra k L] (N : AddSubgroup L) (sc : ∀ (c : k), ∀ x ∈ N, c • x ∈ N) {t t' : Set L} {a b : L}
    (h : ∀ γ ∈ t, ∀ x ∈ N, a * γ * x ∈ N) (h' : ∀ x ∈ t', b * x ∈ N) (j : ℕ) :
    ∀ x ∈ Submodule.span k t ^ j * Submodule.span k t', a ^ j * b * x ∈ N := by
  have s : ∀ {t : Set L} {b : L}, (∀ x ∈ t, b * x ∈ N) → ∀ x ∈ Submodule.span k t, b * x ∈ N := fun h x m =>
    Submodule.span_induction h (by simp) (fun _ _ _ _ a b => mul_add (R := L) .. ▸ add_mem a b)
      (fun c _ _ a => (mul_smul_comm c (α := k) (β := L) ..).symm ▸ sc c _ a) m
  induction j with
  | zero => simpa using s h'
  | succ j ih =>
    intro x m
    rw [pow_succ', mul_assoc] at m
    refine Submodule.mul_induction_on m (fun γ u y v => ?_) fun _ _ a b => mul_add (R := L) .. ▸ add_mem a b
    convert s (b := a * (a ^ j * b * y)) (fun γ u => by convert h γ u _ (ih y v) using 1; ring) γ u using 1
    ring
omit [DecidableEq σ] in
theorem stab_u [Algebra k L] [Algebra K L] (E : Subring (K × K)) (sc : ∀ c : k, ∃ q : K, (q, q) ∈ E ∧ ∀ x : L, c • x = q • x) {t t' m : Set L}
    {a b : L} (h : ∀ x ∈ m, (∃ y, (Algebra.trace K L x, y) ∈ E) ∧ ∀ γ ∈ t, a * γ * x ∈ Submodule.span (E.map (RingHom.fst _ _)) m)
    (h' : ∀ x ∈ t', b * x ∈ Submodule.span (E.map (RingHom.fst _ _)) m) (j : ℕ) {x : L}
    (u : x ∈ Submodule.span k t ^ j * Submodule.span k t') : ∃ y, (Algebra.trace K L (a ^ j * b * x), y) ∈ E := by
  generalize Algebra.trace K L = τ at h
  generalize hA : E.map (RingHom.fst K K) = A at h h'
  have A_j_le_F : ∀ x, x ∈ A ↔ ∃ y, (x, y) ∈ E := fun x => by simp [← hA]
  simp only [← A_j_le_F] at h ⊢
  have large_exponent_constant : ∀ x ∈ Submodule.span A m, τ x ∈ A := fun x a => by
    induction a using Submodule.span_induction with
    | mem x a => exact (h x a).1
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | smul c x _ a => rw [Subring.smul_def, map_smul]; exact mul_mem c.2 a
  refine large_exponent_constant _ (sum_elim_reindex (Submodule.span A m).toAddSubgroup (fun c x a => ?_) (fun γ b x (a : x ∈ Submodule.span A m) => ?_) h' j x u)
  · obtain ⟨q, e, b⟩ := sc c
    rw [b]
    exact Submodule.smul_mem _ (⟨q, (A_j_le_F q).2 ⟨q, e⟩⟩ : A) a
  · induction a using Submodule.span_induction with
    | mem x a => exact (h x a).2 γ b
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ a b => rw [mul_add]; exact add_mem a b
    | smul c x _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ c a
omit [DecidableEq σ] in
theorem adjoin_fg_separable_finite_dim [CharZero K] [Finite σ] (top : Subfield.closure (Set.range u) = ⊤) : (⊤ : IntermediateField ℚ K).FG ∧
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range u)) K ∧ Algebra.IsSeparable (IntermediateField.adjoin ℚ (Set.range u)) K := by
  have main_conclusion_quotients_generate_valuation_conditions : IntermediateField.adjoin ℚ (Set.range u) = ⊤ := eq_top_iff.2 fun x _ => (Subfield.closure_le (t := (IntermediateField.adjoin ℚ
    (Set.range u)).toSubfield)).2 (IntermediateField.subset_adjoin _ _) (top.ge (Subfield.mem_top x))
  have : FiniteDimensional (IntermediateField.adjoin ℚ (Set.range u)) K := .of_surjective (Algebra.linearMap _ K) fun x => ⟨⟨x, main_conclusion_quotients_generate_valuation_conditions.ge trivial⟩, rfl⟩
  exact ⟨main_conclusion_quotients_generate_valuation_conditions ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range u), this, inferInstance⟩
theorem pre [CharZero K] [CharZero L] [Finite σ] [Algebra K L] [FiniteDimensional K L] (ind : AlgebraicIndependent ℚ u)
    (top : Subfield.closure (Set.range u) = ⊤) (O : ValuationSubring L) (q : ∀ c : ℚ, (c : L) ∈ O) (joint_filter : O.valuation (algebraMap K L (u i)) < 1)
    (ga : ∀ P : MvPolynomial {j // j ≠ i} ℚ, P ≠ 0 → O.valuation (aeval (fun j => algebraMap K L (u j.1)) P) = 1) {G M : Submodule ℚ L}
    {H : ℕ → Submodule ℚ L} (I : Finset ℕ) (fg : G.FG) (paired_weight_bracket_h_e_op_o : ∀ r, (H r).FG) (teichmuller_rep_eval : M.FG) {s : ℕ} (s0 : 0 < s) {J g w : L} (kronecker_delta_index : w ≠ 0)
    (hy : (∀ g ∈ G, O.valuation g < O.valuation w) ∨ ((∀ g ∈ G, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ H r,
      O.valuation (η * J * algebraMap K L (u i)) ^ s < O.valuation w ^ r)) (gl_int_to_matrix_R : g ∈ M)
    (bad_place_set : O.valuation w ≤ O.valuation (g * J * algebraMap K L (u i)) ^ s) : ∃ (A : ValuationSubring K) (h : L) (n : ℕ) (m : Finset L) (κ : K)
      (T : L →ₗ[ℚ] K), (∀ a ∈ A, ∃ b, (a, b) ∈ set_indicator_representation u i) ∧ J ≠ 0 ∧ (κ, 0) ∈ set_indicator_representation u i ∧
      (∀ x ∈ M, (κ * Algebra.trace K L (h * J * x), T x) ∈ set_indicator_representation u i) ∧ M ⊓ LinearMap.ker T < M ∧
      (∀ x ∈ m, Algebra.trace K L x ∈ A ∧ ∀ γ ∈ G, h ^ s * γ * x ∈ Submodule.span A (m : Set L)) ∧
      ∀ r ∈ I, ∀ x ∈ G ^ n * H r, h ^ (s * n + r) * x * J ∈ Submodule.span A (m : Set L) := by
  obtain ⟨un, ev⟩ := is_discrete_valuation_ring_of_valuation_powers ind top (O.comap (algebraMap K L)) ((valuation_comap_ring_hom ..).2 joint_filter) fun P n => by
    have e : O.valuation (algebraMap K L _) = 1 := (congrArg O.valuation (comp_aeval_apply (fun j : {j // j ≠ i} => u j.1)
      (algebraMap K L).toRatAlgHom P)).trans (ga P n)
    exact (((O.comap (algebraMap K L)).valuation_le_one_iff _).2 ((O.valuation_le_one_iff _).1 e.le)).eq_of_not_lt fun z =>
      e.not_lt ((valuation_comap_ring_hom ..).1 z)
  obtain ⟨h, n, N, ⟨m, rfl⟩, comap_uniformizer_surjectivity, n1, shift_two⟩ := combined_construction O q un I fg paired_weight_bracket_h_e_op_o s0 kronecker_delta_index hy bad_place_set
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : L →ₗ[ℚ] K, ∀ x, Λ x = Algebra.trace K L (h * J * x) :=
    ⟨((Algebra.trace K L).toAddMonoidHom.comp (AddMonoidHom.mulLeft _)).toRatLinearMap, fun _ => rfl⟩
  obtain ⟨_, ⟨g₁, m₁, rfl⟩, max_valuation⟩ := fg_submodule_max_valuation_element (O.comap (algebraMap K L)) (fun c : ℚ => show algebraMap K L (c : K) ∈ O from
    (map_ratCast (algebraMap K L) c).symm ▸ q c) (teichmuller_rep_eval.map Λ)
  have sigma_tendsto_at_top := (not_le.1 (mt (ValuationSubring.valuation_le_one_iff ..).1 comap_uniformizer_surjectivity)).trans_le (max_valuation _ ⟨g, gl_int_to_matrix_R, by rw [hΛ, mul_right_comm]⟩)
  have joint_filter : (O.comap (algebraMap K L)).valuation (Λ g₁)⁻¹ < 1 := (map_inv₀ ..).trans_lt (inv_lt_one_of_one_lt₀ sigma_tendsto_at_top)
  obtain ⟨_, matrix_property, z0⟩ := ev _ ((ValuationSubring.valuation_le_one_iff ..).1 joint_filter.le)
  obtain rfl := z0 joint_filter
  have eval2_vanishing_specialized : ∀ a ∈ O.comap (algebraMap K L), ∃ b, (a, b) ∈ set_indicator_representation u i := fun a h => (ev a h).imp fun _ => And.left
  obtain ⟨T, hT⟩ := partial_fraction_linear_extension ind M (LinearMap.mulLeft ℚ (Λ g₁)⁻¹ ∘ₗ Λ) fun x m => eval2_vanishing_specialized _ ((ValuationSubring.valuation_le_one_iff ..).1
    ((map_mul ..).trans_le (by rw [map_inv₀]; exact inv_mul_le_one_of_le₀ (max_valuation _ ⟨x, m, rfl⟩) zero_le)))
  refine ⟨_, h, n, m, _, T, eval2_vanishing_specialized, fun e => comap_uniformizer_surjectivity (by rw [e, mul_zero, map_zero]; exact zero_mem _), matrix_property, fun x a => hΛ x ▸ hT x a,
    inf_lt_left.2 fun l => zero_ne_one ((l m₁).symm.trans (floor_div_unique ind (hT _ m₁) ?_)), fun x a => n1 x (Submodule.subset_span a), shift_two⟩
  rw [show (LinearMap.mulLeft ℚ (Λ g₁)⁻¹ ∘ₗ Λ) g₁ = 1 from inv_mul_cancel₀ fun e => by simp [e] at sigma_tendsto_at_top]
  exact one_mem _

end transcendence_bounded_freeness.dual_pair_separation.galois_descent_valuation
