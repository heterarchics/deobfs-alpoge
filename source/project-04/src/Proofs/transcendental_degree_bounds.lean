import Proofs.bounded_vanishing_degree

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.transcendental_zariski_degree
open MvPolynomial hiding funext
open bounded_degree_ideal_bounds.bounded_vanishing_limit (variety_closure_bounded_vanishing_limit bounded_by_m prime_set uniform_bounded_vanishing)
variable {k ι σ κ F : Type} [Field k]

section
variable [CommRing F] [Algebra k F] (y : σ → F)
def vanishing_ideal_cone_geometry (t : F) : Prop := ∃ P : MvPolynomial (Option σ) k, P ≠ 0 ∧ aeval (fun o : Option σ => o.elim t y) P = 0

theorem opt (t : F) (P : MvPolynomial (Option σ) k) :
    (optionEquivLeft k σ P).eval₂ (aeval y : MvPolynomial σ k →ₐ[k] F).toRingHom t = aeval (fun o : Option σ => o.elim t y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp => cases i <;> simp only [map_mul, Polynomial.eval₂_mul, hp] <;> simp

theorem linear_map_preserves_reduction [Fintype ι] (t : ι → F) (a : ι → σ) (h : ∀ i, vanishing_ideal_cone_geometry (k := k) y (t i)) : vanishing_ideal_cone_geometry (k := k) y (∑ i, y (a i) * t i) := by
  let _ := (aeval y : MvPolynomial σ k →ₐ[k] F).toRingHom.toAlgebra
  obtain ⟨p, p0, hp⟩ : ∑ i, y (a i) * t i ∈ Subalgebra.algebraicClosure (MvPolynomial σ k) F := sum_mem fun i _ => mul_mem
    (aeval_X (R := k) y (a i) ▸ Subalgebra.algebraMap_mem _ (X (a i)))
    ((h i).elim fun P hP => ⟨_, (map_ne_zero_iff _ (optionEquivLeft k σ).injective).2 hP.1, (opt y _ P).trans hP.2⟩)
  obtain ⟨P, rfl⟩ := (optionEquivLeft k σ).surjective p
  exact ⟨P, fun e => p0 (e ▸ map_zero _), (opt y _ P).symm.trans hp⟩

theorem norm_from_origin [IsDomain F] {t : F} (h : vanishing_ideal_cone_geometry (k := k) y t) (S : MvPolynomial (Option σ) k) (hS : aeval (fun o : Option σ => o.elim t y) S ≠ 0) :
    ∃ c : MvPolynomial σ k, c ≠ 0 ∧ aeval (fun o : Option σ => o.elim t y) S ∣ aeval y c := by
  let _ := (aeval y : MvPolynomial σ k →ₐ[k] F).toRingHom.toAlgebra
  obtain ⟨P, p0, hp⟩ := h
  have : IsAlgebraic (MvPolynomial σ k) (aeval (fun o : Option σ => o.elim t y) S) := by
    rw [← opt]
    exact Algebra.adjoin_le (S := Subalgebra.algebraicClosure (MvPolynomial σ k) F) (Set.singleton_subset_iff.2
      ⟨_, (map_ne_zero_iff _ (optionEquivLeft k σ).injective).2 p0, (opt y _ P).trans hp⟩) (Polynomial.aeval_mem_adjoin_singleton _ t)
  exact this.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hS)
end

theorem project_2 {R S : MvPolynomial (Option σ) k} (hR : Prime R) (h : ¬ R ∣ S) : ∃ c : MvPolynomial σ k, c ≠ 0 ∧ ∃ a b, rename some c = a * R + S * b := by
  have := (Ideal.span_singleton_prime hR.ne_zero).2 hR
  let π := Ideal.Quotient.mkₐ k (Ideal.span {R})
  have e : aeval (fun o : Option σ => o.elim (π (X none)) fun j => π (X (some j))) = π := algHom_ext fun o => by cases o <;> exact aeval_X _ _
  obtain ⟨c, c0, b, hb⟩ := norm_from_origin (fun j => π (X (some j))) (t := π (X none)) ⟨R, hR.ne_zero, by
    rw [e]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self R)⟩ S (by
    rw [e]; exact fun a => h (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 a)))
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ b
  have e' : aeval (fun j => π (X (some j))) c = π (rename some c) := by
    conv_rhs => rw [← e, aeval_rename]
    rfl
  rw [e, e', ← map_mul] at hb
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hb)
  exact ⟨c, c0, a, b, by rw [ha, sub_add_cancel]⟩

theorem max_fiber_cardinality (f : σ → MvPolynomial κ k) {e : ℕ} (h : ∀ i, (f i).totalDegree ≤ e) (P : MvPolynomial σ k) :
    (aeval f P).totalDegree ≤ P.totalDegree * e := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (le_totalDegree hd)

theorem ev (f : σ → MvPolynomial κ k) (x : κ → k) (P : MvPolynomial σ k) : eval x (aeval f P) = eval (fun i => eval x (f i)) P :=
  comp_aeval_apply f (aeval x) P

theorem good_pair_M_positive {a : MvPolynomial σ k} (h0 : a ≠ 0) (h : ¬ IsUnit a) : 0 < a.totalDegree := Nat.pos_of_ne_zero fun e => by
  rw [totalDegree_eq_zero_iff_eq_C] at e
  rw [e] at h h0
  exact h ((Ne.isUnit fun z => h0 (by rw [z, C_0])).map C)

theorem shift_deriv (i : σ) (a : MvPolynomial σ k) : (pderiv i a).totalDegree ≤ a.totalDegree - 1 := Finset.sup_le fun m hm => by
  have := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul ((coeff_pderiv a m).symm.trans_ne (mem_support_iff.1 hm))))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  exact Nat.le_sub_one_of_lt this

theorem trdeg_eq_via_adjoin_embedding [CharZero k] {R : MvPolynomial (Option σ) k} (h : pderiv none R = 0) : ∃ c, rename some c = R := by
  refine exists_rename_eq_of_vars_subset_range R _ (Option.some_injective σ) ?_
  rintro (_ | j) hj
  · obtain ⟨d, hd, h0⟩ := (mem_vars_iff_mem_support _).1 hj
    obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h0)))
    have := coeff_pderiv (i := none) R m
    rw [h] at this
    exact absurd this.symm (mul_ne_zero (mem_support_iff.1 hd) (Nat.cast_add_one_ne_zero _))
  · exact ⟨j, rfl⟩

def valuation_triviality_structure (δ : ℕ) (Z : Set (ι → k)) : Prop := ∀ x, (∀ A : MvPolynomial ι k, A.totalDegree ≤ δ → (∀ y ∈ Z, eval y A = 0) → eval x A = 0) → x ∈ Z
def full_diophantine_data (B : ℕ) (Z : Set (ι → k)) : Prop := ∃ 𝒵 : Set (Set (ι → k)), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = Z ∧ ∀ W ∈ 𝒵, prime_set W ∧ valuation_triviality_structure B W

section
variable {Z W : Set (ι → k)} {B B' : ℕ}
theorem valuation_triviality_structure.mono (h : valuation_triviality_structure B Z) (l : B ≤ B') : valuation_triviality_structure B' Z := fun x hx => h x fun A hA => hx A (hA.trans l)
theorem full_diophantine_data.mono (h : full_diophantine_data B Z) (l : B ≤ B') : full_diophantine_data B' Z := h.imp fun _ a => ⟨a.1.trans (Nat.cast_le.2 l), a.2.1, fun W hW => (a.2.2 W hW).imp_right (·.mono l)⟩
theorem full_diophantine_data.valuation_trivial (h : ∀ x, x ∉ Z) : full_diophantine_data B Z := ⟨∅, by simp, Set.sUnion_empty.trans (Set.eq_empty_of_forall_notMem h).symm, fun _ a => a.elim⟩
theorem full_diophantine_data.stab_union (h : full_diophantine_data B Z) (h' : full_diophantine_data B' W) : full_diophantine_data (B + B') (Z ∪ W) := by
  obtain ⟨a, a1, a2, a3⟩ := h
  obtain ⟨b, box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := h'
  exact ⟨a ∪ b, (Set.encard_union_le _ _).trans (Nat.cast_add (R := ℕ∞) B B' ▸ add_le_add a1 box_power), by rw [Set.sUnion_union, a2, box_scalar_multiple], fun V hV => hV.elim
    (fun h => (a3 V h).imp_right (·.mono (Nat.le_add_right _ _))) fun h => (card_le_two_pow_threshold V h).imp_right (·.mono (Nat.le_add_left _ _))⟩
end

variable [Fintype ι]
theorem mapped_sub [IsAlgClosed k] [Fintype σ] [Fintype κ] (word_map_in_power : uniform_bounded_vanishing) (D : ℕ) : ∃ c, ∀ (Z : Set (ι → k)) (w : MvPolynomial (ι ⊕ σ) k) (f : κ → MvPolynomial (ι ⊕ σ) k),
    valuation_triviality_structure D Z → w.totalDegree ≤ D → (∀ j, (f j).totalDegree ≤ D) → bounded_by_m c {z | ∃ x ∈ Z, ∃ s, eval (Sum.elim x s) w ≠ 0 ∧ z = fun j => eval (Sum.elim x s) (f j)} := by
  obtain ⟨c, hc⟩ := word_map_in_power k ((ι ⊕ σ) ⊕ κ) κ (D + 1)
  refine ⟨c, fun Z w f morphism_evaluation_at_points hw hf => ?_⟩
  have := hc ({A : MvPolynomial ι k // A.totalDegree ≤ D ∧ ∀ y ∈ Z, eval y A = 0} ⊕ κ) .inr
    (Sum.elim (fun A => rename (.inl ∘ .inl) A.1) fun j => X (.inr j) - rename .inl (f j)) (rename .inl w) (by
      rintro (A | j)
      · exact (totalDegree_rename_le _ _).trans (A.2.1.trans D.le_succ)
      · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).le.trans (Nat.le_add_left _ _))
          ((totalDegree_rename_le _ _).trans ((hf j).trans D.le_succ)))) ((totalDegree_rename_le _ _).trans (hw.trans D.le_succ))
  convert this using 1
  ext z
  constructor
  · rintro ⟨x, hx, s, h0, rfl⟩
    refine ⟨Sum.elim (Sum.elim x s) _, ⟨?_, (eval_rename _ _ _).trans_ne h0⟩, rfl⟩
    rintro (A | j)
    · exact (eval_rename _ _ _).trans (A.2.2 x hx)
    · simp [eval_rename]
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    refine ⟨(v ∘ .inl) ∘ .inl, morphism_evaluation_at_points _ fun A a b => by simpa only [Sum.elim_inl, eval_rename, Function.comp_assoc] using h1 (.inl ⟨A, a, b⟩), (v ∘ .inl) ∘ .inr, ?_⟩
    rw [Sum.elim_comp_inl_inr]
    exact ⟨(eval_rename _ _ _).symm.trans_ne h2, funext fun j => by simpa [eval_rename, sub_eq_zero] using h1 (.inr j)⟩

variable [DecidableEq ι] (u : Finset ι)
def gen {A : Type} [CommRing A] (x : ι → A) (s : ι ⊕ ι → A) : Option (ι ⊕ ι) → A
  | none => ∑ i, s (.inr i) * x i
  | some (.inl i) => if i ∈ u then x i else s (.inl i)
  | some (.inr i) => s (.inr i)
theorem eval_gen_monomial {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (x : ι → A) (s : ι ⊕ ι → A) :
    (fun o => f (gen u x s o)) = gen u (fun i => f (x i)) fun j => f (s j) := by
  funext o
  rcases o with _ | i | i <;> simp [gen, apply_ite f]
theorem gen_degree_bound (x : ι → MvPolynomial κ k) (s : ι ⊕ ι → MvPolynomial κ k) (hx : ∀ i, (x i).totalDegree ≤ 1) (hs : ∀ j, (s j).totalDegree ≤ 1) (o) :
    (gen u x s o).totalDegree ≤ 2 := by
  rcases o with _ | i | i
  · exact totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (Nat.add_le_add (hs _) (hx _))
  · rw [gen]
    split_ifs
    exacts [(hx _).trans one_le_two, (hs _).trans one_le_two]
  · exact (hs _).trans one_le_two
def substitution_hom (x : ι → k) : MvPolynomial (Option (ι ⊕ ι)) k →ₐ[k] MvPolynomial (ι ⊕ ι) k := aeval (gen u (fun i => C (x i)) X)
def depends_on_finitely_many_coords (Z : Set (ι → k)) : Prop := ∃ c : MvPolynomial (ι ⊕ ι) k, c ≠ 0 ∧ ∀ x ∈ Z, substitution_hom u x (rename some c) = 0

theorem substitution_hom_eq_zero_iff [Infinite k] (x : ι → k) (S : MvPolynomial (Option (ι ⊕ ι)) k) : substitution_hom u x S = 0 ↔ ∀ s, eval (gen u x s) S = 0 := by
  rw [MvPolynomial.funext_iff]
  simp only [substitution_hom, ev, eval_gen_monomial, eval_C, eval_X, map_zero]

theorem substitution_hom_zero_from_degree_bound [Infinite k] {Z : Set (ι → k)} {S : MvPolynomial (Option (ι ⊕ ι)) k} (h : ∀ y ∈ Z, substitution_hom u y S = 0) {x : ι → k}
    (hx : ∀ A : MvPolynomial ι k, A.totalDegree ≤ S.totalDegree * 2 → (∀ y ∈ Z, eval y A = 0) → eval x A = 0) : substitution_hom u x S = 0 := by
  refine (substitution_hom_eq_zero_iff u x S).2 fun s => ?_
  have := hx _ (max_fiber_cardinality _ (gen_degree_bound u X (fun j => C (s j)) (fun i => (totalDegree_X i).le) fun j => (totalDegree_C _).le.trans zero_le_one) S)
  simp only [ev, eval_gen_monomial, eval_C, eval_X] at this
  exact this fun y hy => (substitution_hom_eq_zero_iff u y S).1 (h y hy) s

theorem chain_property (x : ι → k) (i : ι) (P : MvPolynomial (Option (ι ⊕ ι)) k) :
    pderiv (.inr i) (substitution_hom u x P) = substitution_hom u x (pderiv (some (.inr i)) P) + C (x i) * substitution_hom u x (pderiv none P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [substitution_hom]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p o hp =>
    have : pderiv (.inr i) (substitution_hom u x (X o)) = substitution_hom u x (pderiv (some (.inr i)) (X o)) + C (x i) * substitution_hom u x (pderiv none (X o)) := by
      rcases o with _ | j | j
      · simp [substitution_hom, gen, Pi.single_apply]
      · by_cases h : j ∈ u <;> simp [substitution_hom, gen, h]
      · by_cases h : j = i <;> simp [substitution_hom, gen, h]
    simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul, hp, this]
    ring

theorem clear (R : MvPolynomial (Option (ι ⊕ ι)) k) (A : MvPolynomial ι k) :
    ∃ (n : ℕ) (S : MvPolynomial (Option (ι ⊕ ι)) k), ∀ x, substitution_hom u x R = 0 → substitution_hom u x S = substitution_hom u x (pderiv none R) ^ n * C (eval x A) := by
  induction A using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun x _ => by simp [substitution_hom]⟩
  | add p q hp hq =>
    obtain ⟨n, S, h⟩ := hp
    obtain ⟨m, T, g⟩ := hq
    exact ⟨n + m, pderiv none R ^ m * S + pderiv none R ^ n * T, fun x hx => by simp only [map_add, map_mul, map_pow, h x hx, g x hx]; ring⟩
  | mul_X p i hp =>
    obtain ⟨n, S, h⟩ := hp
    refine ⟨n + 1, S * -pderiv (some (.inr i)) R, fun x hx => ?_⟩
    have := chain_property u x i R
    rw [hx, map_zero] at this
    simp only [map_mul, map_neg, h x hx, eval_X, neg_eq_of_add_eq_zero_right this.symm]
    ring

theorem prime_vanishing_implies_bound {Z : Set (ι → k)} {R : MvPolynomial (Option (ι ⊕ ι)) k} (hR : Prime R) (h : ∀ x ∈ Z, substitution_hom u x R = 0 ∧ substitution_hom u x (pderiv none R) ≠ 0)
    (d : ¬ depends_on_finitely_many_coords u Z) : prime_set Z := by
  refine ⟨by_contra fun e => d ⟨1, one_ne_zero, fun x hx => (e ⟨x, hx⟩).elim⟩, fun A B hAB => ?_⟩
  choose n S e using clear u R
  have f : ∀ A, R ∣ S A → ∀ x ∈ Z, eval x A = 0 := fun A ⟨b, hb⟩ x hx => by
    have := e A x (h x hx).1
    rw [hb, map_mul, (h x hx).1, zero_mul] at this
    exact C_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (h x hx).2))
  refine (hR.dvd_or_dvd (by_contra fun c => d ((project_2 hR c).imp fun c ⟨c0, a, b, hc⟩ => ⟨c0, fun x hx => ?_⟩))).imp (f A) (f B)
  rw [hc, map_add, map_mul, map_mul, map_mul, (h x hx).1, e A x (h x hx).1, e B x (h x hx).1, mul_mul_mul_comm, ← C_mul, ← map_mul, hAB x hx]
  simp

theorem rel {Z : Set (ι → k)} (h : ∀ i ∉ u, depends_on_finitely_many_coords (insert i u) Z) : ∃ R, R ≠ 0 ∧ ∀ x ∈ Z, substitution_hom u x R = 0 := by
  have mk_valuation_data_entropy_decomposition_determinant : ∀ (v : Option (ι ⊕ ι) → Z → MvPolynomial (ι ⊕ ι) k) (P : MvPolynomial (Option (ι ⊕ ι)) k) x, aeval v P x = aeval (fun o => v o x) P :=
    fun v P x => comp_aeval_apply v (Pi.evalAlgHom k _ x) P
  obtain ⟨R, poly_f, hR⟩ := linear_map_preserves_reduction (k := k) (fun j (x : Z) => gen u (fun i => C (x.1 i)) (X (R := k)) (some j)) (fun i x => C (x.1 i)) .inr fun i => by
    by_cases hi : i ∈ u
    · exact ⟨X none - X (some (.inl i)), sub_ne_zero.2 (X_injective.ne (by simp)), funext fun x => by simp [gen, hi]⟩
    obtain ⟨c, c0, hc⟩ := h i hi
    refine ⟨rename (fun j => if j = .inl i then none else some j) c, (map_ne_zero_iff _ (rename_injective _ fun a b e => by grind)).2 c0, funext fun x => ?_⟩
    rw [mk_valuation_data_entropy_decomposition_determinant, Pi.zero_apply, ← hc x.1 x.2, substitution_hom, aeval_rename, aeval_rename]
    refine congrArg (aeval · c) (funext ?_)
    rintro (j | j)
    · by_cases e : j = i <;> simp [gen, e]
    · simp [gen]
  refine ⟨R, poly_f, fun x hx => Eq.trans (congrArg (aeval · R) (funext fun o => ?_)) ((mk_valuation_data_entropy_decomposition_determinant _ R ⟨x, hx⟩).symm.trans (congrFun hR _))⟩
  cases o
  · simp [gen]
  · rfl

variable [IsAlgClosed k] [CharZero k] (word_map_in_power : uniform_bounded_vanishing)
include word_map_in_power
theorem nondegenerate_locus (p : Set (ι → k) → Prop) (hp : ∀ Z W, W ⊆ Z → p Z → p W) (H : ∀ δ, ∃ B, ∀ Z, valuation_triviality_structure δ Z → p Z → depends_on_finitely_many_coords u Z → full_diophantine_data B Z) (c : ℕ) :
    ∀ δ, ∃ B, ∀ Z R, valuation_triviality_structure δ Z → p Z → R ≠ 0 → R.totalDegree < c → (∀ x ∈ Z, substitution_hom u x R = 0) → full_diophantine_data B Z := by
  induction c with
  | zero => exact fun _ => ⟨0, fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ c ih =>
    intro δ
    obtain ⟨sl2_triple_module_conversion, h1⟩ := ih (δ + c * 2)
    obtain ⟨e, he⟩ := mapped_sub (k := k) (ι := ι) (σ := ι ⊕ ι) (κ := ι) word_map_in_power (δ + c * 2 + 1)
    obtain ⟨etale_lifting, h2⟩ := H e
    obtain ⟨e_base_sequence, h0⟩ := H δ
    refine ⟨e_base_sequence + sl2_triple_module_conversion + etale_lifting + e + 1 + sl2_triple_module_conversion, fun Z R morphism_evaluation_at_points h_orthogonal_family_z poly_f hc hR => ?_⟩
    have sub : ∀ S, S ≠ 0 → S.totalDegree < c → full_diophantine_data sl2_triple_module_conversion {x ∈ Z | substitution_hom u x S = 0} := fun S s0 hS => h1 _ S
      (fun x hx => ⟨morphism_evaluation_at_points x fun A a b => hx A (by omega) fun y hy => b y hy.1, substitution_hom_zero_from_degree_bound u (fun y hy => hy.2) fun A a => hx A (by omega)⟩)
      (hp _ _ (fun _ => And.left) h_orthogonal_family_z) s0 hS fun _ => And.right
    by_cases un : IsUnit R
    · exact .valuation_trivial fun x hx => (un.map (substitution_hom u x)).ne_zero (hR x hx)
    rcases irreducible_or_factor un with ir | ⟨a, b, ha, hb, rfl⟩
    · by_cases d0 : pderiv none R = 0
      · obtain ⟨q, rfl⟩ := trdeg_eq_via_adjoin_embedding d0
        exact (h0 Z morphism_evaluation_at_points h_orthogonal_family_z ⟨q, fun z => poly_f (by rw [z, map_zero]), hR⟩).mono (by omega)
      have d1 := shift_deriv none R
      have d2 := good_pair_M_positive poly_f un
      have norm_ratio_bound_special : valuation_triviality_structure e (variety_closure_bounded_vanishing_limit {x ∈ Z | substitution_hom u x (pderiv none R) ≠ 0}) := by
        have := he Z _ (fun i => X (.inl i)) (morphism_evaluation_at_points.mono (by omega)) ((max_fiber_cardinality _ (gen_degree_bound u (fun i => X (.inl i)) (fun j => X (.inr j))
          (fun _ => (totalDegree_X _).le) fun _ => (totalDegree_X _).le) (pderiv none R)).trans (by omega)) fun _ => (totalDegree_X _).le.trans (by omega)
        simp only [ev, eval_gen_monomial, eval_X, Sum.elim_inl, Sum.elim_inr, exists_and_right, ← and_assoc, exists_eq_right', Ne, ← not_forall, ← substitution_hom_eq_zero_iff] at this
        exact fun x hx => this x fun A a b => hx A a fun y hy => hy A b
      have le : variety_closure_bounded_vanishing_limit {x ∈ Z | substitution_hom u x (pderiv none R) ≠ 0} ⊆ Z := fun x hx => morphism_evaluation_at_points x fun A _ b => hx A fun y hy => b y hy.1
      have g : full_diophantine_data (e_base_sequence + sl2_triple_module_conversion + etale_lifting + e + 1) (variety_closure_bounded_vanishing_limit {x ∈ Z | substitution_hom u x (pderiv none R) ≠ 0}) := by
        by_cases d : depends_on_finitely_many_coords u {x ∈ Z | substitution_hom u x (pderiv none R) ≠ 0}
        · exact (h2 _ norm_ratio_bound_special (hp _ _ le h_orthogonal_family_z) (d.imp fun q hq => ⟨hq.1, fun x hx => substitution_hom_zero_from_degree_bound u hq.2 fun A _ => hx A⟩)).mono (by omega)
        · obtain ⟨⟨x, hx⟩, choice_alpha_exponential_bound⟩ := prime_vanishing_implies_bound u ir.prime (fun x hx => ⟨hR x hx.1, hx.2⟩) d
          refine ⟨{_}, by rw [Set.encard_singleton]; exact Nat.one_le_cast.2 (by omega), Set.sUnion_singleton _, ?_⟩
          rintro _ rfl
          exact ⟨⟨⟨x, fun A a => a x hx⟩, fun A B h => (choice_alpha_exponential_bound A B fun y hy => h y fun A a => a y hy).imp (fun a y hy => hy A a) fun a y hy => hy B a⟩,
            norm_ratio_bound_special.mono (by omega)⟩
      convert g.stab_union (sub _ d0 (by omega)) using 1
      exact Set.Subset.antisymm (fun x hx => (em' _).imp (fun h A a => a x ⟨hx, h⟩) fun h => ⟨hx, h⟩) (Set.union_subset le fun _ => And.left)
    · have a0 := left_ne_zero_of_mul poly_f
      have index_three := right_ne_zero_of_mul poly_f
      have d1 := good_pair_M_positive a0 ha
      have d2 := good_pair_M_positive index_three hb
      rw [totalDegree_mul_of_isDomain a0 index_three] at hc
      convert ((sub a a0 (by omega)).stab_union (sub b index_three (by omega))).mono (show _ ≤ e_base_sequence + sl2_triple_module_conversion + etale_lifting + e + 1 + sl2_triple_module_conversion by omega) using 1
      exact Set.Subset.antisymm (fun x hx => (mul_eq_zero.1 ((map_mul _ a b).symm.trans (hR x hx))).imp (And.intro hx) (And.intro hx))
        (Set.union_subset (fun _ => And.left) fun _ => And.left)

theorem rank_one_matrix_map (n : ℕ) : ∀ δ, ∃ B, ∀ Z : Set (ι → k), valuation_triviality_structure δ Z → {u | ¬ depends_on_finitely_many_coords u Z}.ncard < n → full_diophantine_data B Z := by
  induction n with
  | zero => exact fun _ => ⟨0, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro δ
    obtain ⟨e, he⟩ := mapped_sub (k := k) (ι := ι) (σ := ι ⊕ ι) (κ := Option (ι ⊕ ι)) word_map_in_power (δ + 2)
    choose B hB using fun u : Finset ι => nondegenerate_locus u word_map_in_power (fun Z : Set (ι → k) => ({v | ¬ depends_on_finitely_many_coords v Z} \ {u}).ncard < n)
      (fun Z W l h => lt_of_le_of_lt (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left fun v (fatou_component : ¬ depends_on_finitely_many_coords v W) (d : depends_on_finitely_many_coords v Z) =>
        fatou_component (d.imp fun _ a => ⟨a.1, fun x hx => a.2 x (l hx)⟩))) h)
      (fun δ => (ih δ).imp fun B h Z a b d => h Z a (lt_of_le_of_lt (Set.ncard_le_ncard (Set.subset_sdiff_singleton Set.Subset.rfl fun z => z d)) b)) (e + 1) δ
    refine ⟨∑ u, B u, fun Z morphism_evaluation_at_points hn => ?_⟩
    by_cases d : depends_on_finitely_many_coords ∅ Z
    · obtain ⟨c, c0, hc⟩ := d
      refine .valuation_trivial fun x hx => c0 (Eq.trans ?_ (hc x hx))
      rw [substitution_hom, aeval_rename]
      refine (aeval_X_left_apply c).symm.trans (congrArg (aeval · c) (funext ?_))
      rintro (j | j) <;> simp [gen]
    obtain ⟨u, hu, max_valuation⟩ := Set.exists_max_image {u | ¬ depends_on_finitely_many_coords u Z} Finset.card (Set.toFinite _) ⟨∅, d⟩
    obtain ⟨R, poly_f, hR⟩ := rel u fun i hi => by_contra fun a => Nat.not_succ_le_self _ ((Finset.card_insert_of_notMem hi).ge.trans (max_valuation _ a))
    obtain ⟨z, hz⟩ : ∃ z, eval z R ≠ 0 := by_contra fun a => poly_f (MvPolynomial.funext fun z => (not_not.1 (not_exists.1 a z)).trans (map_zero _).symm)
    have := he Z 1 (gen u (fun i => X (.inl i)) fun j => X (.inr j)) (morphism_evaluation_at_points.mono (by omega)) (by simp) (fun o => (gen_degree_bound u _ _
      (fun _ => (totalDegree_X _).le) (fun _ => (totalDegree_X _).le) o).trans (Nat.le_add_left 2 δ)) z
    simp only [eval_gen_monomial, eval_X, Sum.elim_inl, Sum.elim_inr] at this
    by_contra g
    refine hz (this (fun A a b => by_contra fun a0 => g ((hB u Z A morphism_evaluation_at_points ?_ (fun z => a0 (by rw [z, map_zero])) (Nat.lt_succ_of_le a) fun x hx =>
      (substitution_hom_eq_zero_iff u x A).2 fun s => b _ ⟨x, hx, s, by simp, rfl⟩).mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)))) R ?_)
    · exact (Set.ncard_sdiff_singleton_lt_of_mem hu).trans_le (Nat.le_of_lt_succ hn)
    · rintro _ ⟨x, hx, s, -, rfl⟩
      exact (substitution_hom_eq_zero_iff u x R).1 (hR x hx) s

theorem comp (δ : ℕ) : ∃ B, ∀ Z : Set (ι → k), valuation_triviality_structure δ Z → full_diophantine_data B Z :=
  (rank_one_matrix_map word_map_in_power ((Set.univ : Set (Finset ι)).ncard + 1) δ).imp fun _ h Z a => h Z a (Nat.lt_succ_of_le (Set.ncard_le_ncard (Set.subset_univ _)))

end derivation_approximation_framework.transcendental_zariski_degree
