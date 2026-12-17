import Proofs.linear_derivation_polynomial

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open Polynomial

variable {L P : Type} [Field L] [CharZero L] [CommRing P] {n : ℕ} {T : Fin (n + 1) → L} {O : ValuationSubring L}

abbrev tail_2 (T : Fin (n + 1) → L) : Fin n → L := fun i => T i.succ
def mvPolynomial_eval_ring_hom {σ : Type} (T : σ → L) : MvPolynomial σ ℚ →+* L :=
  (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom
@[simp] theorem mvPolynomial_eval_ring_hom_eq_aeval {σ : Type} (T : σ → L) (f : MvPolynomial σ ℚ) : mvPolynomial_eval_ring_hom T f = MvPolynomial.aeval T f := rfl
theorem mvPolynomial_eval_mem_subring {σ S : Type} [SetLike S L] [SubringClass S L] (A : S) {x : σ → L} (hx : ∀ i, x i ∈ A)
    (hq : ∀ q : ℚ, (q : L) ∈ A) (f : MvPolynomial σ ℚ) : mvPolynomial_eval_ring_hom x f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using hq a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using hx i)
theorem algebraic_independent_consequence {σ : Type} {y y' : σ → L} (h : AlgebraicIndependent ℚ y') (h1 : ∀ i, y' i = y i ∨ y' i = (y i)⁻¹) :
    fraction_ring_embedding (kernel_sub y) (mvPolynomial_eval_ring_hom y') := by
  refine subfield_membership_implies_property (algebraicIndependent_iff_injective_aeval.1 h) (mvPolynomial_eval_mem_subring _ (fun i => ?_) (SubfieldClass.ratCast_mem _))
    fun i => ?_
  · rcases h1 i with e | e <;> rw [e]
    exacts [mem_adjoin_range_T y i, inv_mem (mem_adjoin_range_T y i)]
  · have : y' i ∈ Subfield.closure (Set.range (mvPolynomial_eval_ring_hom y')) := Subfield.subset_closure ⟨MvPolynomial.X i, by simp⟩
    rcases h1 i with e | e <;> rw [e] at this
    exacts [this, inv_mem_iff.1 this]
theorem nat_is_unit_in_mvPolynomial {σ : Type} (m : ℕ) (h : m ≠ 0) : IsUnit (m : MvPolynomial σ ℚ) := by
  simpa using (Ne.isUnit (Nat.cast_ne_zero.2 h : (m : ℚ) ≠ 0)).map (MvPolynomial.C (σ := σ) (R := ℚ))

structure small_leading_coefficient (T : Fin (n + 1) → L) (O : ValuationSubring L) : Prop where
  ne : T 0 ≠ 0
  lt : O.valuation (T 0) < 1
  one : ∀ c ∈ kernel_sub (tail_2 T), c ≠ 0 → O.valuation c = 1

theorem small_leading_coefficient.mem_2 (h : small_leading_coefficient T O) {c : L} (hc : c ∈ kernel_sub (tail_2 T)) : c ∈ O := by
  by_cases h0 : c = 0
  · rw [h0]; exact zero_mem O
  · exact (O.valuation_le_one_iff _).1 (h.one c hc h0).le
theorem small_leading_coefficient.eq (h : small_leading_coefficient T O) {a c c' : L} (hc : c ∈ kernel_sub (tail_2 T)) (hc' : c' ∈ kernel_sub (tail_2 T)) (l : O.valuation (a - c) < 1)
    (l' : O.valuation (a - c') < 1) : c = c' := by
  by_contra hn
  have := O.valuation.map_sub_lt l' l
  rw [sub_sub_sub_cancel_left, h.one _ (sub_mem hc hc') (sub_ne_zero.2 hn)] at this
  exact lt_irrefl _ this
theorem tail_span_le_full_span (T : Fin (n + 1) → L) : kernel_sub (tail_2 T) ≤ kernel_sub T :=
  IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)

def var_index_eq (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  MvPolynomial.aeval (Fin.cons 0 MvPolynomial.X)
theorem drop_first_var_X0_eq_zero : var_index_eq n (MvPolynomial.X 0) = 0 := by simp [var_index_eq]
theorem drop_first_var_X_succ_eq_X (i : Fin n) : var_index_eq n (MvPolynomial.X i.succ) = MvPolynomial.X i := by simp [var_index_eq]
theorem drop_first_var_divisibility (J : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial.X 0 ∣ J - MvPolynomial.rename Fin.succ (var_index_eq n J) := by
  induction J using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [drop_first_var_X0_eq_zero]
    · rw [map_mul, drop_first_var_X_succ_eq_X, map_mul, MvPolynomial.rename_X, ← sub_mul]; exact hp.mul_right _
theorem drop_first_var_rename_succ_left_inv (F : MvPolynomial (Fin n) ℤ) : var_index_eq n (MvPolynomial.rename Fin.succ F) = F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.rename_X, drop_first_var_X_succ_eq_X]
theorem drop_first_var_nonzero_of_not_div {J : MvPolynomial (Fin (n + 1)) ℤ} (h : ¬ MvPolynomial.X 0 ∣ J) : var_index_eq n J ≠ 0 := fun e =>
  h (by simpa [e] using drop_first_var_divisibility J)
theorem evaluation_rename_succ_compat (F : MvPolynomial (Fin n) ℤ) : eval_ring_hom_transcendence_valuation_bounds_3 (tail_2 T) F = eval_ring_hom_transcendence_valuation_bounds_3 T (MvPolynomial.rename Fin.succ F) := by
  rw [adjoin_aeval_eq, adjoin_aeval_eq, MvPolynomial.aeval_rename]; rfl
theorem algebraic_independent_shifted (h : AlgebraicIndependent ℚ T) : AlgebraicIndependent ℚ (tail_2 T) := h.comp _ (Fin.succ_injective n)

theorem Over.over_implies (h : AlgebraicIndependent ℚ T) (hO : Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O) : small_leading_coefficient T O := by
  have u : ∀ F, F ≠ 0 → O.valuation (eval_ring_hom_transcendence_valuation_bounds_3 (tail_2 T) F) = 1 := fun F hF => by
    rw [evaluation_rename_succ_compat]
    refine hO.mem_and_inv_mem_implies_reduction_nonzero fun d => hF ?_
    have := map_dvd (var_index_eq n) d
    rwa [drop_first_var_X0_eq_zero, drop_first_var_rename_succ_left_inv, zero_dvd_iff] at this
  refine ⟨h.ne_zero 0, (valuation_ring_element_in_valuation h hO).lt, fun c hc h0 => ?_⟩
  have hF := algebraic_independence_implies_property (algebraic_independent_shifted h)
  obtain ⟨x, y, hy, e⟩ := hF.lift_fraction_ring ⟨c, hc⟩
  have hx : x ≠ 0 := by rintro rfl; exact mul_ne_zero h0 (hF.map_ne_zero_2 hy) (e.trans (map_zero _))
  have := congrArg O.valuation e
  rwa [map_mul, u x hx, u y hy, mul_one] at this
theorem Over.over_valuation_bound (hO : Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O) (J : MvPolynomial (Fin (n + 1)) ℤ) :
    O.valuation (eval_ring_hom_transcendence_valuation_bounds_3 T J - eval_ring_hom_transcendence_valuation_bounds_3 (tail_2 T) (var_index_eq n J)) < 1 := by
  rw [evaluation_rename_succ_compat, ← map_sub]; exact (hO _).2.2 (drop_first_var_divisibility J)

abbrev eval_ring_hom_transcendence_valuation_bounds_2 (j : P →+* L) (s : L) : P[X] →+* L := eval₂RingHom j s
variable {j : P →+* L} {s : L}
theorem eval_ring_hom_X_transcendence_valuation_bounds : eval_ring_hom_transcendence_valuation_bounds_2 j s X = s := eval₂_X _ _
theorem eval_ring_hom_C_transcendence_valuation_bounds (x : P) : eval_ring_hom_transcendence_valuation_bounds_2 j s (C x) = j x := eval₂_C _ _
theorem eval_ring_hom_mem_subring_transcendence_valuation_bounds {S : Type} [SetLike S L] [SubringClass S L] (A : S) (h : ∀ x, j x ∈ A) (hs : s ∈ A) (x : P[X]) :
    eval_ring_hom_transcendence_valuation_bounds_2 j s x ∈ A := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial m a => rw [coe_eval₂RingHom, eval₂_monomial]; exact mul_mem (h a) (pow_mem hs m)
theorem fraction_ring_embedding.k (hκ : fraction_ring_embedding (kernel_sub (tail_2 T)) j) (x : P) : j x ∈ kernel_sub (tail_2 T) := by
  obtain ⟨b, hb⟩ := hκ.mem x; rw [hb]; exact b.2

theorem small_leading_coefficient.over (h : small_leading_coefficient T O) (hκ : fraction_ring_embedding (kernel_sub (tail_2 T)) j) (hs : O.valuation s < 1) : Over (eval_ring_hom_transcendence_valuation_bounds_2 j s) X O := by
  have m := eval_ring_hom_mem_subring_transcendence_valuation_bounds O (fun x => h.mem_2 (hκ.k x)) ((O.valuation_le_one_iff _).1 hs.le)
  have l : ∀ x, O.valuation (eval_ring_hom_transcendence_valuation_bounds_2 j s (X * x)) < 1 := fun x => by
    rw [map_mul, map_mul, eval_ring_hom_X_transcendence_valuation_bounds]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (m x))) hs
  refine fun x => ⟨m x, fun hx => ?_, by rintro ⟨y, rfl⟩; exact l y⟩
  obtain ⟨y, hy⟩ := X_dvd_sub_C (p := x)
  have := l y
  rw [← hy, map_sub, eval_ring_hom_C_transcendence_valuation_bounds] at this
  exact X_dvd_iff.2 (hκ.inj ((h.eq (hκ.k _) (zero_mem _) this (by rwa [sub_zero])).trans (map_zero j).symm))

variable [IsDomain P] [UniqueFactorizationMonoid P]

theorem small_leading_coefficient.lift_fraction_ring (h : small_leading_coefficient T O) (hκ : fraction_ring_embedding (kernel_sub (tail_2 T)) j) (hs : O.valuation s < 1) (hK : s ∈ kernel_sub T) {c : P}
    (hc : T 0 = j c * s) : fraction_ring_embedding (kernel_sub T) (eval_ring_hom_transcendence_valuation_bounds_2 j s) := by
  have s0 : s ≠ 0 := by rintro rfl; exact h.ne (by rw [hc, mul_zero])
  have m : ∀ x, eval_ring_hom_transcendence_valuation_bounds_2 j s x ∈ Subfield.closure (Set.range (eval_ring_hom_transcendence_valuation_bounds_2 j s)) := fun x => Subfield.subset_closure ⟨x, rfl⟩
  refine subfield_membership_implies_property ((injective_iff_map_eq_zero _).2 fun x hx => ?_) (eval_ring_hom_mem_subring_transcendence_valuation_bounds _ (fun x => tail_span_le_full_span T (hκ.k x)) hK)
    (Fin.cases ?_ fun i => ?_)
  · by_contra h0
    obtain ⟨k, a, ha, rfl⟩ := WfDvdMonoid.max_power_factor h0 prime_X.irreducible
    rw [map_mul, map_pow, eval_ring_hom_X_transcendence_valuation_bounds] at hx
    have := (h.over hκ hs).mem_and_inv_mem_implies_reduction_nonzero ha
    rw [(mul_eq_zero.1 hx).resolve_left (pow_ne_zero k s0), map_zero] at this
    exact zero_ne_one this
  · have := m (C c * X)
    rwa [map_mul, eval_ring_hom_C_transcendence_valuation_bounds, eval_ring_hom_X_transcendence_valuation_bounds, ← hc] at this
  · obtain ⟨x, y, hy, e⟩ := hκ.lift_fraction_ring ⟨_, mem_adjoin_range_T (tail_2 T) i⟩
    have := div_mem (m (C x)) (m (C y))
    rwa [eval_ring_hom_C_transcendence_valuation_bounds, eval_ring_hom_C_transcendence_valuation_bounds, ← e, mul_div_cancel_right₀ _ (hκ.map_ne_zero_2 hy)] at this

theorem small_leading_coefficient.exists_c_close_to_b (h : small_leading_coefficient T O) (hκ : fraction_ring_embedding (kernel_sub (tail_2 T)) j) (b : kernel_sub T) (hb : (b : L) ∈ O) :
    ∃ c ∈ kernel_sub (tail_2 T), O.valuation (b - c) < 1 := by
  have hO := h.over hκ h.lt
  obtain ⟨x, y, -, e, hr⟩ := (h.lift_fraction_ring hκ h.lt (mem_adjoin_range_T T 0) (c := 1) (by simp)).subgroup_map b
  have residual_vector : j (y.coeff 0) ≠ 0 := hκ.map_ne_zero_2 fun e => hr X O prime_X hO hb (X_dvd_iff.2 e)
  have hx := (hO _).2.2 (X_dvd_sub_C (p := x))
  have hy := (hO _).2.2 (X_dvd_sub_C (p := y))
  rw [map_sub, eval_ring_hom_C_transcendence_valuation_bounds] at hx hy
  refine ⟨_, div_mem (hκ.k (x.coeff 0)) (hκ.k (y.coeff 0)), ?_⟩
  have e' : (b : L) - j (x.coeff 0) / j (y.coeff 0) =
      (eval_ring_hom_transcendence_valuation_bounds_2 j (T 0) x - j (x.coeff 0) - b * (eval_ring_hom_transcendence_valuation_bounds_2 j (T 0) y - j (y.coeff 0))) / j (y.coeff 0) := by
    rw [← e]; change _ = ((b : L) * _ - _ - _) / _; field_simp; ring
  rw [e', map_div₀, h.one _ (hκ.k _) residual_vector, div_one]
  refine O.valuation.map_sub_lt hx ?_
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hb)) hy

theorem coeff_vanishes_at_zero (a : O) : IsLocalRing.residue O a = 0 ↔ O.valuation a < 1 :=
  (IsLocalRing.residue_eq_zero_iff a).trans (O.valuation_lt_one_iff a)

theorem small_leading_coefficient.exists_preimage_under_j (h : small_leading_coefficient T O) (hκ : fraction_ring_embedding (kernel_sub (tail_2 T)) j) (hs : O.valuation s < 1) {b c : L}
    (hb : (eval_ring_hom_transcendence_valuation_bounds_2 j s).IsIntegralElem b) (hc : c ∈ kernel_sub (tail_2 T)) (l : O.valuation (b - c) < 1) : ∃ r, j r = c := by
  have hO := h.over hκ hs
  have unit_submodule_one : b ∈ O := (int_independent_of_index _).1 hb O fun x => (hO x).1
  let ρ := IsLocalRing.residue O
  let j' : P[X] →+* O := (eval_ring_hom_transcendence_valuation_bounds_2 j s).codRestrict O fun x => (hO x).1
  let ι : kernel_sub (tail_2 T) →+* O := (algebraMap (kernel_sub (tail_2 T)) L).codRestrict O fun x => h.mem_2 x.2
  let transition_jacobian_identity : P →+* kernel_sub (tail_2 T) := j.codRestrict _ hκ.k
  have e : ρ.comp j' = (ρ.comp ι).comp (transition_jacobian_identity.comp constantCoeff) := RingHom.ext fun x => by
    change ρ (j' x) = ρ (ι (transition_jacobian_identity (x.coeff 0)))
    rw [← sub_eq_zero, ← map_sub, coeff_vanishes_at_zero]
    have := (hO _).2.2 (X_dvd_sub_C (p := x))
    rwa [map_sub, eval_ring_hom_C_transcendence_valuation_bounds] at this
  obtain ⟨Q, hQ, h0⟩ := hb
  have h1 : Q.eval₂ j' ⟨b, unit_submodule_one⟩ = 0 := Subtype.ext ((hom_eval₂ Q j' O.subtype _).trans h0)
  have h2 : ρ ⟨b, unit_submodule_one⟩ = (ρ.comp ι) ⟨c, hc⟩ := by
    change _ = ρ (ι _); rw [← sub_eq_zero, ← map_sub, coeff_vanishes_at_zero]; exact l
  have h3 := hom_eval₂ Q j' ρ ⟨b, unit_submodule_one⟩
  rw [h1, map_zero, e, h2, ← hom_eval₂] at h3
  have h4 := (map_eq_zero _).1 h3.symm
  refine hκ.integral_element_in_image_transcendence_valuation_bounds (b := ⟨c, hc⟩) ⟨Q.map constantCoeff, hQ.map _, ?_⟩
  rw [eval₂_map]
  exact (hom_eval₂ Q (transition_jacobian_identity.comp constantCoeff) (algebraMap (kernel_sub (tail_2 T)) L) _).symm.trans (by rw [h4, map_zero])

theorem small_leading_coefficient.grow_function (ext : field_extension_lift_root_data) (h : small_leading_coefficient T O) (hT : AlgebraicIndependent ℚ T) {a : L} {D : ℕ} {B : ℝ} (ha : lattice_reindexing_linear_maps T a D B)
    {F : MvPolynomial (Fin n) ℤ} (l : O.valuation (a - eval_ring_hom_transcendence_valuation_bounds_3 (tail_2 T) F) < 1) : T_structure F D B := by
  intro t r h1 h2
  have hκ := algebraic_independent_consequence (y := tail_2 T) (algebraic_independent_shifted hT) fun _ => .inl rfl
  have hO := h.over hκ h.lt
  have hi : ∀ b ∈ integral_closure_with_rationals T, (eval_ring_hom_transcendence_valuation_bounds_2 (mvPolynomial_eval_ring_hom (tail_2 T)) (T 0)).IsIntegralElem b := fun b hb => (int_independent_of_index _).2 fun V hV =>
    mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 hb V (Fin.cases (by simpa using hV X) fun i => by simpa using hV (C (MvPolynomial.X i)))
      fun q => by simpa using hV (C (MvPolynomial.C q))
  let ρ : integral_closure_with_rationals T →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp
    ((integral_closure_with_rationals T).subtype.codRestrict O fun b => (int_independent_of_index _).1 (hi b b.2) O fun x => (hO x).1)
  have hρ : ∀ b : integral_closure_with_rationals T, ρ.rangeRestrict b = 0 ↔ O.valuation (b : L) < 1 := fun b =>
    Subtype.ext_iff.trans (coeff_vanishes_at_zero _)
  let eval_nonvanishing : (MvPolynomial (Fin n) ℚ)[X] →+* integral_closure_with_rationals T := (eval_ring_hom_transcendence_valuation_bounds_2 (mvPolynomial_eval_ring_hom (tail_2 T)) (T 0)).codRestrict _
    (eval_ring_hom_mem_subring_transcendence_valuation_bounds _ (mvPolynomial_eval_mem_subring _ (fun i => mem_adjoin_of_mem_transcendence_valuation_bounds T _) (mem_adjoin_of_ratCast T)) (mem_adjoin_of_mem_transcendence_valuation_bounds T 0))
  obtain ⟨ψ, hψ⟩ := ext _ _ ℂ (ρ.rangeRestrict.comp eval_nonvanishing) ((mvPolynomial_eval_ring_hom t).comp constantCoeff)
    (RingHom.IsIntegral.trans _ _ (fun b => by
      obtain ⟨Q, hQ, h0⟩ := hi b b.2
      exact ⟨Q, hQ, Subtype.ext ((hom_eval₂ Q eval_nonvanishing (integral_closure_with_rationals T).subtype _).trans h0)⟩)
      (RingHom.isIntegral_of_surjective _ ρ.rangeRestrict_surjective)) fun x hx => by
        have := X_dvd_iff.1 ((hO x).2.1 ((hρ (eval_nonvanishing x)).1 hx))
        change mvPolynomial_eval_ring_hom t (x.coeff 0) = 0
        rw [this, map_zero]
  have v1 : ∀ x, val (ψ.comp ρ.rangeRestrict) (eval_ring_hom_transcendence_valuation_bounds_2 (mvPolynomial_eval_ring_hom (tail_2 T)) (T 0) x) = mvPolynomial_eval_ring_hom t (x.coeff 0) := fun x =>
    (val_equals_phi _ (eval_nonvanishing x)).trans (RingHom.congr_fun hψ x)
  have v2 : ∀ i, val (ψ.comp ρ.rangeRestrict) (tail_2 T i) = t i := fun i => by simpa using v1 (C (MvPolynomial.X i))
  have v3 : val (ψ.comp ρ.rangeRestrict) (T 0) = 0 := by simpa using v1 X
  have := ha.2 (ψ.comp ρ.rangeRestrict) r h1 (Fin.cases (by rw [v3, norm_zero]; linarith) fun i => (v2 i).symm ▸ h2 i)
  have m : eval_ring_hom_transcendence_valuation_bounds_3 (tail_2 T) F ∈ integral_closure_with_rationals T := aeval_in_over_ring _ (fun i => mem_adjoin_of_mem_transcendence_valuation_bounds T _) F
  have e := val_map_sub (ψ.comp ρ.rangeRestrict) ha.val_in_ring_of_int m
  rw [val_apply_coe _ (sub_mem ha.val_in_ring_of_int m), RingHom.comp_apply, (hρ _).2 l, map_zero, eq_comm, sub_eq_zero, adjoin_aeval_eq,
    val_phi_aeval _ fun i => mem_adjoin_of_mem_transcendence_valuation_bounds T _] at e
  simp only [v2] at e
  rwa [e] at this

variable (δ : Derivation ℤ L L)

theorem delta_rational_is_zero (q : ℚ) : δ q = 0 := by
  rw [Rat.cast_def, δ.leibniz_div, δ.map_intCast, δ.map_natCast]; simp
theorem delta_vanishes_on_integral_closure (h : ∀ i, i ≠ 0 → δ (T i) = 0) {c : L} (hc : c ∈ kernel_sub (tail_2 T)) : δ c = 0 := by
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h _ i.succ_ne_zero
  | algebraMap x => exact delta_rational_is_zero δ x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [δ.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [δ.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
theorem delta_of_eval_eq_eval_derivative (h : ∀ x, δ (j x) = 0) (hs : δ s = s) (x : P[X]) : δ (eval_ring_hom_transcendence_valuation_bounds_2 j s x) = eval_ring_hom_transcendence_valuation_bounds_2 j s (X * derivative x) := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | monomial m a =>
    rw [derivative_monomial, map_mul, eval_ring_hom_X_transcendence_valuation_bounds, coe_eval₂RingHom, eval₂_monomial, eval₂_monomial, δ.leibniz, h,
      δ.leibniz_pow, hs, map_mul, map_natCast]
    simp only [smul_eq_mul, nsmul_eq_mul]; ring

variable [IsAlgClosed L] [Algebra.IsAlgebraic (kernel_sub T) L]

theorem mem_comap_of_mem_valuation_subring {V : ValuationSubring L} (g : L ≃ₐ[kernel_sub T] L) {a : L} (ha : a ∈ kernel_sub T) (h : a ∈ V) :
    a ∈ V.comap (g : L →+* L) := ValuationSubring.mem_comap.2 (by
  have : g a = a := g.commutes ⟨a, ha⟩
  rwa [RingHom.coe_coe, this])

theorem small_leading_coefficient.valuation_log_sup (h : small_leading_coefficient T O) (hκ : fraction_ring_embedding (kernel_sub (tail_2 T)) j) (hQ : ∀ m : ℕ, m ≠ 0 → IsUnit (m : P))
    (d0 : δ (T 0) = T 0) (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) {w w₀ f c : L} (hw : w ∈ kernel_sub T) (hw₀ : w₀ ∈ kernel_sub (tail_2 T))
    (kronecker_delta_index : w₀ ≠ 0) (hww : O.valuation (w - w₀) < 1)
    (hwI : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → w ∈ V)
    (hf : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → f ∈ V) (Λ : Finset (ℕ × ℕ)) (k : ℕ)
    (hD : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → (T 0 * w)⁻¹ ∈ V → prod_linear_derivation_polynomial δ Λ f ∈ V)
    (hO : ∀ g : L ≃ₐ[kernel_sub T] L, O.valuation (g (prod_linear_derivation_polynomial δ Λ f)) ≤ O.valuation (T 0) ^ k)
    {ι : Type} (B : Finset ι) (g : ι → L ≃ₐ[kernel_sub T] L) (hc : c ∈ kernel_sub (tail_2 T))
    (l : O.valuation (∑ i ∈ B, g i (prod_linear_derivation_polynomial δ Λ f) / T 0 ^ k - c) < 1) : ∃ r, j r = w₀ ^ k * c := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := (h.lift_fraction_ring hκ h.lt (mem_adjoin_range_T T 0) (c := 1) (by simp)).integral_element_in_image_transcendence_valuation_bounds (b := ⟨w, hw⟩)
    ((int_independent_of_index _).2 fun V hV => hwI V (fun x => by simpa using hV (C x)) (by simpa using hV X))
  change _ = w at left_kernel_of_one_minus_eps
  have e0 : j (J.coeff 0) = w₀ := h.eq (hκ.k _) hw₀ (by
    have := ((h.over hκ h.lt) _).2.2 (X_dvd_sub_C (p := J))
    rwa [map_sub, eval_ring_hom_C_transcendence_valuation_bounds, left_kernel_of_one_minus_eps] at this) hww
  set c₀ := J.coeff 0
  have u0 := h.one _ hw₀ kronecker_delta_index
  obtain ⟨s, hs⟩ : ∃ s, T 0 = w₀ * s := ⟨T 0 / w₀, by field_simp⟩
  have s0 : s ≠ 0 := by rintro rfl; exact h.ne (by rw [hs, mul_zero])
  have extend_scalars_submodule_theta_series_lie_algebra : s ∈ kernel_sub T := by
    have := div_mem (mem_adjoin_range_T T 0) (tail_span_le_full_span T hw₀)
    rwa [hs, mul_div_cancel_left₀ _ kronecker_delta_index] at this
  have perm_from_sum_and_group : O.valuation s = O.valuation (T 0) := by rw [hs, map_mul, u0, one_mul]
  have snd_equivariant_maps_and_constructible_functions_2 : δ s = s := by
    rw [hs, δ.leibniz, delta_vanishes_on_integral_closure δ d1 hw₀, smul_zero, add_zero, smul_eq_mul] at d0
    exact mul_left_cancel₀ kronecker_delta_index d0
  have val_le_sup := perm_from_sum_and_group.trans_lt h.lt
  have hF := h.lift_fraction_ring hκ val_le_sup extend_scalars_submodule_theta_series_lie_algebra (c := c₀) (by rw [e0, hs])
  have hX := h.over hκ val_le_sup
  have index_encoding := delta_of_eval_eq_eval_derivative δ (fun x => delta_vanishes_on_integral_closure δ d1 (hκ.k x)) snd_equivariant_maps_and_constructible_functions_2
  have hK := hF.shift_deriv δ fun x => ⟨_, index_encoding x⟩
  have term_one_x : eval_ring_hom_transcendence_valuation_bounds_2 j s (C c₀ * X) = T 0 := by rw [map_mul, eval_ring_hom_C_transcendence_valuation_bounds, eval_ring_hom_X_transcendence_valuation_bounds, e0, hs]
  set poly_ring_galois_valuation_descent : P[X] := 1 + X * J.divX.comp (C c₀ * X) with hJt
  have embed_torsion : w = w₀ * eval_ring_hom_transcendence_valuation_bounds_2 j s poly_ring_galois_valuation_descent := by
    have : eval_ring_hom_transcendence_valuation_bounds_2 j s (J.divX.comp (C c₀ * X)) = eval_ring_hom_transcendence_valuation_bounds_2 j (T 0) J.divX := by rw [← term_one_x]; exact eval₂_comp _
    rw [hJt, map_add, map_mul, this, map_one, eval_ring_hom_X_transcendence_valuation_bounds, ← left_kernel_of_one_minus_eps]
    conv_lhs => rw [← divX_mul_X_add J, map_add, map_mul, eval_ring_hom_X_transcendence_valuation_bounds, eval_ring_hom_C_transcendence_valuation_bounds, e0]
    linear_combination eval_ring_hom_transcendence_valuation_bounds_2 j (T 0) J.divX * hs
  have hQ' : ∀ m : ℕ, m ≠ 0 → IsUnit (m : P[X]) := fun m hm => by simpa using (hQ m hm).map (C (R := P))
  have val_order_ne_zero : poly_ring_galois_valuation_descent ≠ 0 := fun e => by simpa [hJt] using congrArg (coeff · 0) e
  have algebraic_integer_denominator_bound : ∀ g : L ≃ₐ[kernel_sub T] L, g (prod_linear_derivation_polynomial δ Λ f) / s ^ k ∈ O := fun g => by
    rw [← O.valuation_le_one_iff, map_div₀, map_pow, perm_from_sum_and_group]; exact div_le_one_of_le₀ (hO g) zero_le
  obtain ⟨m, hm⟩ := hF.clear hQ' (a := ∑ i ∈ B, g i (prod_linear_derivation_polynomial δ Λ f) / s ^ k) val_order_ne_zero fun π hπ corrected_q_module_map => by
    suffices ∃ V, Over (eval_ring_hom_transcendence_valuation_bounds_2 j s) π V ∧ ∀ g : L ≃ₐ[kernel_sub T] L, g (prod_linear_derivation_polynomial δ Λ f) / s ^ k ∈ V by
      obtain ⟨V, h1, h2⟩ := this
      refine ⟨V, h1, fun g' => ?_⟩
      have : g' s = s := g'.commutes ⟨s, extend_scalars_submodule_theta_series_lie_algebra⟩
      simp only [map_sum, map_div₀, map_pow, this]
      exact sum_mem fun i _ => h2 (g' * g i)
    by_cases dX : π ∣ X
    · exact ⟨O, hX.shift_assoc prime_X hπ dX, algebraic_integer_denominator_bound⟩
    obtain ⟨V, hV⟩ := local_open_set_approximation_transcendence_valuation_bounds _ L (eval_ring_hom_transcendence_valuation_bounds_2 j s) π hF.inj hπ
    refine ⟨V, hV, fun g => unit_cancellation_in_valuation_ring (w := s ^ k) (by
      have := hV.mem_and_inv_mem_implies_reduction_nonzero dX
      rw [eval_ring_hom_X_transcendence_valuation_bounds] at this; rw [map_pow, this, one_pow]) ?_⟩
    rw [mul_div_cancel₀ _ (pow_ne_zero k s0)]
    have m1 : ∀ x, j x ∈ V.comap (g : L →+* L) := fun x => mem_comap_of_mem_valuation_subring g (tail_span_le_full_span T (hκ.k x)) (by simpa using (hV (C x)).1)
    have rho_inv_mul_eq_one : T 0 ∈ V.comap (g : L →+* L) := mem_comap_of_mem_valuation_subring g (mem_adjoin_range_T T 0) (term_one_x ▸ (hV _).1)
    by_cases discriminant_of_z : π ∣ C c₀
    · obtain ⟨q, hq⟩ := hF.mem π
      have c0 : c₀ ≠ 0 := fun e => kronecker_delta_index (by rw [← e0, e, map_zero])
      have hd : π.natDegree = 0 := by simpa using natDegree_le_of_dvd discriminant_of_z (C_ne_zero.2 c0)
      have ld := (hV.field_sum_sq_bound hF hπ (fun m hm d => hπ.not_isUnit (isUnit_of_dvd_unit d (hQ' m hm))) hq).safe_pair_index δ
        (hV.approx_log hF hπ δ (fun x => index_encoding x ▸ (hV _).1) (by rw [index_encoding, derivative_of_natDegree_zero hd]; simp))
      rw [← operator_equivariance δ g (derivation_commutes_with_galois_automorphism δ hK g), ← V.valuation_le_one_iff]
      exact (valuation_operator_bound δ ld Λ _).trans ((V.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hf _ m1 rho_inv_mul_eq_one)))
    · refine ValuationSubring.mem_comap.1 (hD _ m1 rho_inv_mul_eq_one (mem_comap_of_mem_valuation_subring g (inv_mem (mul_mem (mem_adjoin_range_T T 0) hw)) ?_))
      have u1 := hV.mem_and_inv_mem_implies_reduction_nonzero discriminant_of_z
      have primrec_snd_unpair := hV.mem_and_inv_mem_implies_reduction_nonzero dX
      rw [eval_ring_hom_C_transcendence_valuation_bounds, e0] at u1; rw [eval_ring_hom_X_transcendence_valuation_bounds] at primrec_snd_unpair
      rw [← V.valuation_le_one_iff, map_inv₀, embed_torsion, hs, map_mul, map_mul, map_mul, u1, primrec_snd_unpair, hV.mem_and_inv_mem_implies_reduction_nonzero corrected_q_module_map]; simp
  refine h.exists_preimage_under_j hκ val_le_sup hm (mul_mem (pow_mem hw₀ k) hc) ?_
  have unit_submodule : ∑ i ∈ B, g i (prod_linear_derivation_polynomial δ Λ f) / s ^ k ∈ O := sum_mem fun i _ => algebraic_integer_denominator_bound _
  have a_prime_decomposition : ∑ i ∈ B, g i (prod_linear_derivation_polynomial δ Λ f) / s ^ k = w₀ ^ k * ∑ i ∈ B, g i (prod_linear_derivation_polynomial δ Λ f) / T 0 ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hs, mul_pow]; field_simp
  have l1 := (hX _).2.2 ((show X ∣ poly_ring_galois_valuation_descent - 1 from ⟨_, add_sub_cancel_left _ _⟩).trans (sub_one_dvd_pow_sub_one poly_ring_galois_valuation_descent m))
  rw [map_sub, map_pow, map_one] at l1
  set a := ∑ i ∈ B, g i (prod_linear_derivation_polynomial δ Λ f) / s ^ k
  have e : eval_ring_hom_transcendence_valuation_bounds_2 j s poly_ring_galois_valuation_descent ^ m * a - w₀ ^ k * c = (eval_ring_hom_transcendence_valuation_bounds_2 j s poly_ring_galois_valuation_descent ^ m - 1) * a + w₀ ^ k * (∑ i ∈ B, g i (prod_linear_derivation_polynomial δ Λ f) / T 0 ^ k - c) := by
    linear_combination a_prime_decomposition
  rw [e]
  refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 unit_submodule)) l1
  · rwa [map_pow, u0, one_pow, one_mul]

end matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
