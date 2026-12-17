import Proofs.transcendence_valuation_bounds_4

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open MvPolynomial

variable {σ L : Type} [Field L]

theorem mem_integral_closure_iff_valuation_subring {s : Set L} {a : L} : a ∈ IC s ↔ ∀ O : ValuationSubring L, (∀ x ∈ s, x ∈ O) → a ∈ O := by
  rw [IC, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  exact ⟨fun h O hO => h ⟨O, hO⟩, fun h O => h O.1 O.2⟩

theorem integral_elem_iff_range_membership {R : Type} [CommRing R] (j : R →+* L) {a : L} :
    a ∈ IC (Set.range j) ↔ j.IsIntegralElem a := by
  have e : Subring.closure (Set.range j) = j.range := by rw [← RingHom.coe_range, Subring.closure_eq]
  unfold IC; rw [e]
  have hc : (algebraMap j.range L).comp j.rangeRestrict = j := rfl
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := j.rangeRestrict)
      ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ j.rangeRestrict_surjective p)) hp
    refine ⟨q, hm, ?_⟩
    rw [← hq, Polynomial.eval₂_map, hc] at h
    exact h
  · rintro ⟨p, hp, h⟩
    exact ⟨p.map j.rangeRestrict, hp.map _, by rw [Polynomial.eval₂_map, hc]; exact h⟩

theorem den_one_iff_int_mul {R : Type} [CommRing R] (j : R →+* L) {a : L} :
    j.IsIntegralElem a ↔ ∀ O : ValuationSubring L, (∀ x, j x ∈ O) → a ∈ O := by
  rw [← integral_elem_iff_range_membership, mem_integral_closure_iff_valuation_subring]; simp only [Set.forall_mem_range]

theorem mem_iff_valuation_subring_transcendence_valuation_bounds_2 {T : σ → L} {a : L} : a ∈ over_element_in_subring T ↔ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → a ∈ O := by
  rw [over_element_in_subring, mem_integral_closure_iff_valuation_subring]; simp only [Set.forall_mem_range]

theorem mem_iff_valuation_subring_transcendence_valuation_bounds_3 {T : σ → L} {a : L} :
    a ∈ integral_closure_with_rationals T ↔ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → (∀ q : ℚ, (q : L) ∈ O) → a ∈ O := by
  rw [integral_closure_with_rationals, mem_integral_closure_iff_valuation_subring]
  refine forall_congr' fun O => ⟨fun h h1 h2 => h ?_, fun h h1 => h (fun i => h1 _ (.inl ⟨i, rfl⟩)) fun q => h1 _ (.inr ⟨q, rfl⟩)⟩
  rintro x (⟨i, rfl⟩ | ⟨q, rfl⟩)
  exacts [h1 i, h2 q]

theorem subset_transcendence_valuation_bounds {T : σ → L} {a : L} (h : a ∈ over_element_in_subring T) : a ∈ integral_closure_with_rationals T := mem_iff_valuation_subring_transcendence_valuation_bounds_3.2 fun O h1 _ => mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 h O h1
theorem T_i_in (T : σ → L) (i : σ) : T i ∈ over_element_in_subring T := mem_iff_valuation_subring_transcendence_valuation_bounds_2.2 fun _ h => h i
theorem mem_adjoin_of_mem_transcendence_valuation_bounds (T : σ → L) (i : σ) : T i ∈ integral_closure_with_rationals T := subset_transcendence_valuation_bounds (T_i_in T i)
theorem mem_adjoin_of_ratCast (T : σ → L) (q : ℚ) : (q : L) ∈ integral_closure_with_rationals T := mem_iff_valuation_subring_transcendence_valuation_bounds_3.2 fun _ _ h => h q

theorem aeval_in_subfield {S : Type} [SetLike S L] [SubringClass S L] (A : S) {x : σ → L} (hx : ∀ i, x i ∈ A)
    (f : MvPolynomial σ ℤ) : aeval x f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem A a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hx i)

@[simp] theorem adjoin_aeval_eq (T : σ → L) (f : MvPolynomial σ ℤ) : eval_ring_hom_transcendence_valuation_bounds_3 T f = aeval T f := rfl

theorem mem_adjoin_iff_isIntegral_transcendence_valuation_bounds {T : σ → L} {a : L} : a ∈ over_element_in_subring T ↔ (eval_ring_hom_transcendence_valuation_bounds_3 T).IsIntegralElem a := by
  rw [mem_iff_valuation_subring_transcendence_valuation_bounds_2, den_one_iff_int_mul]
  exact forall_congr' fun O => ⟨fun h h1 => h fun i => by simpa using h1 (X i), fun h h1 => h fun f => aeval_in_subfield O h1 f⟩

theorem monic_poly_root_in_valuation_subring_transcendence_valuation_bounds (O : ValuationSubring L) {p : Polynomial L} (hp : p.Monic) (hc : ∀ k, p.coeff k ∈ O) {a : L}
    (h : p.eval a = 0) : a ∈ O := by
  have : O.subtype.IsIntegralElem a := by
    obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := O.subtype)
      ((Polynomial.lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hc k⟩, rfl⟩) hp
    exact ⟨q, hm, by rw [← Polynomial.eval_map, hq, h]⟩
  exact (den_one_iff_int_mul _).1 this O fun x => x.2

theorem monic_poly_root_in_integral_closure {s : Set L} {p : Polynomial L} (hp : p.Monic) (hc : ∀ k, p.coeff k ∈ IC s) {a : L}
    (h : p.eval a = 0) : a ∈ IC s :=
  mem_integral_closure_iff_valuation_subring.2 fun O hO => monic_poly_root_in_valuation_subring_transcendence_valuation_bounds O hp (fun k => mem_integral_closure_iff_valuation_subring.1 (hc k) O hO) h

theorem ringHom_maps_adjoin {T : σ → L} (g : L →+* L) (hg : ∀ i, g (T i) = T i) {a : L} (h : a ∈ over_element_in_subring T) : g a ∈ over_element_in_subring T :=
  mem_iff_valuation_subring_transcendence_valuation_bounds_2.2 fun O h1 => ValuationSubring.mem_comap.1 <| mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 h (O.comap g) fun i =>
    ValuationSubring.mem_comap.2 (by rw [hg]; exact h1 i)

theorem ringHom_maps_adjoin_set {T : σ → L} (g : L →+* L) (hg : ∀ i, g (T i) = T i) {a : L} (h : a ∈ integral_closure_with_rationals T) : g a ∈ integral_closure_with_rationals T :=
  mem_iff_valuation_subring_transcendence_valuation_bounds_3.2 fun O h1 h2 => ValuationSubring.mem_comap.1 <| mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 h (O.comap g)
    (fun i => ValuationSubring.mem_comap.2 (by rw [hg]; exact h1 i))
    fun q => ValuationSubring.mem_comap.2 (by rw [map_ratCast]; exact h2 q)

section val
variable {F : Type} [Field F] {A : Subring L} (φ : A →+* F) {a b : L}
theorem for_all_F_S (h : a ∈ A) : val φ a = φ ⟨a, h⟩ := dif_pos h
@[simp] theorem val_finite_eq_eval (x : A) : val φ (x : L) = φ x := dif_pos x.2
theorem val_map_add (ha : a ∈ A) (hb : b ∈ A) : val φ (a + b) = val φ a + val φ b := by
  rw [for_all_F_S φ ha, for_all_F_S φ hb, ← map_add]; exact for_all_F_S φ (add_mem ha hb)
theorem val_map_mul (ha : a ∈ A) (hb : b ∈ A) : val φ (a * b) = val φ a * val φ b := by
  rw [for_all_F_S φ ha, for_all_F_S φ hb, ← map_mul]; exact for_all_F_S φ (mul_mem ha hb)
theorem val_map_sub (ha : a ∈ A) (hb : b ∈ A) : val φ (a - b) = val φ a - val φ b := by
  rw [for_all_F_S φ ha, for_all_F_S φ hb, ← map_sub]; exact for_all_F_S φ (sub_mem ha hb)
theorem valuation_of_negation_equals_valuation (ha : a ∈ A) : val φ (-a) = -val φ a := by
  rw [for_all_F_S φ ha, ← map_neg]; exact for_all_F_S φ (neg_mem ha)
theorem val_map_pow (ha : a ∈ A) (n : ℕ) : val φ (a ^ n) = val φ a ^ n := by
  rw [for_all_F_S φ ha, ← map_pow]; exact for_all_F_S φ (pow_mem ha n)
@[simp] theorem val_phi_zero : val φ 0 = 0 := by rw [← map_zero φ]; exact for_all_F_S φ (zero_mem A)
@[simp] theorem val_phi_one : val φ 1 = 1 := by rw [← map_one φ]; exact for_all_F_S φ (one_mem A)
@[simp] theorem val_phi_int_cast (n : ℤ) : val φ (n : L) = n := by
  rw [← map_intCast φ n]; exact for_all_F_S φ (intCast_mem A n)
@[simp] theorem val_phi_nat_cast (n : ℕ) : val φ (n : L) = n := by
  rw [← map_natCast φ n]; exact for_all_F_S φ (natCast_mem A n)
theorem val_phi_finset_sum {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, f i ∈ A) :
    val φ (∑ i ∈ s, f i) = ∑ i ∈ s, val φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' : ∀ k ∈ s, f k ∈ A := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, val_map_add φ (h i (Finset.mem_insert_self _ _)) (sum_mem h'), ih h']
theorem val_phi_finset_prod {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, f i ∈ A) :
    val φ (∏ i ∈ s, f i) = ∏ i ∈ s, val φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' : ∀ k ∈ s, f k ∈ A := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, val_map_mul φ (h i (Finset.mem_insert_self _ _)) (prod_mem h'), ih h']
theorem val_phi_aeval {x : σ → L} (hx : ∀ i, x i ∈ A) (f : MvPolynomial σ ℤ) :
    val φ (aeval x f) = aeval (fun i => val φ (x i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, val_map_add φ (aeval_in_subfield A hx p) (aeval_in_subfield A hx q), hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, aeval_X, val_map_mul φ (aeval_in_subfield A hx p) (hx i), hp]
end val

theorem bound_mono_real {x B B' ρ : ℝ} {D D' : ℕ} (h0 : 0 ≤ x) (h : x ≤ B * ρ ^ D) (hρ : 1 ≤ ρ) (hD : D ≤ D') (hB : B ≤ B') :
    x ≤ B' * ρ ^ D' := by
  have hp : 0 < ρ ^ D := pow_pos (by linarith) D
  have hB0 : 0 ≤ B := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) hp
    linarith
  exact h.trans (mul_le_mul hB (pow_le_pow_right₀ hρ hD) hp.le (hB0.trans hB))

theorem mul_closed_in {x y : ℂ} {B B' ρ : ℝ} {D D' : ℕ} (h : ‖x‖ ≤ B * ρ ^ D) (h' : ‖y‖ ≤ B' * ρ ^ D') :
    ‖x * y‖ ≤ B * B' * ρ ^ (D + D') := by
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h)

namespace integer_matrix_properties
variable {f g : MvPolynomial σ ℤ} {D D' : ℕ} {B B' : ℝ}
theorem mono (h : integer_matrix_properties f D B) (hD : D ≤ D') (hB : B ≤ B') : integer_matrix_properties f D' B' :=
  fun t ρ h1 h2 => bound_mono_real (norm_nonneg _) (h t ρ h1 h2) h1 hD hB
theorem s_nonneg (h : integer_matrix_properties f D B) : 0 ≤ B := by
  have := (norm_nonneg _).trans (h 0 1 le_rfl (by simp)); simpa using this
theorem add (h : integer_matrix_properties f D B) (h' : integer_matrix_properties g D B') : integer_matrix_properties (f + g) D (B + B') := fun t ρ h1 h2 => by
  rw [map_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add (h t ρ h1 h2) (h' t ρ h1 h2))
theorem sub_2 (h : integer_matrix_properties f D B) (h' : integer_matrix_properties g D B') : integer_matrix_properties (f - g) D (B + B') := fun t ρ h1 h2 => by
  rw [map_sub, add_mul]; exact (norm_sub_le _ _).trans (add_le_add (h t ρ h1 h2) (h' t ρ h1 h2))
theorem mul (h : integer_matrix_properties f D B) (h' : integer_matrix_properties g D' B') : integer_matrix_properties (f * g) (D + D') (B * B') := fun t ρ h1 h2 => by
  rw [map_mul]; exact mul_closed_in (h t ρ h1 h2) (h' t ρ h1 h2)
theorem X (i : σ) : integer_matrix_properties (X i) 1 1 := fun t ρ _ h2 => by simpa using h2 i
theorem C (n : ℤ) : integer_matrix_properties (C n : MvPolynomial σ ℤ) 0 |(n : ℝ)| := fun t ρ _ _ => by simp
theorem one_2 : integer_matrix_properties (1 : MvPolynomial σ ℤ) 0 1 := fun t ρ _ _ => by simp
theorem pow (h : integer_matrix_properties f D B) (n : ℕ) : integer_matrix_properties (f ^ n) (n * D) (B ^ n) := by
  induction n with
  | zero => simpa using one_2
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul h
theorem height_sum_le_bounded_arithmetic_instances_3 {ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ s, integer_matrix_properties (f i) D B) :
    integer_matrix_properties (∑ i ∈ s, f i) D (s.card * B) := fun t ρ h1 h2 => by
  rw [map_sum, mul_assoc, ← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => h i hi t ρ h1 h2)
theorem comp {τ : Type} {x : σ → MvPolynomial τ ℤ} {E : ℕ} {W : ℝ} (h : integer_matrix_properties f D B) (hW : 1 ≤ W)
    (hx : ∀ i, integer_matrix_properties (x i) E W) : integer_matrix_properties (aeval x f) (E * D) (B * W ^ D) := fun t ρ h1 h2 => by
  have := h (fun i => aeval t (x i)) (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ h1))
    fun i => hx i t ρ h1 h2
  rw [mul_pow, ← pow_mul, ← mul_assoc, ← comp_aeval_apply] at this
  exact this
end integer_matrix_properties

namespace lattice_reindexing_linear_maps
variable {T : σ → L} {a b : L} {D D' : ℕ} {B B' : ℝ}
theorem val_in_ring_of_int (h : lattice_reindexing_linear_maps T a D B) : a ∈ integral_closure_with_rationals T := subset_transcendence_valuation_bounds h.1
theorem mono (h : lattice_reindexing_linear_maps T a D B) (hD : D ≤ D') (hB : B ≤ B') : lattice_reindexing_linear_maps T a D' B' :=
  ⟨h.1, fun φ ρ h1 h2 => bound_mono_real (norm_nonneg _) (h.2 φ ρ h1 h2) h1 hD hB⟩
theorem add (h : lattice_reindexing_linear_maps T a D B) (h' : lattice_reindexing_linear_maps T b D B') : lattice_reindexing_linear_maps T (a + b) D (B + B') :=
  ⟨add_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [val_map_add φ h.val_in_ring_of_int h'.val_in_ring_of_int, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2))⟩
theorem sub_2 (h : lattice_reindexing_linear_maps T a D B) (h' : lattice_reindexing_linear_maps T b D B') : lattice_reindexing_linear_maps T (a - b) D (B + B') :=
  ⟨sub_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [val_map_sub φ h.val_in_ring_of_int h'.val_in_ring_of_int, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2))⟩
theorem neg_2 (h : lattice_reindexing_linear_maps T a D B) : lattice_reindexing_linear_maps T (-a) D B :=
  ⟨neg_mem h.1, fun φ ρ h1 h2 => by rw [valuation_of_negation_equals_valuation φ h.val_in_ring_of_int, norm_neg]; exact h.2 φ ρ h1 h2⟩
theorem mul (h : lattice_reindexing_linear_maps T a D B) (h' : lattice_reindexing_linear_maps T b D' B') : lattice_reindexing_linear_maps T (a * b) (D + D') (B * B') :=
  ⟨mul_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [val_map_mul φ h.val_in_ring_of_int h'.val_in_ring_of_int]; exact mul_closed_in (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2)⟩
theorem one_2 : lattice_reindexing_linear_maps T 1 0 1 := ⟨one_mem _, fun φ ρ _ _ => by simp⟩
theorem val_int_int_cast (n : ℤ) : lattice_reindexing_linear_maps T (n : L) 0 |(n : ℝ)| := ⟨intCast_mem _ n, fun φ ρ _ _ => by simp⟩
theorem natCast (n : ℕ) : lattice_reindexing_linear_maps T (n : L) 0 n := ⟨natCast_mem _ n, fun φ ρ _ _ => by simp⟩
theorem projection_2 (i : σ) : lattice_reindexing_linear_maps T (T i) 1 1 := ⟨T_i_in T i, fun φ ρ _ h2 => by simpa using h2 i⟩
theorem pow (h : lattice_reindexing_linear_maps T a D B) (n : ℕ) : lattice_reindexing_linear_maps T (a ^ n) (n * D) (B ^ n) := by
  induction n with
  | zero => simpa using one_2
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul h
theorem height_sum_le_bounded_arithmetic_instances_3 {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, lattice_reindexing_linear_maps T (f i) D B) :
    lattice_reindexing_linear_maps T (∑ i ∈ s, f i) D (s.card * B) :=
  ⟨sum_mem fun i hi => (h i hi).1, fun φ ρ h1 h2 => by
    rw [val_phi_finset_sum φ s fun i hi => (h i hi).val_in_ring_of_int, mul_assoc, ← nsmul_eq_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2 φ ρ h1 h2)⟩
theorem height_prod_le {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, lattice_reindexing_linear_maps T (f i) D B) :
    lattice_reindexing_linear_maps T (∏ i ∈ s, f i) (s.card * D) (B ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_2
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ', Nat.succ_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
theorem comp {τ : Type} {f : MvPolynomial τ ℤ} {x : τ → L} {E : ℕ} {W : ℝ} (h : integer_matrix_properties f D B) (hW : 1 ≤ W)
    (hx : ∀ i, lattice_reindexing_linear_maps T (x i) E W) : lattice_reindexing_linear_maps T (aeval x f) (E * D) (B * W ^ D) :=
  ⟨aeval_in_subfield _ (fun i => (hx i).1) f, fun φ ρ h1 h2 => by
    have := h (fun i => val φ (x i)) (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ h1))
      fun i => (hx i).2 φ ρ h1 h2
    rw [mul_pow, ← pow_mul, ← mul_assoc] at this
    rw [val_phi_aeval φ fun i => (hx i).val_in_ring_of_int]
    exact this⟩
theorem poly_eval_comp {f : MvPolynomial σ ℤ} (h : integer_matrix_properties f D B) : lattice_reindexing_linear_maps T (aeval T f) D B := by
  simpa using comp h le_rfl (projection_2 (T := T))
theorem map (h : lattice_reindexing_linear_maps T a D B) (g : L →+* L) (hg : ∀ i, g (T i) = T i) : lattice_reindexing_linear_maps T (g a) D B := by
  refine ⟨ringHom_maps_adjoin g hg h.1, fun φ ρ h1 h2 => ?_⟩
  have e : ∀ b ∈ integral_closure_with_rationals T, val (φ.comp (g.restrict (integral_closure_with_rationals T) (integral_closure_with_rationals T) fun x hx => ringHom_maps_adjoin_set g hg hx)) b = val φ (g b) :=
    fun b hb => by rw [for_all_F_S _ hb, for_all_F_S _ (ringHom_maps_adjoin_set g hg hb)]; rfl
  rw [← e a h.val_in_ring_of_int]
  exact h.2 _ ρ h1 fun i => by rw [e _ (mem_adjoin_of_mem_transcendence_valuation_bounds T i), hg]; exact h2 i
end lattice_reindexing_linear_maps

section
variable [CharZero L] {T : σ → L}
theorem mem_adjoin_range_T (T : σ → L) (i : σ) : T i ∈ kernel_sub T := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
theorem alg_equiv_fixes_T (g : L ≃ₐ[kernel_sub T] L) (i : σ) : g (T i) = T i := g.commutes ⟨T i, mem_adjoin_range_T T i⟩
theorem lattice_reindexing_linear_maps.gamma_in_level3_implies_L_property {a : L} {D : ℕ} {B : ℝ} (h : lattice_reindexing_linear_maps T a D B) (g : L ≃ₐ[kernel_sub T] L) : lattice_reindexing_linear_maps T (g a) D B :=
  h.map (g : L →+* L) (alg_equiv_fixes_T g)
theorem alg_indep_injective (h : AlgebraicIndependent ℚ T) : Function.Injective (eval_ring_hom_transcendence_valuation_bounds_3 T) :=
  algebraicIndependent_iff_injective_aeval.1 (h.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int)
end

end matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
