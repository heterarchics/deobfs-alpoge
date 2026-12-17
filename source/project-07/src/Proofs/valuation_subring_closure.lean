module
public import Proofs.bounded_height_lift

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

section Ball
variable {F : Type} [Field F]

private def unit_ball_subring_valuation_height_bounds_5 (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) : Subring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    nlinarith [w.nonneg a, w.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (hw a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

private theorem factorial_valuation_one (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) {L n : ℕ}
    (hL : w (L.factorial : F) = 1) (hn : n ≤ L) : w (n.factorial : F) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hn
  have h1 : w (n.factorial : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
  have h2 : w (c : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
  rw [hc, Nat.cast_mul, map_mul] at hL
  nlinarith [w.nonneg (n.factorial : F), w.nonneg (c : F)]

end Ball

section valuation_subring_bundle
variable {A : Type} [CommRing A]

private theorem matrix_det_in_subring_heights_valuations_kahler {n : Type} [Fintype n] [DecidableEq n] (S : Subring A)
    (M : Matrix n n A) (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply']
  exact S.sum_mem fun σ _ => S.mul_mem (intCast_mem S _) (S.prod_mem fun i _ => h _ _)

private theorem adjugate_in_subring_heights_valuations_kahler {n : Type} [Fintype n] [DecidableEq n] (S : Subring A)
    (M : Matrix n n A) (h : ∀ i j, M i j ∈ S) (i j : n) : M.adjugate i j ∈ S := by
  rw [Matrix.adjugate_apply]
  refine matrix_det_in_subring_heights_valuations_kahler S _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  · exact h _ _

private theorem derivation_preserves_subring_closure_heights_valuations_kahler_2 {k : Type} [CommRing k] [Algebra k A] (δ : Derivation k A A)
    (s : Set A) (hs : ∀ a ∈ s, δ a ∈ Subring.closure s) :
    ∀ a ∈ Subring.closure s, δ a ∈ Subring.closure s := by
  intro a ha
  induction ha using Subring.closure_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private def mv_polynomial_subring_map {σ : Type} (S : Subring A) : Subring (MvPolynomial σ A) :=
  (MvPolynomial.map S.subtype).range

private theorem mv_poly_in_subring_iff_coeff {σ : Type} (S : Subring A) (p : MvPolynomial σ A) :
    p ∈ mv_polynomial_subring_map S ↔ ∀ β, p.coeff β ∈ S := by
  classical
  unfold mv_polynomial_subring_map
  rw [RingHom.mem_range, ← Set.mem_range, MvPolynomial.mem_range_map_iff_coeffs_subset]
  constructor
  · intro h β
    by_cases hβ : p.coeff β = 0
    · rw [hβ]; exact S.zero_mem
    · obtain ⟨c, hc⟩ := h (MvPolynomial.coeff_mem_coeffs β hβ)
      rw [← hc]; exact c.2
  · intro h c hc
    obtain ⟨β, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 (Finset.mem_coe.1 hc)
    exact ⟨⟨_, h β⟩, rfl⟩

private theorem monomial_in_subring_map {σ : Type} (S : Subring A) (β : σ →₀ ℕ) {c : A}
    (hc : c ∈ S) : MvPolynomial.monomial β c ∈ mv_polynomial_subring_map (σ := σ) S :=
  (mv_poly_in_subring_iff_coeff S _).2 fun γ => by
    classical
    rw [MvPolynomial.coeff_monomial]
    split_ifs
    · exact hc
    · exact S.zero_mem

end valuation_subring_bundle

section Point
variable {F L : Type} [Field F] [Field L]

private theorem teichmuller_val_zero_zero (z : valuation_data_diophantine_approximation_framework_2 L F) : z.val 0 = 0 := by
  unfold valuation_data_diophantine_approximation_framework_2.val
  split_ifs with h
  · exact map_zero z.φ
  · exact absurd z.A.zero_mem h

private theorem teichmuller_val_agrees_on_A (z : valuation_data_diophantine_approximation_framework_2 L F) (a : z.A) : z.val (a : L) = z.φ a := by
  unfold valuation_data_diophantine_approximation_framework_2.val
  split_ifs with h
  · rfl
  · exact absurd a.2 h

private theorem teichmuller_coeff_map {σ : Type} (z : valuation_data_diophantine_approximation_framework_2 L F) (p : MvPolynomial σ L)
    (γ : σ →₀ ℕ) :
    (one_point_to_dual z p).coeff γ = z.val (p.coeff γ) := by
  classical
  rw [one_point_to_dual, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, teichmuller_val_zero_zero]

private theorem teichmuller_val_sub (z : valuation_data_diophantine_approximation_framework_2 L F) {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  have := teichmuller_val_agrees_on_A z (⟨a, ha⟩ - ⟨b, hb⟩)
  rw [map_sub, ← teichmuller_val_agrees_on_A z ⟨a, ha⟩, ← teichmuller_val_agrees_on_A z ⟨b, hb⟩] at this
  exact this

private theorem teichmuller_val_nat (z : valuation_data_diophantine_approximation_framework_2 L F) (n : ℕ) : z.val (n : L) = n := by
  have := teichmuller_val_agrees_on_A z (n : z.A)
  rw [map_natCast] at this
  simpa using this

private theorem teichmuller_val_inv (z : valuation_data_diophantine_approximation_framework_2 L F) (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {a : L}
    (ha : a ∈ z.A) (h0 : z.val a ≠ 0) : a⁻¹ ∈ z.A ∧ z.val a⁻¹ = (z.val a)⁻¹ := by
  have hi := hinv a ha h0
  refine ⟨hi, ?_⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 (teichmuller_val_zero_zero z)
  have hm : z.φ (⟨a⁻¹, hi⟩ * ⟨a, ha⟩) = 1 := by
    rw [← map_one z.φ]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ ha0)
  rw [map_mul, ← teichmuller_val_agrees_on_A z ⟨a⁻¹, hi⟩, ← teichmuller_val_agrees_on_A z ⟨a, ha⟩] at hm
  exact eq_inv_of_mul_eq_one_left hm

private theorem det_mem_and_val_det {n : Type} [Fintype n] [DecidableEq n] (z : valuation_data_diophantine_approximation_framework_2 L F)
    (M : Matrix n n L) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let M₀ : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h_continuous_bound : M = M₀.map z.A.subtype := by ext i j; rfl
  have hd : M.det = z.A.subtype M₀.det := by
    rw [h_continuous_bound, RingHom.map_det]; rfl
  refine ⟨hd ▸ (M₀.det).2, ?_⟩
  rw [hd]
  change z.val ((M₀.det : z.A) : L) = _
  rw [teichmuller_val_agrees_on_A, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  exact (teichmuller_val_agrees_on_A z (M₀ i j)).symm

private def nonarch_integral_closure (z : valuation_data_diophantine_approximation_framework_2 L F) (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) :
    Subring L :=
  ((unit_ball_subring_valuation_height_bounds_5 w hw).comap z.φ).map z.A.subtype

private theorem mem_nonarch_closure_of_val_le_one (z : valuation_data_diophantine_approximation_framework_2 L F) {w : AbsoluteValue F ℝ} (hw : IsNonarchimedean w)
    {a : L} (ha : a ∈ z.A) (h : w (z.val a) ≤ 1) : a ∈ nonarch_integral_closure z w hw :=
  ⟨⟨a, ha⟩, by
    change w (z.φ ⟨a, ha⟩) ≤ 1
    rw [← teichmuller_val_agrees_on_A]; exact h, rfl⟩

private theorem val_le_one_of_mem_nonarch_closure (z : valuation_data_diophantine_approximation_framework_2 L F) {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) {a : L} (ha : a ∈ nonarch_integral_closure z w hw) : w (z.val a) ≤ 1 := by
  obtain ⟨b, hb, rfl⟩ := ha
  change w (z.val (b : L)) ≤ 1
  rw [teichmuller_val_agrees_on_A]
  exact hb

end Point

section Flow
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K}

private def generating_set_P (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) : Set P.L :=
  {a | ∃ j b, ∃ k : ℕ, a = P.x (.inl j) (𝓑.D^[k] (𝓑.s b))} ∪ {a | ∃ j, a = P.x (.inl j) 𝓑.t}

private def extended_denominator_set (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) (L : ℕ) : Set P.L :=
  generating_set_P P ∪ {a | ∃ j, ∃ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, a = ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹} ∪
    {((Matrix.of fun j b => one_point_coords P (.inl j) b).det)⁻¹} ∪
      {a | ∃ n ≤ L, a = ((n.factorial : ℕ) : P.L)⁻¹}

private theorem pd_on_basis_element (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) (i j : 𝓑.witt_polynomial_data_index_type) (f : K) :
    P.pd (.inl i) (P.x (.inl j) f) = if i = j then P.x (.inl i) (𝓑.D f) else 0 := by
  rw [P.pd_diagonal]
  simp only [Sum.inl.injEq]

private theorem pd_preserves_subring_closure (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) (i : 𝓑.witt_polynomial_data_index_type) :
    ∀ a ∈ Subring.closure (generating_set_P P), P.pd (.inl i) a ∈ Subring.closure (generating_set_P P) := by
  refine derivation_preserves_subring_closure_heights_valuations_kahler_2 _ _ fun a ha => ?_
  rcases ha with ⟨j, b, k, rfl⟩ | ⟨j, rfl⟩
  · rw [pd_on_basis_element]
    split_ifs
    · rw [← Function.iterate_succ_apply' 𝓑.D]
      exact Subring.subset_closure (Or.inl ⟨i, b, k + 1, rfl⟩)
    · exact zero_mem _
  · rw [pd_on_basis_element]
    split_ifs
    · rw [𝓑.det_t_eq_one, map_one]
      exact one_mem _
    · exact zero_mem _

private theorem matrix_det_in_subring_closure (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) :
    (Matrix.of fun j b => one_point_coords P (.inl j) b).det ∈ Subring.closure (generating_set_P P) :=
  matrix_det_in_subring_heights_valuations_kahler _ _ fun j b => Subring.subset_closure (Or.inl ⟨j, b, 0, rfl⟩)

private theorem pd_preserves_extended_closure (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) (L : ℕ) (i : 𝓑.witt_polynomial_data_index_type) :
    ∀ a ∈ Subring.closure (extended_denominator_set P L),
      P.pd (.inl i) a ∈ Subring.closure (extended_denominator_set P L) := by
  have hsub : Subring.closure (generating_set_P P) ≤ Subring.closure (extended_denominator_set P L) :=
    Subring.closure_mono fun a ha => Or.inl (Or.inl (Or.inl ha))
  refine derivation_preserves_subring_closure_heights_valuations_kahler_2 _ _ fun a ha => ?_
  rcases ha with ((ha | ⟨j, e, he, rfl⟩) | rfl) | ⟨n, -, rfl⟩
  · exact hsub (pd_preserves_subring_closure P i a (Subring.subset_closure ha))
  · have hu : ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ ∈ Subring.closure (extended_denominator_set P L) :=
      Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨j, e, he, rfl⟩)))
    have hx : P.pd (.inl i) (P.x (.inl j) 𝓑.t) ∈ Subring.closure (extended_denominator_set P L) :=
      hsub (pd_preserves_subring_closure P i _ (Subring.subset_closure (Or.inr ⟨j, rfl⟩)))
    rw [Derivation.leibniz_inv, map_sub, Derivation.map_natCast, zero_sub, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hu 2)) (neg_mem hx)
  · have hu : ((Matrix.of fun j b => one_point_coords P (.inl j) b).det)⁻¹ ∈ Subring.closure (extended_denominator_set P L) :=
      Subring.subset_closure (Or.inl (Or.inr rfl))
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hu 2)) (hsub (pd_preserves_subring_closure P i _ (matrix_det_in_subring_closure P)))
  · rw [Derivation.leibniz_inv, Derivation.map_natCast, smul_zero]
    exact zero_mem _

end Flow

section Main
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K}

private theorem stays_in_A (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) (L : ℕ) (a : 𝓑.witt_polynomial_data_index_type) {r : P.L}
    (hr : r ∈ Subring.closure (extended_denominator_set P L)) : derived_automorphism P a r ∈ Subring.closure (extended_denominator_set P L) := by
  have hsub : Subring.closure (generating_set_P P) ≤ Subring.closure (extended_denominator_set P L) :=
    Subring.closure_mono fun a ha => Or.inl (Or.inl (Or.inl ha))
  unfold derived_automorphism
  have happ : ∀ (s : Finset 𝓑.witt_polynomial_data_index_type) (f : 𝓑.witt_polynomial_data_index_type → Derivation F P.L P.L),
      (∑ j ∈ s, f j) r = ∑ j ∈ s, f j r := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Derivation.add_apply, ih]
  rw [happ]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv']
  refine mul_mem (mul_mem (Subring.subset_closure (Or.inl (Or.inr rfl))) (hsub ?_))
    (pd_preserves_extended_closure P L j r hr)
  have boolean_component_weight : ∀ j b, (Matrix.of fun j b => one_point_coords P (.inl j) b) j b ∈ Subring.closure (generating_set_P P) :=
    fun j b => Subring.subset_closure (show P.x (.inl j) (𝓑.D^[0] (𝓑.s b)) ∈ generating_set_P P from
      Or.inl ⟨j, b, 0, rfl⟩)
  exact adjugate_in_subring_heights_valuations_kahler _ _ boolean_component_weight _ _

private theorem preserves_mv_poly_range (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) (L : ℕ)
    {p : MvPolynomial 𝓑.witt_polynomial_data_index_type P.L} (hp : p ∈ mv_polynomial_subring_map (Subring.closure (extended_denominator_set P L))) :
    mv_polynomial_derivation_lift P p ∈ mv_polynomial_subring_map (Subring.closure (extended_denominator_set P L)) := by
  unfold mv_polynomial_derivation_lift
  refine Subring.sum_mem _ fun a _ => mul_mem ?_ (Subring.sum_mem _ fun β _ => ?_)
  · exact monomial_in_subring_map _ _ (one_mem _)
  · exact monomial_in_subring_map _ _ (stays_in_A P L a ((mv_poly_in_subring_iff_coeff _ _).1 hp β))

private theorem coeff_poly_in_set (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) (L : ℕ) {f : P.L}
    (hf : f ∈ Subring.closure (extended_denominator_set P L)) {m : ℕ} (hm : m ≤ L) :
    partial_derivative_coeff_test_matrix_bilinear_expansion P f m ∈ mv_polynomial_subring_map (Subring.closure (extended_denominator_set P L)) := by
  unfold partial_derivative_coeff_test_matrix_bilinear_expansion
  rw [MvPolynomial.smul_eq_C_mul]
  refine mul_mem ?_ ?_
  · rw [MvPolynomial.C_apply]
    exact monomial_in_subring_map _ _ (Subring.subset_closure (Or.inr ⟨m, hm, rfl⟩))
  · induction m with
    | zero =>
      rw [Function.iterate_zero_apply, MvPolynomial.C_apply]
      exact monomial_in_subring_map _ _ hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact preserves_mv_poly_range P L (ih (by omega))

private theorem ratio_in_closure_heights_valuations_kahler (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) (L : ℕ) (e : ℕ) :
    characteristic_polynomial_value P e / characteristic_polynomial_value P 0 ∈ Subring.closure (extended_denominator_set P L) := by
  have hx : ∀ j, P.x (.inl j) 𝓑.t ∈ Subring.closure (extended_denominator_set P L) := fun j =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
  unfold characteristic_polynomial_value
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
  refine mul_mem (Subring.prod_mem _ fun j _ => sub_mem (natCast_mem _ _) (hx j))
    (Subring.prod_mem _ fun j _ => Subring.subset_closure ?_)
  exact Or.inl (Or.inl (Or.inr ⟨j, 0, Nat.zero_le _, rfl⟩))

private theorem coeff_in_closure (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) (L e : ℕ) {D : ℕ}
    (hD : 4 * D ≤ L) (β : 𝓑.witt_polynomial_data_index_type →₀ ℕ) :
    (normalized_derivation_polynomial P e D).coeff β ∈ Subring.closure (extended_denominator_set P L) := by
  refine (mv_poly_in_subring_iff_coeff _ _).1 ?_ β
  unfold normalized_derivation_polynomial hankel_determinant
  refine matrix_det_in_subring_heights_valuations_kahler _ _ fun i j => ?_
  simp only [Matrix.of_apply]
  exact coeff_poly_in_set P L (ratio_in_closure_heights_valuations_kahler P L e) (by have := i.isLt; have := j.isLt; omega)

end Main

private theorem iterated_D_in_order {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : witt_polynomial_data F K} {y : K} {H : ℝ} {O : upper_range_set F K} (hO : witt_vector_construction 𝓑 y H O) (b : 𝓑.witt_polynomial_data_index_type)
    (k : ℕ) : 𝓑.D^[k] (𝓑.s b) ∈ O.1 := by
  induction k with
  | zero =>
    have ht := (hO.2.2 𝓑.t (Or.inl rfl)).1
    have hd := (hO.2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
    rw [Function.iterate_zero_apply]
    exact mul_mem (pow_mem ht _) hd
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hO.1 _ ih

theorem coefficient_integrality_property_heights_valuations_kahler_2 : coefficient_integrality_property_heights_valuations_kahler_3 := by
  intro F K _ _ _ _ 𝓑 y H q P z w L hPl hN hE hw hL homogeneous_poly_deriv_at_zero hvt hinv det_bound_divisibility e he D β hD
  have hmem : ∀ j f, f ∈ (q j).1 →
      P.x (.inl j) f ∈ z.A ∧ z.val (P.x (.inl j) f) = valuation_apply_x (q j) f :=
    fun j f hf => hE.mem (.inl j) f hf
  have htm : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b => iterated_D_in_order (hPl j) b 0
  have hgen : extended_denominator_set P L ⊆ nonarch_integral_closure z w hw := by
    rintro a ((((⟨j, b, k, rfl⟩ | ⟨j, rfl⟩) | ⟨j, c, hc, rfl⟩) | rfl) | ⟨n, hn, rfl⟩)
    · obtain ⟨h1, h2⟩ := hmem j _ (iterated_D_in_order (hPl j) b k)
      exact mem_nonarch_closure_of_val_le_one z hw h1 (h2 ▸ homogeneous_poly_deriv_at_zero j b k)
    · obtain ⟨h1, h2⟩ := hmem j _ (htm j)
      exact mem_nonarch_closure_of_val_le_one z hw h1 (h2 ▸ hvt j)
    · obtain ⟨h1, h2⟩ := hmem j _ (htm j)
      have hs : (c : P.L) - P.x (.inl j) 𝓑.t ∈ z.A := sub_mem (natCast_mem _ _) h1
      have boolean_component_weight : z.val ((c : P.L) - P.x (.inl j) 𝓑.t) = (c : F) - valuation_apply_x (q j) 𝓑.t := by
        rw [teichmuller_val_sub z (natCast_mem _ _) h1, teichmuller_val_nat, h2]
      have h0 : z.val ((c : P.L) - P.x (.inl j) 𝓑.t) ≠ 0 := by
        rw [boolean_component_weight]
        exact sub_ne_zero.2 (hN.2.1 j c hc).symm
      obtain ⟨h3, h4⟩ := teichmuller_val_inv z hE.inv hs h0
      exact mem_nonarch_closure_of_val_le_one z hw h3 (by rw [h4, boolean_component_weight]; exact hinv j c hc)
    · have h_p_divides : ∀ j b, (Matrix.of fun j b => one_point_coords P (.inl j) b) j b ∈ z.A :=
        fun j b => (hmem j _ (aeval_homogeneous_scaling_span_integrality_transcendence j b)).1
      obtain ⟨moller_column_decomposition, modular_difference_expression_derivative⟩ := det_mem_and_val_det z _ h_p_divides
      have is_unit_preserved_under_ring_map : (Matrix.of fun j b => one_point_coords P (.inl j) b).map z.val =
          Matrix.of fun j b => valuation_apply_x (q j) (𝓑.s b) := by
        ext j b
        simp only [Matrix.map_apply, Matrix.of_apply, one_point_coords]
        exact (hmem j _ (aeval_homogeneous_scaling_span_integrality_transcendence j b)).2
      rw [is_unit_preserved_under_ring_map] at modular_difference_expression_derivative
      have h0 : z.val (Matrix.of fun j b => one_point_coords P (.inl j) b).det ≠ 0 := by
        rw [modular_difference_expression_derivative]; exact hN.2.2
      obtain ⟨h3, h4⟩ := teichmuller_val_inv z hE.inv moller_column_decomposition h0
      exact mem_nonarch_closure_of_val_le_one z hw h3 (by rw [h4, modular_difference_expression_derivative]; exact det_bound_divisibility)
    · have h1 : ((n.factorial : ℕ) : P.L) ∈ z.A := natCast_mem _ _
      have h0 : z.val ((n.factorial : ℕ) : P.L) ≠ 0 := by
        rw [teichmuller_val_nat]
        exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
      obtain ⟨h3, h4⟩ := teichmuller_val_inv z hE.inv h1 h0
      refine mem_nonarch_closure_of_val_le_one z hw h3 ?_
      rw [h4, teichmuller_val_nat, map_inv₀, factorial_valuation_one w hw hL hn, inv_one]
  rw [teichmuller_coeff_map]
  exact val_le_one_of_mem_nonarch_closure z hw
    ((Subring.closure_le.2 hgen) (coeff_in_closure P L e hD β))

end valuation_height_bounds_4.heights_valuations_kahler
