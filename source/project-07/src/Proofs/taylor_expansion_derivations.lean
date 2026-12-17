module
public import Proofs.divided_power_coefficient

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open valuation_height_bounds_4.heights_valuations_kahler Finset PowerSeries

namespace coefficient_formula_prop

section Leibniz
variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R)

theorem iterate_derivation_sum {α : Type} (s : Finset α) (g : α → R) (n : ℕ) :
    (⇑D)^[n] (∑ a ∈ s, g a) = ∑ a ∈ s, (⇑D)^[n] (g a) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

theorem iterate_derivation_product_leibniz (n : ℕ) (a b : R) :
    (⇑D)^[n] (a * b) = ∑ nat_log_eval ∈ antidiagonal n, n.choose nat_log_eval.1 • ((⇑D)^[nat_log_eval.1] a * (⇑D)^[nat_log_eval.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := R) (fun i j => (⇑D)^[i] a * (⇑D)^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz, smul_eq_mul,
      smul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun nat_log_eval hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

end Leibniz

section Taylor
variable {k R : Type} [CommRing k] [Field R] [CharZero R] [Algebra k R] (D : Derivation k R R)

def taylor_expansion (f : R) : PowerSeries R := PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • (⇑D)^[n] f

theorem taylor_coeff_spec (f : R) (n : ℕ) : coeff n (taylor_expansion D f) = ((n.factorial : ℚ)⁻¹) • (⇑D)^[n] f :=
  coeff_mk _ _

theorem taylor_of_constant {c : R} (hc : D c = 0) : taylor_expansion D c = C c := by
  ext (_ | n)
  · simp [taylor_coeff_spec]
  · simp [taylor_coeff_spec, Function.iterate_succ_apply, hc]

theorem taylor_additive_taylor_expansion_derivations (f g : R) : taylor_expansion D (f + g) = taylor_expansion D f + taylor_expansion D g := by
  ext n
  simp [taylor_coeff_spec, iterate_map_add, smul_add]

theorem taylor_multiplicative (f g : R) : taylor_expansion D (f * g) = taylor_expansion D f * taylor_expansion D g := by
  ext n
  rw [coeff_mul, taylor_coeff_spec, iterate_derivation_product_leibniz, smul_sum]
  refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
  obtain rfl : i + j = n := mem_antidiagonal.1 hij
  have h : ((i + j).choose j : R) * i.factorial * j.factorial = (i + j).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have hi : (i.factorial : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hj : (j.factorial : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hc : ((i + j).choose j : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  simp only [taylor_coeff_spec, Rat.smul_def, nsmul_eq_mul, Rat.cast_inv, Rat.cast_natCast]
  rw [Nat.choose_symm_add, ← h]
  field_simp

def taylor_ring_hom : R →+* PowerSeries R where
  toFun := taylor_expansion D
  map_one' := taylor_of_constant D D.map_one_eq_zero
  map_mul' := taylor_multiplicative D
  map_zero' := (taylor_of_constant D (map_zero D)).trans (map_zero C)
  map_add' := taylor_additive_taylor_expansion_derivations D

end Taylor

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)}

theorem pd_iterate_on_x (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) (f : K) (n : ℕ) :
    (⇑(P.pd p))^[n] (P.x p f) = P.x p ((⇑𝓑.D)^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, P.pd_diagonal, ↓reduceIte]

theorem pd_vanishes_on_other_coords {p q : 𝓑.witt_polynomial_data_index_type ⊕ ι} (h : p ≠ q) (f : K) : P.pd p (P.x q f) = 0 := by
  simp [P.pd_diagonal, h]

theorem taylor_of_partial_deriv_on_x (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) (f : K) : taylor_expansion (P.pd p) (P.x p f) = PowerSeries.mk (divided_power_coefficient P p f) := by
  ext n
  rw [taylor_coeff_spec, coeff_mk, divided_power_coefficient, pd_iterate_on_x]

theorem taylor_of_partial_deriv_on_t (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : PowerSeries.mk (divided_power_coefficient P p 𝓑.t) = X + C (P.x p 𝓑.t) := by
  ext (_ | _ | n)
  · simp [divided_power_coefficient]
  · simp [divided_power_coefficient, 𝓑.det_t_eq_one]
  · simp [divided_power_coefficient, Function.iterate_succ_apply, 𝓑.det_t_eq_one, coeff_X]

theorem dual_basis_sum_eq_one [CharZero k] (𝓑 : witt_polynomial_data k K) : ∑ l, 𝓑.dual l * 𝓑.ω l = 1 := by
  classical
  open IntermediateField in
  have : CharZero k⟮𝓑.t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮𝓑.t⟯).injective
  have : FiniteDimensional k⟮𝓑.t⟯ K := 𝓑.ω.finiteDimensional_of_finite
  have h_divisibility_3 : ∀ (v : K) l, 𝓑.ω.repr v l = Algebra.trace k⟮𝓑.t⟯ K (v * 𝓑.dual l) := by
    intro v l
    conv_rhs => rw [← 𝓑.ω.sum_repr v]
    simp only [sum_mul, map_sum, smul_mul_assoc, LinearMap.map_smul, 𝓑.dual_basis_trace_identity, smul_eq_mul, mul_ite,
      mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have pred_trace : ∀ y : K, Algebra.trace k⟮𝓑.t⟯ K (y * ∑ l, 𝓑.dual l * 𝓑.ω l) = Algebra.trace k⟮𝓑.t⟯ K y := by
    intro y
    rw [Algebra.trace_eq_matrix_trace 𝓑.ω y, Matrix.trace]
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, h_divisibility_3, mul_sum, map_sum]
    exact sum_congr rfl fun l _ => by ring_nf
  by_contra kernel_nonzero
  have h0 := pred_trace (∑ l, 𝓑.dual l * 𝓑.ω l - 1)⁻¹
  rw [← sub_eq_zero, ← map_sub, ← mul_sub_one, inv_mul_cancel₀ (sub_ne_zero.2 kernel_nonzero), ← map_one (algebraMap k⟮𝓑.t⟯ K),
    Algebra.trace_algebraMap, Module.finrank_eq_card_basis 𝓑.ω, nsmul_eq_mul, mul_one] at h0
  exact (Nat.cast_ne_zero.2 (Fintype.card_ne_zero)) h0

end Points

section Series
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} {Y : ramification_data_heights_valuations_kahler P}

def has_power_series_expansion (𝒪 : ramification_filtration Y) (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) (f : Y.E) (F : PowerSeries P.L) : Prop :=
  ∃ h : f ∈ 𝒪.O (𝒪.pt p), 𝒪.eval_exponential_tensor p ⟨f, h⟩ = F

variable {𝒪 : ramification_filtration Y} {p : 𝓑.witt_polynomial_data_index_type ⊕ ι} {f g : Y.E} {F G : PowerSeries P.L}

theorem has_power_series_expansion.coeff_eq_of_has_expansion (h : has_power_series_expansion 𝒪 p f F) (n : ℕ) : 𝒪.coeff p n f = coeff n F := by
  obtain ⟨hf, rfl⟩ := h
  simp [ramification_filtration.coeff, hf]

theorem has_power_series_expansion.unique_2 (hF : has_power_series_expansion 𝒪 p f F) (hG : has_power_series_expansion 𝒪 p f G) : F = G := by
  obtain ⟨_, rfl⟩ := hF
  obtain ⟨_, rfl⟩ := hG
  rfl

theorem has_power_series_expansion.add (hf : has_power_series_expansion 𝒪 p f F) (hg : has_power_series_expansion 𝒪 p g G) : has_power_series_expansion 𝒪 p (f + g) (F + G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨add_mem hf hg, map_add (𝒪.eval_exponential_tensor p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem has_power_series_expansion.sub_2 (hf : has_power_series_expansion 𝒪 p f F) (hg : has_power_series_expansion 𝒪 p g G) : has_power_series_expansion 𝒪 p (f - g) (F - G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨sub_mem hf hg, map_sub (𝒪.eval_exponential_tensor p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem has_power_series_expansion.mul (hf : has_power_series_expansion 𝒪 p f F) (hg : has_power_series_expansion 𝒪 p g G) : has_power_series_expansion 𝒪 p (f * g) (F * G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨mul_mem hf hg, map_mul (𝒪.eval_exponential_tensor p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem has_power_series_expansion.smul (c : P.L) (hf : has_power_series_expansion 𝒪 p f F) : has_power_series_expansion 𝒪 p (c • f) (c • F) := by
  obtain ⟨hf, rfl⟩ := hf
  exact ⟨Subalgebra.smul_mem _ hf c, map_smul (𝒪.eval_exponential_tensor p) c ⟨f, hf⟩⟩

theorem has_expansion_one : has_power_series_expansion 𝒪 p 1 1 := ⟨one_mem _, map_one _⟩

theorem has_expansion_algebra_map (c : P.L) : has_power_series_expansion 𝒪 p (algebraMap P.L Y.E c) (C c) :=
  ⟨Subalgebra.algebraMap_mem _ c, ((𝒪.eval_exponential_tensor p).commutes c).trans (by simp)⟩

theorem has_power_series_expansion.pow (hf : has_power_series_expansion 𝒪 p f F) (N : ℕ) : has_power_series_expansion 𝒪 p (f ^ N) (F ^ N) := by
  induction N with
  | zero => simpa using (has_expansion_one : has_power_series_expansion 𝒪 p 1 1)
  | succ N ih => simpa [pow_succ] using ih.mul hf

theorem has_power_series_expansion.finsum_x {α : Type} (s : Finset α) {f : α → Y.E} {F : α → PowerSeries P.L}
    (h : ∀ a ∈ s, has_power_series_expansion 𝒪 p (f a) (F a)) : has_power_series_expansion 𝒪 p (∑ a ∈ s, f a) (∑ a ∈ s, F a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨zero_mem _, map_zero _⟩
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun b hb => h b (mem_insert_of_mem hb))

variable (𝒪 p)

theorem has_expansion_uniformizer : has_power_series_expansion 𝒪 p (Y.uniformizer_x p) X := ⟨𝒪.y_in_ring_derivation_localization_and_maximal_ideal p, 𝒪.eval_exp_tensor p⟩

theorem has_expansion_coordinate_y (l : Fin (𝓑.m + 1)) :
    has_power_series_expansion 𝒪 p (Y.y (𝓑.ω l)) (PowerSeries.mk (divided_power_coefficient P p (𝓑.ω l))) :=
  ⟨𝒪.lagrange_basis_coeff_in_subfield p l, by ext n; rw [𝒪.coeff_exp_tensor, coeff_mk, divided_power_coefficient]⟩

theorem has_expansion_difference_uniformizer (q : 𝓑.witt_polynomial_data_index_type ⊕ ι) :
    has_power_series_expansion 𝒪 p (Y.uniformizer_x q) (X + C (P.x p 𝓑.t - P.x q 𝓑.t)) := by
  have : Y.uniformizer_x q = Y.uniformizer_x p + algebraMap P.L Y.E (P.x p 𝓑.t - P.x q 𝓑.t) := by
    simp only [ramification_data_heights_valuations_kahler.uniformizer_x, map_sub]
    ring
  rw [this]
  exact (has_expansion_uniformizer 𝒪 p).add (has_expansion_algebra_map _)

theorem inverse_uniformizer_expansion {q : 𝓑.witt_polynomial_data_index_type ⊕ ι} (h : p ≠ q) :
    ∃ G, has_power_series_expansion 𝒪 p (Y.uniformizer_x q)⁻¹ G ∧ G * (X + C (P.x p 𝓑.t - P.x q 𝓑.t)) = 1 := by
  have hG : has_power_series_expansion 𝒪 p (Y.uniformizer_x q)⁻¹ _ := ⟨𝒪.inv_mem p q h, rfl⟩
  refine ⟨_, hG, ?_⟩
  have h1 := hG.mul (has_expansion_difference_uniformizer 𝒪 p q)
  rw [inv_mul_cancel₀ (𝒪.uniformizer_nonzero q)] at h1
  exact h1.unique_2 has_expansion_one

variable {𝒪 p}

theorem has_power_series_expansion.has_expansion_div_uniformizer (h : has_power_series_expansion 𝒪 p f (X * G)) : has_power_series_expansion 𝒪 p (f / Y.uniformizer_x p) G := by
  obtain ⟨hf, hfG⟩ := h
  have hmem := 𝒪.div_mem p ⟨f, hf⟩ (by rw [hfG]; simp)
  have h0 : has_power_series_expansion 𝒪 p (f / Y.uniformizer_x p) (𝒪.eval_exponential_tensor p ⟨_, hmem⟩) := ⟨hmem, rfl⟩
  have h1 := h0.mul (has_expansion_uniformizer 𝒪 p)
  rw [div_mul_cancel₀ _ (𝒪.uniformizer_nonzero p)] at h1
  refine ⟨hmem, mul_right_cancel₀ (X_ne_zero (R := P.L)) ?_⟩
  rw [(h1.unique_2 ⟨hf, hfG⟩), mul_comm]

theorem has_power_series_expansion.div_by_vanishes_after_mul_pow_X : ∀ (N : ℕ) {G : PowerSeries P.L}, has_power_series_expansion 𝒪 p f (X ^ N * G) →
    has_power_series_expansion 𝒪 p (f / Y.uniformizer_x p ^ N) G
  | 0, _, h => by simpa using h
  | N + 1, G, h => by
    have := (has_power_series_expansion.div_by_vanishes_after_mul_pow_X N (G := X * G) (by rwa [← mul_assoc, ← pow_succ])).has_expansion_div_uniformizer
    rwa [div_div, ← pow_succ] at this

end Series

section iterated_pderiv_height
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} {Y : ramification_data_heights_valuations_kahler P}

theorem pd_levitz_rule (j : 𝓑.witt_polynomial_data_index_type ⊕ ι) (c : P.L) {g : Y.E} (hg : Y.pd j g = 0) : Y.pd j (c • g) = P.pd j c • g := by
  rw [Algebra.smul_def, Derivation.leibniz, hg, smul_zero, zero_add, Y.pd_commutes_algebra_map, smul_eq_mul, Algebra.smul_def,
    mul_comm]

theorem iterated_pd_smul_of_kernel (j : 𝓑.witt_polynomial_data_index_type ⊕ ι) (c : P.L) {g : Y.E} (hg : Y.pd j g = 0) (n : ℕ) :
    (⇑(Y.pd j))^[n] (c • g) = ((⇑(P.pd j))^[n] c) • g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pd_levitz_rule j _ hg, Function.iterate_succ_apply']

theorem pd_of_generator (j p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : Y.pd j (Y.uniformizer_x p) = -algebraMap P.L Y.E (P.pd j (P.x p 𝓑.t)) := by
  rw [ramification_data_heights_valuations_kahler.uniformizer_x, map_sub, Y.pd_vanishes, Y.pd_commutes_algebra_map, zero_sub]

theorem iterated_pd_inverse_formula {j p : 𝓑.witt_polynomial_data_index_type ⊕ ι} (h : Y.pd j (Y.uniformizer_x p) = -1) (s : ℕ) :
    (⇑(Y.pd j))^[s] (Y.uniformizer_x p)⁻¹ = s.factorial • (Y.uniformizer_x p)⁻¹ ^ (s + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, Derivation.leibniz_pow, Derivation.leibniz_inv, h]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    push_cast
    ring

theorem pd_of_kernel_is_zero (l : ι) (q : 𝓑.witt_polynomial_data_index_type) : Y.pd (.inr l) (Y.kernel (.inl q)) = 0 := by
  have kernel_nonzero : (Sum.inr l : 𝓑.witt_polynomial_data_index_type ⊕ ι) ≠ .inl q := Sum.inr_ne_inl
  rw [ramification_data_heights_valuations_kahler.kernel, Derivation.leibniz_div, map_sum, pd_of_generator, pd_vanishes_on_other_coords kernel_nonzero]
  simp [pd_levitz_rule _ _ (Y.pd_vanishes _ _), pd_vanishes_on_other_coords kernel_nonzero]

theorem formula_partial_derivative_ramification (l : ι) (n : ℕ) : Y.derivative_element l n = ∑ l', ∑ r ∈ range (n + 1), divided_power_coefficient P (.inr l) (𝓑.dual l') r •
    (Y.y (𝓑.ω l') * (Y.uniformizer_x (.inr l))⁻¹ ^ (n - r + 1)) - ∑ j, iterated_pd_on_basis P l n j • Y.kernel (.inl j) := by
  have hD : Y.pd (.inr l) (Y.uniformizer_x (.inr l)) = -1 := by
    rw [pd_of_generator, P.pd_diagonal]
    simp [𝓑.det_t_eq_one]
  have hA : ∀ r, (⇑(Y.pd (.inr l)))^[r] (∑ l', P.x (.inr l) (𝓑.dual l') • Y.y (𝓑.ω l')) =
      ∑ l', P.x (.inr l) ((⇑𝓑.D)^[r] (𝓑.dual l')) • Y.y (𝓑.ω l') := fun r => by
    rw [iterate_derivation_sum]
    exact sum_congr rfl fun l' _ => by rw [iterated_pd_smul_of_kernel _ _ (Y.pd_vanishes _ _), pd_iterate_on_x]
  rw [ramification_data_heights_valuations_kahler.derivative_element, iterate_map_sub, iterate_derivation_sum, ramification_data_heights_valuations_kahler.kernel, div_eq_mul_inv, iterate_derivation_product_leibniz,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_sub]
  simp only [hA, iterated_pd_inverse_formula hD, iterated_pd_smul_of_kernel _ _ (pd_of_kernel_is_zero l _)]
  congr 1
  · simp only [sum_mul, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
    have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
    have h : (n.choose r : Y.E) * r.factorial * (n - r).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
    have h1 : (r.factorial : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2 : ((n - r).factorial : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h3 : (n.choose r : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hr).ne'
    simp only [divided_power_coefficient, Algebra.smul_def, map_mul, map_inv₀, map_natCast, eq_natCast]
    rw [← h]
    field_simp
  · rw [smul_sum]
    exact sum_congr rfl fun j _ => by rw [iterated_pd_on_basis, smul_assoc]

end iterated_pderiv_height

section Expansion
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} {Y : ramification_data_heights_valuations_kahler P}

theorem power_of_inverse_of_X_plus_const {δ : P.L} {G : PowerSeries P.L} (hG : G * (X + C δ) = 1) (N : ℕ) :
    G ^ (N + 1) = PowerSeries.mk (binomial_inverse_power P δ (N + 1)) := by
  have hδ : δ ≠ 0 := by
    rintro rfl
    have := congrArg constantCoeff hG
    simp at this
  have h0 := congrArg (rescale (-δ⁻¹)) (mk_add_choose_mul_one_sub_pow_eq_one (S := P.L) (d := N))
  rw [map_mul, map_pow, map_sub, map_one, rescale_X] at h0
  have hH : PowerSeries.mk (binomial_inverse_power P δ (N + 1)) =
      C (δ⁻¹ ^ (N + 1)) * rescale (-δ⁻¹) (PowerSeries.mk fun b => ((N + b).choose N : P.L)) := by
    ext b
    rw [coeff_mk, coeff_C_mul, coeff_rescale, coeff_mk, binomial_inverse_power, Nat.choose_symm_add,
      show N + 1 + b - 1 = N + b by omega]
    ring
  have hX : (X + C δ) ^ (N + 1) = C (δ ^ (N + 1)) * (1 - C (-δ⁻¹) * X) ^ (N + 1) := by
    rw [map_pow, ← mul_pow, mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_neg, mul_inv_cancel₀ hδ, map_neg,
      map_one]
    ring
  have h_continuous_on_3 : PowerSeries.mk (binomial_inverse_power P δ (N + 1)) * (X + C δ) ^ (N + 1) = 1 := by
    rw [hH, hX, mul_mul_mul_comm, ← map_mul, ← mul_pow, inv_mul_cancel₀ hδ, one_pow, map_one, one_mul, h0]
  calc G ^ (N + 1) = G ^ (N + 1) * (PowerSeries.mk (binomial_inverse_power P δ (N + 1)) * (X + C δ) ^ (N + 1)) := by
        rw [h_continuous_on_3, mul_one]
    _ = PowerSeries.mk (binomial_inverse_power P δ (N + 1)) * (G * (X + C δ)) ^ (N + 1) := by rw [mul_pow]; ring
    _ = PowerSeries.mk (binomial_inverse_power P δ (N + 1)) := by rw [hG, one_pow, mul_one]

theorem pd_kernel_satisfies_condition (𝒪 : ramification_filtration Y) (i : ι) (q : 𝓑.witt_polynomial_data_index_type) :
    has_power_series_expansion 𝒪 (.inr i) (Y.kernel (.inl q)) (taylor_expansion (P.pd (.inr i)) (partial_fraction_kernel_element P i q)) := by
  have kernel_nonzero : (Sum.inr i : 𝓑.witt_polynomial_data_index_type ⊕ ι) ≠ .inl q := Sum.inr_ne_inl
  obtain ⟨G, hG, hGX⟩ := inverse_uniformizer_expansion 𝒪 (.inr i) kernel_nonzero
  have hδ : P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t ≠ 0 := by
    intro h
    have := congrArg constantCoeff hGX
    simp [h] at this
  have hk := (has_power_series_expansion.finsum_x univ fun l _ =>
    (has_expansion_coordinate_y 𝒪 (.inr i) l).smul (P.x (.inl q) (𝓑.dual l))).mul hG
  rw [← div_eq_mul_inv, ← ramification_data_heights_valuations_kahler.kernel] at hk
  convert hk using 1
  have hc : ∀ f, taylor_expansion (P.pd (.inr i)) (P.x (.inl q) f) = C (P.x (.inl q) f) :=
    fun f => taylor_of_constant _ (pd_vanishes_on_other_coords kernel_nonzero f)
  have H_product_rule : taylor_expansion (P.pd (.inr i)) (partial_fraction_kernel_element P i q) * (X + C (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)) =
      ∑ l, P.x (.inl q) (𝓑.dual l) • PowerSeries.mk (divided_power_coefficient P (.inr i) (𝓑.ω l)) := by
    have e1 := map_mul (taylor_ring_hom (P.pd (.inr i))) (partial_fraction_kernel_element P i q) (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)
    rw [partial_fraction_kernel_element, div_mul_cancel₀ _ hδ, map_sum, map_sub] at e1
    simp only [map_mul] at e1
    change _ = taylor_expansion _ _ * (taylor_expansion _ _ - taylor_expansion _ _) at e1
    rw [hc, taylor_of_partial_deriv_on_x, taylor_of_partial_deriv_on_t] at e1
    rw [← partial_fraction_kernel_element] at e1
    rw [map_sub, ← add_sub_assoc, ← e1]
    refine sum_congr rfl fun l _ => ?_
    change taylor_expansion _ _ * taylor_expansion _ _ = _
    rw [hc, taylor_of_partial_deriv_on_x, smul_eq_C_mul]
  calc taylor_expansion (P.pd (.inr i)) (partial_fraction_kernel_element P i q)
      = taylor_expansion (P.pd (.inr i)) (partial_fraction_kernel_element P i q) * ((X + C (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)) * G) := by
        rw [mul_comm _ G, hGX, mul_one]
    _ = _ := by rw [← mul_assoc, H_product_rule]

end Expansion

section norm_axiomatization_property
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type}
  [DecidableEq ι] {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} {Y : ramification_data_heights_valuations_kahler P}

theorem coeff_of_off_diagonal (𝒪 : ramification_filtration Y) {l i : ι} (hli : l ≠ i) (n j : ℕ) :
    𝒪.coeff (.inr i) j (Y.corrected_derivative l n i) = coefficient_formula_main P l n i j := by
  have kernel_nonzero : (Sum.inr i : 𝓑.witt_polynomial_data_index_type ⊕ ι) ≠ .inr l := fun h => hli (Sum.inr_injective h).symm
  obtain ⟨G, hG, hGX⟩ := inverse_uniformizer_expansion 𝒪 (.inr i) kernel_nonzero
  have hs := (has_power_series_expansion.finsum_x univ fun l' _ => has_power_series_expansion.finsum_x (range (n + 1)) fun r _ =>
      ((has_expansion_coordinate_y 𝒪 (.inr i) l').mul (hG.pow (n - r + 1))).smul
        (divided_power_coefficient P (.inr l) (𝓑.dual l') r)).sub_2
    (has_power_series_expansion.finsum_x univ fun q _ => (pd_kernel_satisfies_condition 𝒪 i q).smul (iterated_pd_on_basis P l n q))
  rw [← formula_partial_derivative_ramification] at hs
  simp only [ramification_data_heights_valuations_kahler.corrected_derivative, hli, ↓reduceIte, sub_zero, hs.coeff_eq_of_has_expansion, coefficient_formula_main]
  simp only [map_sub, map_sum, coeff_smul, smul_eq_mul, taylor_coeff_spec, power_of_inverse_of_X_plus_const hGX, coeff_mul,
    coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem coeff_of_diagonal [CharZero k] (𝒪 : ramification_filtration Y) (i : ι) (n j : ℕ) :
    𝒪.coeff (.inr i) j (Y.corrected_derivative i n i) = coefficient_formula_main P i n i j := by
  have hπ : Y.uniformizer_x (.inr i) ≠ 0 := 𝒪.uniformizer_nonzero _
  set T := fun f => PowerSeries.mk (divided_power_coefficient P (.inr i) f) with hT
  set Q := ∑ q, iterated_pd_on_basis P i n q • (X ^ (n + 1) * taylor_expansion (P.pd (.inr i)) (partial_fraction_kernel_element P i q)) with hQ
  set F := (∑ l', ∑ r ∈ range (n + 1), divided_power_coefficient P (.inr i) (𝓑.dual l') r • (T (𝓑.ω l') * X ^ r)) - Q - 1
    with hF
  have hs : has_power_series_expansion 𝒪 (.inr i) (Y.uniformizer_x (.inr i) ^ (n + 1) * Y.corrected_derivative i n i) F := by
    have h := ((has_power_series_expansion.finsum_x univ fun l' _ => has_power_series_expansion.finsum_x (range (n + 1)) fun r _ =>
      ((has_expansion_coordinate_y 𝒪 (.inr i) l').mul ((has_expansion_uniformizer 𝒪 (.inr i)).pow r)).smul
        (divided_power_coefficient P (.inr i) (𝓑.dual l') r)).sub_2
      (has_power_series_expansion.finsum_x univ fun q _ => (((has_expansion_uniformizer 𝒪 (.inr i)).pow (n + 1)).mul
        (pd_kernel_satisfies_condition 𝒪 i q)).smul (iterated_pd_on_basis P i n q))).sub_2 has_expansion_one
    convert h using 1
    simp only [ramification_data_heights_valuations_kahler.corrected_derivative, ↓reduceIte, formula_partial_derivative_ramification, mul_sub, mul_sum, mul_smul_comm]
    congr 1
    · congr 1
      refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
      have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
      rw [show n + 1 = r + (n - r + 1) by omega, pow_add, inv_pow]
      field_simp
    · rw [← mul_pow, mul_inv_cancel₀ hπ, one_pow]
  have h_matrix_identity_2 : ∀ l', X ^ (n + 1) ∣ T (𝓑.dual l') -
      ∑ r ∈ range (n + 1), C (divided_power_coefficient P (.inr i) (𝓑.dual l') r) * X ^ r := by
    intro l'
    rw [X_pow_dvd_iff]
    intro m hm
    simp [hT, mem_range.2 hm]
  have house_one_le_one_house_function_and_theta_polynomials : ∑ l', T (𝓑.dual l') * T (𝓑.ω l') = 1 := by
    have e := congrArg (taylor_ring_hom (P.pd (.inr i)) ∘ P.x (.inr i)) (dual_basis_sum_eq_one 𝓑)
    simp only [Function.comp_apply, map_sum, map_mul, map_one] at e
    rw [← e]
    exact sum_congr rfl fun l' _ => by simp only [hT]; rw [← taylor_of_partial_deriv_on_x, ← taylor_of_partial_deriv_on_x]; rfl
  have hdvd : X ^ (n + 1) ∣ F := by
    have e : F = ∑ l', (∑ r ∈ range (n + 1), C (divided_power_coefficient P (.inr i) (𝓑.dual l') r) * X ^ r -
        T (𝓑.dual l')) * T (𝓑.ω l') - Q := by
      simp only [hF, sub_mul, sum_sub_distrib, house_one_le_one_house_function_and_theta_polynomials, sum_mul]
      rw [sub_right_comm]
      congr 2
      exact sum_congr rfl fun l' _ => sum_congr rfl fun r _ => by rw [smul_eq_C_mul]; ring
    rw [e]
    refine dvd_sub (dvd_sum fun l' _ => dvd_mul_of_dvd_left ?_ _) (dvd_sum fun q _ => ?_)
    · rw [← dvd_neg, neg_sub]
      exact h_matrix_identity_2 l'
    · rw [smul_eq_C_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨F', hF'⟩ := hdvd
  have h := (hF' ▸ hs).div_by_vanishes_after_mul_pow_X (n + 1)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hπ)] at h
  rw [h.coeff_eq_of_has_expansion, ← coeff_X_pow_mul F' (n + 1) j, ← hF', hF, hQ, coefficient_formula_main]
  simp only [↓reduceIte, map_sub, map_sum, coeff_smul, smul_eq_mul, coeff_X_pow_mul, taylor_coeff_spec, coeff_one,
    hT, coeff_mul_X_pow', coeff_mk]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
  congr 1
  refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
  have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
  have hle : r ≤ j + (n + 1) := by omega
  simp only [hle, ↓reduceIte, show j + (n + 1) - r = j + n + 1 - r by omega]

end norm_axiomatization_property

end coefficient_formula_prop

open coefficient_formula_prop in
theorem main_result_27 : coefficient_formula_prop := by
  intro k K _ _ _ _ 𝓑 ι _ P Y 𝒪 l n i j
  by_cases h : l = i
  · subst h
    exact coeff_of_diagonal 𝒪 l n j
  · exact coeff_of_off_diagonal 𝒪 h n j

end bounded_height_framework.valuation_transcendence_main
