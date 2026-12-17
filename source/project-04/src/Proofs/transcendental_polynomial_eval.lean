module
public import Proofs.integral_closure_valuation_transcendence
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial IntermediateField

namespace integral_algebraic_elements_and_weighted_basis

section norm_axiomatization_property
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

def is_polynomial_in_t (t r : K) : Prop := ∃ p : k[X], r = aeval t p

def is_rational_function_in_t (t r : K) : Prop :=
  ∃ a b : k[X], b ≠ 0 ∧ a.natDegree ≤ b.natDegree ∧ r = aeval t a / aeval t b

variable {k}

theorem finset_sum_closure {ι : Type} (P : K → Prop) (h0 : P 0) (bound_add_diophantine_approximation_bounds_7 : ∀ x y, P x → P y → P (x + y))
    (s : Finset ι) (f : ι → K) (hf : ∀ i, P (f i)) : P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact bound_add_diophantine_approximation_bounds_7 _ _ (hf a) ih

theorem aeval_mem_laurange (t : K) (p : k[X]) : aeval t p ∈ k⟮t⟯ := by
  rw [← AdjoinSimple.coe_aeval_gen_apply]; exact SetLike.coe_mem _

theorem integer_power_mem_laurange (t : K) (z : ℤ) : t ^ z ∈ k⟮t⟯ := by
  have := (AdjoinSimple.gen k t ^ z).2
  rwa [← IntermediateField.algebraMap_apply, map_zpow₀, IntermediateField.algebraMap_apply,
    AdjoinSimple.coe_gen] at this

theorem aeval_nonvanishing {t : K} (ht : Transcendental k t) {b : k[X]} (hb : b ≠ 0) : aeval t b ≠ 0 :=
  fun h => hb (transcendental_iff.mp ht b h)

theorem transcendental_ne_zero_rational_function_field_basics {t : K} (ht : Transcendental k t) : t ≠ 0 := by
  simpa using aeval_nonvanishing ht (X_ne_zero (R := k))

theorem transcendental_aeval_injective_integral_algebraic_elements_and_weighted_basis {t : K} (ht : Transcendental k t) {f g : k[X]} (h : aeval t f = aeval t g) : f = g :=
  sub_eq_zero.mp (transcendental_iff.mp ht _ (by rw [map_sub, h, sub_self]))

theorem is_polynomial_in_t.mem_2 {t r : K} (h : is_polynomial_in_t k t r) : r ∈ k⟮t⟯ := by
  obtain ⟨p, rfl⟩ := h; exact aeval_mem_laurange t p

theorem is_rational_function_in_t.mem_2 {t r : K} (h : is_rational_function_in_t k t r) : r ∈ k⟮t⟯ := by
  obtain ⟨a, b, -, -, rfl⟩ := h; exact div_mem (aeval_mem_laurange t a) (aeval_mem_laurange t b)

theorem is_polynomial_in_t.zero_2 (t : K) : is_polynomial_in_t k t 0 := ⟨0, by simp⟩

theorem is_polynomial_in_t.add {t x y : K} (hx : is_polynomial_in_t k t x) (hy : is_polynomial_in_t k t y) : is_polynomial_in_t k t (x + y) := by
  obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, by rw [map_add]⟩

theorem is_polynomial_in_t.mul {t x y : K} (hx : is_polynomial_in_t k t x) (hy : is_polynomial_in_t k t y) : is_polynomial_in_t k t (x * y) := by
  obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, by rw [map_mul]⟩

theorem is_rational_function_in_t.zero_2 (t : K) : is_rational_function_in_t k t 0 := ⟨0, 1, one_ne_zero, by simp, by simp⟩

theorem is_rational_function_in_t.add {t : K} (ht : Transcendental k t) {x y : K} (hx : is_rational_function_in_t k t x)
    (hy : is_rational_function_in_t k t y) : is_rational_function_in_t k t (x + y) := by
  obtain ⟨a, b, hb, hab, rfl⟩ := hx
  obtain ⟨a', b', hb', hab', rfl⟩ := hy
  refine ⟨a * b' + a' * b, b * b', mul_ne_zero hb hb', ?_, ?_⟩
  · rw [natDegree_mul hb hb']
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by omega)
  · rw [div_add_div _ _ (aeval_nonvanishing ht hb) (aeval_nonvanishing ht hb')]
    simp only [map_add, map_mul]; ring

theorem is_rational_function_in_t.mul {t x y : K} (hx : is_rational_function_in_t k t x) (hy : is_rational_function_in_t k t y) : is_rational_function_in_t k t (x * y) := by
  obtain ⟨a, b, hb, hab, rfl⟩ := hx
  obtain ⟨a', b', hb', hab', rfl⟩ := hy
  refine ⟨a * a', b * b', mul_ne_zero hb hb', ?_, by rw [map_mul, map_mul, div_mul_div_comm]⟩
  rw [natDegree_mul hb hb']; exact natDegree_mul_le.trans (by omega)

theorem aeval_mul_pow_is_algebraic (t : K) {p : k[X]} {e : ℤ} (h : (p.natDegree : ℤ) ≤ e) :
    is_rational_function_in_t k t (aeval t p * t ^ (-e)) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ e)
  refine ⟨p, X ^ n, pow_ne_zero _ X_ne_zero, by rw [natDegree_X_pow]; omega, ?_⟩
  rw [zpow_neg, zpow_natCast, map_pow, aeval_X, div_eq_mul_inv]

theorem nonneg_power_is_algebraic (t : K) {e : ℤ} (h : e ≤ 0) : is_rational_function_in_t k t (t ^ e) := by
  simpa using aeval_mul_pow_is_algebraic (k := k) t (p := 1) (e := -e)
    (by simp only [natDegree_one, Nat.cast_zero]; omega)

theorem algebraic_degree_bound {t : K} (ht : Transcendental k t) {p : k[X]} (hp : p ≠ 0) {e : ℤ}
    (h : is_rational_function_in_t k t (aeval t p * t ^ (-e))) : (p.natDegree : ℤ) ≤ e := by
  obtain ⟨a, b, hb, hab, he⟩ := h
  have hb' := aeval_nonvanishing ht hb
  have height_of_finite_family_nonneg := transcendental_ne_zero_rational_function_field_basics ht
  have key : ∀ n₁ n₂ : ℕ, p * X ^ n₂ * b = a * X ^ n₁ → (p.natDegree : ℤ) ≤ n₁ - n₂ := by
    intro n₁ n₂ hpa
    have h1 := congrArg natDegree hpa
    rw [natDegree_mul (mul_ne_zero hp (pow_ne_zero _ X_ne_zero)) hb,
      natDegree_mul hp (pow_ne_zero _ X_ne_zero), natDegree_X_pow] at h1
    have h2 : (a * X ^ n₁).natDegree ≤ a.natDegree + n₁ :=
      natDegree_mul_le.trans (by rw [natDegree_X_pow])
    omega
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg e
  · have := key n 0 (transcendental_aeval_injective_integral_algebraic_elements_and_weighted_basis ht ?_)
    · simpa using this
    rw [zpow_neg, zpow_natCast] at he
    simp only [map_mul, map_pow, aeval_X, pow_zero, mul_one]
    field_simp at he
    linear_combination he
  · have := key 0 n (transcendental_aeval_injective_integral_algebraic_elements_and_weighted_basis ht ?_)
    · simpa using this
    rw [neg_neg, zpow_natCast] at he
    simp only [map_mul, map_pow, aeval_X, pow_zero, mul_one]
    field_simp at he
    linear_combination he

end norm_axiomatization_property

section Basis
variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι] [DecidableEq ι] {t : K}

theorem integral_element_set_mul_closed {x y : K} (hx : x ∈ elements_in_all_valuation_rings_containing_t k K t) (hy : y ∈ elements_in_all_valuation_rings_containing_t k K t) : x * y ∈ elements_in_all_valuation_rings_containing_t k K t :=
  fun O hO ht => mul_mem (hx O hO ht) (hy O hO ht)

theorem algebraic_element_set_mul_closed {x y : K} (hx : x ∈ elements_in_all_valuation_rings_not_containing_t k K t) (hy : y ∈ elements_in_all_valuation_rings_not_containing_t k K t) : x * y ∈ elements_in_all_valuation_rings_not_containing_t k K t :=
  fun O hO ht => mul_mem (hx O hO ht) (hy O hO ht)

theorem one_is_integral_element : (1 : K) ∈ elements_in_all_valuation_rings_containing_t k K t := fun O _ _ => one_mem O

theorem one_is_algebraic_element : (1 : K) ∈ elements_in_all_valuation_rings_not_containing_t k K t := fun O _ _ => one_mem O

theorem t_in_integral_closure : t ∈ elements_in_all_valuation_rings_containing_t k K t := fun _ _ ht => ht

theorem integral_and_valuation_implies_base_ring (hC : integral_via_valuation_subrings) (hK : intermediate_field_condition k K) {x : K} (hf : x ∈ elements_in_all_valuation_rings_containing_t k K t)
    (hi : x ∈ elements_in_all_valuation_rings_not_containing_t k K t) : x ∈ Set.range (algebraMap k K) :=
  hC k K hK x fun O hO => by
    by_cases ht : t ∈ O
    exacts [hf O hO ht, hi O hO ht]

omit [DecidableEq ι] in
theorem polynomial_span_iff_integral_valuation_span (v : ι → K) (x : K) :
    (∃ p : ι → k[X], x = ∑ l, aeval t (p l) * v l) ↔
      ∃ r : ι → K, (∀ l, is_polynomial_in_t k t (r l)) ∧ x = ∑ l, r l * v l := by
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨fun l => aeval t (p l), fun l => ⟨p l, rfl⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    choose p hp using hr
    exact ⟨p, Finset.sum_congr rfl fun l _ => by rw [hp l]⟩

omit [DecidableEq ι] in
theorem rational_function_span_iff_valuation_span (v : ι → K) (x : K) :
    (∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧
      x = ∑ l, aeval t (a l) / aeval t (b l) * v l) ↔
    ∃ r : ι → K, (∀ l, is_rational_function_in_t k t (r l)) ∧ x = ∑ l, r l * v l := by
  constructor
  · rintro ⟨a, b, hb, hab, rfl⟩; exact ⟨_, fun l => ⟨a l, b l, hb l, hab l, rfl⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    choose a b hb hab hr using hr
    exact ⟨a, b, hb, hab, Finset.sum_congr rfl fun l _ => by rw [hr l]⟩

theorem transfer (P : K → Prop) (h0 : P 0) (bound_add_diophantine_approximation_bounds_7 : ∀ x y, P x → P y → P (x + y))
    (hmul : ∀ x y, P x → P y → P (x * y)) {v v' w : ι → K} (l₀ : ι) (hw : ∀ l, P (w l))
    (fatou_component : ∀ l, v l = v' l + w l * v' l₀) {x : K} (hx : ∃ r : ι → K, (∀ l, P (r l)) ∧ x = ∑ l, r l * v l) :
    ∃ r : ι → K, (∀ l, P (r l)) ∧ x = ∑ l, r l * v' l := by
  obtain ⟨r, hr, rfl⟩ := hx
  refine ⟨fun l => r l + if l = l₀ then ∑ j, r j * w j else 0, fun l => bound_add_diophantine_approximation_bounds_7 _ _ (hr l) ?_, ?_⟩
  · split_ifs
    exacts [finset_sum_closure P h0 bound_add_diophantine_approximation_bounds_7 _ _ fun j => hmul _ _ (hr j) (hw j), h0]
  · simp only [fatou_component, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_mul, mul_assoc]

omit [DecidableEq ι] in
theorem linear_map_coeff_vanishes {ω : ι → K} (hω : LinearIndependent k⟮t⟯ ω) (g : ι → K) (hg : ∀ l, g l ∈ k⟮t⟯)
    (h : ∑ l, g l * ω l = 0) (l : ι) : g l = 0 := by
  have := Fintype.linearIndependent_iff.mp hω (fun l => ⟨g l, hg l⟩) (by simpa [smul_def] using h) l
  simpa using congrArg (fun x : k⟮t⟯ => (x : K)) this

theorem trace_preserves_predicate (P : K → Prop) (h0 : P 0) (bound_add_diophantine_approximation_bounds_7 : ∀ x y, P x → P y → P (x + y))
    (hmem : ∀ r, P r → r ∈ k⟮t⟯) (b : Module.Basis ι k⟮t⟯ K) {e : ι → K} (he : ∀ i, e i ≠ 0)
    (hem : ∀ i, e i ∈ k⟮t⟯) {x : K}
    (hx : ∀ i, ∃ r : ι → K, (∀ j, P (r j)) ∧ x * (b i * e i) = ∑ j, r j * (b j * e j)) :
    P (Algebra.trace k⟮t⟯ K x) := by
  rw [Algebra.trace_eq_matrix_trace b x, Matrix.trace, coe_sum]
  refine finset_sum_closure P h0 bound_add_diophantine_approximation_bounds_7 _ _ fun i => ?_
  obtain ⟨r, hr, hxr⟩ := hx i
  have explicit_5x5_matrix := he i
  let g : ι → k⟮t⟯ := fun j => ⟨r j * e j / e i, div_mem (mul_mem (hmem _ (hr j)) (hem j)) (hem i)⟩
  have hsum : x * b i = b.equivFun.symm g := by
    rw [Module.Basis.equivFun_symm_apply]
    apply mul_right_cancel₀ explicit_5x5_matrix
    rw [mul_assoc, hxr, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_def, smul_eq_mul]
    simp only [g]
    field_simp
  have h_divisibility_4 : b.repr (x * b i) i = g i := by
    rw [← Module.Basis.equivFun_apply, hsum, LinearEquiv.apply_symm_apply]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, h_divisibility_4, g]
  rw [mul_div_cancel_right₀ _ explicit_5x5_matrix]; exact hr i

variable {ω : ι → K} {d : ι → ℤ}

omit [DecidableEq ι] in
theorem integral_closure_char_with_weighted_basis (hω : good_basis_structure_valuation_transcendence_main k K t ω d) (x : K) :
    x ∈ elements_in_all_valuation_rings_containing_t k K t ↔ ∃ r : ι → K, (∀ l, is_polynomial_in_t k t (r l)) ∧ x = ∑ l, r l * ω l := by
  rw [hω.fin, polynomial_span_iff_integral_valuation_span]

omit [DecidableEq ι] in
theorem valuation_ring_char_with_weighted_basis (hω : good_basis_structure_valuation_transcendence_main k K t ω d) (x : K) :
    x ∈ elements_in_all_valuation_rings_not_containing_t k K t ↔ ∃ r : ι → K, (∀ l, is_rational_function_in_t k t (r l)) ∧ x = ∑ l, r l * (ω l * t ^ (-d l)) := by
  rw [hω.inf, rational_function_span_iff_valuation_span]

theorem basis_element_in_integral_closure (hω : good_basis_structure_valuation_transcendence_main k K t ω d) (l : ι) : ω l ∈ elements_in_all_valuation_rings_containing_t k K t :=
  (integral_closure_char_with_weighted_basis hω _).2 ⟨fun j => if j = l then 1 else 0,
    fun j => by dsimp only; split_ifs; exacts [⟨1, by simp⟩, ⟨0, by simp⟩], by simp [ite_mul]⟩

theorem scaled_basis_element_in_valuation_ring (hω : good_basis_structure_valuation_transcendence_main k K t ω d) (l : ι) : ω l * t ^ (-d l) ∈ elements_in_all_valuation_rings_not_containing_t k K t :=
  (valuation_ring_char_with_weighted_basis hω _).2 ⟨fun j => if j = l then 1 else 0,
    fun j => by dsimp only; split_ifs; exacts [⟨1, 1, one_ne_zero, le_rfl, by simp⟩, is_rational_function_in_t.zero_2 t], by simp [ite_mul]⟩

theorem valuation_condition_implies_valuation_ring_membership (hω : good_basis_structure_valuation_transcendence_main k K t ω d) {r : K} (hr : is_rational_function_in_t k t r) :
    r ∈ elements_in_all_valuation_rings_not_containing_t k K t := by
  obtain ⟨s, hs, h1⟩ := (valuation_ring_char_with_weighted_basis hω 1).1 one_is_algebraic_element
  refine (valuation_ring_char_with_weighted_basis hω r).2 ⟨fun l => r * s l, fun l => hr.mul (hs l), ?_⟩
  calc r = r * 1 := (mul_one r).symm
    _ = _ := by rw [h1, Finset.mul_sum]; simp only [mul_assoc]

theorem nonpositive_degree_index_is_constant (hC : integral_via_valuation_subrings) (hK : intermediate_field_condition k K) (ht : Transcendental k t)
    (hω : good_basis_structure_valuation_transcendence_main k K t ω d) {l : ι} (hl : d l ≤ 0) :
    d l = 0 ∧ ∃ c : k, c ≠ 0 ∧ ω l = algebraMap k K c := by
  have height_of_finite_family_nonneg := transcendental_ne_zero_rational_function_field_basics ht
  have shift : ∀ e : ℤ, e ≤ 0 → t ^ e * (ω l * t ^ (-d l)) ∈ elements_in_all_valuation_rings_not_containing_t k K t := fun e he =>
    algebraic_element_set_mul_closed (valuation_condition_implies_valuation_ring_membership hω (nonneg_power_is_algebraic t he)) (scaled_basis_element_in_valuation_ring hω l)
  have hmem := shift (d l) hl
  rw [mul_left_comm, ← zpow_add₀ height_of_finite_family_nonneg, add_neg_cancel, zpow_zero, mul_one] at hmem
  obtain ⟨c, hc⟩ := integral_and_valuation_implies_base_ring hC hK (basis_element_in_integral_closure hω l) hmem
  have kernel_nonzero := hω.indep.ne_zero l
  have hc0 : c ≠ 0 := by rintro rfl; exact kernel_nonzero (by rw [← hc, map_zero])
  refine ⟨?_, c, hc0, hc.symm⟩
  by_contra hd
  have tau_maps_into_o := shift (d l + 1) (by omega)
  rw [mul_left_comm, ← zpow_add₀ height_of_finite_family_nonneg, show d l + 1 + -d l = 1 by ring, zpow_one] at tau_maps_into_o
  obtain ⟨e, he⟩ := integral_and_valuation_implies_base_ring hC hK (integral_element_set_mul_closed (basis_element_in_integral_closure hω l) t_in_integral_closure) tau_maps_into_o
  have : t = algebraMap k K (e / c) := by
    rw [map_div₀, he, hc]; field_simp
  exact ht (by rw [this]; exact isAlgebraic_algebraMap _)

theorem unique_nonpositive_degree_index (hC : integral_via_valuation_subrings) (hK : intermediate_field_condition k K) (ht : Transcendental k t)
    (hω : good_basis_structure_valuation_transcendence_main k K t ω d) {l₁ l₂ : ι} (h₁ : d l₁ ≤ 0) (h₂ : d l₂ ≤ 0) : l₁ = l₂ := by
  by_contra kernel_nonzero
  obtain ⟨-, c₁, hc₁, e₁⟩ := nonpositive_degree_index_is_constant hC hK ht hω h₁
  obtain ⟨-, c₂, hc₂, e₂⟩ := nonpositive_degree_index_is_constant hC hK ht hω h₂
  have := linear_map_coeff_vanishes hω.indep
    (fun l => (if l = l₁ then algebraMap k K c₂ else 0) + (if l = l₂ then -algebraMap k K c₁ else 0))
    (fun l => add_mem (by split_ifs; exacts [IntermediateField.algebraMap_mem _ _, zero_mem _])
      (by split_ifs; exacts [neg_mem (IntermediateField.algebraMap_mem _ _), zero_mem _]))
    (by simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, e₁, e₂]; ring) l₁
  simp [kernel_nonzero] at this
  exact hc₂ this

theorem existence_of_nonpositive_degree_index (ht : Transcendental k t) (hω : good_basis_structure_valuation_transcendence_main k K t ω d) : ∃ l, d l ≤ 0 := by
  by_contra hneg
  simp only [not_exists, not_le] at hneg
  obtain ⟨r, hr, h1⟩ := (integral_closure_char_with_weighted_basis hω 1).1 one_is_integral_element
  obtain ⟨s, hs, h_coeff_eq_10⟩ := (valuation_ring_char_with_weighted_basis hω 1).1 one_is_algebraic_element
  have hg := linear_map_coeff_vanishes hω.indep (fun l => r l - s l * t ^ (-d l))
    (fun l => sub_mem (hr l).mem_2 (mul_mem (hs l).mem_2 (integer_power_mem_laurange t _))) (by
      show ∑ l, (r l - s l * t ^ (-d l)) * ω l = 0
      have : ∑ l, (r l - s l * t ^ (-d l)) * ω l = (∑ l, r l * ω l) - ∑ l, s l * (ω l * t ^ (-d l)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, ← h1, ← h_coeff_eq_10, sub_self])
  have hr0 : ∀ l, r l = 0 := by
    intro l
    obtain ⟨p, hp⟩ := hr l
    by_contra kernel_nonzero
    have hp0 : p ≠ 0 := by rintro rfl; exact kernel_nonzero (by simp [hp])
    have hb : is_rational_function_in_t k t (aeval t p * t ^ (-(-d l))) := by
      rw [neg_neg, ← hp, sub_eq_zero.mp (hg l), mul_assoc, ← zpow_add₀ (transcendental_ne_zero_rational_function_field_basics ht),
        neg_add_cancel, zpow_zero, mul_one]
      exact hs l
    have := algebraic_degree_bound ht hp0 hb
    have := hneg l
    omega
  exact one_ne_zero (h1.trans (by simp [hr0]))

theorem integral_convergence_under_embedding [CharZero k] (hC : integral_via_valuation_subrings) (hK : intermediate_field_condition k K) (ht : Transcendental k t)
    (hω : good_basis_structure_valuation_transcendence_main k K t ω d) : ∃ (ω' : ι → K) (l₀ : ι), good_basis_with_unit_structure k K t ω' d l₀ := by
  have height_of_finite_family_nonneg := transcendental_ne_zero_rational_function_field_basics ht
  obtain ⟨l₀, hl₀⟩ := existence_of_nonpositive_degree_index ht hω
  obtain ⟨hd₀, c, hc, hωc⟩ := nonpositive_degree_index_is_constant hC hK ht hω hl₀
  have hpos : ∀ l, l ≠ l₀ → 0 < d l := fun l hl => by
    by_contra h; exact hl (unique_nonpositive_degree_index hC hK ht hω (by omega) hl₀)
  have house_nonneg_house_function_and_theta_polynomials : ∀ l, 0 ≤ d l := fun l => by
    by_cases hl : l = l₀
    · rw [hl, hd₀]
    · exact (hpos l hl).le
  let b := Module.Basis.mk hω.indep hω.span.ge
  have := Module.Free.of_basis b
  have pred_trace : ∀ l, ∃ q : k[X], (Algebra.trace k⟮t⟯ K (ω l) : K) = aeval t q ∧ (q.natDegree : ℤ) ≤ d l := by
    intro l
    obtain ⟨q, hq⟩ : is_polynomial_in_t k t (Algebra.trace k⟮t⟯ K (ω l)) := by
      refine trace_preserves_predicate (is_polynomial_in_t k t) (is_polynomial_in_t.zero_2 t) (fun _ _ => is_polynomial_in_t.add) (fun _ h => h.mem_2) b
        (e := fun _ => 1) (fun _ => one_ne_zero) (fun _ => one_mem _) fun i => ?_
      obtain ⟨r, hr, hx⟩ := (integral_closure_char_with_weighted_basis hω _).1 (integral_element_set_mul_closed (basis_element_in_integral_closure hω l) (basis_element_in_integral_closure hω i))
      exact ⟨r, hr, by simpa [b] using hx⟩
    refine ⟨q, hq, ?_⟩
    by_cases zero_character_bounded_denominator : q = 0
    · simp [zero_character_bounded_denominator, house_nonneg_house_function_and_theta_polynomials l]
    refine algebraic_degree_bound ht zero_character_bounded_denominator ?_
    have hT : ω l * t ^ (-d l) = (⟨t ^ (-d l), integer_power_mem_laurange t _⟩ : k⟮t⟯) • ω l := by
      rw [smul_def, smul_eq_mul, mul_comm]
    have := trace_preserves_predicate (is_rational_function_in_t k t) (is_rational_function_in_t.zero_2 t) (fun _ _ => is_rational_function_in_t.add ht)
      (fun _ h => h.mem_2) b (e := fun j => t ^ (-d j)) (fun _ => zpow_ne_zero _ height_of_finite_family_nonneg)
      (fun _ => integer_power_mem_laurange t _) (x := ω l * t ^ (-d l)) fun i => by
        obtain ⟨r, hr, hx⟩ := (valuation_ring_char_with_weighted_basis hω _).1 (algebraic_element_set_mul_closed (scaled_basis_element_in_valuation_ring hω l) (scaled_basis_element_in_valuation_ring hω i))
        exact ⟨r, hr, by simpa [b] using hx⟩
    rw [hT, map_smul, smul_eq_mul] at this
    have e : ((⟨t ^ (-d l), integer_power_mem_laurange t _⟩ * Algebra.trace k⟮t⟯ K (ω l) : k⟮t⟯) : K) =
        t ^ (-d l) * aeval t q := by rw [← hq]; rfl
    rw [e, mul_comm] at this; exact this
  choose q hq h_fourth_component_2 using pred_trace
  have : Nonempty ι := ⟨l₀⟩
  let u : ι → k[X] := fun l => if l = l₀ then C (c - 1) else C ((Fintype.card ι : k)⁻¹) * q l
  have hud : ∀ l, ((u l).natDegree : ℤ) ≤ d l := by
    intro l
    by_cases hl : l = l₀
    · simp only [u, hl, ↓reduceIte, natDegree_C, Nat.cast_zero, hd₀, le_refl]
    · simp only [u, hl, ↓reduceIte]; exact (Int.ofNat_le.mpr (natDegree_C_mul_le _ _)).trans (h_fourth_component_2 l)
  let ω' : ι → K := fun l => ω l - aeval t (u l)
  have hc' : algebraMap k K c ≠ 0 := (map_ne_zero (algebraMap k K)).mpr hc
  have h_omega_prime : ω' l₀ = 1 := by simp [ω', u, hωc]
  have hrel : ∀ l, ω l = ω' l + aeval t (u l) * ω' l₀ := by
    intro l; rw [h_omega_prime, mul_one]; simp [ω']
  have h_alg_extension_eq : ∀ l, ω' l = ω l + aeval t (C (-c⁻¹) * u l) * ω l₀ := by
    intro l; simp only [ω', hωc, map_mul, aeval_C, map_neg, map_inv₀]; field_simp; ring
  have h_deformation : ⊤ ≤ Submodule.span k⟮t⟯ (Set.range ω') := by
    rw [← hω.span, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    rw [hrel l]
    refine add_mem (Submodule.subset_span ⟨l, rfl⟩) ?_
    have : aeval t (u l) * ω' l₀ = (⟨aeval t (u l), aeval_mem_laurange t _⟩ : k⟮t⟯) • ω' l₀ := by
      rw [smul_def, smul_eq_mul]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l₀, rfl⟩)
  have hindep : LinearIndependent k⟮t⟯ ω' :=
    linearIndependent_of_top_le_span_of_card_eq_finrank h_deformation (Module.finrank_eq_card_basis b).symm
  have hfin : ∀ x, x ∈ elements_in_all_valuation_rings_containing_t k K t ↔ ∃ p : ι → k[X], x = ∑ l, aeval t (p l) * ω' l := by
    intro x
    rw [polynomial_span_iff_integral_valuation_span, integral_closure_char_with_weighted_basis hω]
    exact ⟨transfer (is_polynomial_in_t k t) (is_polynomial_in_t.zero_2 t) (fun _ _ => is_polynomial_in_t.add) (fun _ _ => is_polynomial_in_t.mul) l₀
        (fun l => ⟨u l, rfl⟩) hrel,
      transfer (is_polynomial_in_t k t) (is_polynomial_in_t.zero_2 t) (fun _ _ => is_polynomial_in_t.add) (fun _ _ => is_polynomial_in_t.mul) l₀
        (fun l => ⟨_, rfl⟩) h_alg_extension_eq⟩
  have hinf : ∀ x, x ∈ elements_in_all_valuation_rings_not_containing_t k K t ↔ ∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧
      (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * (ω' l * t ^ (-d l)) := by
    intro x
    rw [rational_function_span_iff_valuation_span, valuation_ring_char_with_weighted_basis hω]
    constructor
    · refine transfer (is_rational_function_in_t k t) (is_rational_function_in_t.zero_2 t) (fun _ _ => is_rational_function_in_t.add ht) (fun _ _ => is_rational_function_in_t.mul)
        l₀ (w := fun l => aeval t (u l) * t ^ (-d l)) (fun l => aeval_mul_pow_is_algebraic t (hud l)) fun l => ?_
      rw [hrel l, hd₀, h_omega_prime, neg_zero, zpow_zero]; ring
    · refine transfer (is_rational_function_in_t k t) (is_rational_function_in_t.zero_2 t) (fun _ _ => is_rational_function_in_t.add ht) (fun _ _ => is_rational_function_in_t.mul)
        l₀ (w := fun l => aeval t (C (-c⁻¹) * u l) * t ^ (-d l))
        (fun l => aeval_mul_pow_is_algebraic t ((Int.ofNat_le.mpr (natDegree_C_mul_le _ _)).trans (hud l)))
        fun l => ?_
      rw [h_alg_extension_eq l, hd₀, neg_zero, zpow_zero]; ring
  refine ⟨ω', l₀, ⟨⟨hindep, top_le_iff.mp h_deformation, hfin, hinf⟩, h_omega_prime, hd₀, hpos, fun l hl => ?_⟩⟩
  have hn : ((Fintype.card ι : ℕ) : k⟮t⟯) ≠ 0 := by
    intro h
    have h' := congrArg (algebraMap k⟮t⟯ K) h
    rw [map_natCast, map_zero] at h'
    have : ((Fintype.card ι : ℕ) : k) = 0 := (algebraMap k K).injective (by rw [map_natCast, map_zero]; exact h')
    exact Fintype.card_ne_zero (Nat.cast_eq_zero.mp this)
  have hu : aeval t (u l) = algebraMap k⟮t⟯ K (Algebra.trace k⟮t⟯ K (ω l) / (Fintype.card ι : k⟮t⟯)) := by
    rw [map_div₀, map_natCast, IntermediateField.algebraMap_apply, hq l]
    simp only [u, hl, ↓reduceIte, map_mul, aeval_C, map_inv₀, map_natCast]
    ring
  show Algebra.trace k⟮t⟯ K (ω l - aeval t (u l)) = 0
  rw [hu, map_sub, Algebra.trace_algebraMap, Module.finrank_eq_card_basis b, nsmul_eq_mul,
    mul_div_cancel₀ _ hn, sub_self]

end Basis

end integral_algebraic_elements_and_weighted_basis

open integral_algebraic_elements_and_weighted_basis in
theorem existence_special_element_with_exponents : integral_algebraic_elements_and_weighted_basis := by
  intro hC k K _ _ _ _ hK t ht m ω d hω
  obtain ⟨ω', l₀, h⟩ := integral_convergence_under_embedding hC hK ht hω
  exact ⟨ω', d, l₀, h⟩

end bounded_height_framework.valuation_transcendence_main
