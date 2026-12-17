module
public import Proofs.transcendental_adjoin_pir

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler.integral_closure_valuation_3
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem adjoin_element_is_integral {u x : K} (hx : x ∈ Algebra.adjoin k {u}) :
    IsIntegral (Algebra.adjoin k {u}) x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin k {u}))

theorem aeval_is_integral_integral_closure_valuation_2 (u : K) (p : k[X]) : IsIntegral (Algebra.adjoin k {u}) (aeval u p) :=
  adjoin_element_is_integral (aeval_mem_adjoin_singleton k u)

theorem aeval_in_adjoin_integral_closure_valuation_2 (t : K) (p : k[X]) : aeval t p ∈ k⟮t⟯ :=
  algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)

open Classical in
def max_degree_exponent (k : Type) [Field k] [Algebra k K] (t f : K) : ℕ :=
  if h : ∃ D : ℕ, IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D) then Nat.find h else 0

theorem integral_power_monotone_integral_closure_valuation_2 {t f : K} {D E : ℕ}
    (h : IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D)) (hDE : D ≤ E) :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ E) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hDE
  rw [pow_add, ← mul_assoc]
  exact h.mul (adjoin_element_is_integral
    (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k _) e))

open Classical in
theorem minimal_power_bound {t f : K} {D : ℕ} (h : IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D)) :
    max_degree_exponent k t f ≤ D := by
  classical
  have hex : ∃ D : ℕ, IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D) := ⟨D, h⟩
  unfold max_degree_exponent
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex h

open Classical in
theorem integral_at_minimal_power {t f : K} (ht : t ≠ 0) (hf : IsIntegral (Algebra.adjoin k {t}) f) :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ max_degree_exponent k t f) := by
  classical
  have hex := integral_adjoin_inv_scaling ht hf
  unfold max_degree_exponent
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

theorem integral_power_iff_bound {t f : K} (ht : t ≠ 0)
    (hf : IsIntegral (Algebra.adjoin k {t}) f) {D : ℕ} :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D) ↔ max_degree_exponent k t f ≤ D :=
  ⟨minimal_power_bound, integral_power_monotone_integral_closure_valuation_2 (integral_at_minimal_power ht hf)⟩

theorem vanishing_integral_element (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t f : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hf : IsIntegral (Algebra.adjoin k {t}) f) (h : IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t)) :
    f = 0 := by
  have height_of_finite_family_nonneg := transcendental_implies_nonzero_heights_valuations_kahler ht
  have hB : IsIntegral (Algebra.adjoin k {t⁻¹}) f := by
    have hft : f = f * t * t⁻¹ := by field_simp
    rw [hft]
    exact h.mul (adjoin_element_is_integral (Algebra.self_mem_adjoin_singleton k _))
  obtain ⟨c, rfl⟩ := hK f (integral_both_sides_implies_algebraic ht hf hB)
  by_contra hc
  have hc' : c ≠ 0 := fun h0 => hc (by simp [h0])
  apply ht
  have h_teichmuller_zero : IsIntegral (Algebra.adjoin k {t⁻¹}) t := by
    have H_product_rule := (adjoin_element_is_integral
      (Subalgebra.algebraMap_mem (Algebra.adjoin k {t⁻¹}) c⁻¹)).mul h
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc', map_one, one_mul] at H_product_rule
  exact integral_both_sides_implies_algebraic ht
    (adjoin_element_is_integral (Algebra.self_mem_adjoin_singleton k t)) h_teichmuller_zero

variable {ι : Type} [Fintype ι]

structure integral_basis_structure_integral_closure_valuation_2 (k : Type) [Field k] [Algebra k K] (t : K) (ω : ι → K) : Prop where
  integral : ∀ l, IsIntegral (Algebra.adjoin k {t}) (ω l)
  y_bound_implies_integral : ∀ f : K, IsIntegral (Algebra.adjoin k {t}) f →
    ∃ c : ι → k[X], f = ∑ l, aeval t (c l) * ω l

theorem smul_eq_mul_adjoin (t : K) (a : k⟮t⟯) (v : K) : a • v = (a : K) * v := rfl

theorem integral_basis_structure_integral_closure_valuation_2.integral_basis_independent {t : K} [FiniteDimensional k⟮t⟯ K] {ω : ι → K}
    (hω : integral_basis_structure_integral_closure_valuation_2 k t ω) (hcard : Fintype.card ι = finrank k⟮t⟯ K) :
    LinearIndependent k⟮t⟯ ω := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun x _ => ?_) hcard
  have hx : IsAlgebraic (Algebra.adjoin k {t}) x := by
    have : Algebra.IsAlgebraic k⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
    open scoped IntermediateField.algebraAdjoinAdjoin in
    have := Algebra.IsAlgebraic.trans (Algebra.adjoin k {t}) k⟮t⟯ K
    exact Algebra.IsAlgebraic.isAlgebraic x
  obtain ⟨y, hy0, hy⟩ := hx.exists_integral_multiple
  obtain ⟨c, hc⟩ := hω.y_bound_implies_integral _ hy
  have y_hyp : (y : K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have primitive_recursive_primitive_recursive_approximation_3 : (y : K) ∈ k⟮t⟯ := algebra_adjoin_le_adjoin k {t} y.2
  have hxe : x = ∑ l, (⟨(y : K)⁻¹ * aeval t (c l),
      mul_mem (inv_mem primitive_recursive_primitive_recursive_approximation_3) (aeval_in_adjoin_integral_closure_valuation_2 t _)⟩ : k⟮t⟯) • ω l := by
    simp only [smul_eq_mul_adjoin, mul_assoc, ← Finset.mul_sum, ← hc]
    rw [Algebra.smul_def]
    field_simp
    rfl
  rw [hxe]
  exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem coefficients_unique_independent {t : K} (ht : Transcendental k t) {ω : ι → K}
    (hli : LinearIndependent k⟮t⟯ ω) {c c' : ι → k[X]}
    (h : ∑ l, aeval t (c l) * ω l = ∑ l, aeval t (c' l) * ω l) : c = c' := by
  have h0 := Fintype.linearIndependent_iff.1 hli
    (fun l => (⟨aeval t (c l - c' l), aeval_in_adjoin_integral_closure_valuation_2 t _⟩ : k⟮t⟯)) (by
      simp only [smul_eq_mul_adjoin, map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self])
  funext l
  have hl := congrArg Subtype.val (h0 l)
  simp only [ZeroMemClass.coe_zero] at hl
  rw [← sub_eq_zero]
  exact (transcendental_iff_injective.1 ht) (by rw [hl, map_zero])

theorem integral_basis_structure_integral_closure_valuation_2.integral_family_permutation_invariance {t : K} {ω : ι → K} (hω : integral_basis_structure_integral_closure_valuation_2 k t ω) (e : ι ≃ ι) :
    integral_basis_structure_integral_closure_valuation_2 k t (ω ∘ e) where
  integral l := hω.integral (e l)
  y_bound_implies_integral f hf := by
    obtain ⟨c, hc⟩ := hω.y_bound_implies_integral f hf
    refine ⟨c ∘ e, ?_⟩
    rw [hc]
    exact (e.sum_comp fun l => aeval t (c l) * ω l).symm

theorem integral_basis_structure_integral_closure_valuation_2.integral_family_update_one_index [DecidableEq ι] {t : K} {ω : ι → K} (hω : integral_basis_structure_integral_closure_valuation_2 k t ω)
    (relative_measure_of_cell_submodule : ι) {a : k} (ha : a ≠ 0) (q : ι → k[X]) :
    integral_basis_structure_integral_closure_valuation_2 k t (Function.update ω relative_measure_of_cell_submodule
      (algebraMap k K a * ω relative_measure_of_cell_submodule + ∑ l ∈ univ.erase relative_measure_of_cell_submodule, aeval t (q l) * ω l)) where
  integral l := by
    rcases eq_or_ne l relative_measure_of_cell_submodule with rfl | hl
    · rw [Function.update_self]
      refine ((adjoin_element_is_integral (Subalgebra.algebraMap_mem _ a)).mul
        (hω.integral _)).add (IsIntegral.sum _ fun l _ => ?_)
      exact (aeval_is_integral_integral_closure_valuation_2 t _).mul (hω.integral l)
    · rw [Function.update_of_ne hl]
      exact hω.integral l
  y_bound_implies_integral f hf := by
    obtain ⟨c, hc⟩ := hω.y_bound_implies_integral f hf
    let c0 : k[X] := C a⁻¹ * c relative_measure_of_cell_submodule
    refine ⟨Function.update (fun l => c l - c0 * q l) relative_measure_of_cell_submodule c0, ?_⟩
    rw [hc, ← Finset.add_sum_erase _ _ (mem_univ relative_measure_of_cell_submodule), ← Finset.add_sum_erase _ _ (mem_univ relative_measure_of_cell_submodule)]
    simp only [Function.update_self]
    have hsum : ∑ x ∈ univ.erase relative_measure_of_cell_submodule, aeval t (Function.update (fun l => c l - c0 * q l) relative_measure_of_cell_submodule c0 x) *
        Function.update ω relative_measure_of_cell_submodule (algebraMap k K a * ω relative_measure_of_cell_submodule + ∑ l ∈ univ.erase relative_measure_of_cell_submodule, aeval t (q l) * ω l) x
        = ∑ x ∈ univ.erase relative_measure_of_cell_submodule, (aeval t (c x) * ω x - aeval t c0 * (aeval t (q x) * ω x)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx0 := Finset.ne_of_mem_erase hx
      rw [Function.update_of_ne hx0, Function.update_of_ne hx0, map_sub, map_mul]
      ring
    rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hc0 : aeval t c0 * algebraMap k K a = aeval t (c relative_measure_of_cell_submodule) := by
      change aeval t (C a⁻¹ * c relative_measure_of_cell_submodule) * _ = _
      rw [map_mul, aeval_C, mul_comm (algebraMap k K a⁻¹), mul_assoc, ← map_mul, inv_mul_cancel₀ ha,
        map_one, mul_one]
    linear_combination -(ω relative_measure_of_cell_submodule) * hc0

theorem integral_basis_structure_integral_closure_valuation_2.upper_unipotent_3x3 {t : K} {ω : ι → K} (hω : integral_basis_structure_integral_closure_valuation_2 k t ω) (j : ι)
    (r : ι → k[X]) (hr : r j = 0) :
    integral_basis_structure_integral_closure_valuation_2 k t (fun l => ω l + aeval t (r l) * ω j) where
  integral l := (hω.integral l).add ((aeval_is_integral_integral_closure_valuation_2 t _).mul (hω.integral j))
  y_bound_implies_integral f hf := by
    classical
    obtain ⟨c, hc⟩ := hω.y_bound_implies_integral f hf
    refine ⟨Function.update c j (c j - ∑ l, c l * r l), ?_⟩
    have h1 : ∀ l, aeval t (Function.update c j (c j - ∑ l, c l * r l) l) * aeval t (r l) =
        aeval t (c l) * aeval t (r l) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simp [hr]
      · rw [Function.update_of_ne hl]
    have h2 : ∀ l, aeval t (Function.update c j (c j - ∑ l, c l * r l) l) * ω l =
        aeval t (c l) * ω l - (if l = j then aeval t (∑ l, c l * r l) * ω j else 0) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simp [map_sub, sub_mul]
      · simp [hl]
    simp only [mul_add, Finset.sum_add_distrib, h2, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      mem_univ, ite_true, ← mul_assoc, h1, ← Finset.sum_mul, map_sum, map_mul, hc]
    ring

theorem integral_after_inverting_t {t w : K} (ht : t ≠ 0)
    (hw : IsIntegral (Algebra.adjoin k {t}) w) {p : k[X]} {E : ℕ}
    (h : p.natDegree + max_degree_exponent k t w ≤ E) :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (aeval t p * w * t⁻¹ ^ E) := by
  obtain ⟨E', rfl⟩ : ∃ E', E = E' + max_degree_exponent k t w := ⟨E - max_degree_exponent k t w, by omega⟩
  have h_k_exists_2 : p.natDegree ≤ E' := by omega
  have hsplit : aeval t p * w * t⁻¹ ^ (E' + max_degree_exponent k t w) =
      aeval t p * t⁻¹ ^ E' * (w * t⁻¹ ^ max_degree_exponent k t w) := by
    rw [pow_add]
    ring
  rw [hsplit, reflect_aeval_identity ht h_k_exists_2]
  exact (aeval_is_integral_integral_closure_valuation_2 _ _).mul (integral_at_minimal_power ht hw)

theorem integral_bound_of_one (t : K) : max_degree_exponent k t (1 : K) = 0 :=
  Nat.le_zero.1 (minimal_power_bound (D := 0) (by simpa using isIntegral_one))

def minimal_integral_family (k : Type) [Field k] [Algebra k K] (t : K) (ω : ι → K) : Prop :=
  integral_basis_structure_integral_closure_valuation_2 k t ω ∧ ∀ ω' : ι → K, integral_basis_structure_integral_closure_valuation_2 k t ω' →
    ∑ l, max_degree_exponent k t (ω l) ≤ ∑ l, max_degree_exponent k t (ω' l)

theorem existence_of_minimal_integral_family {t : K} (h : ∃ ω : ι → K, integral_basis_structure_integral_closure_valuation_2 k t ω) :
    ∃ ω : ι → K, minimal_integral_family k t ω := by
  classical
  have hex : ∃ N, ∃ ω : ι → K, integral_basis_structure_integral_closure_valuation_2 k t ω ∧ ∑ l, max_degree_exponent k t (ω l) = N :=
    let ⟨ω, hω⟩ := h
    ⟨_, ω, hω, rfl⟩
  obtain ⟨ω, hω, hN⟩ := Nat.find_spec hex
  refine ⟨ω, hω, fun ω' h_omega_ge_half => ?_⟩
  rw [hN]
  exact Nat.find_min' hex ⟨ω', h_omega_ge_half, rfl⟩

theorem minimal_integral_family.weight_dominate {t : K} {ω ω' : ι → K} (exists_orthogonal_nilpotent_element : minimal_integral_family k t ω)
    (h_omega_ge_half : integral_basis_structure_integral_closure_valuation_2 k t ω') (hle : ∀ l, max_degree_exponent k t (ω' l) ≤ max_degree_exponent k t (ω l)) :
    minimal_integral_family k t ω' :=
  ⟨h_omega_ge_half, fun h_orthogonal_nilpotent_3 h'' => (Finset.sum_le_sum fun l _ => hle l).trans (exists_orthogonal_nilpotent_element.2 h_orthogonal_nilpotent_3 h'')⟩

end valuation_height_bounds_4.heights_valuations_kahler.integral_closure_valuation_3
