import Proofs.countable_compactness_encoding
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
namespace polynomial_index_transformations
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable

theorem ring_hom_preserves_interleave_val {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (v : ℕ → R) (c : signed_nat_list) : c.val (fun i => f (v i)) = f (c.val v) := by
  unfold signed_nat_list.val
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, map_mul, map_list_prod, List.map_map]
  split_ifs <;> simp [Function.comp_def]

theorem eval_as_aeval_transcendental_element_existence {R : Type} [CommRing R] (v : ℕ → R) (c : signed_nat_list) :
    c.val v = aeval v (c.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  rw [← ring_hom_preserves_interleave_val (aeval (R := ℤ) v)]; simp only [aeval_X]

def double_indices (c : signed_nat_list) : signed_nat_list := c.map fun m => (m.1, m.2.map (2 * ·))

def nz (c : signed_nat_list) : signed_nat_list := ((double_indices c).map fun m => (m.1, 1 :: m.2)) ++ [(true, [])]

def list_prod_val (l : List signed_nat_list) : signed_nat_list := l.foldr signed_nat_list.mul [(false, [])]

theorem double_indices_eval {R : Type} [CommRing R] (c : signed_nat_list) (v : ℕ → R) : (double_indices c).val v = c.val fun j => v (2 * j) := by
  simp [double_indices, signed_nat_list.val, List.map_map, Function.comp_def]

theorem nonzero_shift_eval {R : Type} [CommRing R] (c : signed_nat_list) (v : ℕ → R) : (nz c).val v = v 1 * (double_indices c).val v - 1 := by
  simp only [nz, signed_nat_list.val, List.map_append, List.sum_append, List.map_map, Function.comp_def, List.map_cons,
    List.prod_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_nil]
  rw [← List.sum_map_mul_left]
  simp only [mul_left_comm (v 1)]
  simp [sub_eq_add_neg]

theorem interleave_even_index_polynomial_index_transformations (x y : ℕ → ℂ) (j : ℕ) : matrix_patch x y (2 * j) = x j := by simp [matrix_patch]

theorem interleave_one (x y : ℕ → ℂ) : matrix_patch x y 1 = y 0 := by simp [matrix_patch]

theorem list_product_evaluation (h : eval_ring_homomorphism_properties) (l : List signed_nat_list) (x : ℕ → ℂ) :
    (list_prod_val l).val x = (l.map fun c => c.val x).prod := by
  induction l with
  | nil => simp [list_prod_val, signed_nat_list.val]
  | cons c l ih =>
    simp only [list_prod_val, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [eval_as_aeval_transcendental_element_existence, (h c _).2.2.1, map_mul, ← eval_as_aeval_transcendental_element_existence, ← eval_as_aeval_transcendental_element_existence, ih]

open scoped Classical in
def vanishing_step (E : List signed_nat_list) (x : ℕ → ℂ) : ℕ → List signed_nat_list
  | 0 => E
  | n + 1 => match (decode n : Option signed_nat_list) with
    | none => []
    | some c => if c.val x = 0 then [double_indices c] else [nz c]

theorem double_indices_vanishes_iff (c : signed_nat_list) (x : ℕ → ℂ) : satisfiable_by_interleave [double_indices c] x ↔ c.val x = 0 := by
  simp only [satisfiable_by_interleave, List.mem_singleton, forall_eq, double_indices_eval, interleave_even_index_polynomial_index_transformations, exists_const]

theorem nonzero_shift_nonvanishes_iff (c : signed_nat_list) (x : ℕ → ℂ) : satisfiable_by_interleave [nz c] x ↔ c.val x ≠ 0 := by
  simp only [satisfiable_by_interleave, List.mem_singleton, forall_eq, nonzero_shift_eval, double_indices_eval, interleave_even_index_polynomial_index_transformations, interleave_one]
  constructor
  · rintro ⟨y, hy⟩ h0
    rw [h0, mul_zero, zero_sub] at hy
    exact one_ne_zero (neg_eq_zero.mp hy)
  · intro h0
    exact ⟨fun _ => (c.val x)⁻¹, by simp [h0]⟩

end polynomial_index_transformations
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable polynomial_index_transformations
open scoped Classical

theorem second_implication_main_result : second_implication_transcendence_main_implications := by
  intro iterate_satisfies_property drop_prefix_x q_bounded_closed_is_compact E x hx
  obtain ⟨N, hN⟩ : ∃ N, ¬∃ x', ∀ i ≤ N, satisfiable_by_interleave (vanishing_step E x i) x' := by
    by_contra hc
    obtain ⟨x', hx'⟩ := q_bounded_closed_is_compact (vanishing_step E x) fun N => by
      by_contra h
      exact hc ⟨N, h⟩
    refine hx (drop_prefix_x.shadow E x' x (fun p => ?_) (hx' 0))
    obtain ⟨r, hr, -⟩ := (iterate_satisfies_property.code [] []).2.2.2.2.2.2 p
    have key := hx' (encode r + 1)
    simp only [vanishing_step, encodek] at key
    rw [← hr, ← eval_as_aeval_transcendental_element_existence, ← eval_as_aeval_transcendental_element_existence]
    split_ifs at key with h0
    · exact ⟨fun _ => h0, fun _ => (double_indices_vanishes_iff r x').mp key⟩
    · exact ⟨fun h1 => absurd h1 ((nonzero_shift_nonvanishes_iff r x').mp key), fun h1 => absurd h1 h0⟩
  let L : List signed_nat_list := (List.range N).filterMap fun n => (decode n : Option signed_nat_list)
  refine ⟨L.filter fun c => c.val x = 0, list_prod_val (L.filter fun c => c.val x ≠ 0), ?_, ?_, ?_⟩
  · intro c hc
    simpa using (List.mem_filter.mp hc).2
  · rw [list_product_evaluation iterate_satisfies_property.code]
    refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨c, hc, e⟩ := List.mem_map.mp h0
    exact (by simpa using (List.mem_filter.mp hc).2 : c.val x ≠ 0) e
  · intro x' hA hd hE
    refine hN ⟨x', fun i hi => ?_⟩
    cases i with
    | zero => exact hE
    | succ n =>
      simp only [vanishing_step]
      cases h_frobenius_defect_eq : (decode n : Option signed_nat_list) with
      | none => exact ⟨0, by simp⟩
      | some c =>
        have supported_by_k : c ∈ L := List.mem_filterMap.mpr ⟨n, List.mem_range.mpr (by omega), h_frobenius_defect_eq⟩
        simp only
        split_ifs with h0
        · exact (double_indices_vanishes_iff c x').mpr (hA c (List.mem_filter.mpr ⟨supported_by_k, by simpa using h0⟩))
        · refine (nonzero_shift_nonvanishes_iff c x').mpr fun h1 => hd ?_
          rw [list_product_evaluation iterate_satisfies_property.code]
          exact List.prod_eq_zero (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨supported_by_k, by simpa using h0⟩, h1⟩)

end bounded_height_framework.algebraic_independence_bounding
