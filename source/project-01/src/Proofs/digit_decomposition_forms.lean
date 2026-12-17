import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.theta_kernel_existence
import Proofs.galois_stabilizer_arithmetic
import Proofs.computable_ring_ops
import Proofs.eigenvalue_quotient_action

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K

namespace digit_decomposition_quadratic_forms

def bound_sum_involving_T6 (b c j : ℕ) : ℕ := c / b ^ j % b

def upper_half_digit (g r c j i : ℕ) : ℕ := bound_sum_involving_T6 r (bound_sum_involving_T6 (r ^ g * r ^ g) c j / r ^ g) i

def lower_half_digit (g r c j i : ℕ) : ℕ := bound_sum_involving_T6 r (bound_sum_involving_T6 (r ^ g * r ^ g) c j % r ^ g) i

def d_dx2 (g t d j i : ℕ) : ℤ := (bound_sum_involving_T6 (2 * t + 1) (bound_sum_involving_T6 ((2 * t + 1) ^ g) d j) i : ℤ) - t

def gl_integral_lift (g r l c t d : ℕ) : List (List ℤ) := (List.range g).map fun i => (List.range g).map fun i' =>
  ((List.range l).map fun j => (r * d_dx2 g t d j i + upper_half_digit g r c j i) * (r * d_dx2 g t d j i' + upper_half_digit g r c j i')).sum

def quadratic_form_value_digit_decomposition_quadratic_forms (g r l c t d : ℕ) : ℤ := ((List.range l).map fun j => ((List.range g).map fun i =>
  (upper_half_digit g r c j i + 2 * r * d_dx2 g t d j i) * lower_half_digit g r c j i).sum).sum

def over_implies (ζ : algebraic_closure_Q_galois_stabilizer_arithmetic) (z : ℤ) : algebraic_closure_Q_galois_stabilizer_arithmetic := ζ ^ z.toNat * ζ⁻¹ ^ (-z).toNat

def sqrt_eight_lambda_eta (g : ℕ) (L : List (List ℤ)) : ℕ := ((List.range g).map fun i => (L.getD i []).getD i 0).sum.toNat

def real_span_lie (ζ : algebraic_closure_Q_galois_stabilizer_arithmetic) (g r l c t : ℕ) (L : List (List ℤ)) : algebraic_closure_Q_galois_stabilizer_arithmetic :=
  ((List.range (((2 * t + 1) ^ g) ^ l)).map fun d =>
    if gl_integral_lift g r l c t d = L then over_implies ζ (quadratic_form_value_digit_decomposition_quadratic_forms g r l c t d) else 0).sum

def central_element (ζ : algebraic_closure_Q_galois_stabilizer_arithmetic) (g r l N : ℕ) (L : List (List ℤ)) : List (List ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic) :=
  if sqrt_eight_lambda_eta g L ≤ N then (List.range ((r ^ g * r ^ g) ^ l)).map fun c =>
    ((List.range l).map (bound_sum_involving_T6 (r ^ g * r ^ g) c), real_span_lie ζ g r l c (sqrt_eight_lambda_eta g L) L) else []

def enumerate_c_and_d (ζ : algebraic_closure_Q_galois_stabilizer_arithmetic) (g r l N : ℕ) : List (List (List ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic)) :=
  (List.range ((r ^ g * r ^ g) ^ l)).flatMap fun c => (List.range (((2 * N + 1) ^ g) ^ l)).map fun d =>
    central_element ζ g r l N (gl_integral_lift g r l c N d)

section
attribute [local irreducible] Computable
variable {α : Type} [Primcodable α] {g r l c t d j i : α → ℕ} {L : α → List (List ℤ)}

@[fun_prop] theorem base_j_digit_computable (a : Computable r) (b : Computable c) (e : Computable j) :
    Computable fun x => bound_sum_involving_T6 (r x) (c x) (j x) := prime_ideal_containment_set.computable_int_mod (prime_ideal_containment_set.map_div_2 b (prime_ideal_containment_set.pow a e)) a

@[fun_prop] theorem upper_half_digit_computable (a : Computable g) (b : Computable r) (e : Computable c) (f : Computable j)
    (h : Computable i) : Computable fun x => upper_half_digit (g x) (r x) (c x) (j x) (i x) :=
  base_j_digit_computable b (prime_ideal_containment_set.map_div_2 (base_j_digit_computable (prime_ideal_containment_set.mul (prime_ideal_containment_set.pow b a) (prime_ideal_containment_set.pow b a)) e f) (prime_ideal_containment_set.pow b a)) h

@[fun_prop] theorem computable_5ary_composition_a (a : Computable g) (b : Computable r) (e : Computable c) (f : Computable j)
    (h : Computable i) : Computable fun x => lower_half_digit (g x) (r x) (c x) (j x) (i x) :=
  base_j_digit_computable b (prime_ideal_containment_set.computable_int_mod (base_j_digit_computable (prime_ideal_containment_set.mul (prime_ideal_containment_set.pow b a) (prime_ideal_containment_set.pow b a)) e f) (prime_ideal_containment_set.pow b a)) h

@[fun_prop] theorem computable_5ary_composition_b (a : Computable g) (b : Computable t) (e : Computable d) (f : Computable j)
    (h : Computable i) : Computable fun x => d_dx2 (g x) (t x) (d x) (j x) (i x) := by
  have k : Computable fun x => 2 * t x + 1 := prime_ideal_containment_set.add (prime_ideal_containment_set.mul (.const 2) b) (.const 1)
  exact prime_ideal_containment_set.nonzero_divisors_image (prime_ideal_containment_set.natCast (base_j_digit_computable k (base_j_digit_computable (prime_ideal_containment_set.pow k a) e f) h)) (prime_ideal_containment_set.natCast b)

@[fun_prop] theorem computable_6ary_composition_a (a : Computable g) (b : Computable r) (e : Computable l) (f : Computable c)
    (h : Computable t) (k : Computable d) :
    Computable fun x => gl_integral_lift (g x) (r x) (l x) (c x) (t x) (d x) := by
  unfold gl_integral_lift
  fun_prop

@[fun_prop] theorem computable_6ary_composition_b (a : Computable g) (b : Computable r) (e : Computable l) (f : Computable c)
    (h : Computable t) (k : Computable d) :
    Computable fun x => quadratic_form_value_digit_decomposition_quadratic_forms (g x) (r x) (l x) (c x) (t x) (d x) := by
  unfold quadratic_form_value_digit_decomposition_quadratic_forms
  fun_prop

@[fun_prop] theorem over_hom_comp (a : Computable g) (b : Computable L) :
    Computable fun x => sqrt_eight_lambda_eta (g x) (L x) := by
  unfold sqrt_eight_lambda_eta
  fun_prop

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [prime_ideal_containment_set.computable_ring] {ζ : α → algebraic_closure_Q_galois_stabilizer_arithmetic}

@[fun_prop] theorem computable_zeta_int_composition {z : α → ℤ} (a : Computable ζ) (b : Computable z) :
    Computable fun x => over_implies (ζ x) (z x) :=
  prime_ideal_containment_set.computable_mul_computable_function_closure_2_3 (prime_ideal_containment_set.computable_pow_computable_function_closure_2_3 a (prime_ideal_containment_set.primrec_int_toNat b)) (prime_ideal_containment_set.computable_pow_computable_function_closure_2_3 (prime_ideal_containment_set.computable_inv_computable_function_closure_2 a) (prime_ideal_containment_set.primrec_int_toNat (prime_ideal_containment_set.computable_int_neg b)))

@[fun_prop] theorem computable_sevenary_pointwise_composition (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (f : Computable c) (h : Computable t) (k : Computable L) :
    Computable fun x => real_span_lie (ζ x) (g x) (r x) (l x) (c x) (t x) (L x) := by
  have u : Computable fun y : α × ℕ => gl_integral_lift (g y.1) (r y.1) (l y.1) (c y.1) (t y.1) y.2 := by fun_prop
  have v : Computable fun y : α × ℕ => over_implies (ζ y.1) (quadratic_form_value_digit_decomposition_quadratic_forms (g y.1) (r y.1) (l y.1) (c y.1) (t y.1) y.2) := by
    fun_prop
  exact prime_ideal_containment_set.computable_list_sum_computable_function_closure_2 (prime_ideal_containment_set.map (by fun_prop) (prime_ideal_containment_set.computable_if_computable_function_closure_5 (prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 u (k.comp .fst)) v (.const 0)))

@[fun_prop] theorem computable_senary_pointwise_composition (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (h : Computable t) (k : Computable L) :
    Computable fun x => central_element (ζ x) (g x) (r x) (l x) (t x) (L x) := by
  have u : Computable fun y : α × ℕ => (List.range (l y.1)).map (bound_sum_involving_T6 (r y.1 ^ g y.1 * r y.1 ^ g y.1) y.2) :=
    prime_ideal_containment_set.map (by fun_prop) (by fun_prop)
  have v : Computable fun y : α × ℕ =>
    real_span_lie (ζ y.1) (g y.1) (r y.1) (l y.1) y.2 (sqrt_eight_lambda_eta (g y.1) (L y.1)) (L y.1) := by fun_prop
  exact prime_ideal_containment_set.computable_if_computable_function_closure_5 (prime_ideal_containment_set.computable_pred_nat_le_computable_function_closure_5 (over_hom_comp a k) h) (prime_ideal_containment_set.map (by fun_prop) (u.pair v)) (.const [])

theorem computable_quinary_pointwise_composition (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (h : Computable t) : Computable fun x => enumerate_c_and_d (ζ x) (g x) (r x) (l x) (t x) := by
  have u : Computable fun y : (α × ℕ) × ℕ => central_element (ζ y.1.1) (g y.1.1) (r y.1.1) (l y.1.1) (t y.1.1)
    (gl_integral_lift (g y.1.1) (r y.1.1) (l y.1.1) y.1.2 (t y.1.1) y.2) := by fun_prop
  exact prime_ideal_containment_set.computable_list_flatMap (by fun_prop) (prime_ideal_containment_set.map (by fun_prop) u)

end

theorem range_map_eq_ofFn {β : Type} {n : ℕ} {f : Fin n → β} {h : ℕ → β} (e : ∀ i : Fin n, h i = f i) :
    (List.range n).map h = List.ofFn f :=
  List.ext_getElem (by simp) fun i a _ => by simpa using e ⟨i, by simpa using a⟩

theorem range_map_sum_eq_finsum {β : Type} [AddCommMonoid β] {n : ℕ} {f : Fin n → β} {h : ℕ → β}
    (e : ∀ i : Fin n, h i = f i) : ((List.range n).map h).sum = ∑ i, f i := by
  rw [range_map_eq_ofFn e, List.sum_ofFn]

variable {g r l t : ℕ}

def fin_function_fin_equiv_digit_decomposition_quadratic_forms (g r l : ℕ) : Fin ((r ^ g * r ^ g) ^ l) ≃ (Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (index_reindexing_map g r).symm)

theorem equiv_component_decomposition_property (c : Fin ((r ^ g * r ^ g) ^ l)) (j : Fin l) :
    bound_sum_involving_T6 (r ^ g * r ^ g) c j = index_reindexing_map g r (fin_function_fin_equiv_digit_decomposition_quadratic_forms g r l c j) ∧
      ∀ i : Fin g, upper_half_digit g r c j i = (fin_function_fin_equiv_digit_decomposition_quadratic_forms g r l c j).1 i ∧ lower_half_digit g r c j i = (fin_function_fin_equiv_digit_decomposition_quadratic_forms g r l c j).2 i := by
  refine ⟨by simp [fin_function_fin_equiv_digit_decomposition_quadratic_forms, bound_sum_involving_T6], fun i => ⟨rfl, rfl⟩⟩

def integer_valued_index_function (g t l : ℕ) (d : Fin (((2 * t + 1) ^ g) ^ l)) (j : Fin l) (i : Fin g) : ℤ := d_dx2 g t d j i

def bounded_function_finset (g l : ℕ) (t : ℤ) : Finset (Fin l → Fin g → ℤ) :=
  Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g => Finset.Icc (-t) t

theorem index_fn_bijection_with_bounded_set : Function.Injective (integer_valued_index_function g t l) ∧ ∀ f, f ∈ bounded_function_finset g l t ↔ ∃ d, integer_valued_index_function g t l d = f := by
  let E : Fin (((2 * t + 1) ^ g) ^ l) ≃ (Fin l → Fin g → Fin (2 * t + 1)) :=
    finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => finFunctionFinEquiv.symm)
  have e (d j i) : integer_valued_index_function g t l d j i = (E d j i : ℤ) - t := rfl
  refine ⟨fun d d' h => E.injective (funext fun j => funext fun i => Fin.ext ?_), fun f => ⟨fun m => ?_, ?_⟩⟩
  · have := congrFun (congrFun h j) i
    rw [e, e] at this
    omega
  · simp only [bounded_function_finset, Fintype.mem_piFinset, Finset.mem_Icc] at m
    refine ⟨E.symm fun j i => ⟨(f j i + t).toNat, by have := m j i; omega⟩, funext fun j => funext fun i => ?_⟩
    rw [e, E.apply_symm_apply]
    have := m j i
    dsimp only
    omega
  · rintro ⟨d, rfl⟩
    simp only [bounded_function_finset, Fintype.mem_piFinset, Finset.mem_Icc, e]
    intro j i
    have := (E d j i).2
    omega

def matrix_to_nested_list (M : Fin g → Fin g → ℤ) : List (List ℤ) := List.ofFn fun i => List.ofFn (M i)

theorem matrix_to_nested_list_injective : Function.Injective (matrix_to_nested_list (g := g)) := fun _ _ h =>
  funext fun i => List.ofFn_injective (congrFun (List.ofFn_injective h) i)

theorem nested_list_trace_to_nat (M : Fin g → Fin g → ℤ) : sqrt_eight_lambda_eta g (matrix_to_nested_list M) = (∑ i, M i i).toNat :=
  congrArg Int.toNat (range_map_sum_eq_finsum fun i => by simp [matrix_to_nested_list])

theorem eq_matrix_encoding (c : Fin ((r ^ g * r ^ g) ^ l)) (d : Fin (((2 * t + 1) ^ g) ^ l)) :
    gl_integral_lift g r l c t d = matrix_to_nested_list (quadratic_form_entry (fin_function_fin_equiv_digit_decomposition_quadratic_forms g r l c) (integer_valued_index_function g t l d)) :=
  range_map_eq_ofFn fun i => range_map_eq_ofFn fun i' => range_map_sum_eq_finsum fun j => by
    rw [((equiv_component_decomposition_property c j).2 i).1, ((equiv_component_decomposition_property c j).2 i').1]
    rfl

variable {k : Type} [Field k] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* k) (ζ : algebraic_closure_Q_galois_stabilizer_arithmetic)

theorem eval_mul_pow (z : ℤ) : e (over_implies ζ z) = e ζ ^ z := by
  rw [over_implies, map_mul, map_pow, map_pow, map_inv₀]
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg <;> simp

theorem residue_of_mem (c : Fin ((r ^ g * r ^ g) ^ l)) {M : Fin g → Fin g → ℤ} (h : ∑ i, M i i = t) :
    e (real_span_lie ζ g r l c t (matrix_to_nested_list M)) = row (fin_function_fin_equiv_digit_decomposition_quadratic_forms g r l c) (e ζ) M := by
  rw [row, h, Finset.sum_filter, real_span_lie, range_map_sum_eq_finsum (f := fun d => _) fun _ => rfl, map_sum]
  refine Finset.sum_bij (fun d _ => integer_valued_index_function g t l d) (fun d _ => (index_fn_bijection_with_bounded_set.2 _).2 ⟨d, rfl⟩)
    (fun _ _ _ _ h => index_fn_bijection_with_bounded_set.1 h) (fun f m => ((index_fn_bijection_with_bounded_set.2 f).1 m).imp fun d h => ⟨Finset.mem_univ _, h⟩)
    fun d _ => ?_
  rw [eq_matrix_encoding, apply_ite e, map_zero, eval_mul_pow]
  refine if_congr matrix_to_nested_list_injective.eq_iff (congrArg (e ζ ^ ·) ?_) rfl
  exact range_map_sum_eq_finsum fun j => range_map_sum_eq_finsum fun i => by
    rw [((equiv_component_decomposition_property c j).2 i).1, ((equiv_component_decomposition_property c j).2 i).2]
    rfl

theorem sum_zero_iff_trace_bound_condition (N : ℕ) (x : List ℕ → k) {M : Fin g → Fin g → ℤ} (h : 0 ≤ ∑ i, M i i) :
    ((central_element ζ g r l N (matrix_to_nested_list M)).map fun t => x t.1 * e t.2).sum = 0 ↔ ((∑ i, M i i).toNat ≤ N →
      ∑ m : Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r, x (List.ofFn fun j => index_reindexing_map g r (m j)) * row m (e ζ) M = 0) := by
  rw [central_element, nested_list_trace_to_nat]
  split_ifs with c
  · rw [List.map_map, ← (fin_function_fin_equiv_digit_decomposition_quadratic_forms g r l).sum_comp, imp_iff_right c]
    refine Eq.congr_left (range_map_sum_eq_finsum fun c => ?_)
    rw [← residue_of_mem e ζ c (Int.toNat_of_nonneg h).symm, ← range_map_eq_ofFn fun j => (equiv_component_decomposition_property c j).1]
    rfl
  · simp [c]

theorem diagonal_sum_nonneg (m : Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) (f : Fin l → Fin g → ℤ) : 0 ≤ ∑ i, quadratic_form_entry m f i i :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

end digit_decomposition_quadratic_forms

open digit_decomposition_quadratic_forms in
theorem computable_equivalence_main [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [prime_ideal_containment_set.computable_ring] :
    ∃ A : (algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ × ℕ → List (List (List ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic)), Computable A ∧
      ∀ (ζ : algebraic_closure_Q_galois_stabilizer_arithmetic) (g r l N : ℕ) (k : Type) [Field k] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* k) (x : List ℕ → k),
        (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x t.1 * e t.2).sum = 0) ↔
        ∀ M : Fin g → Fin g → ℤ, (∑ i, M i i).toNat ≤ N →
          ∑ m : Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r, x (List.ofFn fun j => index_reindexing_map g r (m j)) * row m (e ζ) M = 0 := by
  refine ⟨fun p => enumerate_c_and_d p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2, computable_quinary_pointwise_composition (prime_ideal_containment_set.computable_fst_computable_function_closure_5 .fst) (prime_ideal_containment_set.computable_fst_computable_function_closure_5 (prime_ideal_containment_set.snd .fst))
    (prime_ideal_containment_set.snd (prime_ideal_containment_set.snd .fst)) (prime_ideal_containment_set.computable_fst_computable_function_closure_5 .snd) (prime_ideal_containment_set.snd .snd), fun ζ g r l N k _ e x => ?_⟩
  simp only [enumerate_c_and_d, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨fun h M b => ?_, ?_⟩
  · by_contra n
    obtain ⟨m, -, n'⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    obtain ⟨f, u, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul n')
    obtain ⟨u, rfl⟩ := Finset.mem_filter.1 u
    obtain ⟨c, rfl⟩ := (fin_function_fin_equiv_digit_decomposition_quadratic_forms g r l).surjective m
    obtain ⟨d, rfl⟩ := ((index_fn_bijection_with_bounded_set (t := N)).2 f).1 (by
      simp only [bounded_function_finset, Fintype.mem_piFinset, Finset.mem_Icc] at u ⊢
      intro j i
      have := u j i
      omega)
    exact n ((sum_zero_iff_trace_bound_condition e ζ N x (diagonal_sum_nonneg _ _)).1 (h _ ⟨c, c.2, d, d.2, by rw [eq_matrix_encoding]⟩) b)
  · rintro h _ ⟨c, a, d, b, rfl⟩
    rw [eq_matrix_encoding ⟨c, a⟩ ⟨d, b⟩]
    exact (sum_zero_iff_trace_bound_condition e ζ N x (diagonal_sum_nonneg _ _)).2 (h _)

end lattice_reindexing_linear_maps.K

end
