module
public import Proofs.box_circuit_complexity
import Proofs.adic_valuation_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.sign_type_construction
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section

def sign_type_int_pair (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (fin_function_fin_equiv_combinatorics v : ℤ) - 2 ^ d)

abbrev encoding_type (i d : ℕ) := Fin (i + 1) × Fin (d + 1)

def mono_product_construction {i d : ℕ} (φ : encoding_type i d → F) : valuation_and_derivative_properties := ∏ j : Fin (i + 1), mono j (sign_type_int_pair d fun t => φ (j, t))

variable {i d c m D : ℕ}

lemma norm_bound_of_poly (hD : 2 ^ d ≤ D) (φ : encoding_type i d → F) : norm_from_origin D (mono_product_construction φ) ≤ 2 ^ (i + 1) := by
  have hD' : (2 : ℤ) ^ d ≤ D := by exact_mod_cast hD
  simpa [mono_product_construction] using multi_step_construction.product_bound_by_pow (D := D) (b := 1)
    (f := fun j : Fin (i + 1) => mono j (sign_type_int_pair d fun t => φ (j, t))) fun j => by
      have h1 : ((fin_function_fin_equiv_combinatorics fun t => φ (j, t) : ℕ) : ℤ) < 2 ^ d * 2 := by
        exact_mod_cast (pow_succ 2 d) ▸ encoding_bounded_by_power fun t => φ (j, t)
      refine (norm_mono_le_two (abs_le.2 ⟨?_, ?_⟩)).trans_eq (pow_one 2).symm <;>
        simp only [sign_type_int_pair] <;> linarith [Nat.cast_nonneg (α := ℤ) (fin_function_fin_equiv_combinatorics fun t => φ (j, t))]

lemma flatness_of_poly (φ : encoding_type i d → F) : support_in_range 0 (i + 1) (mono_product_construction φ) :=
  support_in_range.prod_finite fun j _ => mono_is_bounded _ (Nat.zero_le _) j.isLt

lemma product_mono_equals_finsupp {R : Type} [Fintype R] (v : R → ℕ) (a : R → ℤ) :
    ∏ r, mono (v r) (1, a r) = single_element_monomial (∑ r, Finsupp.single (v r) (a r)) := by
  simp [mono, single_element_monomial, AddMonoidAlgebra.prod_single]

lemma mono_sign_decomposition_sign_type_construction (i : ℕ) (s : SignType) (a : ℤ) : mono i (s, a) = mono i (1, a) * (s : valuation_and_derivative_properties) := by
  cases s <;> simp [mono]

def color_count (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) : Fin (i + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j + (2 ^ d - c)) (2 ^ d - p.2)

def field_element_from_index (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (a : encoding_type i d) : F := inv_fun_decode (d + 1) (color_count d c p a.1) a.2

lemma evaluation_identity_sign_type_construction (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (j : Fin (i + 1)) :
    fin_function_fin_equiv_combinatorics (fun t => field_element_from_index d c p (j, t)) = color_count d c p j := by
  show fin_function_fin_equiv_combinatorics (inv_fun_decode (d + 1) (color_count d c p j)) = _
  refine binary_inverse_left ?_
  rw [pow_succ]
  have := p.2.isLt
  induction j using Fin.lastCases with
  | last => simp only [color_count, Fin.snoc_last]; omega
  | cast j => have := (p.1 j).isLt; simp only [color_count, Fin.snoc_castSucc]; omega

lemma injective_sign_type_construction_3 (h : c + m < 2 ^ d) : (field_element_from_index (i := i) (m := m) d c).Injective := by
  intro p q hpq
  have key (j : Fin (i + 1)) : color_count d c p j = color_count d c q j := by
    rw [← evaluation_identity_sign_type_construction h p j, ← evaluation_identity_sign_type_construction h q j, hpq]
  have h1 (j : Fin i) := key j.castSucc
  have h2 := key (Fin.last i)
  simp only [color_count, Fin.snoc_castSucc, Fin.snoc_last] at h1 h2
  have := p.2.isLt
  have := q.2.isLt
  exact Prod.ext (funext fun j => Fin.ext (by have := h1 j; omega)) (Fin.ext (by omega))

lemma poly_of (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) :
    mono_product_construction (field_element_from_index d c p) = single_element_monomial (shifted_finsupp_encoding Fin.val c fun r => p.1 r) * mono i (1, -(p.2.1 : ℤ)) := by
  have hc : c ≤ 2 ^ d := by omega
  have hm : p.2.1 ≤ 2 ^ d := by have := p.2.isLt; omega
  simp only [mono_product_construction, sign_type_int_pair, evaluation_identity_sign_type_construction h, Fin.prod_univ_castSucc, color_count, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last]
  rw [product_mono_equals_finsupp, shifted_finsupp_encoding]
  congr 3
  · funext r
    congr 1
    push_cast [Nat.cast_sub hc]
    ring
  · push_cast [Nat.cast_sub hm]
    ring

theorem exists_sign_type_decomposition_sign_type_construction {w : valuation_and_derivative_properties} (hD : 0 < D) (hn : norm_from_origin D w ≤ 2 ^ m) (he : support_in_range 0 i w) (h : D * m + m < 2 ^ d) :
    ∃ β : (encoding_type i d → F) → SignType, equiv_modulo_i i (∑ φ, mono_product_construction φ * (β φ : valuation_and_derivative_properties)) w := by
  obtain ⟨b, hb⟩ := bit_decode (i := i) (v := (Fin.val : Fin i → ℕ)) Fin.val_injective hD hn
    fun e coroot_commutes_with_other_e j hj => ⟨⟨j, (he e coroot_commutes_with_other_e j hj).2⟩, rfl⟩
  have hi := injective_sign_type_construction_3 (i := i) (m := m) h
  let β := Function.extend (field_element_from_index (i := i) (m := m) d (D * m)) (fun p => b p.1 p.2) fun _ => 0
  refine ⟨β, ?_⟩
  rw [← Fintype.sum_of_injective _ hi (fun p => mono_product_construction (field_element_from_index d (D * m) p) * ((b p.1 p.2 : SignType) : valuation_and_derivative_properties))
    (fun φ => mono_product_construction φ * (β φ : valuation_and_derivative_properties)) (fun φ hφ => by simp [β, Function.extend_apply' _ _ _ hφ])
    fun p => by simp [β, hi.extend_apply]]
  simpa only [Fintype.sum_prod_type, poly_of h, mul_assoc, ← mono_sign_decomposition_sign_type_construction] using hb

end
end entropy_decomposition_determinant.circuit_complexity_encoding.sign_type_construction
