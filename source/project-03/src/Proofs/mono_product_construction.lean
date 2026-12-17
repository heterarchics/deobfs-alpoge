module

public import Proofs.box_combinatorics

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.sign_type_construction
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section

def sign_type_int_pair (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (fin_function_fin_equiv_combinatorics v : ℤ) - 2 ^ d)

abbrev intermediate_field_Q_galois_stabilizer_arithmetic (i d : ℕ) := Fin (i + 1) × Fin (d + 1)

def mono_product_construction {i d : ℕ} (φ : intermediate_field_Q_galois_stabilizer_arithmetic i d → F) : nnreal_weighted_index := ∏ j : Fin (i + 1), mono j (sign_type_int_pair d fun t => φ (j, t))

variable {i d c m D : ℕ}

lemma mono_product_degree_bound (hD : 2 ^ d ≤ D) (φ : intermediate_field_Q_galois_stabilizer_arithmetic i d → F) : norm_from_origin D (mono_product_construction φ) ≤ 2 ^ (i + 1) := by
  refine (weight_finset_prod_le_circuit_complexity_encoding _ _).trans ?_
  have h : ∀ j : Fin (i + 1), norm_from_origin D (mono j (sign_type_int_pair d fun t => φ (j, t))) ≤ 2 := fun j => by
    refine weight_mono_le_two ?_
    have h1 : ((fin_function_fin_equiv_combinatorics fun t => φ (j, t) : ℕ) : ℤ) < 2 ^ (d + 1) := by exact_mod_cast encode_lt_two_pow _
    have h2 : (2 : ℤ) ^ d ≤ D := by exact_mod_cast hD
    have h3 : (0 : ℤ) ≤ (fin_function_fin_equiv_combinatorics fun t => φ (j, t) : ℕ) := Int.natCast_nonneg _
    rw [pow_succ] at h1
    simp only [sign_type_int_pair]
    rw [abs_le]
    constructor <;> linarith
  calc _ ≤ ∏ _j : Fin (i + 1), (2 : ℝ) := prod_le_prod₀ (fun j _ => norm_nonneg_normed_cone_structure_2 _ _) fun j _ => h j
    _ = 2 ^ (i + 1) := by simp

lemma mono_product_vanishing (φ : intermediate_field_Q_galois_stabilizer_arithmetic i d → F) : support_in_range 0 (i + 1) (mono_product_construction φ) :=
  support_in_range.finset_prod_x fun j _ => monomial_in_band _ (Nat.zero_le _) j.2

lemma mono_product_as_finsupp_sum {R : Type} [Fintype R] (v : R → ℕ) (a : R → ℤ) :
    ∏ r, mono (v r) (1, a r) = single_element_monomial (∑ r, Finsupp.single (v r) (a r)) := by
  have key : ∀ s : Finset R, ∏ r ∈ s, mono (v r) (1, a r) = single_element_monomial (∑ r ∈ s, Finsupp.single (v r) (a r)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [single_element_monomial, AddMonoidAlgebra.one_def]
    | insert r s hr ih =>
      rw [prod_insert hr, sum_insert hr, ih]
      simp [mono, single_element_monomial, AddMonoidAlgebra.single_mul_single]
  exact key univ

lemma mono_sign_decomposition_sign_type_construction (i : ℕ) (s : SignType) (a : ℤ) : mono i (s, a) = mono i (1, a) * (s : nnreal_weighted_index) := by
  cases s <;> simp [mono]

def color_count (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) : Fin (i + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j + (2 ^ d - c)) (2 ^ d - p.2)

def field_element_from_index (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (a : intermediate_field_Q_galois_stabilizer_arithmetic i d) : F := inv_fun_decode (d + 1) (color_count d c p a.1) a.2

lemma slice_decomposition_sign_type_construction (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (j : Fin (i + 1)) :
    fin_function_fin_equiv_combinatorics (fun t => field_element_from_index d c p (j, t)) = color_count d c p j := by
  refine encode_decode_roundtrip_combinatorics (n := d + 1) (k := color_count d c p j) ?_
  rw [pow_succ]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [color_count, Fin.snoc_last]; omega
  · have := (p.1 j).2
    simp only [color_count, Fin.snoc_castSucc]; omega

lemma encode_state_injective (h : c + m < 2 ^ d) : (field_element_from_index (i := i) (m := m) d c).Injective := by
  intro p q e
  have k : ∀ j, color_count d c p j = color_count d c q j := fun j => by rw [← slice_decomposition_sign_type_construction h, ← slice_decomposition_sign_type_construction h, e]
  refine Prod.ext (funext fun j => Fin.ext ?_) (Fin.ext ?_)
  · simpa [color_count] using k j.castSucc
  · have h1 := k (Fin.last i)
    have := p.2.2
    have := q.2.2
    simp only [color_count, Fin.snoc_last] at h1
    omega

lemma weight_of_encoding (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) :
    mono_product_construction (field_element_from_index d c p) = single_element_monomial (shifted_finsupp_encoding Fin.val c fun r => p.1 r) * mono i (1, -(p.2.1 : ℤ)) := by
  have h2 := p.2.2
  simp only [mono_product_construction, sign_type_int_pair, slice_decomposition_sign_type_construction h, Fin.prod_univ_castSucc, color_count, Fin.snoc_last, Fin.snoc_castSucc, shifted_finsupp_encoding, ← mono_product_as_finsupp_sum]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    rw [Nat.cast_add, Nat.cast_sub (by omega), Fin.val_castSucc]
    congr 2
    push_cast; ring
  · rw [Nat.cast_sub (by omega)]
    congr 2
    push_cast; ring

theorem sign_type_existence {w : nnreal_weighted_index} (hD : 0 < D) (hn : norm_from_origin D w ≤ 2 ^ m) (he : support_in_range 0 i w) (h : D * m + m < 2 ^ d) :
    ∃ β : (intermediate_field_Q_galois_stabilizer_arithmetic i d → F) → SignType, equiv_modulo_i i (∑ φ, mono_product_construction φ * (β φ : nnreal_weighted_index)) w := by
  obtain ⟨b, hb⟩ := bit_decode (v := (Fin.val : Fin i → ℕ)) Fin.val_injective hD hn
    fun e h1 j h2 => ⟨⟨j, (he e h1 j h2).2⟩, rfl⟩
  refine ⟨Function.extend (field_element_from_index d (D * m)) (fun p => b p.1 p.2) fun _ => 0, ?_⟩
  convert hb using 1
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective (field_element_from_index d (D * m)) (encode_state_injective h) _ _ (fun φ hφ => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hφ]; simp
  · rw [(encode_state_injective h).extend_apply, weight_of_encoding h, mono_sign_decomposition_sign_type_construction i (b p.1 p.2), mul_assoc]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.sign_type_construction
