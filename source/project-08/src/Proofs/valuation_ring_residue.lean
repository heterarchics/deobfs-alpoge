module
public import Proofs.eisenstein_galois_main
import Proofs.weil_representation_law
import Proofs.conic_matrix_card_bound
import Proofs.security_parameter_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 Matrix
open scoped MatrixGroups

namespace valuation_ring_residue_field

section short_element_data

variable {L : Subfield ℂ} (v : AbsoluteValue L ℝ) (boolean_component_weight : IsNonarchimedean v)

def valuation_subring_nonneg_order : Subring L where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    have ha' : v a ≤ 1 := ha
    have hb' : v b ≤ 1 := hb
    show v (a * b) ≤ 1
    rw [map_mul]
    nlinarith [v.nonneg a, v.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (boolean_component_weight a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

def maximal_ideal_of_valuation_valuation_ring_residue_field : Ideal (valuation_subring_nonneg_order v boolean_component_weight) where
  carrier := {a | v a < 1}
  add_mem' {a b} ha hb := (boolean_component_weight a b).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    have ha' : v (a : L) < 1 := ha
    show v ((c : L) * a) < 1
    rw [map_mul]
    calc v c * v a ≤ 1 * v a := mul_le_mul_of_nonneg_right c.2 (v.nonneg _)
      _ < 1 := by rwa [one_mul]

theorem valuation_maximal_ideal_is_maximal : (maximal_ideal_of_valuation_valuation_ring_residue_field v boolean_component_weight).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun I x hle hx hxI => ?_⟩
  · have h1 : v ((1 : valuation_subring_nonneg_order v boolean_component_weight) : L) < 1 := h
    simp at h1
  · have hx1 : v (x : L) = 1 := le_antisymm x.2 (not_lt.mp hx)
    have hx0 : (x : L) ≠ 0 := by
      intro h
      rw [h, map_zero] at hx1
      exact zero_ne_one hx1
    have hinv : (x : L)⁻¹ ∈ valuation_subring_nonneg_order v boolean_component_weight := by
      show v (x : L)⁻¹ ≤ 1
      rw [map_inv₀, hx1, inv_one]
    have h1 : (1 : valuation_subring_nonneg_order v boolean_component_weight) = ⟨(x : L)⁻¹, hinv⟩ * x :=
      Subtype.ext (by simp [hx0])
    rw [h1]
    exact I.mul_mem_left _ hxI

instance : (maximal_ideal_of_valuation_valuation_ring_residue_field v boolean_component_weight).IsMaximal := valuation_maximal_ideal_is_maximal v boolean_component_weight

abbrev residue_field_valuation_ring_residue_field : Type := valuation_subring_nonneg_order v boolean_component_weight ⧸ maximal_ideal_of_valuation_valuation_ring_residue_field v boolean_component_weight

noncomputable instance : Field (residue_field_valuation_ring_residue_field v boolean_component_weight) := Ideal.Quotient.field _

noncomputable def scaled_approximating_set : Subring ℂ := (valuation_subring_nonneg_order v boolean_component_weight).map L.subtype

theorem mem_unit_ball_iff_exists_l_integral_val_le_one {z : ℂ} : z ∈ scaled_approximating_set v boolean_component_weight ↔ ∃ a : L, v a ≤ 1 ∧ (a : ℂ) = z := by
  simp only [scaled_approximating_set, Subring.mem_map]
  rfl

noncomputable def unit_ball_to_residue_ring_hom : scaled_approximating_set v boolean_component_weight →+* residue_field_valuation_ring_residue_field v boolean_component_weight :=
  (Ideal.Quotient.mk (maximal_ideal_of_valuation_valuation_ring_residue_field v boolean_component_weight)).comp
    ((valuation_subring_nonneg_order v boolean_component_weight).equivMapOfInjective L.subtype Subtype.val_injective).symm.toRingHom

noncomputable def reduce (z : ℂ) : residue_field_valuation_ring_residue_field v boolean_component_weight := by
  classical
  exact if h : z ∈ scaled_approximating_set v boolean_component_weight then unit_ball_to_residue_ring_hom v boolean_component_weight ⟨z, h⟩ else 0

theorem reduce_eq_hom_on_unit_ball {z : ℂ} (h : z ∈ scaled_approximating_set v boolean_component_weight) : reduce v boolean_component_weight z = unit_ball_to_residue_ring_hom v boolean_component_weight ⟨z, h⟩ := by
  simp [reduce, h]

theorem reduce_add_valuation_ring_residue_field {z w : ℂ} (hz : z ∈ scaled_approximating_set v boolean_component_weight) (hw : w ∈ scaled_approximating_set v boolean_component_weight) :
    reduce v boolean_component_weight (z + w) = reduce v boolean_component_weight z + reduce v boolean_component_weight w := by
  rw [reduce_eq_hom_on_unit_ball v boolean_component_weight (add_mem hz hw), reduce_eq_hom_on_unit_ball v boolean_component_weight hz, reduce_eq_hom_on_unit_ball v boolean_component_weight hw, ← map_add]
  rfl

theorem reduce_mul_valuation_ring_residue_field {z w : ℂ} (hz : z ∈ scaled_approximating_set v boolean_component_weight) (hw : w ∈ scaled_approximating_set v boolean_component_weight) :
    reduce v boolean_component_weight (z * w) = reduce v boolean_component_weight z * reduce v boolean_component_weight w := by
  rw [reduce_eq_hom_on_unit_ball v boolean_component_weight (mul_mem hz hw), reduce_eq_hom_on_unit_ball v boolean_component_weight hz, reduce_eq_hom_on_unit_ball v boolean_component_weight hw, ← map_mul]
  rfl

theorem reduce_one : reduce v boolean_component_weight 1 = 1 := by
  rw [reduce_eq_hom_on_unit_ball v boolean_component_weight (one_mem _), ← map_one (unit_ball_to_residue_ring_hom v boolean_component_weight)]
  rfl

theorem reduce_zero : reduce v boolean_component_weight 0 = 0 := by
  rw [reduce_eq_hom_on_unit_ball v boolean_component_weight (zero_mem _), ← map_zero (unit_ball_to_residue_ring_hom v boolean_component_weight)]
  rfl

theorem reduce_nat_cast (m : ℕ) : reduce v boolean_component_weight (m : ℂ) = m := by
  rw [reduce_eq_hom_on_unit_ball v boolean_component_weight (natCast_mem _ m), ← map_natCast (unit_ball_to_residue_ring_hom v boolean_component_weight) m]
  rfl

theorem reduce_finset_sum_valuation_ring_residue_field {ι : Type*} (t : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ t, f i ∈ scaled_approximating_set v boolean_component_weight) :
    reduce v boolean_component_weight (∑ i ∈ t, f i) = ∑ i ∈ t, reduce v boolean_component_weight (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [reduce_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      reduce_add_valuation_ring_residue_field v boolean_component_weight (h a (Finset.mem_insert_self a t))
        (sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem reduce_of_l_integral {a : L} (ha : v a ≤ 1) :
    reduce v boolean_component_weight (a : ℂ) = Ideal.Quotient.mk (maximal_ideal_of_valuation_valuation_ring_residue_field v boolean_component_weight) ⟨a, ha⟩ := by
  have hm : (a : ℂ) ∈ scaled_approximating_set v boolean_component_weight := (mem_unit_ball_iff_exists_l_integral_val_le_one v boolean_component_weight).2 ⟨a, ha, rfl⟩
  rw [reduce_eq_hom_on_unit_ball v boolean_component_weight hm]
  have he : ((valuation_subring_nonneg_order v boolean_component_weight).equivMapOfInjective L.subtype Subtype.val_injective).symm ⟨(a : ℂ), hm⟩ =
      ⟨a, ha⟩ := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.mk _
    (((valuation_subring_nonneg_order v boolean_component_weight).equivMapOfInjective L.subtype Subtype.val_injective).symm ⟨(a : ℂ), hm⟩) = _
  rw [he]

theorem reduce_nonzero_on_val_one {a : L} (ha : v a = 1) : reduce v boolean_component_weight (a : ℂ) ≠ 0 := by
  rw [reduce_of_l_integral v boolean_component_weight ha.le, Ne, Ideal.Quotient.eq_zero_iff_mem]
  intro h
  have h1 : v a < 1 := h
  rw [ha] at h1
  exact lt_irrefl _ h1

theorem exists_l_integral_val_one_of_reduce_nonzero {z : ℂ} (hz : z ∈ scaled_approximating_set v boolean_component_weight) (h : reduce v boolean_component_weight z ≠ 0) :
    ∃ a : L, (a : ℂ) = z ∧ v a = 1 := by
  obtain ⟨a, ha, rfl⟩ := (mem_unit_ball_iff_exists_l_integral_val_le_one v boolean_component_weight).1 hz
  refine ⟨a, rfl, le_antisymm ha (not_lt.mp fun hlt => h ?_)⟩
  rw [reduce_of_l_integral v boolean_component_weight ha, Ideal.Quotient.eq_zero_iff_mem]
  exact hlt

end short_element_data

section h_section_3

variable {p : ℕ} [Fact p.Prime]

theorem mul_char_homomorphism (s t : ZMod p) : scaled_additive_character (s + t) = scaled_additive_character s * scaled_additive_character t := by
  simp only [scaled_additive_character, mul_add, AddChar.map_add_eq_mul]

theorem mul_char_zero : scaled_additive_character (0 : ZMod p) = 1 := by
  simp [scaled_additive_character]

theorem exists_l_integral_val_one_for_std_add_char {L : Subfield ℂ} (v : AbsoluteValue L ℝ)
    (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    ∃ a : L, (a : ℂ) = scaled_additive_character t ∧ v a = 1 := by
  set ζ : L := ⟨_, hζ⟩ with h_zeta_def
  have house_pow_le_pow_house : ζ ^ p = 1 := by
    apply Subtype.ext
    simp only [h_zeta_def, SubmonoidClass.coe_pow, OneMemClass.coe_one]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]
  have hv1 : v ζ = 1 := by
    have h : v ζ ^ p = 1 := by rw [← map_pow, house_pow_le_pow_house, map_one]
    exact (pow_eq_one_iff_of_nonneg (v.nonneg _) (Fact.out : p.Prime).ne_zero).1 h
  refine ⟨ζ ^ ((48 : ZMod p)⁻¹ * t).val, ?_, by rw [map_pow, hv1, one_pow]⟩
  simp only [h_zeta_def, SubmonoidClass.coe_pow, scaled_additive_character]
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

theorem sum_mul_char_eq_zero (h_four_le_b_pow : (48 : ZMod p) ≠ 0) : ∑ t : ZMod p, scaled_additive_character t = 0 := by
  have kernel_nonzero : (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹ ≠ 1 :=
    ZMod.isPrimitive_stdAddChar p (inv_ne_zero h_four_le_b_pow)
  simpa [AddChar.mulShift_apply, scaled_additive_character] using AddChar.sum_eq_zero_of_ne_one kernel_nonzero

end h_section_3

def bounded_integer_vectors_sum_sq_eq_2n (n : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-6 : ℤ) 6).filter
    fun w => w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2

theorem card_bound_for_special_n {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) :
    (bounded_integer_vectors_sum_sq_eq_2n n).card ≤ 36 ∧ 0 < (bounded_integer_vectors_sum_sq_eq_2n n).card := by
  rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem mem_bounded_integer_vectors_iff {n : ℕ} {w : Fin 3 → ℤ} : w ∈ bounded_integer_vectors_sum_sq_eq_2n n ↔ (∀ i, -6 ≤ w i ∧ w i ≤ 6) ∧
    w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2 := by
  simp [bounded_integer_vectors_sum_sq_eq_2n, Fintype.mem_piFinset]

theorem mem_bounded_integer_vectors_of_dot_and_div {n : ℕ} (hn : n ≤ 19) {w : Fin 3 → ℤ} (hw : w ⬝ᵥ w = 2 * n)
    (reduction_coordinate_height_dichotomy : (6 : ℤ) ∣ ∑ i, w i) : w ∈ bounded_integer_vectors_sum_sq_eq_2n n := by
  simp only [dotProduct, Fin.sum_univ_three] at hw reduction_coordinate_height_dichotomy
  have hn' : (n : ℤ) ≤ 19 := by exact_mod_cast hn
  refine mem_bounded_integer_vectors_iff.2 ⟨fun i => ?_, hw, reduction_coordinate_height_dichotomy⟩
  fin_cases i <;> simp <;> constructor <;>
    nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]

theorem weight_mod_p_injective {p : ℕ} (hp : 13 ≤ p) {n : ℕ} {w w' : Fin 3 → ℤ} (hw : w ∈ bounded_integer_vectors_sum_sq_eq_2n n)
    (hw' : w' ∈ bounded_integer_vectors_sum_sq_eq_2n n) (h : (fun i => (w i : ZMod p)) = fun i => (w' i : ZMod p)) : w = w' := by
  funext i
  have hi := congrFun h i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
  have b := (mem_bounded_integer_vectors_iff.1 hw).1 i
  have b' := (mem_bounded_integer_vectors_iff.1 hw').1 i
  have hlt : |w' i - w i| < (p : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hi hlt
  omega

theorem kappa_values_are_unit {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : is_valid_theta_kernel n κ) {w : Fin 3 → ℤ}
    (hw : w ∈ bounded_integer_vectors_sum_sq_eq_2n n) : κ w = 1 ∨ κ w = -1 := by
  obtain ⟨-, hsq, reduction_coordinate_height_dichotomy⟩ := mem_bounded_integer_vectors_iff.1 hw
  have h := hκ.1 w
  have hc : (6 : ℤ) ∣ ∑ i, w i ∧ w ⬝ᵥ w ≡ 2 * n [ZMOD 48] := by
    refine ⟨by simpa [Fin.sum_univ_three] using reduction_coordinate_height_dichotomy, ?_⟩
    simp only [dotProduct, Fin.sum_univ_three]
    rw [hsq]
  simp only [hc, and_self, ite_true] at h
  have h2 : (κ w - 1) * (κ w + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h1 | h1
  · left; linarith
  · right; linarith

theorem klein_point_count_mod_p {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : is_valid_theta_kernel n κ) (x : Fin 3 → ZMod p) :
    fibonacci_sum_mod_p n κ x = ∑ w ∈ bounded_integer_vectors_sum_sq_eq_2n n, if (fun i => (w i : ZMod p)) = x then (κ w : ℂ) else 0 := by
  classical
  unfold fibonacci_sum_mod_p
  have opaque_X_property_from_group_data : ∀ w : Fin 3 → ℤ, (∑ᶠ (_ : w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x), (κ w : ℂ)) =
      if w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x then (κ w : ℂ) else 0 := fun w => finsum_eq_if
  simp_rw [opaque_X_property_from_group_data]
  rw [finsum_eq_sum_of_support_subset (s := bounded_integer_vectors_sum_sq_eq_2n n)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have hsq : w ⬝ᵥ w = 2 * n := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact (mem_bounded_integer_vectors_iff.1 hw).2.1
    simp [hsq]
  · intro w hw
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hw
    obtain ⟨⟨hsq, -⟩, mul_le_scaled_4⟩ := hw
    refine mem_bounded_integer_vectors_of_dot_and_div hn hsq ?_
    have h := hκ.1 w
    have kernel_nonzero : κ w ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast mul_le_scaled_4)
    rw [h] at kernel_nonzero
    by_contra reduction_coordinate_height_dichotomy
    exact kernel_nonzero (ite_eq_right_iff.2 fun hc => absurd hc.1 reduction_coordinate_height_dichotomy)

section Cube

variable {p : ℕ} [Fact p.Prime] {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}

theorem weil_rep_formula_nonzero_lower (hρ : is_valid_weil_representation ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0)
    (V : Finset (Fin 3 → ZMod p)) (ν : ZMod p) (φ : (Fin 3 → ZMod p) → ℂ) (hφ : ∀ y ∉ V, φ y = 0)
    (hV : ∀ y ∈ V, y ⬝ᵥ y = ν) (x : Fin 3 → ZMod p) :
    weil_tensor_action ρ g φ x = ∑ y ∈ V, (ρ g 0 0 ^ 3 * scaled_additive_character (g 1 1 * ν / g 1 0) * φ y) *
      scaled_additive_character ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  have valuation_compat_3 : ρ g 0 0 = C := by rw [hC]; simp [mul_char_zero]
  unfold weil_tensor_action
  rw [← Finset.sum_subset (Finset.subset_univ V) fun y _ hy => by rw [hφ y hy, mul_zero]]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [valuation_compat_3]
  simp only [hC, Fin.prod_univ_three]
  have key : scaled_additive_character ((g 0 0 * x 0 ^ 2 - 2 * x 0 * y 0 + g 1 1 * y 0 ^ 2) / g 1 0) *
      scaled_additive_character ((g 0 0 * x 1 ^ 2 - 2 * x 1 * y 1 + g 1 1 * y 1 ^ 2) / g 1 0) *
      scaled_additive_character ((g 0 0 * x 2 ^ 2 - 2 * x 2 * y 2 + g 1 1 * y 2 ^ 2) / g 1 0) =
      scaled_additive_character (g 1 1 * ν / g 1 0) * scaled_additive_character ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
    rw [← mul_char_homomorphism, ← mul_char_homomorphism, ← mul_char_homomorphism]
    congr 1
    rw [← hV y hy]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  linear_combination (C ^ 3 * φ y) * key

theorem weil_rep_zero_when_degenerate (hρ : is_valid_weil_representation ρ) {g : SL(2, ZMod p)} (hg : g 1 0 = 0)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) (hx : φ (fun i => g 0 0 * x i) = 0) :
    weil_tensor_action ρ g φ x = 0 := by
  classical
  obtain ⟨C, -, hC⟩ := hρ.2.2.2 g hg
  unfold weil_tensor_action
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y = fun i => g 0 0 * x i
  · rw [hy, hx, mul_zero]
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ g 0 0 * x i := by
      by_contra h
      push Not at h
      exact hy (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hC]; exact ite_eq_right_iff.2 fun h => absurd h hi),
      zero_mul]

theorem operator_identity (φ : (Fin 3 → ZMod p) → ℂ) : weil_tensor_action ρ 1 φ = φ := by
  classical
  funext x
  unfold weil_tensor_action
  rw [map_one, Finset.sum_eq_single x (fun y _ hy => ?_) (by simp)]
  · simp [Matrix.one_apply_eq]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hy (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (show (1 : Matrix (ZMod p) (ZMod p) ℂ) (x i) (y i) = 0 from Matrix.one_apply_ne hi), zero_mul]

theorem lower_left_nonzero_implies_g00_nonzero (hρ : is_valid_weil_representation ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) : ρ g 0 0 ≠ 0 := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  intro h0
  have valuation_compat_3 : C = 0 := by rw [← h0, hC]; simp [mul_char_zero]
  have hz : ρ g = 0 := by
    ext x y
    rw [hC, valuation_compat_3, zero_mul, Matrix.zero_apply]
  have h1 := hρ.1 g
  rw [hz, zero_mul] at h1
  exact zero_ne_one h1

end Cube

section stabilizer_bilinear_form_bound

variable {p : ℕ} [Fact p.Prime]

theorem char_sum_p_ne_zero {m : ℕ} (h0 : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

theorem trace_zero_exists_nonzero_lower_left (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (pred_trace : J.trace = 0)
    (eval_sum_result : J 1 0 ≠ 0) : ∃ g ∈ stabilizer_orbit_set J, g 1 0 ≠ 0 := by
  classical
  have hd_one_one : J 1 1 = -J 0 0 := by
    rw [Matrix.trace_fin_two] at pred_trace
    linear_combination pred_trace
  set d : ZMod p := -J 0 0 ^ 2 - J 0 1 * J 1 0 with hd
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast char_sum_p_ne_zero (p := p) (m := 2) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast char_sum_p_ne_zero (p := p) (m := 3) (by omega) (by omega)
  obtain ⟨a, ha, hN⟩ : ∃ a : ZMod p, a ≠ 0 ∧ a ^ 2 + d ≠ 0 := by
    by_cases h1 : (1 : ZMod p) + d = 0
    · refine ⟨2, h2, fun h => h3 ?_⟩
      linear_combination h - h1
    · exact ⟨1, one_ne_zero, by simpa using h1⟩
  set N := a ^ 2 + d
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    !![N⁻¹ * (a ^ 2 - d + 2 * a * J 0 0), N⁻¹ * (2 * a * J 0 1);
      N⁻¹ * (2 * a * J 1 0), N⁻¹ * (a ^ 2 - d - 2 * a * J 0 0)]
  have hM : M.det = 1 := by
    rw [Matrix.det_fin_two_of]
    field_simp
    rw [hd]
    ring
  refine ⟨⟨M, hM⟩, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ?_⟩
    show M * J = J * M
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, hd_one_one] <;> ring
  · show N⁻¹ * (2 * a * J 1 0) ≠ 0
    exact mul_ne_zero (inv_ne_zero hN) (mul_ne_zero (mul_ne_zero h2 ha) eval_sum_result)

theorem degenerate_elements_bounded_by_four (hp : p ≠ 2) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (pred_trace : J.trace = 0)
    (det_bound_divisibility : J.det ≠ 0) (eval_sum_result : J 1 0 ≠ 0) {R : Finset SL(2, ZMod p)} (hR : R ⊆ stabilizer_orbit_set J) :
    (R.filter fun g => g 1 0 = 0).card ≤ 4 := by
  classical
  refine le_trans (Finset.card_le_card ?_)
    (linear_equation_card_bound_main p hp J pred_trace det_bound_divisibility eval_sum_result 0 0 1 (by simp))
  intro g hg
  rw [Finset.mem_filter] at hg ⊢
  exact ⟨hR hg.1, by simp [hg.2]⟩

end stabilizer_bilinear_form_bound

section Character

variable {L : Subfield ℂ} (v : AbsoluteValue L ℝ) (boolean_component_weight : IsNonarchimedean v) {p : ℕ} [Fact p.Prime]

theorem mul_char_mem_roots (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    scaled_additive_character t ∈ scaled_approximating_set v boolean_component_weight := by
  obtain ⟨a, ha, h1⟩ := exists_l_integral_val_one_for_std_add_char v hζ t
  exact (mem_unit_ball_iff_exists_l_integral_val_le_one v boolean_component_weight).2 ⟨a, h1.le, ha⟩

noncomputable def add_char_construction (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) :
    AddChar (ZMod p) (residue_field_valuation_ring_residue_field v boolean_component_weight) where
  toFun t := reduce v boolean_component_weight (scaled_additive_character t)
  map_zero_eq_one' := by rw [mul_char_zero, reduce_one]
  map_add_eq_mul' a b := by
    rw [mul_char_homomorphism, reduce_mul_valuation_ring_residue_field v boolean_component_weight (mul_char_mem_roots v boolean_component_weight hζ a) (mul_char_mem_roots v boolean_component_weight hζ b)]

theorem add_char_eval_eq_reduce (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    add_char_construction v boolean_component_weight hζ t = reduce v boolean_component_weight (scaled_additive_character t) := rfl

end Character

end valuation_ring_residue_field

open valuation_ring_residue_field in
theorem main_module_statement : valuation_ring_residue_field := by
  intro h_join_defect h_intro_var_38 p n s k _ κ ρ J R h L v h_main_6 hθ hκ hρ pred_trace det_bound_divisibility eval_sum_result hR boolean_component_weight hζ h_selector_def
  classical
  have hp : 100 ≤ p := by
    have h1 := valuation_height_bounds_4.height_security_bounds.two_pow_200_le_p h_main_6
    have h2 : (100 : ℝ) ≤ 2 ^ 200 := by norm_num
    exact_mod_cast h2.trans h1
  have hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 := hθ.1
  have h_n_le_19 : n ≤ 19 := by omega
  have h_four_le_b_pow : (48 : ZMod p) ≠ 0 := by
    exact_mod_cast char_sum_p_ne_zero (p := p) (m := 48) (by omega) (by omega)
  have hE : ∀ g x y, ρ g x y ∈ scaled_approximating_set v boolean_component_weight := fun g x y => by
    obtain ⟨a, ha, hle, -⟩ := h_intro_var_38 p ρ L v (by omega) hρ boolean_component_weight hζ h_selector_def g x y
    exact (mem_unit_ball_iff_exists_l_integral_val_le_one v boolean_component_weight).2 ⟨a, hle, ha⟩
  have h_lex_group_def : ∀ t : ZMod p, scaled_additive_character t ∈ scaled_approximating_set v boolean_component_weight := mul_char_mem_roots v boolean_component_weight hζ
  have h_poly_ineq_2 : ∀ g (φ : (Fin 3 → ZMod p) → ℂ), (∀ y, φ y ∈ scaled_approximating_set v boolean_component_weight) →
      ∀ x, weil_tensor_action ρ g φ x ∈ scaled_approximating_set v boolean_component_weight :=
    fun g φ hφ x => sum_mem fun y _ => mul_mem (prod_mem fun i _ => hE g _ _) (hφ y)
  set e : (Fin 3 → ZMod p) → ℂ := fibonacci_sum_mod_p (p := p) n κ with he
  set V : Finset (Fin 3 → ZMod p) := (bounded_integer_vectors_sum_sq_eq_2n n).image fun w i => (w i : ZMod p)
  have e_in_finite_type : ∀ x, e x ∈ scaled_approximating_set v boolean_component_weight := fun x => by
    rw [he, klein_point_count_mod_p h_n_le_19 hκ x]
    exact sum_mem fun w _ => by split_ifs; exacts [intCast_mem _ _, zero_mem _]
  have h_ext_zero : ∀ x ∉ V, e x = 0 := fun x hx => by
    rw [he, klein_point_count_mod_p h_n_le_19 hκ x]
    exact Finset.sum_eq_zero fun w hw =>
      ite_eq_right_iff.2 fun hwx => absurd (Finset.mem_image.2 ⟨w, hw, hwx⟩) hx
  have h_exists_preimage : ∀ x ∈ V, ∃ a : L, (a : ℂ) = e x ∧ v a = 1 := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    rw [he, klein_point_count_mod_p h_n_le_19 hκ, Finset.sum_eq_single w]
    · refine ⟨(κ w : L), by simp, ?_⟩
      rcases kappa_values_are_unit hκ hw with h1 | h1 <;> simp [h1]
    · intro w' hw' kernel_nonzero
      exact ite_eq_right_iff.2 fun hc => absurd (weight_mod_p_injective (by omega) hw' hw hc) kernel_nonzero
    · intro hw'
      exact absurd hw hw'
  have h_tsum_eq : V.card ≤ 36 := Finset.card_image_le.trans (card_bound_for_special_n hn).1
  have h_cover_4 : V.Nonempty := (Finset.card_pos.1 (card_bound_for_special_n hn).2).image _
  set ν : ZMod p := 2 * n
  have norm_eq_nu : ∀ y ∈ V, y ⬝ᵥ y = ν := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    have h1 := congrArg (Int.cast : ℤ → ZMod p) (mem_bounded_integer_vectors_iff.1 hw).2.1
    push_cast at h1
    simp only [dotProduct, Fin.sum_univ_three]
    exact h1
  have hν : ν ≠ 0 := by
    have h1 := char_sum_p_ne_zero (p := p) (m := 2 * n) (by omega) (by omega)
    push_cast at h1
    exact h1
  set ψ := add_char_construction v boolean_component_weight hζ with h_cod_restrict
  have hψ : ψ ≠ 1 := by
    intro h1
    have cubic_diophantine_bound_for_helper_fn : ∀ t, reduce v boolean_component_weight (scaled_additive_character t) = 1 := fun t => by
      rw [← add_char_eval_eq_reduce v boolean_component_weight hζ, ← h_cod_restrict, h1, AddChar.one_apply]
    have hsum := congrArg (reduce v boolean_component_weight) (sum_mul_char_eq_zero h_four_le_b_pow)
    rw [reduce_finset_sum_valuation_ring_residue_field v boolean_component_weight _ _ fun t _ => h_lex_group_def t, reduce_zero] at hsum
    simp only [cubic_diophantine_bound_for_helper_fn, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsum
    have hp0 := reduce_nonzero_on_val_one v boolean_component_weight (h_selector_def (p : L) (by simp))
    rw [show (((p : L)) : ℂ) = (p : ℂ) by simp, reduce_nat_cast] at hp0
    exact hp0 hsum
  set s' := R.filter fun g => g 1 0 ≠ 0 with h_sigma_over_sqrt_m
  set Z := ((R.filter fun g => g 1 0 = 0) ×ˢ V).image fun q => (q.1 0 0)⁻¹ • q.2
  have morphism_evaluation_at_points : Z.card ≤ 200 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have h4 := degenerate_elements_bounded_by_four (by omega) pred_trace det_bound_divisibility eval_sum_result hR.1
    nlinarith
  have h_nonempty_4 : s'.Nonempty := by
    obtain ⟨g, hg, hg10⟩ := trace_zero_exists_nonzero_lower_left (by omega) pred_trace eval_sum_result
    rcases hR.2.1 g hg with h_g_le_n_3 | h_g_le_n_3
    · exact ⟨g, Finset.mem_filter.2 ⟨h_g_le_n_3, hg10⟩⟩
    · refine ⟨-g, Finset.mem_filter.2 ⟨h_g_le_n_3, ?_⟩⟩
      simpa [Matrix.SpecialLinearGroup.coe_neg] using hg10
  have g_nonzero_cond : ∀ g ∈ s', g 1 0 ≠ 0 ∧ -g ∉ s' := fun g hg => by
    rw [Finset.mem_filter] at hg
    exact ⟨hg.2, fun hng => hR.2.2 g hg.1 (Finset.mem_filter.1 hng).1⟩
  set c : SL(2, ZMod p) → (Fin 3 → ZMod p) → residue_field_valuation_ring_residue_field v boolean_component_weight :=
    fun g y => reduce v boolean_component_weight (ρ g 0 0 ^ 3 * scaled_additive_character (g 1 1 * ν / g 1 0) * e y)
  have hc : ∀ g ∈ s', ∀ y ∈ V, c g y ≠ 0 := fun g hg y hy => by
    have hg10 := (Finset.mem_filter.1 hg).2
    obtain ⟨a₁, ha₁, hv₁⟩ : ∃ a : L, (a : ℂ) = ρ g 0 0 ∧ v a = 1 := by
      obtain ⟨a, ha, -, h1⟩ := h_intro_var_38 p ρ L v (by omega) hρ boolean_component_weight hζ h_selector_def g 0 0
      exact ⟨a, ha, h1 (lower_left_nonzero_implies_g00_nonzero hρ hg10)⟩
    obtain ⟨a₂, ha₂, hv₂⟩ := exists_l_integral_val_one_for_std_add_char v hζ (g 1 1 * ν / g 1 0)
    obtain ⟨a₃, ha₃, v_le_one⟩ := h_exists_preimage y hy
    have hmul : ((a₁ ^ 3 * a₂ * a₃ : L) : ℂ) = ρ g 0 0 ^ 3 * scaled_additive_character (g 1 1 * ν / g 1 0) * e y := by
      simp [ha₁, ha₂, ha₃]
    have hvm : v (a₁ ^ 3 * a₂ * a₃) = 1 := by
      rw [map_mul, map_mul, map_pow, hv₁, hv₂, v_le_one]
      norm_num
    have := reduce_nonzero_on_val_one v boolean_component_weight hvm
    rwa [hmul] at this
  obtain ⟨x, h_is_integral_11, hx⟩ := h_join_defect p (residue_field_valuation_ring_residue_field v boolean_component_weight) ψ J s' V Z ν c hψ h_main_6 pred_trace det_bound_divisibility eval_sum_result
    ((Finset.filter_subset _ _).trans hR.1) h_nonempty_4 g_nonzero_cond h_cover_4 h_tsum_eq hν norm_eq_nu morphism_evaluation_at_points hc
  set u := summed_representation_action ρ R e with hu_def
  have h_seq_limit_2 : ∀ y, u y ∈ scaled_approximating_set v boolean_component_weight := fun y => by
    rw [hu_def, summed_representation_action, Finset.sum_apply]
    exact sum_mem fun g _ => h_poly_ineq_2 g e e_in_finite_type y
  have h_tendsto_sum : reduce v boolean_component_weight (u x) ≠ 0 := by
    have hsplit : u x = ∑ g ∈ s', weil_tensor_action ρ g e x := by
      rw [hu_def, summed_representation_action, Finset.sum_apply, h_sigma_over_sqrt_m, Finset.sum_filter_of_ne]
      intro g hg kernel_nonzero hg10
      apply kernel_nonzero
      refine weil_rep_zero_when_degenerate hρ hg10 e x (h_ext_zero _ fun hmem => h_is_integral_11 ?_)
      have h_det_eq_5 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        have h1 := g.2
        rwa [Matrix.det_fin_two] at h1
      have h_val_bound_9 : g 0 0 ≠ 0 := by
        intro h0
        rw [h0, hg10] at h_det_eq_5
        simp at h_det_eq_5
      refine Finset.mem_image.2 ⟨(g, fun i => g 0 0 * x i),
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hg, hg10⟩, hmem⟩, ?_⟩
      funext i
      simp [← mul_assoc, inv_mul_cancel₀ h_val_bound_9]
    have hA : ∀ g y, ρ g 0 0 ^ 3 * scaled_additive_character (g 1 1 * ν / g 1 0) * e y ∈ scaled_approximating_set v boolean_component_weight :=
      fun g y => mul_mem (mul_mem (pow_mem (hE g 0 0) 3) (h_lex_group_def _)) (e_in_finite_type y)
    rw [hsplit, Finset.sum_congr rfl fun g hg =>
      weil_rep_formula_nonzero_lower hρ (Finset.mem_filter.1 hg).2 V ν e h_ext_zero norm_eq_nu x,
      reduce_finset_sum_valuation_ring_residue_field v boolean_component_weight _ _ fun g _ => sum_mem fun y _ => mul_mem (hA g y) (h_lex_group_def _)]
    convert hx using 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [reduce_finset_sum_valuation_ring_residue_field v boolean_component_weight _ _ fun y _ => mul_mem (hA g y) (h_lex_group_def _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [reduce_mul_valuation_ring_residue_field v boolean_component_weight (hA g y) (h_lex_group_def _)]
    rfl
  have weil_in_approx_set : ∀ y, weil_tensor_action ρ h u y ∈ scaled_approximating_set v boolean_component_weight := h_poly_ineq_2 h u h_seq_limit_2
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨a, ha, h1⟩ := (mem_unit_ball_iff_exists_l_integral_val_le_one v boolean_component_weight).1 (weil_in_approx_set y)
    exact ⟨a, h1, ha⟩
  · by_contra hno
    push Not at hno
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ y, reduce v boolean_component_weight (weil_tensor_action ρ h u y) = 0 := fun y => by
      by_contra hy
      obtain ⟨a, ha, h1⟩ := exists_l_integral_val_one_of_reduce_nonzero v boolean_component_weight (weil_in_approx_set y) hy
      exact hno y a ha h1
    have h_rk_apply : u x = weil_tensor_action ρ h⁻¹ (weil_tensor_action ρ h u) x := by
      rw [← representation_composition_law_unconditional, inv_mul_cancel, operator_identity]
    apply h_tendsto_sum
    rw [h_rk_apply]
    show reduce v boolean_component_weight (∑ y, (∏ i, ρ h⁻¹ (x i) (y i)) * weil_tensor_action ρ h u y) = 0
    rw [reduce_finset_sum_valuation_ring_residue_field v boolean_component_weight _ _ fun y _ => mul_mem (prod_mem fun i _ => hE _ _ _) (weil_in_approx_set y)]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [reduce_mul_valuation_ring_residue_field v boolean_component_weight (prod_mem fun i _ => hE _ _ _) (weil_in_approx_set y), house_zero_eq_zero_house_function_and_theta_polynomials y, mul_zero]

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
