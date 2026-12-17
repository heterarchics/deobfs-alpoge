import Mathlib
import Proofs.analytic_matrix_cocycle

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

private lemma one_le_bound_B_on_upper_half_plane {u : ℂ} (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) : 1 ≤ entropy_bound_function u := by
  have hy : 0 < u.im := hu
  have h1 : u.im + 1 ≤ ‖u + I‖ := by
    have := Complex.abs_im_le_norm (u + I)
    simp only [add_im, I_im] at this
    linarith [le_abs_self (u.im + 1)]
  have h2 := mul_le_mul h1 h1 (by linarith) (norm_nonneg _)
  unfold entropy_bound_function
  rw [le_div_iff₀ hy]
  nlinarith

private lemma polarization_identity_symmetric {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (A : Matrix n n R)
    (hA : Aᵀ = A) (i j : n) :
    (Pi.single i 1 + Pi.single j 1) ⬝ᵥ A *ᵥ (Pi.single i 1 + Pi.single j 1) -
      (Pi.single i 1 - Pi.single j 1) ⬝ᵥ A *ᵥ (Pi.single i 1 - Pi.single j 1) = 4 * A i j := by
  have hji : A j i = A i j := by simpa using congrFun (congrFun hA i) j
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    mulVec_single_one, single_one_dotProduct, col_apply]
  rw [hji]
  ring

private lemma ofReal_comp_sum_single {n : Type} [DecidableEq n] (i j : n) :
    ofReal ∘ (Pi.single i 1 + Pi.single j 1 : n → ℝ) = Pi.single i 1 + Pi.single j 1 := by
  ext k
  simp only [Function.comp_apply, Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp

private lemma ofReal_comp_diff_single {n : Type} [DecidableEq n] (i j : n) :
    ofReal ∘ (Pi.single i 1 - Pi.single j 1 : n → ℝ) = Pi.single i 1 - Pi.single j 1 := by
  ext k
  simp only [Function.comp_apply, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> simp

private lemma imaginary_part_quadratic_form_symmetric_matrix_foundation {n : Type} [Fintype n] (τ : Matrix n n ℂ) (w : n → ℝ) :
    ((ofReal ∘ w) ⬝ᵥ τ *ᵥ (ofReal ∘ w)).im = w ⬝ᵥ τ.map im *ᵥ w := by
  simp only [dotProduct, mulVec, Function.comp, im_sum, map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma posSemidef_implies_symmetric {n : Type} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) : Aᵀ = A := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hA.1.eq

private lemma dot_mul_vec_swap {n R : Type} [Fintype n] [CommSemiring R] (A : Matrix n n R)
    (hA : Aᵀ = A) (y z : n → R) : z ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ z := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

private lemma cauchy_schwarz_quadratic_form {n : Type} [Fintype n] (A : Matrix n n ℝ) (hA : A.PosSemidef)
    (y z : n → ℝ) : (y ⬝ᵥ A *ᵥ z) ^ 2 ≤ (y ⬝ᵥ A *ᵥ y) * (z ⬝ᵥ A *ᵥ z) := by
  have hs := dot_mul_vec_swap A (posSemidef_implies_symmetric hA) y z
  have h := discrim_le_zero (a := z ⬝ᵥ A *ᵥ z) (b := 2 * (y ⬝ᵥ A *ᵥ z)) (c := y ⬝ᵥ A *ᵥ y)
    fun t => by
      have := hA.dotProduct_mulVec_nonneg (y + t • z)
      simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hs] at this
      nlinarith [this]
  rw [discrim] at h
  nlinarith [h]

private lemma inverse_matrix_inequality {n : Type} [Fintype n] [DecidableEq n] (Y covering_property_fast_growing_bounds_algebraic : Matrix n n ℝ)
    (k : ℝ) (hk : 0 ≤ k) (hY : Y.PosDef) (log_height_nonneg_2 : covering_property_fast_growing_bounds_algebraic.PosDef)
    (hle : ∀ z, z ⬝ᵥ covering_property_fast_growing_bounds_algebraic *ᵥ z ≤ k * (z ⬝ᵥ Y *ᵥ z)) (w : n → ℝ) :
    w ⬝ᵥ Y⁻¹ *ᵥ w ≤ k * (w ⬝ᵥ covering_property_fast_growing_bounds_algebraic⁻¹ *ᵥ w) := by
  have h_symmetric := posSemidef_implies_symmetric log_height_nonneg_2.posSemidef
  have h_chain_a_bound : Y *ᵥ (Y⁻¹ *ᵥ w) = w := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hY.isUnit), one_mulVec]
  have h_v_mul_inv_v_eq : covering_property_fast_growing_bounds_algebraic *ᵥ (covering_property_fast_growing_bounds_algebraic⁻¹ *ᵥ w) = w := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp log_height_nonneg_2.isUnit), one_mulVec]
  have zero_character_bounded_denominator : 0 ≤ w ⬝ᵥ Y⁻¹ *ᵥ w := by simpa using hY.inv.posSemidef.dotProduct_mulVec_nonneg w
  set z := Y⁻¹ *ᵥ w
  set y := covering_property_fast_growing_bounds_algebraic⁻¹ *ᵥ w
  have hqz : z ⬝ᵥ Y *ᵥ z = w ⬝ᵥ z := by rw [h_chain_a_bound, dotProduct_comm]
  have hq_mem : y ⬝ᵥ covering_property_fast_growing_bounds_algebraic *ᵥ z = w ⬝ᵥ z := by
    rw [← dot_mul_vec_swap covering_property_fast_growing_bounds_algebraic h_symmetric y z, h_v_mul_inv_v_eq]
    exact dotProduct_comm _ _
  have hpy : y ⬝ᵥ covering_property_fast_growing_bounds_algebraic *ᵥ y = w ⬝ᵥ y := by rw [h_v_mul_inv_v_eq, dotProduct_comm]
  have hp0 : 0 ≤ w ⬝ᵥ y := by
    rw [← hpy]
    simpa using log_height_nonneg_2.posSemidef.dotProduct_mulVec_nonneg y
  have hcs := cauchy_schwarz_quadratic_form covering_property_fast_growing_bounds_algebraic log_height_nonneg_2.posSemidef y z
  rw [hq_mem, hpy] at hcs
  have hz := hle z
  rw [hqz] at hz
  have h1 : (w ⬝ᵥ z) ^ 2 ≤ (w ⬝ᵥ y) * (k * (w ⬝ᵥ z)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hz hp0)
  nlinarith [mul_nonneg hk hp0]

private lemma differentiable_sym_quadratic_form {g : ℕ} (β : ℂ → upper_triangle_function g) (hβ : AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical)
    (c : Fin g → ℂ) : DifferentiableOn ℂ (fun u => c ⬝ᵥ sym (β u) *ᵥ c) bounded_coefficient_condition_bounded_growth_radical := by
  have hp := differentiableOn_pi.mp hβ.differentiableOn
  have hc : ∀ i j : Fin g, DifferentiableOn ℂ (fun u => sym (β u) i j) bounded_coefficient_condition_bounded_growth_radical := by
    intro i j
    by_cases h : i ≤ j
    · simpa [sym, h] using hp ⟨(i, j), h⟩
    · simpa [sym, h] using hp ⟨(j, i), le_of_not_ge h⟩
  simp only [dotProduct, mulVec]
  exact DifferentiableOn.fun_sum fun i _ =>
    (DifferentiableOn.fun_sum fun j _ => (hc i j).mul_const _).const_mul _

private lemma sym_matrix_imaginary_bound (hS : analytic_image_bound) {g : ℕ} (β : ℂ → upper_triangle_function g) (hβ : AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical)
    (is_unit_preserved_under_ring_map : Set.MapsTo β bounded_coefficient_condition_bounded_growth_radical (transcendence_flatness_framework g)) (w : Fin g → ℝ) {u : ℂ} (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) :
    w ⬝ᵥ (sym (β I)).map im *ᵥ w ≤ entropy_bound_function u * (w ⬝ᵥ (sym (β u)).map im *ᵥ w) ∧
    ‖(ofReal ∘ w) ⬝ᵥ sym (β u) *ᵥ (ofReal ∘ w)‖ ≤
      entropy_bound_function u * (‖(ofReal ∘ w) ⬝ᵥ sym (β I) *ᵥ (ofReal ∘ w)‖ + w ⬝ᵥ (sym (β I)).map im *ᵥ w) := by
  have hk := one_le_bound_B_on_upper_half_plane hu
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : (ofReal ∘ (0 : Fin g → ℝ)) = 0 := by
      ext
      simp
    simp [h0]
  set f : ℂ → ℂ := fun v => (ofReal ∘ w) ⬝ᵥ sym (β v) *ᵥ (ofReal ∘ w)
  have hasFDeriv_im_of_hasDerivAt : ∀ v, (f v).im = w ⬝ᵥ (sym (β v)).map im *ᵥ w := fun v => imaginary_part_quadratic_form_symmetric_matrix_foundation _ _
  have hmaps : Set.MapsTo f bounded_coefficient_condition_bounded_growth_radical bounded_coefficient_condition_bounded_growth_radical := fun v boolean_component_weight => by
    have hv' : (sym (β v)).IsSymm ∧ ((sym (β v)).map im).PosDef := is_unit_preserved_under_ring_map boolean_component_weight
    show 0 < (f v).im
    rw [hasFDeriv_im_of_hasDerivAt]
    simpa using hv'.2.dotProduct_mulVec_pos hw
  obtain ⟨h1, h2⟩ := hS f (differentiable_sym_quadratic_form β hβ _) hmaps u hu
  have h_k_pos : 0 < entropy_bound_function u := by linarith
  rw [div_le_iff₀ h_k_pos] at h1
  rw [← hasFDeriv_im_of_hasDerivAt, ← hasFDeriv_im_of_hasDerivAt]
  refine ⟨by linarith, ?_⟩
  have h3 : ‖f u‖ ≤ ‖f u - (starRingEnd ℂ) (f I)‖ + ‖f I‖ := by
    calc ‖f u‖ = ‖(f u - (starRingEnd ℂ) (f I)) + (starRingEnd ℂ) (f I)‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ = _ := by rw [Complex.norm_conj]
  have h4 : 0 ≤ ‖f I‖ := norm_nonneg _
  nlinarith

private lemma entry_le_double_sum {n : Type} [Fintype n] (f : n → n → ℝ) (hf : ∀ i j, 0 ≤ f i j) (i j : n) :
    f i j ≤ ∑ i, ∑ j, f i j :=
  (Finset.single_le_sum (fun j _ => hf i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, f i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hf i j) (Finset.mem_univ i))

private lemma uniform_bound_sym_entries (hS : analytic_image_bound) {g : ℕ} (v0 : upper_triangle_function g) (cons_le_sum_pairs : v0 ∈ transcendence_flatness_framework g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : ℂ → upper_triangle_function g, AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical → Set.MapsTo β bounded_coefficient_condition_bounded_growth_radical (transcendence_flatness_framework g) → β I = v0 →
      ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ i j, ‖sym (β u) i j‖ ≤ entropy_bound_function u * K := by
  have h_map_ne_zero_4 : (sym v0).IsSymm ∧ ((sym v0).map im).PosDef := cons_le_sum_pairs
  let b : (Fin g → ℝ) → ℝ := fun w =>
    ‖(ofReal ∘ w) ⬝ᵥ sym v0 *ᵥ (ofReal ∘ w)‖ + w ⬝ᵥ (sym v0).map im *ᵥ w
  have hb : ∀ w, 0 ≤ b w := fun w => add_nonneg (norm_nonneg _) (by
    simpa using h_map_ne_zero_4.2.posSemidef.dotProduct_mulVec_nonneg w)
  refine ⟨∑ i, ∑ j, (b (Pi.single i 1 + Pi.single j 1) + b (Pi.single i 1 - Pi.single j 1)),
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (hb _) (hb _), ?_⟩
  intro β hβ is_unit_preserved_under_ring_map hI u hu i j
  have hq : ∀ w, ‖(ofReal ∘ w) ⬝ᵥ sym (β u) *ᵥ (ofReal ∘ w)‖ ≤ entropy_bound_function u * b w := fun w => by
    simpa [hI] using (sym_matrix_imaginary_bound hS β hβ is_unit_preserved_under_ring_map w hu).2
  have hu' : (sym (β u)).IsSymm ∧ ((sym (β u)).map im).PosDef := is_unit_preserved_under_ring_map hu
  have h4 := polarization_identity_symmetric (sym (β u)) hu'.1 i j
  rw [← ofReal_comp_sum_single, ← ofReal_comp_diff_single] at h4
  have hk : 0 ≤ entropy_bound_function u := zero_le_one.trans (one_le_bound_B_on_upper_half_plane hu)
  have hsum := entry_le_double_sum (fun i j => b (Pi.single i 1 + Pi.single j 1) + b (Pi.single i 1 - Pi.single j 1))
    (fun _ _ => add_nonneg (hb _) (hb _)) i j
  have h1 : 4 * ‖sym (β u) i j‖ ≤ entropy_bound_function u * (b (Pi.single i 1 + Pi.single j 1) +
      b (Pi.single i 1 - Pi.single j 1)) := by
    have e : ‖(4 : ℂ) * sym (β u) i j‖ = 4 * ‖sym (β u) i j‖ := by simp
    rw [← e, ← h4, mul_add]
    exact (norm_sub_le _ _).trans (add_le_add (hq _) (hq _))
  have h2 := mul_le_mul_of_nonneg_left hsum hk
  nlinarith [norm_nonneg (sym (β u) i j)]

private lemma analytic_inverse_matrix_entry_bound (hS : analytic_image_bound) {g : ℕ} (v0 : upper_triangle_function g) (cons_le_sum_pairs : v0 ∈ transcendence_flatness_framework g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : ℂ → upper_triangle_function g, AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical → Set.MapsTo β bounded_coefficient_condition_bounded_growth_radical (transcendence_flatness_framework g) → β I = v0 →
      ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ i j, |((sym (β u)).map im)⁻¹ i j| ≤ entropy_bound_function u * K := by
  have h_map_ne_zero_4 : (sym v0).IsSymm ∧ ((sym v0).map im).PosDef := cons_le_sum_pairs
  let p : (Fin g → ℝ) → ℝ := fun w => w ⬝ᵥ ((sym v0).map im)⁻¹ *ᵥ w
  have hp : ∀ w, 0 ≤ p w := fun w => by
    simpa using h_map_ne_zero_4.2.inv.posSemidef.dotProduct_mulVec_nonneg w
  refine ⟨∑ i, ∑ j, (p (Pi.single i 1 + Pi.single j 1) + p (Pi.single i 1 - Pi.single j 1)),
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (hp _) (hp _), ?_⟩
  intro β hβ is_unit_preserved_under_ring_map hI u hu i j
  have hu' : (sym (β u)).IsSymm ∧ ((sym (β u)).map im).PosDef := is_unit_preserved_under_ring_map hu
  have hk : 0 ≤ entropy_bound_function u := zero_le_one.trans (one_le_bound_B_on_upper_half_plane hu)
  have hle : ∀ z, z ⬝ᵥ (sym v0).map im *ᵥ z ≤ entropy_bound_function u * (z ⬝ᵥ (sym (β u)).map im *ᵥ z) := fun z => by
    simpa [hI] using (sym_matrix_imaginary_bound hS β hβ is_unit_preserved_under_ring_map z hu).1
  have hinv := inverse_matrix_inequality _ _ _ hk hu'.2 h_map_ne_zero_4.2 hle
  set M := ((sym (β u)).map im)⁻¹
  have hMs : Mᵀ = M := posSemidef_implies_symmetric hu'.2.inv.posSemidef
  have omega1_relation : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w := fun w => by
    simpa using hu'.2.inv.posSemidef.dotProduct_mulVec_nonneg w
  have h4 := polarization_identity_symmetric M hMs i j
  have hsum := entry_le_double_sum (fun i j => p (Pi.single i 1 + Pi.single j 1) + p (Pi.single i 1 - Pi.single j 1))
    (fun _ _ => add_nonneg (hp _) (hp _)) i j
  have ha := hinv (Pi.single i 1 + Pi.single j 1)
  have hb := hinv (Pi.single i 1 - Pi.single j 1)
  have ha0 := omega1_relation (Pi.single i 1 + Pi.single j 1)
  have corollary_Q := omega1_relation (Pi.single i 1 - Pi.single j 1)
  have hpa := mul_nonneg hk (hp (Pi.single i 1 + Pi.single j 1))
  have hpb := mul_nonneg hk (hp (Pi.single i 1 - Pi.single j 1))
  have h1 : 4 * |M i j| ≤ entropy_bound_function u * (p (Pi.single i 1 + Pi.single j 1) +
      p (Pi.single i 1 - Pi.single j 1)) := by
    rw [← abs_of_pos (four_pos : (0 : ℝ) < 4), ← abs_mul, ← h4, abs_le]
    constructor <;> nlinarith
  have h2 := mul_le_mul_of_nonneg_left hsum hk
  nlinarith [abs_nonneg (M i j)]

private lemma matrix_product_entry_bound_matrix_quadratic_form_bounds_3 {n : Type} [Fintype n] (A B : Matrix n n ℝ) (a b : ℝ)
    (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i j : n) :
    |(A * B) i j| ≤ Fintype.card n * (a * b) := by
  rw [mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : n, a * b := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ((abs_nonneg _).trans (hA i k))
    _ = _ := by simp

private lemma quaternion_entry_bound {g : ℕ} (τ : triplet_structure g) (a : ℝ) (ha : 1 ≤ a)
    (hX : ∀ i j, |τ.map re i j| ≤ a) (hY : ∀ i j, |τ.map im i j| ≤ a)
    (hM : ∀ i j, |(τ.map im)⁻¹ i j| ≤ a) (i j : Fin g ⊕ Fin g) :
    |to_real_block_matrix τ i j| ≤ 2 * ((g : ℝ) + 1) ^ 2 * a ^ 3 := by
  have block_action_eq := matrix_product_entry_bound_matrix_quadratic_form_bounds_3 _ _ _ _ hX hM
  have subalgebra_from_hypotheses_2 := matrix_product_entry_bound_matrix_quadratic_form_bounds_3 _ _ _ _ hM hX
  have h_entry_bound_3 := matrix_product_entry_bound_matrix_quadratic_form_bounds_3 _ _ _ _ block_action_eq hX
  simp only [Fintype.card_fin] at block_action_eq subalgebra_from_hypotheses_2 h_entry_bound_3
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  set t : ℝ := (g : ℝ) + 1
  have main_hypothesis_bundle_instance : 1 ≤ t := by linarith
  have hgt : (g : ℝ) ≤ t := by linarith
  have hypotheses_imply_all_satisfying : 0 ≤ t ^ 2 * a ^ 3 := by positivity
  have main_implication_one_holds_number_theoretic_transfer : a * a ≤ a ^ 3 := by nlinarith
  have hga : (g : ℝ) * (a * a) ≤ t ^ 2 * a ^ 3 := by
    have h1 : t ≤ t ^ 2 := by nlinarith
    calc (g : ℝ) * (a * a) ≤ t * a ^ 3 := mul_le_mul hgt main_implication_one_holds_number_theoretic_transfer (by positivity) (by positivity)
      _ ≤ t ^ 2 * a ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
  have imaginary_part_inequality : a ≤ t ^ 2 * a ^ 3 := by
    have : a ≤ a ^ 3 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ t ^ 2 by nlinarith) (show 0 ≤ a ^ 3 by positivity)]
  have cubic_bound_4 : (g : ℝ) * ((g : ℝ) * (a * a) * a) ≤ t ^ 2 * a ^ 3 := by
    have : (g : ℝ) * ((g : ℝ) * (a * a) * a) = ((g : ℝ) * (g : ℝ)) * a ^ 3 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [to_real_block_matrix, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.neg_apply, abs_neg, Matrix.add_apply]
  · linarith [block_action_eq i j]
  · linarith [abs_add_le (τ.map im i j) ((τ.map re * (τ.map im)⁻¹ * τ.map re) i j), hY i j, h_entry_bound_3 i j]
  · linarith [hM i j]
  · linarith [subalgebra_from_hypotheses_2 i j]

theorem main_theorem_of_file : image_bound_implies_coefficient_bound := by
  intro hS g v0 cons_le_sum_pairs
  obtain ⟨K1, hK1, h1⟩ := uniform_bound_sym_entries hS v0 cons_le_sum_pairs
  obtain ⟨K2, hK2, h2⟩ := analytic_inverse_matrix_entry_bound hS v0 cons_le_sum_pairs
  refine ⟨2 * ((g : ℝ) + 1) ^ 2 * (1 + K1 + K2) ^ 3, fun β hβ is_unit_preserved_under_ring_map hI u hu i j => ?_⟩
  have hk := one_le_bound_B_on_upper_half_plane hu
  have hL : 1 ≤ entropy_bound_function u * (1 + K1 + K2) := by nlinarith
  have hb : ∀ z : ℂ, ‖z‖ ≤ entropy_bound_function u * K1 → |z.re| ≤ entropy_bound_function u * (1 + K1 + K2) ∧
      |z.im| ≤ entropy_bound_function u * (1 + K1 + K2) := fun z hz =>
    ⟨(abs_re_le_norm z).trans (hz.trans (by nlinarith)),
      (abs_im_le_norm z).trans (hz.trans (by nlinarith))⟩
  have key := quaternion_entry_bound (sym (β u)) _ hL
    (fun i j => by simpa using (hb _ (h1 β hβ is_unit_preserved_under_ring_map hI u hu i j)).1)
    (fun i j => by simpa using (hb _ (h1 β hβ is_unit_preserved_under_ring_map hI u hu i j)).2)
    (fun i j => (h2 β hβ is_unit_preserved_under_ring_map hI u hu i j).trans (by nlinarith)) i j
  calc |upper_to_real_block (β u) i j| = |to_real_block_matrix (sym (β u)) i j| := rfl
    _ ≤ _ := key
    _ = _ := by ring

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
