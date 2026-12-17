module
public import Proofs.adjoin_integral_degree
public import Proofs.valuation_frobenius_expansion

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {x y : L} {G : k[X][Y]}

theorem valuation_unit_from_aeval_zero (P : place_type_measure_minkowski_constructions k L) {a b : k} (hx : P.1 (x - algebraMap k L a) < 1)
    (hy : P.1 (y - algebraMap k L b) < 1) (h0 : aevalAeval x y G = 0)
    (hG : P.1 (aevalAeval x y (derivative G)) = 1) (htop : adjoin k {x, y} = ⊤) :
    P.valuation_log_val (x - algebraMap k L a) = 1 := by
  set t := x - algebraMap k L a with ht
  set A := Algebra.adjoin k ({x, y} : Set L)
  have hconst (c : k) : P.1 (algebraMap k L c) ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact (P.2.2 c hc).le
  have valuation_ring_hom_prop_2 : P.1 x ≤ 1 := by
    rw [show x = t + algebraMap k L a by rw [ht]; ring]
    exact (P.1.map_add _ _).trans (max_le hx.le (hconst a))
  have h_place_attained : P.1 y ≤ 1 := by
    rw [show y = (y - algebraMap k L b) + algebraMap k L b by ring]
    exact (P.1.map_add _ _).trans (max_le hy.le (hconst b))
  have hAv : ∀ f ∈ A, P.1 f ≤ 1 := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with h | h <;> rw [h]
      exacts [valuation_ring_hom_prop_2, h_place_attained]
    | algebraMap c => exact hconst c
    | add f g _ _ hf hg => exact (P.1.map_add _ _).trans (max_le hf hg)
    | mul f g _ _ hf hg => rw [map_mul]; exact mul_le_one' hf hg
  have h_24 (p : k[X][Y]) : aevalAeval x y p ∈ A := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n q =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
      exact mul_mem (Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton k x))
        (pow_mem (Algebra.subset_adjoin (by simp)) n)
  let B : Subalgebra k L :=
    { carrier := {z | ∃ h ∈ A, P.1 h = 1 ∧ z * h ∈ A}
      mul_mem' := by
        rintro z₁ z₂ ⟨h₁, hh₁, hv₁, hz₁⟩ ⟨h₂, hh₂, hv₂, hz₂⟩
        exact ⟨h₁ * h₂, mul_mem hh₁ hh₂, by rw [map_mul, hv₁, hv₂, one_mul],
          by convert mul_mem hz₁ hz₂ using 1; ring⟩
      add_mem' := by
        rintro z₁ z₂ ⟨h₁, hh₁, hv₁, hz₁⟩ ⟨h₂, hh₂, hv₂, hz₂⟩
        exact ⟨h₁ * h₂, mul_mem hh₁ hh₂, by rw [map_mul, hv₁, hv₂, one_mul],
          by convert add_mem (mul_mem hz₁ hh₂) (mul_mem hz₂ hh₁) using 1; ring⟩
      algebraMap_mem' c :=
        ⟨1, one_mem A, map_one _, by rw [mul_one]; exact Subalgebra.algebraMap_mem A c⟩ }
  have quotient_mv_poly_prop (z : L) : z ∈ B ↔ ∃ h ∈ A, P.1 h = 1 ∧ z * h ∈ A := Iff.rfl
  have h_special_eigvec : ∀ z ∈ B, P.1 z ≤ 1 := by
    intro z hz
    obtain ⟨h, _, boolean_component_weight, h_house_bound_2⟩ := (quotient_mv_poly_prop z).1 hz
    simpa [boolean_component_weight] using hAv _ h_house_bound_2
  have hinv : ∀ h ∈ A, P.1 h = 1 → h⁻¹ ∈ B := by
    intro h hh boolean_component_weight
    have h0 : h ≠ 0 := by rintro rfl; simp at boolean_component_weight
    exact ⟨h, hh, boolean_component_weight, by rw [inv_mul_cancel₀ h0]; exact one_mem A⟩
  have hAB : ∀ f ∈ A, f ∈ B := fun f hf => ⟨1, one_mem A, map_one _, by rwa [mul_one]⟩
  have h_teichmuller_zero : t ∈ B :=
    hAB _ (sub_mem (Algebra.subset_adjoin (by simp)) (Subalgebra.algebraMap_mem A a))
  obtain ⟨w, hwB, hw⟩ : ∃ w ∈ B, y - algebraMap k L b = t * w := by
    obtain ⟨U, hU⟩ : ∃ U, G = C (G.eval (C b)) + (X - C (C b)) * U :=
      ⟨_, by rw [← modByMonic_X_sub_C_eq_C_eval]; exact (modByMonic_add_div _ _).symm⟩
    obtain ⟨V, hV⟩ : ∃ V, G.eval (C b) = C (G.evalEval a b) + (X - C a) * V :=
      ⟨_, by rw [evalEval, ← modByMonic_X_sub_C_eq_C_eval]; exact (modByMonic_add_div _ _).symm⟩
    have hc : G.evalEval a b = 0 := by
      by_contra kernel_nonzero
      have := valuation_bivariate_approx P hx hy G
      rw [h0, zero_sub, Valuation.map_neg, P.2.2 _ kernel_nonzero] at this
      exact lt_irrefl _ this
    have hd : derivative G = U + (X - C (C b)) * derivative U := by
      conv_lhs => rw [hU]
      rw [derivative_add, derivative_C, derivative_mul, derivative_sub, derivative_X,
        derivative_C]
      ring
    have hu_prop : P.1 (aevalAeval x y U) = 1 := by
      have nat_equiv_unit_finsupp : aevalAeval x y (derivative G) =
          aevalAeval x y U + (y - algebraMap k L b) * aevalAeval x y (derivative U) := by
        rw [hd, map_add, map_mul, map_sub, aevalAeval_Y, aevalAeval_C, aeval_C]
      refine (P.1.map_eq_of_sub_lt (x := aevalAeval x y (derivative G)) ?_).trans hG
      rw [hG, nat_equiv_unit_finsupp, sub_add_cancel_left, Valuation.map_neg, map_mul]
      exact (mul_le_of_le_one_right' (hAv _ (h_24 _))).trans_lt hy
    have h_bound_42 : aevalAeval x y U ≠ 0 := by intro e; simp [e] at hu_prop
    rw [hU, map_add, map_mul, map_sub, aevalAeval_C, aevalAeval_Y, aevalAeval_C, aeval_C, hV,
      map_add, map_mul, map_sub, aeval_C, aeval_X, aeval_C, hc, map_zero, zero_add] at h0
    refine ⟨-aeval x V * (aevalAeval x y U)⁻¹,
      mul_mem (neg_mem (hAB _ (by simpa using h_24 (C V)))) (hinv _ (h_24 U) hu_prop), ?_⟩
    field_simp
    linear_combination h0
  have hS1 : ∀ f ∈ A, ∃ c : k, ∃ f' ∈ B, f = algebraMap k L c + t * f' := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with h | h <;> rw [h]
      · exact ⟨a, 1, one_mem B, by rw [ht]; ring⟩
      · exact ⟨b, w, hwB, by rw [← hw]; ring⟩
    | algebraMap c => exact ⟨c, 0, zero_mem B, by rw [mul_zero, add_zero]⟩
    | add f g _ _ hf hg =>
      obtain ⟨c, f', hf', rfl⟩ := hf
      obtain ⟨d, g', hg', rfl⟩ := hg
      exact ⟨c + d, f' + g', add_mem hf' hg', by rw [map_add]; ring⟩
    | mul f g _ _ hf hg =>
      obtain ⟨c, f', hf', rfl⟩ := hf
      obtain ⟨d, g', hg', rfl⟩ := hg
      refine ⟨c * d, algebraMap k L c * g' + algebraMap k L d * f' + t * f' * g',
        add_mem (add_mem (mul_mem (B.algebraMap_mem c) hg') (mul_mem (B.algebraMap_mem d) hf'))
          (mul_mem (mul_mem h_teichmuller_zero hf') hg'), by rw [map_mul]; ring⟩
  have hS2 : ∀ z ∈ B, ∃ c : k, ∃ z' ∈ B, z = algebraMap k L c + t * z' := by
    intro z hz
    obtain ⟨h, x_minus_base, norm_le_one_2, h_house_bound_2⟩ := (quotient_mv_poly_prop z).1 hz
    obtain ⟨ch, h', hh', hh⟩ := hS1 h x_minus_base
    obtain ⟨cf, f', hf', hf⟩ := hS1 _ h_house_bound_2
    have hch : algebraMap k L ch ≠ 0 := by
      rw [_root_.map_ne_zero]
      rintro rfl
      rw [hh, map_zero, zero_add, map_mul] at norm_le_one_2
      exact ((mul_le_of_le_one_right' (h_special_eigvec h' hh')).trans_lt hx).ne norm_le_one_2
    have k_nonneg : h ≠ 0 := by rintro rfl; simp at norm_le_one_2
    refine ⟨cf / ch, (f' - algebraMap k L (cf / ch) * h') * h⁻¹,
      mul_mem (sub_mem hf' (mul_mem (B.algebraMap_mem _) hh')) (hinv h x_minus_base norm_le_one_2), ?_⟩
    rw [map_div₀]
    field_simp
    linear_combination algebraMap k L ch * hf - algebraMap k L cf * hh
  have base_change_dvd : ∀ n : ℕ, ∀ z ∈ B, z ≠ 0 → P.valuation_log_val z < n → P.valuation_log_val t ∣ P.valuation_log_val z := by
    intro n
    induction n with
    | zero =>
      intro z hz _ hn
      have := (P.valuation_le_one_implies_int_val_nonneg z).2 (h_special_eigvec z hz)
      omega
    | succ n ih =>
      intro z hz norm_nonneg_z hn
      obtain ⟨c, z', hz', rfl⟩ := hS2 z hz
      rcases eq_or_ne c 0 with rfl | hc
      · rw [map_zero, zero_add] at norm_nonneg_z hn ⊢
        have height_of_finite_family_nonneg : t ≠ 0 := left_ne_zero_of_mul norm_nonneg_z
        have h_z_ne_zero_2 : z' ≠ 0 := right_ne_zero_of_mul norm_nonneg_z
        rw [P.valuation_mul_brunn_minkowski_lattice height_of_finite_family_nonneg h_z_ne_zero_2] at hn ⊢
        have := (P.valuation_of_over_prime_positive height_of_finite_family_nonneg).2 hx
        exact dvd_add dvd_rfl (ih z' hz' h_z_ne_zero_2 (by push_cast at hn; omega))
      · have boolean_component_weight : P.1 (algebraMap k L c + t * z') = 1 := by
          rw [P.1.map_eq_of_sub_lt (x := algebraMap k L c), P.2.2 c hc]
          rw [add_sub_cancel_left, map_mul, P.2.2 c hc]
          exact (mul_le_of_le_one_right' (h_special_eigvec z' hz')).trans_lt hx
        simp [place_type_measure_minkowski_constructions.valuation_log_val, boolean_component_weight]
  have cubic_diophantine_bound_for_helper_fn : ∀ z : L, z ≠ 0 → P.valuation_log_val t ∣ P.valuation_log_val z := by
    intro z hz
    have hmem : z ∈ adjoin k {x, y} := by rw [htop]; trivial
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hmem
    have hs0 : s ≠ 0 := by rintro rfl; simp at hz
    have hr0 : r ≠ 0 := by rintro rfl; simp at hz
    have key : ∀ f ∈ A, f ≠ 0 → P.valuation_log_val t ∣ P.valuation_log_val f := fun f hf rational_in_zmultiples_implies_zero =>
      base_change_dvd ((P.valuation_log_val f).toNat + 1) f (hAB f hf) rational_in_zmultiples_implies_zero (by push_cast; omega)
    rw [div_eq_mul_inv, P.valuation_mul_brunn_minkowski_lattice hr0 (inv_ne_zero hs0), ← zpow_neg_one, P.valuation_pow_additive_valuation_derivation_degree]
    exact dvd_add (key r hr hr0) (dvd_mul_of_dvd_right (key s hs hs0) _)
  exact Int.eq_one_of_dvd_one ((P.valuation_le_one_implies_int_val_nonneg t).2 hx.le) (P.valuation_uniformizer_properties.2.1 ▸ cubic_diophantine_bound_for_helper_fn _ P.valuation_uniformizer_properties.2.2)

end

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [transcendental_extension_class_valuation_derivation_degree k L]
variable {x y : L} {G : k[X][Y]}

theorem valuation_derivative_bound_linear_recurrence_and_polynomial_bounds.monic_unit_condition {P : place_type_measure_minkowski_constructions k L} (h : valuation_derivative_bound_linear_recurrence_and_polynomial_bounds x y G P) (hG : G.Monic)
    (h0 : aevalAeval x y G = 0) (htop : adjoin k {x, y} = ⊤) :
    P.valuation_log_val (x - algebraMap k L (P.ev x)) = 1 := by
  exact valuation_unit_from_aeval_zero P (place_type_measure_minkowski_constructions.ring_hom_to_spec_construction P h.1)
    (place_type_measure_minkowski_constructions.ring_hom_to_spec_construction P (valuation_y_bound_from_monic_poly P hG h0 h.1)) h0 h.2 htop

theorem unit_implies_zero {P : place_type_measure_minkowski_constructions k L} {a : k} (h : P.valuation_log_val (x - algebraMap k L a) = 1) :
    dual_separation_condition k x ∧ valuation_via_derivation k x P = 0 := by
  have height_of_finite_family_nonneg : x - algebraMap k L a ≠ 0 := fun e => by simp [e, place_type_measure_minkowski_constructions.valuation_log_val] at h
  have hsep : dual_separation_condition k (x - algebraMap k L a) :=
    ⟨transcendental_iff_not_in_range.2 fun ⟨c, hc⟩ => by rw [← hc, P.valuation_base_field_trivial] at h; exact zero_ne_one h, valuation_one_implies_separable P h⟩
  have hd (z : L) : dual_derivation k z x = dual_derivation k z (x - algebraMap k L a) := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
  refine ⟨(tangent_vector_iff_differential_nonzero hsep).2 ?_, ?_⟩
  · rw [hd, differential_at_tangent_vector_of_unit hsep]
    exact one_ne_zero
  · rw [valuation_via_derivation, hd, (valuation_shift_nonzero_and_val P height_of_finite_family_nonneg (by rw [h]; simp)).2, h, sub_self]

theorem valuation_derivative_bound_linear_recurrence_and_polynomial_bounds.implies_zero_linear_recurrence_and_polynomial_bounds {P : place_type_measure_minkowski_constructions k L} (h : valuation_derivative_bound_linear_recurrence_and_polynomial_bounds x y G P) (hG : G.Monic)
    (h0 : aevalAeval x y G = 0) (htop : adjoin k {x, y} = ⊤) : valuation_via_derivation k x P = 0 :=
  (unit_implies_zero (h.monic_unit_condition hG h0 htop)).2

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
