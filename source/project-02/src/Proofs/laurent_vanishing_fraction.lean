import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem coeff_below_vanishing_is_zero (P : valuation_subring_data_reduced_basis_valuation k F) (z f : F) {i : ℤ} (hi : i < P.to_fin_conversion f) :
    (P.transition_sum_vanishes z f).coeff i = 0 := by
  unfold valuation_subring_data_reduced_basis_valuation.transition_sum_vanishes
  split_ifs with h
  · show P.basis_enum z i f = 0
    unfold valuation_subring_data_reduced_basis_valuation.basis_enum
    rw [ite_eq_left_iff.mpr fun h => absurd hi h]
  · simp

private theorem laurent_coeff_zero_nonzero_at_minimal_order (hM : valuation_multiplicative_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) (z : F)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.transition_sum_vanishes z f) {u : F} (hu : u ≠ 0)
    (h0 : P.to_fin_conversion u = 0) : (φ u).coeff 0 ≠ 0 := by
  have hnn : ∀ v : F, P.to_fin_conversion v = 0 → φ v ≠ 0 → 0 ≤ (φ v).order := by
    intro v frame_derivative_formula kernel_nonzero
    by_contra hlt
    push Not at hlt
    have := (HahnSeries.coeff_order_eq_zero.not).mpr kernel_nonzero
    rw [hφ] at this hlt
    rw [coeff_below_vanishing_is_zero P z v (by rw [frame_derivative_formula]; exact hlt)] at this
    exact this rfl
  have H_product_rule : φ u * φ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu, map_one]
  have hA : φ u ≠ 0 := fun h => by rw [h, zero_mul] at H_product_rule; exact zero_ne_one H_product_rule
  have hB : φ u⁻¹ ≠ 0 := fun h => by rw [h, mul_zero] at H_product_rule; exact zero_ne_one H_product_rule
  intro hc
  have h1 : (φ u).order ≠ 0 := fun h => (HahnSeries.coeff_order_eq_zero.not).mpr hA (by rw [h]; exact hc)
  have h2 := hnn u h0 hA
  have h3 := hnn u⁻¹ (by rw [P.valuation_inv_negates hM hu, h0, neg_zero]) hB
  have h4 := HahnSeries.order_mul hA hB
  rw [H_product_rule, HahnSeries.order_one] at h4
  omega

private theorem exists_constant_subtraction_reduces_vanishing (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (hH : uniformizer_embedding_laurent) (hP : valuation_surjective_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {f : F} (hf : P.upper_tail_sup 0 f) :
    ∃ c : k, P.upper_tail_sup 1 (f - algebraMap k F c) := by
  obtain ⟨φ, hφ, -⟩ := hH k F P P.frame_K_of_other_place (P.valuation_uniformizer_val hP)
  refine ⟨(φ f).coeff 0, ?_⟩
  by_cases hg0 : f - algebraMap k F ((φ f).coeff 0) = 0
  · exact Or.inl hg0
  have hpos : 0 ≤ P.to_fin_conversion (f - algebraMap k F ((φ f).coeff 0)) :=
    (P.val_sub_valuation_algebraic_properties_3 hM hA hf (P.zero_algebraMap hC _)).resolve_left hg0
  refine Or.inr ?_
  by_contra hlt
  apply laurent_coeff_zero_nonzero_at_minimal_order hM P P.frame_K_of_other_place φ hφ hg0 (by omega)
  rw [map_sub, AlgHom.commutes, HahnSeries.coeff_sub, LaurentSeries.algebraMap_apply,
    HahnSeries.C_apply]
  simp

private theorem nonvanishing_set_is_finite (morphism_evaluation_at_points : valuation_finite_support) (a : F) :
    {P : valuation_subring_data_reduced_basis_valuation k F | ¬ P.upper_tail_sup 0 a}.Finite := by
  by_cases ha : a = 0
  · simp [valuation_subring_data_reduced_basis_valuation.upper_tail_sup, ha]
  · refine (morphism_evaluation_at_points k F a ha).subset fun P hP => ?_
    simp only [Set.mem_ofPred_eq, valuation_subring_data_reduced_basis_valuation.upper_tail_sup, not_or, not_le] at hP ⊢
    omega

private def regular_span_submodule (hM : valuation_multiplicative_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) (B : Subalgebra k F) : Subalgebra k F where
  carrier := {f | ∃ g ∈ B, ∃ h ∈ B, h ≠ 0 ∧ P.to_fin_conversion h = 0 ∧ f = g / h}
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h0, ho, rfl⟩ ⟨g', hg', h', hh', k_nonneg, ho', rfl⟩
    exact ⟨g * g', B.mul_mem hg hg', h * h', B.mul_mem hh hh', mul_ne_zero h0 k_nonneg,
      by rw [hM k F P h h' h0 k_nonneg, ho, ho', add_zero], by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h0, ho, rfl⟩ ⟨g', hg', h', hh', k_nonneg, ho', rfl⟩
    exact ⟨g * h' + h * g', B.add_mem (B.mul_mem hg hh') (B.mul_mem hh hg'), h * h',
      B.mul_mem hh hh', mul_ne_zero h0 k_nonneg, by rw [hM k F P h h' h0 k_nonneg, ho, ho', add_zero],
      by rw [div_add_div _ _ h0 k_nonneg]⟩
  algebraMap_mem' c := ⟨algebraMap k F c, B.algebraMap_mem c, 1, B.one_mem, one_ne_zero,
    P.height_one_valuation_one hM, by rw [div_one]⟩

private theorem fraction_subalgebra_mem_iff {hM : valuation_multiplicative_reduced_basis_valuation} {P : valuation_subring_data_reduced_basis_valuation k F} {B : Subalgebra k F} {f : F} :
    f ∈ regular_span_submodule hM P B ↔ ∃ g ∈ B, ∃ h ∈ B, h ≠ 0 ∧ P.to_fin_conversion h = 0 ∧ f = g / h := Iff.rfl

private def congruent_mod_s (L : Subalgebra k F) (s f : F) : Prop :=
  ∃ κ : k, ∃ f₁ ∈ L, f = algebraMap k F κ + s * f₁

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem congruent_mod_s.const (L : Subalgebra k F) (s : F) (κ : k) :
    congruent_mod_s L s (algebraMap k F κ) :=
  ⟨κ, 0, L.zero_mem, by rw [mul_zero, add_zero]⟩

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem congruent_mod_s.add {L : Subalgebra k F} {s f g : F} (hf : congruent_mod_s L s f)
    (hg : congruent_mod_s L s g) : congruent_mod_s L s (f + g) := by
  obtain ⟨κ, f₁, hf₁, rfl⟩ := hf
  obtain ⟨ι, g₁, hg₁, rfl⟩ := hg
  exact ⟨κ + ι, f₁ + g₁, L.add_mem hf₁ hg₁, by rw [map_add]; ring⟩

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem congruent_mod_s.mul {L : Subalgebra k F} {s f g : F} (hs : s ∈ L) (hf : congruent_mod_s L s f)
    (hg : congruent_mod_s L s g) : congruent_mod_s L s (f * g) := by
  obtain ⟨κ, f₁, hf₁, rfl⟩ := hf
  obtain ⟨ι, g₁, hg₁, rfl⟩ := hg
  refine ⟨κ * ι, algebraMap k F κ * g₁ + algebraMap k F ι * f₁ + s * f₁ * g₁, ?_,
    by rw [map_mul]; ring⟩
  exact L.add_mem (L.add_mem (L.mul_mem (L.algebraMap_mem κ) hg₁)
    (L.mul_mem (L.algebraMap_mem ι) hf₁)) (L.mul_mem (L.mul_mem hs hf₁) hg₁)

private theorem valuation_divisibility_from_rational_root (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (P : valuation_subring_data_reduced_basis_valuation k F) {x y s : F} {c b : k} (hx : P.upper_tail_sup 0 x) (hy : P.upper_tail_sup 0 y)
    (hsx : x = algebraMap k F c + s) (hs1 : P.upper_tail_sup 1 s) (hs0 : s ≠ 0)
    (hyb : P.upper_tail_sup 1 (y - algebraMap k F b)) (p : F[X])
    (hp : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F), ∃ h ∈ Algebra.adjoin k ({x} : Set F),
      h ≠ 0 ∧ P.to_fin_conversion h = 0 ∧ p.coeff n = g / h)
    (hpy : p.eval y = 0) (moller_character_formula : (derivative p).eval y ≠ 0)
    (hd : P.to_fin_conversion ((derivative p).eval y) = 0) {f : F} (hf : f ∈ Algebra.adjoin k ({x, y} : Set F))
    (rational_in_zmultiples_implies_zero : f ≠ 0) : P.to_fin_conversion s ∣ P.to_fin_conversion f := by
  set B := Algebra.adjoin k ({x, y} : Set F) with hB
  set L := regular_span_submodule hM P B with hL
  have hxB : x ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have h_choose_7 : y ∈ B := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have hXB : Algebra.adjoin k ({x} : Set F) ≤ B :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have h_b_le_c_n : ∀ g ∈ B, P.upper_tail_sup 0 g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with h | h
      · rw [h]; exact hx
      · rw [Set.mem_singleton_iff.mp h]; exact hy
    | algebraMap r => exact P.zero_algebraMap hC r
    | add a b _ _ ha hb => exact hA k F P 0 a b ha hb
    | mul a b _ _ ha hb => simpa using P.field_valuation_mul hM ha hb
  have factorization_eq : ∀ g ∈ L, P.upper_tail_sup 0 g := by
    intro g hg
    obtain ⟨g', hg', h, _, h0, ho, rfl⟩ := fraction_subalgebra_mem_iff.mp hg
    by_cases hg0 : g' = 0
    · exact Or.inl (by rw [hg0, zero_div])
    · exact Or.inr (by rw [P.valuation_div_subtracts hM hg0 h0, ho, sub_zero]; exact (h_b_le_c_n g' hg').resolve_left hg0)
  have h_alg_indep_basis : ∀ g ∈ B, g ∈ L := fun g hg =>
    fraction_subalgebra_mem_iff.mpr ⟨g, hg, 1, B.one_mem, one_ne_zero, P.height_one_valuation_one hM, (div_one g).symm⟩
  have hinv : ∀ g ∈ L, g ≠ 0 → P.to_fin_conversion g = 0 → g⁻¹ ∈ L := by
    intro g hg hg0 h_gen_bound
    obtain ⟨g', hg', h, hh, h0, ho, rfl⟩ := fraction_subalgebra_mem_iff.mp hg
    have gcd_ne_zero : g' ≠ 0 := by rintro rfl; simp at hg0
    refine fraction_subalgebra_mem_iff.mpr ⟨h, hh, g', hg', gcd_ne_zero, ?_, by rw [inv_div]⟩
    rw [P.valuation_div_subtracts hM gcd_ne_zero h0, ho, sub_zero] at h_gen_bound
    exact h_gen_bound
  have hsL : s ∈ L := h_alg_indep_basis s (by
    rw [show s = x - algebraMap k F c by rw [hsx]; ring]
    exact B.sub_mem hxB (B.algebraMap_mem c))
  have fraction_surj : ∀ g h, congruent_mod_s L s g → congruent_mod_s L s h → h ∈ L → h ≠ 0 → P.to_fin_conversion h = 0 →
      congruent_mod_s L s (g / h) := by
    rintro _ _ ⟨γ, g₁, hg₁, rfl⟩ ⟨η, h₁, hh₁, rfl⟩ h_star_proj height_bound_with_discriminant_height_and_lattice_definitions h_sum_nonneg
    have hη : η ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_add] at height_bound_with_discriminant_height_and_lattice_definitions h_sum_nonneg
      rcases P.field_valuation_mul hM hs1 (factorization_eq h₁ hh₁) with h | h
      · exact height_bound_with_discriminant_height_and_lattice_definitions h
      · omega
    have h_eta_eq_4 : algebraMap k F η ≠ 0 := (_root_.map_ne_zero _).mpr hη
    refine ⟨γ / η, algebraMap k F η⁻¹ * (algebraMap k F η * g₁ - algebraMap k F γ * h₁) *
      (algebraMap k F η + s * h₁)⁻¹, ?_, ?_⟩
    · exact L.mul_mem (L.mul_mem (L.algebraMap_mem _) (L.sub_mem (L.mul_mem
        (L.algebraMap_mem _) hg₁) (L.mul_mem (L.algebraMap_mem _) hh₁))) (hinv _ h_star_proj height_bound_with_discriminant_height_and_lattice_definitions h_sum_nonneg)
    · rw [map_div₀, map_inv₀]
      field_simp
      ring
  have h_nonzero_conductor : ∀ g, congruent_mod_s L s g → P.upper_tail_sup 1 g → ∃ g₁ ∈ L, g = s * g₁ := by
    rintro _ ⟨κ, g₁, hg₁, rfl⟩ hg
    have h1 : P.upper_tail_sup 1 (algebraMap k F κ) := by
      have := P.val_sub_valuation_algebraic_properties_3 hM hA hg (by simpa using P.field_valuation_mul hM hs1 (factorization_eq g₁ hg₁))
      simpa using this
    rw [P.valuation_algebra_map_one_iff_zero hC h1, map_zero, zero_add]
    exact ⟨g₁, hg₁, rfl⟩
  have hxA : congruent_mod_s L s x := ⟨c, 1, L.one_mem, by rw [hsx, mul_one]⟩
  have hX : ∀ g ∈ Algebra.adjoin k ({x} : Set F), congruent_mod_s L s g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha => rw [Set.mem_singleton_iff.mp ha]; exact hxA
    | algebraMap r => exact congruent_mod_s.const L s r
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hsL hb
  have supported_by_k : ∀ n, p.coeff n ∈ L := by
    intro n
    obtain ⟨g, hg, h, hh, h0, ho, he⟩ := hp n
    exact fraction_subalgebra_mem_iff.mpr ⟨g, hXB hg, h, hXB hh, h0, ho, he⟩
  have hermitian_matrix_eq : ∀ n, congruent_mod_s L s (p.coeff n) := by
    intro n
    obtain ⟨g, hg, h, hh, h0, ho, he⟩ := hp n
    rw [he]
    exact fraction_surj g h (hX g hg) (hX h hh) (h_alg_indep_basis h (hXB hh)) h0 ho
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).mp
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L F) p).mpr fun n =>
      Set.mem_range.mpr ⟨⟨p.coeff n, supported_by_k n⟩, rfl⟩)
  have v_le_bound_expr : ∀ (r : L[X]) (a : L), algebraMap L F (r.eval a) =
      (r.map (algebraMap L F)).eval (algebraMap L F a) := fun r a => by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  set half_deriv_weierstrass_p_weierstrass_curve_parametrization : L := ⟨y, h_alg_indep_basis y h_choose_7⟩
  set bL : L := algebraMap k L b
  set N := q /ₘ (X - C bL)
  have gauss_valuation_on_polynomials : q = C (q.eval bL) + (X - C bL) * N := by
    have := Polynomial.modByMonic_add_div q (X - C bL)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at this
    exact this.symm
  have fourier_parity : q.eval half_deriv_weierstrass_p_weierstrass_curve_parametrization = q.eval bL + (half_deriv_weierstrass_p_weierstrass_curve_parametrization - bL) * N.eval half_deriv_weierstrass_p_weierstrass_curve_parametrization := by
    conv_lhs => rw [gauss_valuation_on_polynomials]
    simp
  have implies_euclidean_plane : (derivative q).eval half_deriv_weierstrass_p_weierstrass_curve_parametrization = N.eval half_deriv_weierstrass_p_weierstrass_curve_parametrization + (half_deriv_weierstrass_p_weierstrass_curve_parametrization - bL) * (derivative N).eval half_deriv_weierstrass_p_weierstrass_curve_parametrization := by
    conv_lhs => rw [gauss_valuation_on_polynomials]
    simp [derivative_mul]
  have primitive_recursive_primitive_recursive_approximation_3 : algebraMap L F half_deriv_weierstrass_p_weierstrass_curve_parametrization = y := rfl
  have hbF : algebraMap L F bL = algebraMap k F b := rfl
  have hq_mem : algebraMap L F (q.eval half_deriv_weierstrass_p_weierstrass_curve_parametrization) = 0 := by rw [v_le_bound_expr, hq, primitive_recursive_primitive_recursive_approximation_3, hpy]
  have h_fourth_component_3 : algebraMap L F ((derivative q).eval half_deriv_weierstrass_p_weierstrass_curve_parametrization) = (derivative p).eval y := by
    rw [v_le_bound_expr, ← Polynomial.derivative_map, hq, primitive_recursive_primitive_recursive_approximation_3]
  set r := algebraMap L F (q.eval bL) with hr
  set n₀ := algebraMap L F (N.eval half_deriv_weierstrass_p_weierstrass_curve_parametrization) with hn₀
  set n₁ := algebraMap L F ((derivative N).eval half_deriv_weierstrass_p_weierstrass_curve_parametrization) with hn₁
  have n_zero_in_l : n₀ ∈ L := (N.eval half_deriv_weierstrass_p_weierstrass_curve_parametrization).2
  have h_n1_mem : n₁ ∈ L := ((derivative N).eval half_deriv_weierstrass_p_weierstrass_curve_parametrization).2
  have spectrum_map_composition_2 : 0 = r + (y - algebraMap k F b) * n₀ := by
    rw [← hq_mem, fourier_parity, map_add, map_mul, map_sub, primitive_recursive_primitive_recursive_approximation_3, hbF]
  have zmod_two_2 : (derivative p).eval y = n₀ + (y - algebraMap k F b) * n₁ := by
    rw [← h_fourth_component_3, implies_euclidean_plane, map_add, map_mul, map_sub, primitive_recursive_primitive_recursive_approximation_3, hbF]
  have r_le_a_prime : congruent_mod_s L s r := by
    have : r = p.eval (algebraMap k F b) := by rw [hr, v_le_bound_expr, hq, hbF]
    rw [this, Polynomial.eval_eq_sum_range]
    refine Finset.sum_induction _ (congruent_mod_s L s) (fun a b ha hb => ha.add hb)
      (by simpa using congruent_mod_s.const L s 0) fun i _ => (hermitian_matrix_eq i).mul hsL ?_
    rw [← map_pow]
    exact congruent_mod_s.const L s _
  have n0_nonzero_submodule : n₀ ≠ 0 ∧ P.to_fin_conversion n₀ = 0 := by
    by_contra hcon
    have h1 : P.upper_tail_sup 1 n₀ := by
      rcases factorization_eq n₀ n_zero_in_l with h | h
      · exact Or.inl h
      · by_cases h0 : n₀ = 0
        · exact Or.inl h0
        · exact Or.inr (by have := not_and.mp hcon h0; omega)
    have h2 : P.upper_tail_sup 1 ((derivative p).eval y) := by
      rw [zmod_two_2]
      exact hA k F P 1 _ _ h1 (by simpa using P.field_valuation_mul hM hyb (factorization_eq n₁ h_n1_mem))
    rcases h2 with h | h
    · exact moller_character_formula h
    · omega
  have hr1 : P.upper_tail_sup 1 r := by
    have : r = -((y - algebraMap k F b) * n₀) := by linear_combination -spectrum_map_composition_2
    rw [this]
    exact P.val_neg_valuation_algebraic_properties_3 hM (by simpa using P.field_valuation_mul hM hyb (factorization_eq n₀ n_zero_in_l))
  obtain ⟨w, h_witness_29, hw⟩ := h_nonzero_conductor r r_le_a_prime hr1
  have hyA : congruent_mod_s L s y := by
    refine ⟨b, -(w * n₀⁻¹), L.neg_mem (L.mul_mem h_witness_29 (hinv n₀ n_zero_in_l n0_nonzero_submodule.1 n0_nonzero_submodule.2)), ?_⟩
    have h1 : (y - algebraMap k F b) * n₀ = -(s * w) := by linear_combination -spectrum_map_composition_2 - hw
    calc y = algebraMap k F b + (y - algebraMap k F b) * n₀ * n₀⁻¹ := by
          rw [mul_inv_cancel_right₀ n0_nonzero_submodule.1]; ring
      _ = _ := by rw [h1]; ring
  have hBA : ∀ g ∈ B, congruent_mod_s L s g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with h | h
      · rw [h]; exact hxA
      · rw [Set.mem_singleton_iff.mp h]; exact hyA
    | algebraMap r => exact congruent_mod_s.const L s r
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hsL hb
  have h_witness_85 : ∀ g ∈ L, congruent_mod_s L s g := by
    intro g hg
    obtain ⟨g', hg', h, hh, h0, ho, rfl⟩ := fraction_subalgebra_mem_iff.mp hg
    exact fraction_surj g' h (hBA g' hg') (hBA h hh) (h_alg_indep_basis h hh) h0 ho
  have hdvd : ∀ n : ℕ, ∀ g ∈ L, g ≠ 0 → P.to_fin_conversion g = n → P.to_fin_conversion s ∣ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g g_in_closure hg0 hgn
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact dvd_zero _
      obtain ⟨g₁, hg₁, rfl⟩ := h_nonzero_conductor g (h_witness_85 g g_in_closure) (Or.inr (by omega))
      have h_g1_pos : g₁ ≠ 0 := right_ne_zero_of_mul hg0
      have add_order_eq_n := hM k F P s g₁ hs0 h_g1_pos
      have hpos := (factorization_eq g₁ hg₁).resolve_left h_g1_pos
      have hs := hs1.resolve_left hs0
      have := ih (P.to_fin_conversion g₁).toNat (by omega) g₁ hg₁ h_g1_pos (by omega)
      rw [Int.toNat_of_nonneg hpos] at this
      rw [← hgn, add_order_eq_n]
      exact dvd_add dvd_rfl this
  have hpos := (h_b_le_c_n f hf).resolve_left rational_in_zmultiples_implies_zero
  have := hdvd (P.to_fin_conversion f).toNat f (h_alg_indep_basis f hf) rational_in_zmultiples_implies_zero (by omega)
  rwa [Int.toNat_of_nonneg hpos] at this

theorem implication_chain_twelve_proof : implication_chain_11_prop_a := by
  intro morphism_evaluation_at_points h_product_bound_6 h_one_le_pow_5 morphism_point _ hM hA hC hR hP k F _ _ _ _ Φ
  have h_separation_3 : alg_closed_char_zero_with_transcendental_ext k F := inferInstance
  have := h_separation_3.char_zero_k
  set x := Φ.x with h_x_def
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    intro c h
    have := Φ.hD
    rw [← h_x_def, h, Derivation.map_algebraMap] at this
    exact zero_ne_one this
  set K := IntermediateField.adjoin k ({x} : Set F) with hK
  have : FiniteDimensional K F := (h_product_bound_6 k F x hnc).1
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨y, hy⟩ := Field.exists_primitive_element K F
  have hgen : ∀ f : F, ∃ r ∈ Algebra.adjoin k ({x, y} : Set F),
      ∃ t ∈ Algebra.adjoin k ({x, y} : Set F), f = r / t := by
    intro f
    rw [← IntermediateField.mem_adjoin_iff_div, ← IntermediateField.adjoin_simple_adjoin_simple,
      hy]
    simp
  have hint : IsIntegral K y := IsIntegral.of_finite K y
  set p : F[X] := (minpoly K y).map (algebraMap K F) with poly_map_exists
  have hpy : p.eval y = 0 := by
    rw [poly_map_exists, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have moller_character_formula : (derivative p).eval y ≠ 0 := by
    rw [poly_map_exists, Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (Irreducible.separable (minpoly.irreducible hint)).aeval_derivative_ne_zero
      (minpoly.aeval K y)
  have h_deg : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F), ∃ h ∈ Algebra.adjoin k ({x} : Set F),
      h ≠ 0 ∧ p.coeff n = g / h := by
    intro n
    have hmem : p.coeff n ∈ K := by
      rw [poly_map_exists, Polynomial.coeff_map]
      exact ((minpoly K y).coeff n).2
    obtain ⟨g, hg, h, hh, he⟩ := IntermediateField.mem_adjoin_iff_div.mp hmem
    by_cases h0 : h = 0
    · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero,
        by rw [he, h0, div_zero, zero_div]⟩
    · exact ⟨g, hg, h, hh, h0, he⟩
  choose exponent_q_P h_g_le_n hN hhN valuation_bound_submodule_2 hNe using h_deg
  have hfin : ({P : valuation_subring_data_reduced_basis_valuation k F | ¬ P.upper_tail_sup 0 x} ∪ {P | ¬ P.upper_tail_sup 0 y} ∪
      {P | P.to_fin_conversion ((derivative p).eval y) ≠ 0} ∪
      ⋃ n ∈ Finset.range (p.natDegree + 1), {P : valuation_subring_data_reduced_basis_valuation k F | P.to_fin_conversion (hN n) ≠ 0}).Finite :=
    (((nonvanishing_set_is_finite morphism_evaluation_at_points x).union (nonvanishing_set_is_finite morphism_evaluation_at_points y)).union
      (morphism_evaluation_at_points k F _ moller_character_formula)).union
      (Set.Finite.biUnion (Finset.finite_toSet _) fun n _ => morphism_evaluation_at_points k F (hN n) (valuation_bound_submodule_2 n))
  refine hfin.subset fun P hsupp => ?_
  by_contra ht_result
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_not, not_exists,
    Finset.mem_range] at ht_result
  obtain ⟨⟨⟨hxP, h_y_exists_8⟩, hdP⟩, scalar_point_eq_zero⟩ := ht_result
  apply hsupp
  obtain ⟨c, hc⟩ := exists_constant_subtraction_reduces_vanishing hM hA hC morphism_point hP P hxP
  obtain ⟨b, hb⟩ := exists_constant_subtraction_reduces_vanishing hM hA hC morphism_point hP P h_y_exists_8
  have hs0 : x - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have h_coeff_exists : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F),
      ∃ h ∈ Algebra.adjoin k ({x} : Set F), h ≠ 0 ∧ P.to_fin_conversion h = 0 ∧ p.coeff n = g / h := by
    intro n
    by_cases hn : n < p.natDegree + 1
    · exact ⟨exponent_q_P n, h_g_le_n n, hN n, hhN n, valuation_bound_submodule_2 n, scalar_point_eq_zero n hn, hNe n⟩
    · refine ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, P.height_one_valuation_one hM, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
  have hdvd : ∀ f ∈ Algebra.adjoin k ({x, y} : Set F), f ≠ 0 →
      P.to_fin_conversion (x - algebraMap k F c) ∣ P.to_fin_conversion f := fun f hf rational_in_zmultiples_implies_zero =>
    valuation_divisibility_from_rational_root hM hA hC P hxP h_y_exists_8 (by ring) hc hs0 hb p h_coeff_exists hpy moller_character_formula hdP hf rational_in_zmultiples_implies_zero
  have hz := P.valuation_uniformizer_val hP
  have norm_nonneg_z := P.valuation_uniformizer_is_nonzero hP
  obtain ⟨r, hr, t, ht, monic_root_height_bound⟩ := hgen P.frame_K_of_other_place
  have height_of_finite_family_nonneg : t ≠ 0 := by rintro rfl; rw [div_zero] at monic_root_height_bound; exact norm_nonneg_z monic_root_height_bound
  have hr0 : r ≠ 0 := by rintro rfl; rw [zero_div] at monic_root_height_bound; exact norm_nonneg_z monic_root_height_bound
  have he1 : P.to_fin_conversion (x - algebraMap k F c) = 1 := by
    have hd : P.to_fin_conversion (x - algebraMap k F c) ∣ 1 := by
      rw [← hz, monic_root_height_bound, P.valuation_div_subtracts hM hr0 height_of_finite_family_nonneg]
      exact dvd_sub (hdvd r hr hr0) (hdvd t ht height_of_finite_family_nonneg)
    have hpos : 0 ≤ P.to_fin_conversion (x - algebraMap k F c) := by
      have := hc.resolve_left hs0
      omega
    exact Int.eq_one_of_dvd_one hpos hd
  have hDs : Φ.D (x - algebraMap k F c) = 1 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact Φ.hD
  have corollary_Q : ∀ (E : Derivation k F F) (c : k), (E.restrictScalars ℤ) (algebraMap k F c) =
      algebraMap k F ((0 : Derivation ℤ k k) c) := fun E c => by simp
  have hpres : ∀ f ∈ P.R, Φ.D f ∈ P.R := fun f hf =>
    ((h_one_le_pow_5 k F P _ (Φ.D.restrictScalars ℤ) 0 he1 (corollary_Q Φ.D)).1.mpr
      (by simp [hDs])) f hf
  have h_coord_2 : P.frame_K_of_other_place ∈ P.R := (hR k F P _).mpr (Or.inr (by rw [hz]; norm_num))
  have hxR : x ∈ P.R := (hR k F P _).mpr hxP
  have hDz : P.upper_tail_sup 0 (Φ.D P.frame_K_of_other_place) := (hR k F P _).mp (hpres _ h_coord_2)
  show -(P.to_fin_conversion (Φ.D P.frame_K_of_other_place)) = 0
  by_cases hD0 : Φ.D P.frame_K_of_other_place = 0
  · rw [hD0, P.valuation_alt_zero_maps_to_zero, neg_zero]
  set E := (Φ.D P.frame_K_of_other_place)⁻¹ • Φ.D with hE
  have he_apply : E P.frame_K_of_other_place = 1 := by
    rw [hE, Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hD0]
  have h_poly_comb_prop : E x = (Φ.D P.frame_K_of_other_place)⁻¹ := by
    rw [hE, Derivation.smul_apply, smul_eq_mul, h_x_def, Φ.hD, mul_one]
  have h_e_maps_to_r : ∀ f ∈ P.R, E f ∈ P.R := fun f hf =>
    ((h_one_le_pow_5 k F P _ (E.restrictScalars ℤ) 0 hz (corollary_Q E)).1.mpr
      (by simp [he_apply])) f hf
  have hinv : P.upper_tail_sup 0 (Φ.D P.frame_K_of_other_place)⁻¹ := by
    rw [← h_poly_comb_prop]
    exact (hR k F P _).mp (h_e_maps_to_r x hxR)
  have h1 := hDz.resolve_left hD0
  have h2 := hinv.resolve_left (inv_ne_zero hD0)
  rw [P.valuation_inv_negates hM hD0] at h2
  omega

end bounded_height_framework.reduced_basis_valuation
