module
public import Proofs.isotropic_vectors_mod_p

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 Matrix
open scoped MatrixGroups

namespace dot_product_expansions_and_bounds

variable {p : ℕ} [Fact p.Prime]

private def power_of_two_definition (m : ℕ) : ℕ := 2 ^ m

private theorem pow_two_exceeds_145_pow_n (n m : ℕ) (hn : n ≠ 0) (hm : 8 * n ≤ m) : (144 + 1) ^ n < power_of_two_definition m := by
  have h1 : (144 + 1) ^ n < (2 ^ 8) ^ n := Nat.pow_lt_pow_left (by norm_num) hn
  rw [← pow_mul] at h1
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hm)

private theorem prime_large_lower_bounds (m : ℕ) (hm : 2 ^ 147 ≤ m) :
    2 < power_of_two_definition m ∧ 10 ^ 4 ≤ power_of_two_definition m ∧ (144 + 1) ^ 2 ^ 144 < power_of_two_definition m := by
  have one_minus_s_sq : 14 ≤ m := le_trans (by norm_num) hm
  have ideal_restriction_norm_bound : 2 ^ 14 ≤ power_of_two_definition m := Nat.pow_le_pow_right (by norm_num) one_minus_s_sq
  refine ⟨lt_of_lt_of_le (by norm_num) ideal_restriction_norm_bound, le_trans (by norm_num) ideal_restriction_norm_bound, ?_⟩
  exact pow_two_exceeds_145_pow_n (2 ^ 144) m (pow_pos (by norm_num) _).ne' (le_trans (by norm_num) hm)

omit [Fact p.Prime] in
theorem prime_lower_bounds (hp : security_parameter_bound ≤ p) :
    p ≠ 2 ∧ 10 ^ 4 ≤ p ∧ (144 + 1) ^ 2 ^ 144 < p := by
  have hT : security_parameter_bound = power_of_two_definition (2 ^ 160) := rfl
  rw [hT] at hp
  obtain ⟨h2, h4, hR⟩ := prime_large_lower_bounds (2 ^ 160) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  exact ⟨(lt_of_lt_of_le h2 hp).ne', h4.trans hp, lt_of_lt_of_le hR hp⟩

theorem two_ne_zero_in_zmod_p_dot_product_expansions_and_bounds (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  have hle := Nat.le_of_dvd (by norm_num) h'
  have independent_on_Z := (Fact.out : p.Prime).two_le
  omega

theorem dot_product_quadratic_expansion (x₀ u w : Fin 3 → ZMod p) (s t : ZMod p) :
    (x₀ + s • u + t • w) ⬝ᵥ (x₀ + s • u + t • w) =
      x₀ ⬝ᵥ x₀ + 2 * s * (x₀ ⬝ᵥ u) + 2 * t * (x₀ ⬝ᵥ w) + s ^ 2 * (u ⬝ᵥ u)
        + 2 * s * t * (u ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ w) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm u x₀, dotProduct_comm w x₀, dotProduct_comm w u]
  ring

theorem dot_product_linear_expansion (x₀ u w v : Fin 3 → ZMod p) (s t : ZMod p) :
    (x₀ + s • u + t • w) ⬝ᵥ v = x₀ ⬝ᵥ v + s * (u ⬝ᵥ v) + t * (w ⬝ᵥ v) := by
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem exists_nonzero_non_dot_value (hp : 10 ^ 4 ≤ p) (Z : Finset (Fin 3 → ZMod p)) (morphism_evaluation_at_points : Z.card ≤ 200)
    (u : Fin 3 → ZMod p) : ∃ B : ZMod p, B ≠ 0 ∧ ∀ z ∈ Z, z ⬝ᵥ u ≠ B := by
  obtain ⟨B, hB⟩ : ∃ B : ZMod p, B ∉ insert 0 (Z.image fun z => z ⬝ᵥ u) := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (ZMod p)) ⊆ insert 0 (Z.image fun z => z ⬝ᵥ u) :=
      fun B _ => h B
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, ZMod.card] at hcard
    have h_algebraic_indep := (Finset.card_insert_le (0 : ZMod p) (Z.image fun z => z ⬝ᵥ u)).trans
      (Nat.succ_le_succ (Finset.card_image_le.trans morphism_evaluation_at_points))
    omega
  rw [Finset.mem_insert, Finset.mem_image, not_or] at hB
  refine ⟨B, hB.1, fun z hz h_indexed_eq => hB.2 ⟨z, hz, h_indexed_eq⟩⟩

theorem dot_product_surjective (u : Fin 3 → ZMod p) (hu : u ≠ 0) (B : ZMod p) :
    ∃ x₀ : Fin 3 → ZMod p, x₀ ⬝ᵥ u = B := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  refine ⟨(B / u i) • Pi.single i 1, ?_⟩
  rw [smul_dotProduct, single_one_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hi]

def coeff_B_u (B : ZMod p) (u : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) :
    ZMod p :=
  2 * B * (i.1 0 0 / i.1 1 0) - 2 * (i.1 1 0)⁻¹ * (u ⬝ᵥ i.2)

def coeff_w_w (w : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  i.1 0 0 / i.1 1 0 * (w ⬝ᵥ w)

def coeff_x0_w (x₀ w : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  2 * (i.1 0 0 / i.1 1 0) * (x₀ ⬝ᵥ w) - 2 * (i.1 1 0)⁻¹ * (w ⬝ᵥ i.2)

def coeff_x0_x0 (x₀ : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  i.1 0 0 / i.1 1 0 * (x₀ ⬝ᵥ x₀) - 2 * (i.1 1 0)⁻¹ * (x₀ ⬝ᵥ i.2)

theorem quadratic_form_decomposition_dot_product_expansions_and_bounds (g : SL(2, ZMod p)) (x₀ u w v : Fin 3 → ZMod p) (B s t : ZMod p)
    (h_u_le_pow13 : u ⬝ᵥ u = 0) (huw : u ⬝ᵥ w = 0) (hB : x₀ ⬝ᵥ u = B) :
    (g 0 0 * ((x₀ + s • u + t • w) ⬝ᵥ (x₀ + s • u + t • w))
        - 2 * ((x₀ + s • u + t • w) ⬝ᵥ v)) / g 1 0 =
      coeff_x0_x0 x₀ (g, v) + (coeff_B_u B u (g, v) * s + coeff_w_w w (g, v) * t ^ 2
        + coeff_x0_w x₀ w (g, v) * t) := by
  rw [dot_product_quadratic_expansion, dot_product_linear_expansion, h_u_le_pow13, huw, hB]
  simp only [coeff_x0_x0, coeff_B_u, coeff_w_w, coeff_x0_w]
  ring

theorem fiber_card_bound_dot_product_expansions_and_bounds (h_theta_diff_2 : linear_equation_card_bound) (hp2 : p ≠ 2)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (pred_trace : J.trace = 0) (det_bound_divisibility : J.det ≠ 0) (left_kernel_of_one_minus_eps : J 1 0 ≠ 0)
    (s : Finset SL(2, ZMod p)) (hs : s ⊆ stabilizer_orbit_set J) (h_nonzero_action : ∀ g ∈ s, g 1 0 ≠ 0)
    (V : Finset (Fin 3 → ZMod p)) (hV : V.card ≤ 36) (B : ZMod p) (hB : B ≠ 0)
    (u : Fin 3 → ZMod p) (z : ZMod p) :
    ((s ×ˢ V).filter fun i => coeff_B_u B u i = z).card ≤ 144 := by
  have hper : ∀ v ∈ V, (s.filter fun g => coeff_B_u B u (g, v) = z).card ≤ 4 := by
    intro v _
    refine le_trans (Finset.card_le_card ?_)
      (h_theta_diff_2 p hp2 J pred_trace det_bound_divisibility left_kernel_of_one_minus_eps (2 * B) (-(2 * (u ⬝ᵥ v))) z
        (Or.inl (mul_ne_zero (two_ne_zero_in_zmod_p_dot_product_expansions_and_bounds hp2) hB)))
    intro g hg
    rw [Finset.mem_filter] at hg ⊢
    refine ⟨hs hg.1, ?_⟩
    have eval_sum_result := h_nonzero_action g hg.1
    rw [← hg.2]
    simp only [coeff_B_u]
    field_simp
    ring
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  calc ∑ v ∈ V, ∑ g ∈ s, (if coeff_B_u B u (g, v) = z then 1 else 0)
      ≤ ∑ _v ∈ V, 4 := by
        refine Finset.sum_le_sum fun v boolean_component_weight => ?_
        rw [← Finset.card_filter]
        exact hper v boolean_component_weight
    _ ≤ 144 := by
        rw [Finset.sum_const, smul_eq_mul]
        omega

theorem injectivity_of_coefficients (h_norm_uniq : normalized_vector_uniqueness) (hp2 : p ≠ 2)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (pred_trace : J.trace = 0) (det_bound_divisibility : J.det ≠ 0)
    (s : Finset SL(2, ZMod p)) (hs : s ⊆ stabilizer_orbit_set J)
    (hsg : ∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) (V : Finset (Fin 3 → ZMod p)) (ν : ZMod p) (hν : ν ≠ 0)
    (hV : ∀ v ∈ V, v ⬝ᵥ v = ν) (x₀ u w : Fin 3 → ZMod p) (B : ZMod p) (hww : w ⬝ᵥ w ≠ 0)
    (h_trace_zero : ∀ y : Fin 3 → ZMod p, y ⬝ᵥ u = 0 → y ⬝ᵥ w = 0 → ∃ l : ZMod p, y = l • u)
    (h_deformation : ∀ v ∈ V, ∀ v' ∈ V, ∀ a b : ZMod p, u ≠ a • v + b • v') :
    ∀ i ∈ s ×ˢ V, ∀ j ∈ s ×ˢ V, coeff_B_u B u i = coeff_B_u B u j →
      coeff_w_w w i = coeff_w_w w j → coeff_x0_w x₀ w i = coeff_x0_w x₀ w j → i = j := by
  rintro ⟨g, v⟩ hi ⟨g', v'⟩ hj hf ha hb
  rw [Finset.mem_product] at hi hj
  simp only [coeff_B_u, coeff_w_w, coeff_x0_w] at hf ha hb
  have h2 := two_ne_zero_in_zmod_p_dot_product_expansions_and_bounds hp2
  have hα : g 0 0 / g 1 0 = g' 0 0 / g' 1 0 := mul_right_cancel₀ hww ha
  rw [hα] at hf hb
  have hfu : (g 1 0)⁻¹ * (u ⬝ᵥ v) = (g' 1 0)⁻¹ * (u ⬝ᵥ v') := by
    have : 2 * ((g 1 0)⁻¹ * (u ⬝ᵥ v)) = 2 * ((g' 1 0)⁻¹ * (u ⬝ᵥ v')) := by
      linear_combination -hf
    exact mul_left_cancel₀ h2 this
  have hbw : (g 1 0)⁻¹ * (w ⬝ᵥ v) = (g' 1 0)⁻¹ * (w ⬝ᵥ v') := by
    have : 2 * ((g 1 0)⁻¹ * (w ⬝ᵥ v)) = 2 * ((g' 1 0)⁻¹ * (w ⬝ᵥ v')) := by
      linear_combination -hb
    exact mul_left_cancel₀ h2 this
  obtain ⟨l, hl⟩ := h_trace_zero ((g 1 0)⁻¹ • v - (g' 1 0)⁻¹ • v')
    (by rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_comm v, dotProduct_comm v', hfu, sub_self])
    (by rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_comm v, dotProduct_comm v', hbw, sub_self])
  have h_mul_self_sqrt : (g 1 0)⁻¹ • v = (g' 1 0)⁻¹ • v' := by
    by_cases h_last_bound : l = 0
    · rw [h_last_bound, zero_smul, sub_eq_zero] at hl
      exact hl
    · exfalso
      refine h_deformation v hi.2 v' hj.2 (l⁻¹ * (g 1 0)⁻¹) (-(l⁻¹ * (g' 1 0)⁻¹)) ?_
      funext k
      have hk := congrFun hl k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hk ⊢
      field_simp
      linear_combination -hk
  have v_self_nonzero : v ⬝ᵥ v ≠ 0 := by rw [hV v hi.2]; exact hν
  have h_dot_eq : v' ⬝ᵥ v' = v ⬝ᵥ v := by rw [hV v hi.2, hV v' hj.2]
  rcases h_norm_uniq p hp2 J pred_trace det_bound_divisibility g (hs hi.1) g' (hs hj.1) v v' v_self_nonzero h_dot_eq (hsg g hi.1).1
      (hsg g' hj.1).1 hα h_mul_self_sqrt with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
  · rfl
  · exact absurd hj.1 (hsg g hi.1).2

theorem add_char_nonzero_valuation_height_bounds_5 {K : Type} [Field K] (ψ : AddChar (ZMod p) K) (a : ZMod p) : ψ a ≠ 0 := by
  intro h
  have h' := ψ.map_add_eq_mul a (-a)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at h'
  exact one_ne_zero h'

end dot_product_expansions_and_bounds

open dot_product_expansions_and_bounds in
theorem main_result_modular_forms_eisenstein_galois_3 : dot_product_expansions_and_bounds := by
  intro h_theta_diff_2 h_main_4 h_norm_uniq h_impl p _ K _ ψ J s V Z ν c hψ hp pred_trace det_bound_divisibility left_kernel_of_one_minus_eps hs hsne hsg h_cover_4
    h_tsum_eq hν hV morphism_evaluation_at_points hc
  obtain ⟨hp2, nonneg_eight_m0, h_has_fderiv_2⟩ := prime_lower_bounds hp
  obtain ⟨u, w, hu0, h_u_le_pow13, huw, hww, h_trace_zero, h_deformation⟩ := h_main_4 p nonneg_eight_m0 V h_tsum_eq
  obtain ⟨B, hB0, h_omega_bound⟩ := exists_nonzero_non_dot_value nonneg_eight_m0 Z morphism_evaluation_at_points u
  obtain ⟨x₀, hx₀⟩ := dot_product_surjective u hu0 B
  by_contra hcon
  push Not at hcon
  have house_zero_eq_zero_house_function_and_theta_polynomials := h_impl p K ψ (SL(2, ZMod p) × (Fin 3 → ZMod p)) (s ×ˢ V) (coeff_B_u B u)
    (coeff_w_w w) (coeff_x0_w x₀ w) (fun i => c i.1 i.2 * ψ (coeff_x0_x0 x₀ i)) 144 hψ h_has_fderiv_2
    (injectivity_of_coefficients h_norm_uniq hp2 J pred_trace det_bound_divisibility s hs hsg V ν hν hV x₀ u w B hww h_trace_zero h_deformation)
    (fiber_card_bound_dot_product_expansions_and_bounds h_theta_diff_2 hp2 J pred_trace det_bound_divisibility left_kernel_of_one_minus_eps s hs (fun g hg => (hsg g hg).1) V h_tsum_eq B hB0 u)
    (by
      intro σ τ
      have hx : x₀ + σ • u + τ • w ∉ Z := by
        intro h_is_integral_11
        refine h_omega_bound _ h_is_integral_11 ?_
        rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hx₀,
          dotProduct_comm w u, h_u_le_pow13, huw, smul_zero, smul_zero, add_zero, add_zero]
      rw [← hcon _ hx, Finset.sum_product]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun v _ => ?_
      rw [quadratic_form_decomposition_dot_product_expansions_and_bounds g x₀ u w v B σ τ h_u_le_pow13 huw hx₀, ψ.map_add_eq_mul (coeff_x0_x0 x₀ (g, v))]
      dsimp only
      ring)
  obtain ⟨g, hg⟩ := hsne
  obtain ⟨v, boolean_component_weight⟩ := h_cover_4
  have h0 := house_zero_eq_zero_house_function_and_theta_polynomials (g, v) (Finset.mem_product.mpr ⟨hg, boolean_component_weight⟩)
  exact mul_ne_zero (hc g hg v boolean_component_weight) (add_char_nonzero_valuation_height_bounds_5 ψ _) h0

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
