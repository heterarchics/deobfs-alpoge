module
public import Proofs.period_point_j_invariant

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix Real Filter Topology Polynomial
open scoped MatrixGroups Classical

namespace modular_forms_core.A
noncomputable section
variable {O : ValuationSubring ℂ} {N : ℕ} [Fact (1 < N)]

theorem n_nonzero : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_one.trans Fact.out).ne'
theorem teichmuller_ring_element_in_O {z : ℂ} (h : z ∈ iterate_bound_arithmetic.teichmuller_ring N) : z ∈ O := by
  refine (Subring.closure_le (t := O.toSubring)).2 ?_ h
  rintro _ rfl
  refine root_of_power_in_ring_of_integers (n := N) (zero_lt_one.trans Fact.out).ne' ?_
  rw [← AddChar.map_nsmul_eq_pow]
  simp
theorem inverse_decomposition (h : (6 * N : ℂ)⁻¹ ∈ O) : (2 : ℂ)⁻¹ ∈ O ∧ (3 : ℂ)⁻¹ ∈ O ∧ (N : ℂ)⁻¹ ∈ O := by
  have := n_nonzero (N := N)
  refine ⟨?_, ?_, ?_⟩
  · convert mul_mem (natCast_mem O (3 * N)) h using 1; push_cast; field_simp; norm_num
  · convert mul_mem (natCast_mem O (2 * N)) h using 1; push_cast; field_simp; norm_num
  · convert mul_mem (natCast_mem O 6) h using 1; push_cast; field_simp
theorem homomorphism_construction (h : (6 * N : ℂ)⁻¹ ∈ O) {a : Fin 2 → ZMod N} (ha : a ≠ 0) : Hom O N 1 (·.x N a) := by
  have := n_nonzero (N := N)
  have : (π : ℂ) ≠ 0 := by simp
  refine ⟨_, integral_q_expansion_gives_modular_function ((iterate_bound_arithmetic.power_series_identity_mod_p N a ha).qexpansion_smul ((2 * π) ^ 2)⁻¹) fun n => ?_, funext fun P => ?_⟩
  · convert neg_mem (mul_mem (mul_mem (inverse_decomposition h).1 h) (teichmuller_ring_element_in_O (iterate_bound_arithmetic.twelve_p_times_coeff_in_ring N a ha n))) using 1
    simp only [PowerSeries.coeff_C_mul]; field_simp; ring
  · simp only [dual_pair_separation.x, Pi.mul_apply, pow_one, q_factor]; field_simp

theorem small_truncation_span {β : Type} (Φ : SL(2, ℤ) → β) (h : ∀ g g', modular_action_on_zmodn_vectors (N := N) g = modular_action_on_zmodn_vectors g' → Φ g = Φ g')
    (T : SL(2, ℤ) → β → β) (e : ∀ g k, T k (Φ g) = Φ (g * k)) :
    ∃ s : Finset β, (∀ x, x ∈ s ↔ ∃ g, Φ g = x) ∧ ∀ k, Set.BijOn (T k) s s := by
  have f : (Set.range Φ).Finite := (Set.finite_range (Φ ∘ Function.invFun (modular_action_on_zmodn_vectors (N := N)))).subset (by
    rintro _ ⟨g, rfl⟩; exact ⟨modular_action_on_zmodn_vectors g, h _ _ (Function.invFun_eq ⟨g, rfl⟩)⟩)
  refine ⟨f.toFinset, fun x => f.mem_toFinset, fun k => ?_⟩
  rw [f.coe_toFinset]
  refine (f.surjOn_iff_bijOn_of_mapsTo (by rintro _ ⟨g, rfl⟩; exact ⟨_, (e g k).symm⟩)).1 ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨_, ⟨g * k⁻¹, rfl⟩, by rw [e, inv_mul_cancel_right]⟩
theorem ev_finset_prod {ι : Type} (s : Finset ι) (F : ι → dual_pair_separation → ℂ) (P : dual_pair_separation) (n : ℕ) :
    (∏ i ∈ s, (X + C (F i))).coeff n P = (∏ i ∈ s, (X + C (F i P))).coeff n := by
  have := coeff_map (p := ∏ i ∈ s, (X + C (F i))) (Pi.evalRingHom (fun _ => ℂ) P) n
  simpa [Polynomial.map_prod] using this.symm
theorem phi_one_P_in_ring (Φ : SL(2, ℤ) → dual_pair_separation → ℂ) (h : ∀ g g', modular_action_on_zmodn_vectors (N := N) g = modular_action_on_zmodn_vectors g' → Φ g = Φ g')
    (e : ∀ g k P, Φ g (base_tag_true k P) = Φ (g * k) P) (m : ∀ g, Φ g ∈ is_adic_power_series_pair O N) {P : dual_pair_separation} (c : P.c₄ ∈ O) : Φ 1 P ∈ O := by
  obtain ⟨s, s1, s2⟩ := small_truncation_span Φ h (fun k F => F ∘ base_tag_true k) fun g k => funext (e g k)
  refine neg_mem_iff.1 (monic_poly_root_in_ring_of_integers (q := ∏ F ∈ s, (X + C (F P))) (monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _)
    (fun n => ?_) (by rw [eval_prod]; exact Finset.prod_eq_zero ((s1 _).2 ⟨1, rfl⟩) (by simp)))
  obtain ⟨H, hH⟩ := modular_form_is_polynomial_in_j (Hom.eval_exponential_tensor (O := O) (N := N) (k := 0) (by
    simpa using Hom.coeff (k := 0) (s := s) (F := fun F => F) (fun F hF => ⟨F, by
      obtain ⟨g, rfl⟩ := (s1 F).1 hF; exact m g, by simp⟩) n)) fun k P => by
    rw [ev_finset_prod, ev_finset_prod]
    exact congrArg (coeff · n) (Finset.prod_nbij _ (s2 k).1 (s2 k).2.1 (s2 k).2.2 fun _ _ => rfl)
  rw [← ev_finset_prod s fun F => F, hH, j_invariant_cubed_equals_c4, show P.c₄ ^ 3 = algebraMap O ℂ (⟨_, c⟩ ^ 3) from rfl, aeval_algebraMap_apply]
  exact Subtype.prop _
theorem x_function_in_ring (h : (6 * N : ℂ)⁻¹ ∈ O) {P : dual_pair_separation} (c : P.c₄ ∈ O) {a : Fin 2 → ZMod N} (ha : a ≠ 0) : P.x N a ∈ O := by
  have := phi_one_P_in_ring (N := N) (fun g P => P.x N (modular_action_on_zmodn_vectors g a) ^ 6) (fun g g' e => by rw [e])
    (fun g k P => by rw [sl2z_action_compatible_with_x_evaluation, modular_action_composition]) (fun g => Hom.eval_exponential_tensor (k := 1) ((homomorphism_construction h (modular_action_preserves_nonzero g ha)).pow 6)) c
  rw [modular_action_identity] at this
  exact root_of_power_in_ring_of_integers (by norm_num) this
theorem x_difference_not_unit (h : (6 * N : ℂ)⁻¹ ∈ O) {P : dual_pair_separation} (c : P.c₄ ∈ O) {a b : Fin 2 → ZMod N} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a ≠ b) (h2 : a ≠ -b) : P.x N a - P.x N b ∉ O.nonunits := by
  have W := iterate_bound_arithmetic.main_result_valuation_height_bounds_5_2 symmetric_function_factorization_holds j_invariant_six_properties_conjunction.1 N
  have := phi_one_P_in_ring (N := N) (fun g P => (P.x N (modular_action_on_zmodn_vectors g a) - P.x N (modular_action_on_zmodn_vectors g b))⁻¹ ^ 12) (fun g g' e => by rw [e])
    (fun g k P => by rw [sl2z_action_compatible_with_x_evaluation, sl2z_action_compatible_with_x_evaluation, modular_action_composition, modular_action_composition]) (fun g => by
      obtain ⟨-, m, A, β, β', exponential_size_bound, -, product_le_exponential⟩ := W _ _ (modular_action_preserves_nonzero g ha) (modular_action_preserves_nonzero g hb) ((modular_action_injective g).ne h1)
        fun e => h2 (modular_action_injective g (e.trans (mulVec_neg _ _).symm))
      convert mul_mem (constant_modular_form (pow_mem (inverse_decomposition h).2.2 m)) (modular_form_composition product_le_exponential fun n => teichmuller_ring_element_in_O (exponential_size_bound n).2) using 1
      funext P
      have := n_nonzero (N := N)
      simp only [Pi.mul_apply, eta_quotient_ratio, dual_pair_separation.x, ← P.abbrev_polynomial_in_X, ← sub_div, inv_div, div_pow, inv_pow, div_div_eq_mul_div]
      rw [← mul_div_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ this), ← pow_mul]) c
  simp only [modular_action_identity] at this
  rw [O.mem_nonunits_iff_or, not_or, not_not]
  exact ⟨by rw [dual_pair_separation.x, dual_pair_separation.x, ← sub_div]; exact div_ne_zero (sub_ne_zero.2 ((W a b ha hb h1 h2).1 _)) (denominator_nonzero_modular_units_actions P),
    root_of_power_in_ring_of_integers (by norm_num) this⟩

theorem algebra_eval_extension : separates_points_by_algebra_maps := fun O N P hN h c a ha => by
  have : Fact (1 < N) := ⟨hN⟩
  exact ⟨x_function_in_ring h c ha, fun b hb k => not_not.1 fun n => x_difference_not_unit h c ha hb (not_or.1 n).1 (not_or.1 n).2 k⟩

def nonzero_c4_c6 (P : dual_pair_separation) : Prop := P.c₄ ≠ 0 ∧ P.c₆ ≠ 0
variable (O) in
def band_bounded_set (θ : dual_pair_separation → ℂ) : Subring (dual_pair_separation → ℂ) := Subring.closure {F | (∃ c ∈ O, F = fun _ => c) ∨ F = dual_pair_separation.c₄ ∨ F = dual_pair_separation.c₆ ∨ F = θ}
variable {θ : dual_pair_separation → ℂ}
theorem constant_function_in_subring_modular_units_actions {c : ℂ} (h : c ∈ O) : (fun _ => c) ∈ band_bounded_set O θ := Subring.subset_closure (.inl ⟨c, h, rfl⟩)
theorem c4_in_subring_modular_units_actions : dual_pair_separation.c₄ ∈ band_bounded_set O θ := Subring.subset_closure (.inr (.inl rfl))
theorem c6_in_subring : dual_pair_separation.c₆ ∈ band_bounded_set O θ := Subring.subset_closure (.inr (.inr (.inl rfl)))
theorem theta_in_subring : θ ∈ band_bounded_set O θ := Subring.subset_closure (.inr (.inr (.inr rfl)))
theorem subring_zero_leq_subring_theta : band_bounded_set O 0 ≤ band_bounded_set O θ := Subring.closure_le.2 (by
  rintro _ (⟨c, h, rfl⟩ | rfl | rfl | rfl); exacts [constant_function_in_subring_modular_units_actions h, c4_in_subring_modular_units_actions, c6_in_subring, zero_mem _])
theorem invariant_hom_is_polynomial_in_subring {k : ℕ} {F : dual_pair_separation → ℂ} (h : Hom O N k F) (inv : ∀ g P, F (base_tag_true g P) = F P) :
    ∃ R ∈ band_bounded_set O 0, ∀ P, nonzero_c4_c6 P → F P = R P := by
  obtain ⟨a, a', b, b', n, e1, e2, e⟩ : ∃ a a' b b' n, a + a' = 2 ∧ b + b' = 1 ∧ k + 2 * (a + 1) + 3 * (b + 1) = 6 * n :=
    ⟨(k + 2) % 3, 2 - (k + 2) % 3, (k + 1) % 2, 1 - (k + 1) % 2,
      (k + 2 * ((k + 2) % 3 + 1) + 3 * ((k + 1) % 2 + 1)) / 6, by omega, by omega, by omega⟩
  obtain ⟨H, hH⟩ := modular_form_is_polynomial_in_j (Hom.eval_exponential_tensor (e ▸ (h.mul (c4_is_hom_weight_2.pow (a + 1))).mul (c6_is_hom_weight_3.pow (b + 1))))
    fun g P => by simp only [Pi.mul_apply, Pi.pow_apply, inv, sl2z_action_preserves_c4, sl2z_action_preserves_c6]
  simp only [Pi.mul_apply, Pi.pow_apply] at hH
  have scaling_factor_existence : ∀ (H : O[X]) (r : O), aeval (r : ℂ) H = 0 → X - C r ∣ H := fun H r e => dvd_iff_isRoot.2
    (Subtype.ext ((aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) r H).symm.trans e))
  have pt : ∀ z, ∃ P : dual_pair_separation, modular_j_invariant_ratio P.τ = z := fun z =>
    let ⟨τ, h⟩ := j_invariant_six_properties_conjunction.1.1 z; let ⟨P, e⟩ := every_tau_is_a_period_point τ; ⟨P, e ▸ h⟩
  obtain ⟨H, rfl⟩ := scaling_factor_existence H 0 (by
    obtain ⟨P, e⟩ := pt 0
    have := hH P
    rw [e, pow_eq_zero_iff (n := 3) (by norm_num) |>.1 ((j_invariant_cubed_equals_c4 P).symm.trans e)] at this
    simpa using this.symm)
  obtain ⟨H, rfl⟩ := scaling_factor_existence H 1728 (by
    obtain ⟨P, e⟩ := pt 1728
    have := hH P
    rw [e, pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((j_invariant_shifted_equals_c6_sq P).symm.trans (sub_eq_zero.2 e))] at this
    change aeval (1728 : ℂ) H = 0
    simpa using this.symm)
  refine ⟨dual_pair_separation.c₄ ^ a' * dual_pair_separation.c₆ ^ b' * ∑ i ∈ Finset.range (H.natDegree + 1), (fun _ => (H.coeff i : ℂ)) * (dual_pair_separation.c₄ ^ 3) ^ i,
    mul_mem (mul_mem (pow_mem c4_in_subring_modular_units_actions _) (pow_mem c6_in_subring _))
      (sum_mem fun i _ => mul_mem (constant_function_in_subring_modular_units_actions (H.coeff i).2) (pow_mem (pow_mem c4_in_subring_modular_units_actions _) _)), fun P g => ?_⟩
  have := hH P
  simp only [map_mul, map_sub, aeval_X, map_zero, sub_zero, map_ofNat] at this
  rw [j_invariant_shifted_equals_c6_sq, j_invariant_cubed_equals_c4, aeval_eq_sum_range] at this
  refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (a + 1) g.1) (pow_ne_zero (b + 1) g.2)) ?_
  rw [← mul_assoc, this]
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_apply]
  rw [show P.c₆ ^ 2 = P.c₆ ^ b' * P.c₆ ^ (b + 1) by rw [← pow_add]; congr 1; omega]
  nth_rw 1 [show P.c₄ ^ 3 = P.c₄ ^ a' * P.c₄ ^ (a + 1) by rw [← pow_add]; congr 1; omega]
  simp only [Algebra.smul_def, ValuationSubring.algebraMap_apply]
  ring

theorem product_expansion_and_difference_formula {β : Type} [DecidableEq β] {s : Finset β} {T : SL(2, ℤ) → β → β} (hT : ∀ k, Set.BijOn (T k) s s) (t : β → dual_pair_separation → ℂ)
    (t1 : ∀ x ∈ s, Hom O N 1 (t x)) (t2 : ∀ k x P, t x (base_tag_true k P) = t (T k x) P) {x₀ : β} (h0 : x₀ ∈ s) :
    (∃ (n : ℕ) (R : ℕ → dual_pair_separation → ℂ), (∀ i, R i ∈ band_bounded_set O 0) ∧ ∀ P, nonzero_c4_c6 P → ∀ z,
      ∏ x ∈ s, (z + t x P) = ∑ i ∈ Finset.range n, R i P * z ^ i) ∧
    ∀ r : β → dual_pair_separation → ℂ, (∀ x ∈ s, r x ∈ is_adic_power_series_pair O N) → (∀ k x P, r x (base_tag_true k P) = r (T k x) P) →
      ∃ S ∈ band_bounded_set O (t x₀), ∀ P, nonzero_c4_c6 P → S P = r x₀ P * ∏ x ∈ s.erase x₀, (-t x₀ P + t x P) := by
  have key : ∀ q : (dual_pair_separation → ℂ)[X], (∀ i, ∃ R ∈ band_bounded_set O 0, ∀ P, nonzero_c4_c6 P → q.coeff i P = R P) →
      ∃ (n : ℕ) (R : ℕ → dual_pair_separation → ℂ), (∀ i, R i ∈ band_bounded_set O 0) ∧ ∀ P, nonzero_c4_c6 P → ∀ z,
        (q.map (Pi.evalRingHom (fun _ => ℂ) P)).eval z = ∑ i ∈ Finset.range n, R i P * z ^ i := fun q h => by
    choose R a b using h
    exact ⟨_, R, a, fun P g z => by
      rw [eval_map, eval₂_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => by rw [← b i P g]; rfl⟩
  constructor
  · simpa [Polynomial.map_prod, eval_prod] using key _ fun i => invariant_hom_is_polynomial_in_subring (Hom.coeff t1 i) fun k P => by
      rw [ev_finset_prod, ev_finset_prod]
      exact congrArg (coeff · i) (Finset.prod_nbij _ (hT k).1 (hT k).2.1 (hT k).2.2 fun _ _ => by rw [t2])
  intro r r1 r2
  obtain ⟨n, R, a, b⟩ := key (∑ x ∈ s, C (r x) * ∏ y ∈ s.erase x, (X + C (t y))) fun i => by
    simp only [finsetSum_coeff, coeff_C_mul]
    refine invariant_hom_is_polynomial_in_subring (k := 0 + 1 * (s.card - 1 - i)) (Hom.eval_finset_sum_valuation_height_bounds_5 fun x hx => Hom.mul ⟨_, r1 x hx, by simp⟩
      (Finset.card_erase_of_mem hx ▸ Hom.coeff (fun y hy => t1 y (Finset.mem_of_mem_erase hy)) i)) fun k P => ?_
    simp only [Finset.sum_apply, Pi.mul_apply, ev_finset_prod, r2, t2]
    refine Finset.sum_nbij _ (hT k).1 (hT k).2.1 (hT k).2.2 fun x hx => ?_
    rw [← Finset.prod_image (f := fun y => X + C (t y P)) ((hT k).2.1.mono (Finset.erase_subset x s))]
    congr 4
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_erase, Finset.coe_erase,
      (hT k).2.1.image_sdiff_subset (Set.singleton_subset_iff.2 hx), (hT k).image_eq, Set.image_singleton]
  refine ⟨∑ i ∈ Finset.range n, R i * (-t x₀) ^ i, sum_mem fun i _ => mul_mem (subring_zero_leq_subring_theta (a i))
    (pow_mem (neg_mem theta_in_subring) _), fun P g => ?_⟩
  have := b P g (-t x₀ P)
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_add, map_X, map_C,
    eval_finsetSum, eval_mul, eval_prod, eval_add, eval_X, eval_C, Pi.evalRingHom_apply] at this
  rw [Finset.sum_eq_single_of_mem x₀ h0 fun x _ ne => mul_eq_zero_of_right _
    (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨ne.symm, h0⟩) (neg_add_cancel _))] at this
  simpa using this.symm
end
end modular_forms_core.A
