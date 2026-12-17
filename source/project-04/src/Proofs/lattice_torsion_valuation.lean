module
public import Proofs.residue_field_map_props
public import Proofs.lattice_functional_eq
public import Proofs.weierstrass_torsion_curve
public import Proofs.weierstrass_lattice_scaling
public import Proofs.height_one_spectrum_2
public import Proofs.eisenstein_series_identities
public import Proofs.eisenstein_j_invariant
public import Proofs.lattice_coset_index

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma linear_independence_of_one_and_tau {τ : ℍ} {m n : ℤ} (h : (m : ℂ) + n * τ = 0) :
    m = 0 ∧ n = 0 := by
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, coe_im,
    coe_re, zero_mul, add_zero, zero_add, Complex.zero_im, mul_eq_zero] at hasFDeriv_im_of_hasDerivAt
  have hn : n = 0 := by
    rcases hasFDeriv_im_of_hasDerivAt with h' | h'
    · exact_mod_cast h'
    · exact absurd h' τ.im_pos.ne'
  subst hn
  exact ⟨by simpa using h, rfl⟩

private lemma lattice_scaling_preserves_coset_representatives {L Λ L' Λ' : PeriodPair} {s : Finset ℂ} {c : ℂ}
    (hc : c ≠ 0) (hL : ∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice)
    (hΛ : ∀ z, z ∈ Λ'.lattice ↔ c * z ∈ Λ.lattice) (hs : lattice_coset_representatives L Λ s) :
    lattice_coset_representatives L' Λ' (s.image (c⁻¹ * ·)) := by
  obtain ⟨hle, hmem, hinj, hcov⟩ := hs
  have hcc : ∀ t : ℂ, c * (c⁻¹ * t) = t := fun t ↦ mul_inv_cancel_left₀ hc t
  refine ⟨fun z hz ↦ (hΛ z).2 (hle ((hL z).1 hz)), ?_, ?_, ?_⟩
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ t ht rfl
    rw [hΛ, hL, hcc]
    exact hmem t ht
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ t ht rfl _ t' ht' rfl h
    rw [hL, mul_sub, hcc, hcc] at h
    rw [hinj t ht t' ht' h]
  · intro z hz
    rcases hcov (c * z) ((hΛ z).1 hz) with h | ⟨t, ht, h⟩
    · exact Or.inl ((hL z).2 h)
    · refine Or.inr ⟨c⁻¹ * t, Finset.mem_image_of_mem _ ht, ?_⟩
      rw [hL, mul_sub, hcc]
      exact h

private lemma torsion_point_in_lattice {p : ℕ} [Fact p.Prime] (τ : ℍ) (a : Fin 2 → ZMod p) :
    (p : ℂ) * combined_index_map p a τ ∈ (period_pair_from_tau τ).lattice := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (p : ℂ) * combined_index_map p a τ = (a 0).val - (a 1).val * τ := by
    rw [combined_index_map]
    field_simp
  rw [e, PeriodPair.mem_lattice]
  refine ⟨(a 0).val, -((a 1).val : ℤ), ?_⟩
  simp only [period_pair_from_tau]
  push_cast
  ring

private lemma torsion_point_injection {p : ℕ} [Fact p.Prime] {τ : ℍ} {a b : Fin 2 → ZMod p}
    (h : combined_index_map p a τ - combined_index_map p b τ ∈ (period_pair_from_tau τ).lattice) : a = b := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
  simp only [period_pair_from_tau, combined_index_map] at hmn
  rw [div_sub_div_same, eq_div_iff hp] at hmn
  have h0 : ((((a 0).val - (b 0).val - p * m : ℤ)) : ℂ) +
      ((((b 1).val - (a 1).val - p * n : ℤ)) : ℂ) * τ = 0 := by
    push_cast
    linear_combination -hmn
  obtain ⟨h₀, h₁⟩ := linear_independence_of_one_and_tau h0
  have complex_sign_to_zmod2 : ∀ x y : ZMod p, ∀ k : ℤ, (x.val : ℤ) - y.val - p * k = 0 → x = y := by
    intro x y k hk
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    have hd : (x.val : ℤ) - y.val = 0 :=
      Int.eq_zero_of_abs_lt_dvd (m := (p : ℤ)) ⟨k, by linarith⟩ (by rw [abs_lt]; constructor <;> omega)
    exact ZMod.val_injective p (by omega)
  funext i
  fin_cases i
  · exact complex_sign_to_zmod2 _ _ m h₀
  · exact (complex_sign_to_zmod2 _ _ n h₁).symm

private lemma torsion_point_not_in_sublattice {p : ℕ} [Fact p.Prime] {τ : ℍ} {Λ : PeriodPair}
    {s : Finset ℂ} (hs : lattice_coset_representatives (period_pair_from_tau τ) Λ s) (hp : Nat.Coprime p (s.card + 1))
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) : combined_index_map p a τ ∉ Λ.lattice := by
  intro h
  have h₁ := lattice_index_multiplication_holds _ _ s hs _ h
  have h₂ := torsion_point_in_lattice τ a
  have hg := Nat.gcd_eq_gcd_ab p (s.card + 1)
  rw [Nat.Coprime.gcd_eq_one hp, Nat.cast_one] at hg
  have hx : combined_index_map p a τ ∈ (period_pair_from_tau τ).lattice := by
    have e : combined_index_map p a τ =
        ((p.gcdA (s.card + 1) : ℤ) : ℂ) * ((p : ℂ) * combined_index_map p a τ) +
          ((p.gcdB (s.card + 1) : ℤ) : ℂ) * (((s.card : ℂ) + 1) * combined_index_map p a τ) := by
      have hg' := congrArg (fun k : ℤ ↦ (k : ℂ)) hg
      push_cast at hg'
      linear_combination combined_index_map p a τ * hg'
    rw [e, ← zsmul_eq_mul, ← zsmul_eq_mul]
    exact add_mem (Submodule.smul_mem _ _ h₂) (Submodule.smul_mem _ _ h₁)
  apply ha
  refine torsion_point_injection (τ := τ) (b := 0) ?_
  simpa [combined_index_map] using hx

section surjective_valuation_structure

variable {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ} {w : HeightOneSpectrum (𝓞 L)}
  {K : Subfield ℂ} {hK : ∀ x : L, ι x ∈ K} {v : Valuation K ℝ≥0}

private lemma valuation_bounded_by_one_under_height_spectrum (group_morphism_eq_of_hom_eq : valuation_from_height_spectrum ι w K hK v) {x : L}
    (hx : 0 ≤ valuation_log_at w x) : v ⟨ι x, hK x⟩ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have e : (⟨ι 0, hK 0⟩ : K) = 0 := Subtype.ext (by simp)
    rw [e, map_zero]
    exact zero_le_one
  · rw [group_morphism_eq_of_hom_eq x hx0]
    exact zpow_le_one_of_nonpos₀ one_le_two (neg_nonpos.2 hx)

private lemma valuation_less_than_one (group_morphism_eq_of_hom_eq : valuation_from_height_spectrum ι w K hK v) {x : L}
    (hx : w.valuation L x < 1) : v ⟨ι x, hK x⟩ < 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have e : (⟨ι 0, hK 0⟩ : K) = 0 := Subtype.ext (by simp)
    rw [e, map_zero]
    exact zero_lt_one
  · rw [group_morphism_eq_of_hom_eq x hx0]
    refine zpow_lt_one_of_neg₀ one_lt_two (neg_lt_zero.2 ?_)
    unfold valuation_log_at
    rw [neg_pos, ← WithZero.log_one]
    exact (WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 hx0) one_ne_zero).2 hx

private lemma valuation_of_integer_is_one (group_morphism_eq_of_hom_eq : valuation_from_height_spectrum ι w K hK v) {n : ℕ} (quadratic_form_real_part_nonnegativity : n ≠ 0)
    (hn : valuation_log_at w (n : L) = 0) : v (n : K) = 1 := by
  have e : (n : K) = ⟨ι n, hK n⟩ := Subtype.ext (by simp)
  rw [e, group_morphism_eq_of_hom_eq _ (Nat.cast_ne_zero.2 quadratic_form_real_part_nonnegativity), hn, neg_zero, zpow_zero]

end surjective_valuation_structure

theorem lattice_equality_from_congruence {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) {p : ℕ} [Fact p.Prime] (τ : ℍ) (j : L)
    (hj : ι j = modular_j_invariant_ratio τ) (h_nilpotent : 0 ≤ valuation_log_at w j) {Λ₁ Λ₂ : PeriodPair} {s₁ s₂ : Finset ℂ}
    (hs₁ : lattice_coset_representatives (period_pair_from_tau τ) Λ₁ s₁) (hs₂ : lattice_coset_representatives (period_pair_from_tau τ) Λ₂ s₂)
    (hw : valuation_log_at w ((6 * p * (s₁.card + 1) * (s₂.card + 1) : ℕ) : L) = 0)
    (hsize : 24 * (s₁.card + s₂.card + 2) < p ^ 2)
    (h_prime_contains : Nat.Coprime p ((s₁.card + 1) * (s₂.card + 1)))
    (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (h_sober_point_2 : ∀ k v, ι (ξ 0 k v) = normalized_weierstrass_power k Λ₁ (combined_index_map p v τ))
    (term_ozqizf : ∀ k v, ι (ξ 1 k v) = normalized_weierstrass_power k Λ₂ (combined_index_map p v τ))
    (hcong : ∀ k v, v ≠ 0 → w.valuation L (ξ 0 k v - ξ 1 k v) < 1) :
    Λ₁.lattice = Λ₂.lattice := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have hD : discriminant_j_invariant τ = weierstrass_discriminant_valuation_height_bounds_5 (period_pair_from_tau τ) := by
    simp only [discriminant_j_invariant, eisenstein_g2_scaled, eisenstein_g3_scaled, weierstrass_discriminant_valuation_height_bounds_5]
    ring
  have hD0 : weierstrass_discriminant_valuation_height_bounds_5 (period_pair_from_tau τ) ≠ 0 := hD ▸ discriminant_nonzero_valuation_height_bounds_5_3 τ
  obtain ⟨c, h_cost_bound⟩ :=
    IsAlgClosed.exists_pow_nat_eq (weierstrass_discriminant_valuation_height_bounds_5 (period_pair_from_tau τ))⁻¹ (by norm_num : 0 < 12)
  have hc : c ≠ 0 := by
    rintro rfl
    exact inv_ne_zero hD0 (by simpa using h_cost_bound.symm)
  obtain ⟨M, hM, h_card_bound_28, h_last_2, -⟩ := period_pair_scaling_existence (period_pair_from_tau τ) hc
  obtain ⟨h_frobenius_comp, h_lambda1, -, -, -⟩ := period_pair_scaling_existence Λ₁ hc
  obtain ⟨period_pair, def_x, -, -, -⟩ := period_pair_scaling_existence Λ₂ hc
  have continuity_witness := lattice_scaling_preserves_coset_representatives hc hM h_lambda1 hs₁
  have h_summable_f2 := lattice_scaling_preserves_coset_representatives hc hM def_x hs₂
  have hcard : ∀ s : Finset ℂ, (s.image (c⁻¹ * ·)).card = s.card := fun s ↦
    Finset.card_image_of_injective _ (mul_right_injective₀ (inv_ne_zero hc))
  have hΔ : weierstrass_discriminant_valuation_height_bounds_5 M = 1 := by
    have e : weierstrass_discriminant_valuation_height_bounds_5 M = c ^ 12 * weierstrass_discriminant_valuation_height_bounds_5 (period_pair_from_tau τ) := by
      simp only [weierstrass_discriminant_valuation_height_bounds_5, h_card_bound_28, h_last_2]
      ring
    rw [e, h_cost_bound, inv_mul_cancel₀ hD0]
  have left_kernel_of_one_minus_eps : j_invariant_ratio τ = ι j := by rw [hj]; exact j_invariant_two_definitions_agree τ
  have g2_cubed_eq : M.g₂ ^ 3 * 1728 = ι j := by
    rw [← left_kernel_of_one_minus_eps, j_invariant_ratio, hD, eisenstein_g2_scaled, h_card_bound_28]
    have e : (c ^ 4 * (period_pair_from_tau τ).g₂) ^ 3 = c ^ 12 * (period_pair_from_tau τ).g₂ ^ 3 := by ring
    rw [e, h_cost_bound]
    field_simp
    ring
  have h_g3_identity : 27 * M.g₃ ^ 2 * 1728 = ι j - 1728 := by
    have h := hΔ
    rw [weierstrass_discriminant_valuation_height_bounds_5] at h
    linear_combination (-1728) * h + g2_cubed_eq
  have halg : ∀ x : L, IsAlgebraic ℚ (ι x) := fun x ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom ι.toRatAlgHom
  have g2_algebraic : IsAlgebraic ℚ M.g₂ := by
    refine IsAlgebraic.of_pow (n := 3) (by norm_num) ?_
    have e : M.g₂ ^ 3 = ι (j / 1728) := by
      rw [map_div₀, map_ofNat, ← g2_cubed_eq]
      field_simp
    rw [e]
    exact halg _
  have h_is_algebraic_8 : IsAlgebraic ℚ M.g₃ := by
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    have e : M.g₃ ^ 2 = ι ((j - 1728) / (27 * 1728)) := by
      rw [map_div₀, map_sub, map_mul, map_ofNat, map_ofNat, ← h_g3_identity]
      field_simp
    rw [e]
    exact halg _
  obtain ⟨m, m_def⟩ : ∃ m, m = p * (s₁.card + 1) * (s₂.card + 1) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [m_def]
    exact Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hp0) (Nat.succ_pos _)) (Nat.succ_pos _)
  obtain ⟨K, hK, v, group_morphism_eq_of_hom_eq, h_weierstrass_val, weierstrass_subfield, h_bound_product⟩ := algebraic_weierstrass_values_in_subfield ι w M g2_algebraic h_is_algebraic_8 hm0
  have hw' : ∀ x y : ℕ, x * y = 6 * p * (s₁.card + 1) * (s₂.card + 1) → y ≠ 0 →
      valuation_log_at w (x : L) = 0 := by
    intro x y hxy hy
    refine height_one_spectrum_mul_cancel hy ?_
    rw [← Nat.cast_mul, hxy]
    exact hw
  have global_presentation_existence_conjecture_trivial : v 2 = 1 := by
    have h := valuation_of_integer_is_one group_morphism_eq_of_hom_eq (n := 2) (by norm_num)
      (hw' 2 (3 * m) (by rw [m_def]; ring) (by omega))
    simpa using h
  have h_projection_2 : v 3 = 1 := by
    have h := valuation_of_integer_is_one group_morphism_eq_of_hom_eq (n := 3) (by norm_num)
      (hw' 3 (2 * m) (by rw [m_def]; ring) (by omega))
    simpa using h
  have hvm : v (m : K) = 1 :=
    valuation_of_integer_is_one group_morphism_eq_of_hom_eq hm0.ne' (hw' m 6 (by rw [m_def]; ring) (by norm_num))
  have h_weight_bound_3 : v (1728 : K) = 1 := by
    rw [show (1728 : K) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, global_presentation_existence_conjecture_trivial, h_projection_2]
    norm_num
  have val_eq_one_2 : v (27 : K) = 1 := by
    rw [show (27 : K) = 3 ^ 3 by norm_num, map_pow, h_projection_2]
    norm_num
  have h_j_le_integral : v ⟨ι j, hK j⟩ ≤ 1 := valuation_bounded_by_one_under_height_spectrum group_morphism_eq_of_hom_eq h_nilpotent
  have hv₂ : v ⟨M.g₂, h_weierstrass_val⟩ ≤ 1 := by
    have e : (⟨M.g₂, h_weierstrass_val⟩ : K) ^ 3 * 1728 = ⟨ι j, hK j⟩ :=
      Subtype.ext (by push_cast; exact g2_cubed_eq)
    have h := congrArg v e
    rw [map_mul, map_pow, h_weight_bound_3, mul_one] at h
    exact (pow_le_one_iff_of_nonneg zero_le (by norm_num)).1 (h ▸ h_j_le_integral)
  have v_le_one : v ⟨M.g₃, weierstrass_subfield⟩ ≤ 1 := by
    have e : 27 * (⟨M.g₃, weierstrass_subfield⟩ : K) ^ 2 * 1728 = ⟨ι j, hK j⟩ - 1728 :=
      Subtype.ext (by push_cast; exact h_g3_identity)
    have h := congrArg v e
    rw [map_mul, map_mul, map_pow, h_weight_bound_3, val_eq_one_2, one_mul, mul_one] at h
    have hle : v (⟨ι j, hK j⟩ - 1728) ≤ 1 := (v.map_sub _ _).trans (max_le h_j_le_integral h_weight_bound_3.le)
    exact (pow_le_one_iff_of_nonneg zero_le (by norm_num)).1 (h ▸ hle)
  obtain ⟨f, hf⟩ : ∃ f : (Fin 2 → ZMod p) → ℂ, f = fun a ↦ c⁻¹ * combined_index_map p a τ := ⟨_, rfl⟩
  have hcf : ∀ a, c * f a = combined_index_map p a τ := fun a ↦ by
    rw [hf]
    exact mul_inv_cancel_left₀ hc _
  have hfinj : ∀ a b, f a - f b ∈ M.lattice → a = b := by
    intro a b h
    rw [hM, mul_sub, hcf, hcf] at h
    exact torsion_point_injection h
  obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z : Finset ℂ, Z = (Finset.univ.filter (· ≠ (0 : Fin 2 → ZMod p))).image f :=
    ⟨_, rfl⟩
  have z_in_weight_le_submodule : ∀ z ∈ Z, ∃ a, a ≠ 0 ∧ f a = z := by
    intro z hz
    rw [morphism_evaluation_at_points] at hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨a, (Finset.mem_filter.1 ha).2, rfl⟩
  have h_finite_zero_set : Z.card = p ^ 2 - 1 := by
    rw [morphism_evaluation_at_points, Finset.card_image_of_injOn, Finset.filter_ne', Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    intro a _ b _ hab
    exact hfinj a b (by rw [hab, sub_self]; exact M.lattice.zero_mem)
  have digit_weighted_surjective : ∀ z ∈ Z, (m : ℂ) * z ∈ M.lattice := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := z_in_weight_le_submodule z hz
    rw [hM, mul_left_comm, hcf]
    have e : (m : ℂ) * combined_index_map p a τ =
        (((s₁.card + 1) * (s₂.card + 1) : ℕ) : ℂ) * ((p : ℂ) * combined_index_map p a τ) := by
      rw [m_def]
      push_cast
      ring
    rw [e, ← nsmul_eq_mul]
    exact nsmul_mem (torsion_point_in_lattice τ a) _
  have h_diff_on_ball_4 : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ M.lattice → z = z' := by
    intro z hz z' hz' h
    obtain ⟨a, -, rfl⟩ := z_in_weight_le_submodule z hz
    obtain ⟨b, -, rfl⟩ := z_in_weight_le_submodule z' hz'
    rw [hfinj a b h]
  have finite_reindex_prop : ∀ z ∈ Z, z ∉ h_frobenius_comp.lattice := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := z_in_weight_le_submodule z hz
    rw [h_lambda1, hcf]
    exact torsion_point_not_in_sublattice hs₁ (Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) h_prime_contains) ha
  have h_decay : ∀ z ∈ Z, z ∉ period_pair.lattice := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := z_in_weight_le_submodule z hz
    rw [def_x, hcf]
    exact torsion_point_not_in_sublattice hs₂ (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) h_prime_contains) ha
  have hZc : 12 * ((s₁.image (c⁻¹ * ·)).card + (s₂.image (c⁻¹ * ·)).card + 1) < Z.card := by
    have h := hsize
    rw [h_finite_zero_set, hcard, hcard]
    generalize p ^ 2 = P at h ⊢
    omega
  have h_valuation_implies_eq : ∀ (k : Fin 3), ∀ z ∈ Z, ∀ (h₁ : normalized_weierstrass_power k h_frobenius_comp z ∈ K)
      (h₂ : normalized_weierstrass_power k period_pair z ∈ K), v (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1 := by
    intro k z hz h₁ h₂
    obtain ⟨a, ha, rfl⟩ := z_in_weight_le_submodule z hz
    have e : (⟨_, h₁⟩ - ⟨_, h₂⟩ : K) = ⟨ι (ξ 0 k a - ξ 1 k a), hK _⟩ := by
      apply Subtype.ext
      show normalized_weierstrass_power k h_frobenius_comp (f a) - normalized_weierstrass_power k period_pair (f a) = ι (ξ 0 k a - ξ 1 k a)
      rw [weierstrass_scaled_lattice k hc h_lambda1, weierstrass_scaled_lattice k hc def_x, hcf, ← h_sober_point_2, ← term_ozqizf, map_sub]
    rw [e]
    exact valuation_less_than_one group_morphism_eq_of_hom_eq (hcong k a ha)
  obtain ⟨k, _, a, c', d, e, l, he, hl, two_pow_k_bound, fiber_product_construction, ha, hcd, degree_bound_eq_3⟩ :=
    main_comparison_theorem_j_invariant_torsion M K v global_presentation_existence_conjecture_trivial h_projection_2 h_weierstrass_val weierstrass_subfield hv₂ v_le_one hΔ hm0 hvm h_bound_product continuity_witness h_summable_f2
      (by rw [hcard, m_def]; exact ⟨p * (s₂.card + 1), by ring⟩)
      (by rw [hcard, m_def]; exact ⟨p * (s₁.card + 1), by ring⟩) Z digit_weighted_surjective finite_reindex_prop h_decay h_diff_on_ball_4 hZc h_valuation_implies_eq
  have heq := lattice_equality_from_functional_equation continuity_witness h_summable_f2 he hl two_pow_k_bound fiber_product_construction ha hcd degree_bound_eq_3
  have h₁ : ∀ z, z ∈ Λ₁.lattice ↔ c⁻¹ * z ∈ h_frobenius_comp.lattice := fun z ↦ by
    rw [h_lambda1, mul_inv_cancel_left₀ hc]
  have h₂ : ∀ z, z ∈ Λ₂.lattice ↔ c⁻¹ * z ∈ period_pair.lattice := fun z ↦ by
    rw [def_x, mul_inv_cancel_left₀ hc]
  ext z
  rw [h₁, h₂, heq]

end valuation_height_bounds_4.entropy_structure
