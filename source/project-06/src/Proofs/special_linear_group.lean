module
public import Proofs.det_bilinear_upper_half
public import Proofs.fourier_coefficient_vanishing

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace modular_forms_core.weighted_finsupp_sum_def
noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def matroid_isomorphism : Subgroup (mat2_zmod_p p ≃ₗ[ZMod p] mat2_zmod_p p) where
  carrier := {κ | ∀ X, (κ X).det = X.det}
  mul_mem' := fun {a b} ha hb X => (ha (b X)).trans (hb X)
  one_mem' := fun _ => rfl
  inv_mem' := fun {a} ha X => by
    have := ha (a.symm X)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm

instance : Fintype (matroid_isomorphism p) :=
  haveI : Finite (mat2_zmod_p p ≃ₗ[ZMod p] mat2_zmod_p p) := Finite.of_injective _ DFunLike.coe_injective
  Fintype.ofFinite _

def sub_of_unit (κ : matroid_isomorphism p) (U : Sub p) : Sub p := U.map (κ.1 : mat2_zmod_p p →ₗ[ZMod p] mat2_zmod_p p)

theorem det_preserving_property (κ : matroid_isomorphism p) (X : mat2_zmod_p p) : (κ.1 X).det = X.det := κ.2 X

theorem bilinear_form_preserved (κ : matroid_isomorphism p) (X Y : mat2_zmod_p p) : matrix_trace_product_adjugate (κ.1 X) (κ.1 Y) = matrix_trace_product_adjugate X Y := by
  rw [det_sub_formula, det_sub_formula, ← map_add, det_preserving_property, det_preserving_property, det_preserving_property]

theorem mem_mapped_submodule_iff_modular_form_fourier_parity (κ : matroid_isomorphism p) (U : Sub p) (X : mat2_zmod_p p) : κ.1 X ∈ sub_of_unit κ U ↔ X ∈ U := by
  simp [sub_of_unit]

theorem orthogonality_preserved_under_equiv (κ : matroid_isomorphism p) (U : Sub p) (X : mat2_zmod_p p) : is_orthogonal_family (sub_of_unit κ U) (κ.1 X) ↔ is_orthogonal_family U X := by
  refine ⟨fun h Y hY => ?_, fun h Y hY => ?_⟩
  · rw [← bilinear_form_preserved κ]
    exact h _ ((mem_mapped_submodule_iff_modular_form_fourier_parity κ U Y).2 hY)
  · obtain ⟨Z, rfl⟩ := κ.1.surjective Y
    rw [bilinear_form_preserved]
    exact h _ ((mem_mapped_submodule_iff_modular_form_fourier_parity κ U Z).1 hY)

theorem finrank_preserved_under_equiv (κ : matroid_isomorphism p) (U : Sub p) : finrank (ZMod p) (sub_of_unit κ U) = finrank (ZMod p) U :=
  LinearEquiv.finrank_map_eq _ _

theorem support_mul_anti_mul (κ σ : matroid_isomorphism p) (U : Sub p) : sub_of_unit (κ * σ) U = sub_of_unit κ (sub_of_unit σ U) := by
  ext X
  obtain ⟨Z, rfl⟩ := (κ * σ).1.surjective X
  rw [mem_mapped_submodule_iff_modular_form_fourier_parity]
  change _ ↔ κ.1 (σ.1 Z) ∈ _
  rw [mem_mapped_submodule_iff_modular_form_fourier_parity, mem_mapped_submodule_iff_modular_form_fourier_parity]

theorem sum_reindex_by_group_action {R : Type*} [AddCommMonoid R] (σ : matroid_isomorphism p) (f : Sub p → mat2_zmod_p p → R) (U : Sub p) (X : mat2_zmod_p p) :
    ∑ κ : matroid_isomorphism p, f (sub_of_unit κ (sub_of_unit σ U)) (κ.1 (σ.1 X)) = ∑ κ : matroid_isomorphism p, f (sub_of_unit κ U) (κ.1 X) := by
  rw [← Equiv.sum_comp (Equiv.mulRight σ) fun κ : matroid_isomorphism p => f (sub_of_unit κ U) (κ.1 X)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← support_mul_anti_mul]
  rfl

theorem det_preserving_injective_map_is_group_element (f : mat2_zmod_p p →ₗ[ZMod p] mat2_zmod_p p) (hinj : Function.Injective f)
    (hf : ∀ X, (f X).det = X.det) : ∃ σ : matroid_isomorphism p, (∀ X, σ.1 X = f X) ∧ ∀ U, sub_of_unit σ U = U.map f :=
  ⟨⟨LinearEquiv.ofInjectiveEndo f hinj, hf⟩, fun _ => rfl, fun _ => rfl⟩

theorem det_product_one_gives_group_element {g h : mat2_zmod_p p} (hgh : g.det * h.det = 1) :
    ∃ σ : matroid_isomorphism p, (∀ X, σ.1 X = g * X * h) ∧ ∀ U, sub_of_unit σ U = map_scalar_mult g h U := by
  have hg : IsUnit g := (isUnit_iff_isUnit_det g).2 (IsUnit.of_mul_eq_one _ hgh)
  have hh : IsUnit h := (isUnit_iff_isUnit_det h).2 (IsUnit.of_mul_eq_one_right _ hgh)
  refine det_preserving_injective_map_is_group_element (LinearMap.mulLeftRight (ZMod p) (g, h))
    (fun X Y e => hg.mul_left_cancel (hh.mul_right_cancel e)) fun X => ?_
  rw [LinearMap.mulLeftRight_apply, det_mul, det_mul]
  linear_combination X.det * hgh

theorem adjugate_is_group_action : ∃ σ : matroid_isomorphism p, ∀ X, σ.1 X = X.adjugate := by
  have hinv : Function.Involutive fun X : mat2_zmod_p p => X.adjugate := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  obtain ⟨σ, h, -⟩ := det_preserving_injective_map_is_group_element (p := p) ⟨⟨fun X => X.adjugate, fun X Y => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]⟩, fun k X => by simp [adjugate_smul]⟩
    hinv.injective fun X => by simp [det_adjugate]
  exact ⟨σ, h⟩

theorem hassum_shift_index_valuation_height_bounds_5_2 {a : ℤ → ℂ} {q s : ℂ} (hq : q ≠ 0) {M : ℕ} (B : ℕ)
    (ha : ∀ m : ℤ, m < -(M : ℤ) → a m = 0) :
    HasSum (fun n : ℕ => a ((n : ℤ) - (M + B : ℕ)) * q ^ n) (q ^ (M + B) * s) ↔
      HasSum (fun n : ℕ => a ((n : ℤ) - M) * q ^ n) (q ^ M * s) := by
  have hz : ∑ i ∈ Finset.range B, a ((i : ℤ) - (M + B : ℕ)) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [ha _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  rw [← hasSum_nat_add_iff' B, hz, sub_zero, ← hasSum_mul_left_iff (pow_ne_zero B hq)
    (f := fun n : ℕ => a ((n : ℤ) - M) * q ^ n)]
  have e : (fun n : ℕ => a (((n + B : ℕ) : ℤ) - (M + B : ℕ)) * q ^ (n + B)) =
      fun n : ℕ => q ^ B * (a ((n : ℤ) - M) * q ^ n) := by
    funext n
    rw [show ((n + B : ℕ) : ℤ) - (M + B : ℕ) = (n : ℤ) - M by push_cast; ring, pow_add]
    ring
  rw [e, show q ^ (M + B) * s = q ^ B * (q ^ M * s) by ring]

theorem modular_form_coefficient_vanishing {F : mat2_zmod_p p → ℍ → ℂ} {A M : ℕ} {c : ℤ → mat2_zmod_p p → ℂ} (h : coefficient_structure_def F A c)
    (hM : ∀ (m : ℤ) X, m < -(M : ℤ) → c m X = 0) : coefficient_structure_def F M c := by
  intro X
  obtain ⟨⟨hd, hs⟩, ideal_restriction_norm_bound, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m => hM m X, hcong⟩
  have hq : Function.Periodic.qParam (p : ℝ) τ ≠ 0 := Complex.exp_ne_zero _
  have h1 := (hassum_shift_index_valuation_height_bounds_5_2 (a := fun m => c m X) hq M ideal_restriction_norm_bound).2 (hs τ)
  rw [Nat.add_comm] at h1
  exact (hassum_shift_index_valuation_height_bounds_5_2 (a := fun m => c m X) hq A fun m => hM m X).1 h1

theorem loc_finite_support {i M : ℕ} {a b : ℕ → ℚ} (h0 : ∀ m, M < m → a m = 0 ∧ b m = 0)
    (h : ∀ U : Sub p, finrank (ZMod p) U = i → ∃ F P, rational_weak_modular_form F ∧ negative_index_coefficient_relation F P ∧
      ∀ (m : ℕ) X, (m : ZMod p) = X.det →
        P (m, X) = (if X ∈ U then a m else 0) + if is_orthogonal_family U X then b m else 0) :
    ∃ (d : ℕ) (F : Sub p → mat2_zmod_p p → ℍ → ℂ) (z : Sub p → ℤ → mat2_zmod_p p → ℤ), 0 < d ∧
      ∀ U : Sub p, finrank (ZMod p) U = i → coefficient_structure_def (F U) M (fun m X => z U m X / d) ∧
        (∀ X τ, F U X (ModularGroup.S • τ) = fourier_transform_on_matrices (fun Y => F U Y τ) X) ∧
        ∀ (m : ℕ) X, (m : ZMod p) = X.det → (z U (-(m : ℤ)) X : ℝ) =
          d * ((if X ∈ U then (a m : ℝ) else 0) + if is_orthogonal_family U X then (b m : ℝ) else 0) := by
  have : Finite (Sub p) := Finite.of_injective _ SetLike.coe_injective
  have : Fintype (Sub p) := Fintype.ofFinite _
  have h' : ∀ U : Sub p, ∃ (d : ℕ) (F : mat2_zmod_p p → ℍ → ℂ) (z : ℤ → mat2_zmod_p p → ℤ), 0 < d ∧
      (finrank (ZMod p) U = i → coefficient_structure_def F M (fun m X => z m X / d) ∧
        (∀ X τ, F X (ModularGroup.S • τ) = fourier_transform_on_matrices (fun Y => F Y τ) X) ∧
        ∀ (m : ℕ) X, (m : ZMod p) = X.det → (z (-(m : ℤ)) X : ℝ) =
          d * ((if X ∈ U then (a m : ℝ) else 0) + if is_orthogonal_family U X then (b m : ℝ) else 0)) := fun U => by
    by_cases hU : finrank (ZMod p) U = i
    swap
    · exact ⟨1, 0, 0, one_pos, fun h => absurd h hU⟩
    obtain ⟨F, P, ⟨⟨-, hS⟩, A, d, c, hd, hc, hq⟩, ⟨A', c', hc', next_witness⟩, hP⟩ := h U hU
    obtain rfl := hc.coefficient_function_unique hc'
    choose z hz using hq
    obtain rfl : c = fun m X => (z m X : ℂ) / d := by funext m X; exact hz m X
    refine ⟨d, F, z, hd, fun _ => ⟨modular_form_coefficient_vanishing hc fun m X hm => ?_, hS, fun m X hX => ?_⟩⟩
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
      by_cases hX : (n : ZMod p) = X.det
      · have := next_witness n X
        rw [hP n X hX, (h0 n (by omega)).1, (h0 n (by omega)).2] at this
        simpa using this
      · exact (hc X).2.2 _ (by simpa using hX)
    · have h1 := next_witness m X
      have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      rw [hP m X hX, div_eq_iff hd', mul_comm] at h1
      apply Complex.ofReal_injective
      rw [Complex.ofReal_intCast, h1]
      split_ifs <;> simp
  choose d F z hd hF using h'
  refine ⟨∏ U, d U, F, fun U m X => (∏ V ∈ Finset.univ.erase U, d V : ℕ) * z U m X,
    Finset.prod_pos fun U _ => hd U, fun U hU => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF U hU
  have hpos : 0 < ∏ V ∈ Finset.univ.erase U, d V := Finset.prod_pos fun V _ => hd V
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ U)]
  beta_reduce
  generalize ∏ V ∈ Finset.univ.erase U, d V = e at hpos ⊢
  refine ⟨?_, h2, fun m X hX => ?_⟩
  · convert h1 using 3 with m X
    push_cast
    exact mul_div_mul_left _ _ (by exact_mod_cast hpos.ne')
  · push_cast
    rw [h3 m X hX, mul_assoc]

theorem sum_over_orbit_modular_form_bound {i y M d : ℕ} {a b : ℕ → ℚ} (ha : a 0 = 1) (hb : b 0 = y / p ^ (4 - i))
    (hab : ∀ m, 0 < m → m ≤ M → (q_coeff_base y m / 2 ≤ a m ∧ a m ≤ 2 * q_coeff_base y m) ∧
      q_coeff_weighted p i y m / 2 ≤ b m ∧ b m ≤ 2 * q_coeff_weighted p i y m)
    {F : Sub p → mat2_zmod_p p → ℍ → ℂ} {z : Sub p → ℤ → mat2_zmod_p p → ℤ} (hd : 0 < d)
    (h : ∀ U : Sub p, finrank (ZMod p) U = i → coefficient_structure_def (F U) M (fun m X => z U m X / d) ∧
      (∀ X τ, F U X (ModularGroup.S • τ) = fourier_transform_on_matrices (fun Y => F U Y τ) X) ∧
      ∀ (m : ℕ) X, (m : ZMod p) = X.det → (z U (-(m : ℤ)) X : ℝ) =
        d * ((if X ∈ U then (a m : ℝ) else 0) + if is_orthogonal_family U X then (b m : ℝ) else 0))
    {U : Sub p} (hU : finrank (ZMod p) U = i) :
    fourier_coefficient_structure i y (2 * p * d * Fintype.card (matroid_isomorphism p)) M
      (fun U m X => (2 * p : ℤ) * ∑ κ : matroid_isomorphism p, z (sub_of_unit κ U) m (κ.1 X))
      (fun U X τ => 2 * p * d * ∑ κ : matroid_isomorphism p, F (sub_of_unit κ U) (κ.1 X) τ) U := by
  have hκ := fun κ : matroid_isomorphism p => h (sub_of_unit κ U) ((finrank_preserved_under_equiv κ U).trans hU)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have norm_nonneg_z : ∀ n : ℤ, (n : ℂ) / d = 0 → n = 0 := fun n hn => by simpa [hd.ne'] using hn
  have complex_sign_to_zmod2 : ∀ (m : ℕ) X, (m : ZMod p) = X.det →
      (((2 * p : ℤ) * ∑ κ : matroid_isomorphism p, z (sub_of_unit κ U) (-(m : ℤ)) (κ.1 X) : ℤ) : ℝ) =
        (2 * p * d * Fintype.card (matroid_isomorphism p) : ℕ) *
          ((if X ∈ U then (a m : ℝ) else 0) + if is_orthogonal_family U X then (b m : ℝ) else 0) := fun m X hX => by
    push_cast
    rw [Finset.sum_congr rfl fun κ _ => (hκ κ).2.2 m (κ.1 X) (by rwa [det_preserving_property])]
    simp only [mem_mapped_submodule_iff_modular_form_fourier_parity, orthogonality_preserved_under_equiv, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    ring
  refine ⟨fun X => ⟨?_, fun τ => ?_⟩, fun X τ => ?_, fun m X => dvd_mul_right _ _,
    fun m X hm => ?_, fun m X hm => ?_, fun X hX h_log_height_nonneg_3 => ?_, fun m X hm hmM hX => ?_,
    fun g h hgh m X => ?_, fun U' hU' m X => ?_⟩
  · refine mdifferentiable_const.mul ?_
    have := MDifferentiable.sum (t := Finset.univ) fun κ _ => ((hκ κ).1 (κ.1 X)).1.1
    convert this using 1
    ext τ
    simp
  · have := (hasSum_sum (s := Finset.univ) fun κ _ => ((hκ κ).1 (κ.1 X)).1.2 τ).mul_left (2 * p * d : ℂ)
    convert this using 1
    · funext n
      push_cast
      simp only [← Finset.sum_mul, ← Finset.sum_div]
      field_simp
    · rw [← Finset.mul_sum]
      ring
  · have e : ∀ κ : matroid_isomorphism p, F (sub_of_unit κ U) (κ.1 X) (ModularGroup.S • τ) =
        ∑ Y, ((p : ℂ) ^ 2)⁻¹ * (ZMod.stdAddChar (matrix_trace_product_adjugate X Y) * F (sub_of_unit κ U) (κ.1 Y) τ) := fun κ => by
      rw [(hκ κ).2.1, fourier_transform_on_matrices, ← Equiv.sum_comp κ.1.toEquiv, Finset.mul_sum]
      simp only [LinearEquiv.coe_toEquiv, bilinear_form_preserved]
    simp only [e]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun κ _ => ?_
    ring
  · rw [Finset.sum_eq_zero fun κ _ => norm_nonneg_z _ (((hκ κ).1 (κ.1 X)).2.1 m hm), mul_zero]
  · rw [Finset.sum_eq_zero fun κ _ => norm_nonneg_z _ (((hκ κ).1 (κ.1 X)).2.2 m (by rwa [det_preserving_property])), mul_zero]
  · have := complex_sign_to_zmod2 0 X (by simp [hX])
    rw [Nat.cast_zero, neg_zero] at this
    rw [this, ha, hb]
    simp [wt]
  · rw [complex_sign_to_zmod2 m X hX]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hab m hm hmM
    generalize (2 * p * d * Fintype.card (matroid_isomorphism p) : ℕ) = N
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    have e : wt i y U X m = (if X ∈ U then q_coeff_base y m else 0) + if is_orthogonal_family U X then q_coeff_weighted p i y m else 0 := rfl
    rw [e, mul_div_assoc, mul_comm (2 : ℝ), mul_assoc]
    constructor <;> refine mul_le_mul_of_nonneg_left ?_ hN <;> split_ifs <;> linarith
  · obtain ⟨σ, h1, h2⟩ := det_product_one_gives_group_element hgh
    rw [← h1, ← h2, sum_reindex_by_group_action σ fun V Y => z V m Y]
  · obtain ⟨σ, h1⟩ := adjugate_is_group_action (p := p)
    obtain rfl : U' = sub_of_unit σ U := by
      ext Y
      obtain ⟨Z, rfl⟩ := σ.1.surjective Y
      rw [mem_mapped_submodule_iff_modular_form_fourier_parity, h1, hU']
    rw [← h1, sum_reindex_by_group_action σ fun V Y => z V m Y]

end
end modular_forms_core.weighted_finsupp_sum_def
