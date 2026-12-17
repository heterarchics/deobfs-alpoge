module
public import Proofs.witt_kahler_derivation

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.heights_valuations_kahler

open Finset

namespace valuation_set_properties

section approximation_condition_weighted_triple_approximation

variable {R M : Type} [CommRing R] [Algebra ℚ R] (S : normed_valuation_structure R M)

theorem valuation_set_monotone_valuation_set_properties {a : R} {α α' : M → ℤ} {ρ ρ' : ℝ} (h : a ∈ S.V α ρ) (hα : α = α') (hρ : ρ ≤ ρ') :
    a ∈ S.V α' ρ' :=
  hα ▸ S.mono α ρ ρ' hρ h

theorem pow_mem_f_zero {a : R} (h : a ∈ S.V 0 0) (m : ℕ) : a ^ m ∈ S.V 0 0 := by
  induction m with
  | zero => simpa using S.one_mem
  | succ m ih => simpa [pow_succ] using S.mul_mem 0 0 0 0 _ _ ih h

end approximation_condition_weighted_triple_approximation

section Poly

variable {A M J : Type} [CommRing A] [Algebra ℚ A] {S : normed_valuation_structure A M} {wt : J → M → ℤ}
  {S' : normed_valuation_structure (MvPolynomial J A) M}

theorem const_coeff_in_valuation_set (hS' : ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ) {x : A} {α : M → ℤ} {ρ : ℝ}
    (h : x ∈ S.V α ρ) : MvPolynomial.C x ∈ S'.V α ρ := by
  classical
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_C]
  split_ifs with hβ
  · subst hβ
    simpa using h
  · exact zero_mem _

theorem variable_j_in_valuation (hS' : ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ) (j : J) :
    MvPolynomial.X j ∈ S'.V (-wt j) 0 := by
  classical
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_X]
  split_ifs with hβ
  · subst hβ
    simpa using S.one_mem
  · exact zero_mem _

end Poly

section Series

variable {A M : Type} [CommRing A] [Algebra ℚ A] {S : normed_valuation_structure A M} {s : ℕ}
  {S' : normed_valuation_structure (PowerSeries A) M}

theorem constant_series_in_valuation (hS' : ∀ α ρ f, f ∈ S'.V α ρ ↔ S.witt_vector_bounded_forms s f α ρ) {x : A} {α : M → ℤ} {ρ : ℝ}
    (h : x ∈ S.V α ρ) : PowerSeries.C x ∈ S'.V α ρ := by
  rw [hS']
  intro m
  rw [PowerSeries.coeff_C]
  split_ifs with hm
  · subst hm
    simpa using h
  · exact zero_mem _

theorem unit_map_preserves_valuation (hS' : ∀ α ρ f, f ∈ S'.V α ρ ↔ S.witt_vector_bounded_forms s f α ρ) {a : A} (h : a ∈ S.V 0 0) :
    exponential_power_series_heights_valuations_kahler a ∈ S'.V 0 0 := by
  rw [hS']
  intro m
  rw [exponential_power_series_heights_valuations_kahler, PowerSeries.coeff_mk]
  exact S.mono _ _ _ (by positivity) (Submodule.smul_mem _ _ (pow_mem_f_zero S h m))

theorem unit_map_constant_coeff_one (a : A) : PowerSeries.constantCoeff (exponential_power_series_heights_valuations_kahler a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, exponential_power_series_heights_valuations_kahler, PowerSeries.coeff_mk]
  simp

end Series

section delta_function_structure

variable {B ι J : Type} [CommRing B] [Fintype ι] [DecidableEq ι] [Fintype J]

theorem divisibility_of_det_difference (x : B) (Z Z' : Matrix ι ι B) (h : ∀ a b, x ∣ Z a b - Z' a b) : x ∣ Z.det - Z'.det := by
  have e : ∀ y z : B, x ∣ y - z ↔
      Ideal.Quotient.mk (Ideal.span {x}) y = Ideal.Quotient.mk (Ideal.span {x}) z := fun y z => by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [e, RingHom.map_det, RingHom.map_det]
  congr 1
  ext a b
  exact (e _ _).1 (h a b)

theorem det_divisibility_with_perturbation (x θ κ : B) (γ δ : J → ℕ → B) (W : J → ℕ → Matrix ι ι B) (n : ℕ)
    (h : ∀ l, ∀ j < n, x ∣ θ * γ l j - κ * δ l j) :
    x ∣ θ ^ Fintype.card ι * (κ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, γ l j • W l j).det -
      κ ^ Fintype.card ι * (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j).det := by
  rw [← Matrix.det_smul, ← Matrix.det_smul]
  apply divisibility_of_det_difference
  intro a b
  have hsum : ∑ l, ∑ j ∈ range n, (θ * γ l j - κ * δ l j) * W l j a b =
      θ * ∑ l, ∑ j ∈ range n, γ l j * W l j a b - κ * ∑ l, ∑ j ∈ range n, δ l j * W l j a b := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, sub_mul, mul_assoc]
  have h_p_divides : (θ • (κ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, γ l j • W l j)) a b -
      (κ • (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j)) a b =
      ∑ l, ∑ j ∈ range n, (θ * γ l j - κ * δ l j) * W l j a b := by
    rw [hsum]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul]
    ring
  rw [h_p_divides]
  exact Finset.dvd_sum fun l _ => Finset.dvd_sum fun j hj =>
    dvd_mul_of_dvd_left (h l j (Finset.mem_range.1 hj)) _

theorem det_constant_coeff_one (θ : PowerSeries B) (δ : J → ℕ → PowerSeries B)
    (W : J → ℕ → Matrix ι ι (PowerSeries B)) (n : ℕ) (hθ : PowerSeries.constantCoeff θ = 1)
    (hδ : ∀ l, ∀ j < n, PowerSeries.constantCoeff (δ l j) = 0) :
    PowerSeries.constantCoeff (θ • (1 : Matrix ι ι _) + ∑ l, ∑ j ∈ range n, δ l j • W l j).det = 1 := by
  have is_unit_preserved_under_ring_map : (PowerSeries.constantCoeff (R := B)).mapMatrix
      (θ • (1 : Matrix ι ι _) + ∑ l, ∑ j ∈ range n, δ l j • W l j) = 1 := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, map_add, map_mul, map_sum, hθ, one_mul]
    rw [Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun j hj => by
      rw [hδ l j (Finset.mem_range.1 hj), zero_mul], add_zero]
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [RingHom.map_det, is_unit_preserved_under_ring_map, Matrix.det_one]

end delta_function_structure

section Quotient

variable {B : Type} [CommRing B]

theorem cross_divisibility_identity (x : B) {K Θ N₀ h_theta_2 c E₀ cross_div_param T₀ h_t0 f f_var h_delta_3 w_cross_div_term x_param : B} (hK : IsUnit K) (hN : IsUnit N₀)
    (h₁ : x ∣ h_theta_2 * f_var - cross_div_param * h_t0) (h₂ : x ∣ N₀ * h_delta_3 - E₀ * T₀) (h₃ : x ∣ Θ * f_var - K * w_cross_div_term)
    (h₄ : x ∣ Θ * h_delta_3 - K * x_param) (h₅ : h_t0 = f * T₀) (h₆ : h_theta_2 = c * N₀) :
    x ∣ cross_div_param * x_param * f - c * w_cross_div_term * E₀ := by
  set π := Ideal.Quotient.mk (Ideal.span {x})
  have e : ∀ y z : B, x ∣ y - z ↔ π y = π z := fun y z => by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [e] at h₁ h₂ h₃ h₄ ⊢
  have hu : IsUnit (π K * π N₀) := (hK.map π).mul (hN.map π)
  apply_fun π at h₅ h₆
  simp only [map_mul] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  apply hu.mul_left_cancel
  linear_combination (-(π cross_div_param * π f * π N₀)) * h₄ + (π Θ * π cross_div_param * π f) * h₂ - (π Θ * π cross_div_param * π E₀) * h₅ -
    (π Θ * π E₀) * h₁ + (π E₀ * π h_theta_2) * h₃ + (π E₀ * π K * π w_cross_div_term) * h₆

end Quotient

theorem det_mem_integral_subring (h_intro_37 : determinant_filtration_bound) {B M ι J : Type} [CommRing B] [Algebra ℚ B] [Fintype ι] [DecidableEq ι]
    [Fintype J] (S : normed_valuation_structure B M) (θ : B) (δ : J → ℕ → B) (W : J → ℕ → Matrix ι ι B) (n : ℕ) (r : ℝ)
    (wt : J → ℕ → M → ℤ) (hθ : θ ∈ S.V 0 r) (hδ : ∀ l, ∀ j < n, δ l j ∈ S.V (-wt l j) r)
    (hW : ∀ l j a b, W l j a b ∈ S.V (wt l j) 3) :
    (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j).det ∈ S.V 0 (Fintype.card ι * (r + 3)) := by
  have h_p_divides : ∀ a b, (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j) a b ∈ S.V 0 (r + 3) := by
    intro a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine add_mem ?_ (sum_mem fun l _ => sum_mem fun j hj => ?_)
    · have h₁ : (1 : Matrix ι ι B) a b ∈ S.V 0 0 := by
        rw [Matrix.one_apply]
        split_ifs
        · exact S.one_mem
        · exact zero_mem _
      exact valuation_set_monotone_valuation_set_properties S (S.mul_mem _ _ _ _ _ _ hθ h₁) (by simp) (by norm_num)
    · exact valuation_set_monotone_valuation_set_properties S (S.mul_mem _ _ _ _ _ _ (hδ l j (mem_range.1 hj)) (hW l j a b)) (by simp) le_rfl
  have h := h_intro_37 B M S ι _ 0 0 (fun _ => r + 3) 0 fun a b => valuation_set_monotone_valuation_set_properties S (h_p_divides a b) (by simp) (by simp)
  exact valuation_set_monotone_valuation_set_properties S h (by simp) (le_of_eq (by simp; ring))

end valuation_set_properties

open valuation_set_properties in
theorem module_instance : valuation_set_properties := by
  classical
  intro h_intro_54 intro_hypothesis_3 h_intro_37 h_adjoin_norm_bound h_g_intro h_extra_29 hg_intro_var k K _ _ _ _ hK 𝓑 ι M _ _ _ P p
  obtain ⟨Γ, A, W, κ, γ, χ, hB, log_height_division_bound, hsize⟩ := h_intro_54 k K hK 𝓑 ι M P p (Fintype.card 𝓑.witt_polynomial_data_index_type)
  obtain ⟨⟨T, hT, -⟩, -⟩ := intro_hypothesis_3 k K 𝓑 ι P
  have hmul : ∀ x y : P.L, power_series_construction P p (x * y) = power_series_construction P p x * power_series_construction P p y := by
    have h_mem_3 : ∀ x, power_series_construction P p x = PowerSeries.map (MvPolynomial.aeval fun a =>
        ∑ j, MvPolynomial.C (one_point_coords P (.inr (p j)) a) * MvPolynomial.X j).toRingHom (T x) := by
      intro x
      ext m
      simp [power_series_construction, edge_point, PowerSeries.coeff_map, hT]
    intro x y
    rw [h_mem_3, h_mem_3, h_mem_3, map_mul, map_mul]
  have ht : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have hN₀ : characteristic_polynomial_value P 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
    rw [Nat.cast_zero, zero_sub, neg_ne_zero, map_ne_zero]
    exact ht
  have hκ : IsUnit κ := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hB.const]; exact isUnit_one)
  have bdd_above_cond : ∀ l j, PowerSeries.constantCoeff (γ l j) = 0 := by
    intro l j
    obtain ⟨q, hq⟩ := hB.principal 1 l j
    have hT₀ : PowerSeries.constantCoeff
        (exponential_monomial (MvPolynomial.X l : MvPolynomial M P.L) (j + 1 + 0)) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, exponential_monomial, PowerSeries.coeff_monomial]
      simp
    have h := congrArg PowerSeries.constantCoeff hq
    rw [Finset.sum_range_one, map_sub, map_mul, hT₀, mul_zero, sub_zero, map_mul, map_pow,
      PowerSeries.constantCoeff_X, zero_pow one_ne_zero, zero_mul] at h
    exact h
  refine ⟨Γ ∪ (range (Fintype.card 𝓑.witt_polynomial_data_index_type + 1)).image fun e => characteristic_polynomial_value P e / characteristic_polynomial_value P 0, fun η hη => ?_⟩
  set s : ℕ := ⌈8 / η⌉₊ + 1 with hs
  set c : ℝ := 1 + (𝓑.m + 1) * (Fintype.card M * 9 * s + 3) with hc
  refine ⟨⌈4 * c / η⌉₊, fun e he D hD S hS => ?_⟩
  have eq_sum_gamma : valuation_subring_condition_heights_valuations_kahler P p Γ S :=
    ⟨fun g hg => hS.total_cost_group_permutation_cost_bounds g (Finset.mem_union_left _ hg), hS.log_derivatives, hS.diff⟩
  obtain ⟨hA, hW⟩ := hsize S eq_sum_gamma
  obtain ⟨S', hS'⟩ := h_adjoin_norm_bound P.L M S M fun i => Pi.single i 1
  obtain ⟨S'', hS''⟩ := h_g_intro (MvPolynomial M P.L) M S' s
  have hX : ∀ i, MvPolynomial.X i ∈ S'.V (Pi.single i (-1)) 0 := fun i => by
    simpa [Pi.single_neg] using variable_j_in_valuation hS' i
  obtain ⟨θ, δ, hθ₀, hθs, hδ⟩ := h_extra_29 (MvPolynomial M P.L) M S' MvPolynomial.X
    (fun l j i j' => MvPolynomial.C (A l j i j')) κ γ χ 3 s (2 * D) (Nat.succ_pos _) hB hX
    (fun l k i j => const_coeff_in_valuation_set hS' (valuation_set_monotone_valuation_set_properties S (hA l k i j) rfl (by norm_num)))
  have hθ : θ ∈ S''.V 0 (Fintype.card M * 9 * s) :=
    (hS'' _ _ _).2 fun m => valuation_set_monotone_valuation_set_properties S' (hθs m) rfl (le_of_eq (by push_cast; ring))
  have h_comp_witness : ∀ l, ∀ j < 2 * D, δ l j ∈ S''.V (-Pi.single l ((j : ℤ) + 1)) (Fintype.card M * 9 * s) :=
    fun l j hj => (hS'' _ _ _).2 fun m =>
      valuation_set_monotone_valuation_set_properties S' ((hδ l j hj).1 m) (by rw [← Pi.single_neg]) (le_of_eq (by push_cast; ring))
  have hδ₀ : ∀ l, ∀ j < 2 * D, PowerSeries.constantCoeff (δ l j) = 0 := by
    intro l j hj
    obtain ⟨q, hq⟩ := (hδ l j hj).2
    have h := congrArg PowerSeries.constantCoeff hq
    rw [map_sub, map_mul, map_mul, hθ₀, bdd_above_cond, hB.const, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega), zero_mul] at h
    linear_combination -h
  have det_bound_divisibility : ∀ e' ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, (θ • (1 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) _) +
      ∑ l, ∑ j ∈ range (2 * D), δ l j • (W e' l j).map fun a => PowerSeries.C (MvPolynomial.C a)).det ∈
      S''.V 0 ((𝓑.m + 1) * (Fintype.card M * 9 * s + 3)) := fun e' coroot_commutes_with_other_e =>
    valuation_set_monotone_valuation_set_properties S'' (det_mem_integral_subring h_intro_37 S'' θ δ _ (2 * D) _ (fun l j => Pi.single l ((j : ℤ) + 1)) hθ h_comp_witness
      fun l j a b => by simpa using constant_series_in_valuation hS'' (const_coeff_in_valuation_set hS' (hW e' coroot_commutes_with_other_e l j a b))) rfl
      (le_of_eq (by simp))
  have exp_nilpotent_intertiner : ∀ e' : ℕ, exponential_power_series_heights_valuations_kahler (∑ i, MvPolynomial.C (((e' : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹) *
      MvPolynomial.X i) ∈ S''.V 0 0 := by
    intro e'
    refine unit_map_preserves_valuation hS'' (sum_mem fun i _ => ?_)
    have hinv : ((e' : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ ∈ S.V (Pi.single i 1) 0 := by
      have hmem : (e' : P.L) - P.x (.inr (p i)) 𝓑.t ∈ P.sub_2 (insert (.inr (p i)) (Set.range Sum.inl)) :=
        sub_mem (natCast_mem _ e') (IntermediateField.subset_adjoin _ _
          (Set.mem_biUnion (Set.mem_insert _ _) ⟨𝓑.t, rfl⟩))
      have h := neg_mem (hS.log_derivatives i _ hmem)
      rw [map_sub, Derivation.map_natCast, P.pd_diagonal] at h
      simp only [↓reduceIte, 𝓑.det_t_eq_one, map_one] at h
      convert h using 1
      ring
    exact valuation_set_monotone_valuation_set_properties S' (S'.mul_mem _ _ _ _ _ _ (const_coeff_in_valuation_set hS' hinv) (hX i))
      (by rw [← Pi.single_add, add_neg_cancel, Pi.single_zero]) (by norm_num)
  have hφ : characteristic_polynomial_value P e / characteristic_polynomial_value P 0 ∈ S.V 0 1 :=
    hS.total_cost_group_permutation_cost_bounds _ (mem_union_right _ (mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_of_le he))))
  have hP := S''.mul_mem _ _ _ _ _ _ (S''.mul_mem _ _ _ _ _ _ (constant_series_in_valuation hS'' (const_coeff_in_valuation_set hS' hφ))
    (det_bound_divisibility e he)) (exp_nilpotent_intertiner 0)
  have hQ := S''.mul_mem _ _ _ _ _ _ (exp_nilpotent_intertiner e) (det_bound_divisibility 0 (Nat.zero_le _))
  have h_nu_in_lattice : IsUnit (PowerSeries.C (MvPolynomial.C (characteristic_polynomial_value P 0)) : PowerSeries (MvPolynomial M P.L)) :=
    ((isUnit_iff_ne_zero.2 hN₀).map _).map _
  have key := cross_divisibility_identity _ (hκ.pow _) h_nu_in_lattice (log_height_division_bound e (2 * D)) (log_height_division_bound 0 (2 * D))
    (det_divisibility_with_perturbation _ θ κ γ δ _ (2 * D) fun l j hj => (hδ l j hj).2)
    (det_divisibility_with_perturbation _ θ κ γ δ _ (2 * D) fun l j hj => (hδ l j hj).2)
    (by rw [← hmul, div_mul_cancel₀ _ hN₀])
    (by rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hN₀])
  have H := hg_intro_var (MvPolynomial M P.L) M S' s D c _ _ _
    (by rw [map_mul, unit_map_constant_coeff_one, det_constant_coeff_one _ _ _ _ hθ₀ hδ₀, one_mul]) key
    ((hS'' _ _ _).1 (valuation_set_monotone_valuation_set_properties S'' hP (by simp) (le_of_eq (by simp [hc]))))
    ((hS'' _ _ _).1 (valuation_set_monotone_valuation_set_properties S'' hQ (by simp) (by simp [hc])))
  rw [← hS']
  have hH : edge_point (fun i => one_point_coords P (.inr (p i))) (normalized_derivation_polynomial P e D) =
      hankel_determinant (fun m => PowerSeries.coeff m (power_series_construction P p (characteristic_polynomial_value P e / characteristic_polynomial_value P 0))) D := by
    rw [normalized_derivation_polynomial, hankel_determinant, hankel_determinant, edge_point, AlgHom.map_det]
    congr 1
    ext i j
    simp [power_series_construction, edge_point]
  rw [hH]
  refine valuation_set_monotone_valuation_set_properties S' H rfl ?_
  have h_iterate_lower_bound_3 : 8 / η < s := by
    rw [hs]
    push_cast
    linarith [Nat.le_ceil (8 / η)]
  have h_choice_4 : 8 < η * s := by rwa [div_lt_iff₀ hη, mul_comm] at h_iterate_lower_bound_3
  have h_val_lt_one_11 : 4 * c ≤ η * D := by rw [← div_le_iff₀' hη]; exact Nat.ceil_le.1 hD
  have h_sqrt_pos_2 : (0 : ℝ) < s := by positivity
  have h_eventually_2 : (0 : ℝ) ≤ D := by positivity
  have h₁ : 2 * D * c ≤ η * D ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_left h_val_lt_one_11 h_eventually_2]
  have h₂ : 2 * D * (2 * D / s) ≤ η * D ^ 2 / 2 := by
    rw [show (2 : ℝ) * D * (2 * D / s) = 4 * D ^ 2 / s by ring, div_le_iff₀ h_sqrt_pos_2]
    nlinarith [mul_le_mul_of_nonneg_right h_choice_4.le (sq_nonneg (D : ℝ))]
  rw [mul_add]
  linarith

end valuation_height_bounds_4.heights_valuations_kahler
