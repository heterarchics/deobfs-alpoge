module
public import Proofs.derivation_extension_bounds
public import Proofs.valuation_size_props
public import Proofs.padic_norm_ultraproduct

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds.valuation_approximation
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.main_implication_framework bounded_height_framework.V.main_implication_framework.aeval_ring_hom_localization bounded_height_framework.V.adelic_transcendence_setup derivation_logarithmic_matrix
open bounded_height_framework.V.adelic_transcendence_setup.main_assembly_and_implication_chain.modular_action_structure (abs_or_padic_absolute_value abs_or_padic_apply)

namespace pair_nonvanishing_indexed_family

section Size
variable {τ K : Type} [CommRing K] {y : τ → K}

theorem approximation_monotone_in_degree_approximation_ring_operations {x : K} {g g' : ℕ} (h : g ≤ g') (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩

theorem succ_at_zero [Nontrivial K] {g : ℕ} (hg : 1 ≤ g) : bounded_dependence_with_constant g y (0 : K) := by
  refine ⟨X none, X_ne_zero _, ⟨?_, ?_⟩, ?_⟩
  · rw [totalDegree_X]
    exact hg
  · simpa [support_X] using Nat.one_le_two_pow
  · simp

theorem interpolation_ring_hom_equiv {L : Type} [CommRing L] (f : K →+* L) (hf : Function.Injective f) {g : ℕ} {x : K} :
    bounded_dependence_with_constant g (f ∘ y) (f x) ↔ bounded_dependence_with_constant g y x := by
  have h_sum_elim_eq : (fun o : Option τ => o.elim (f x) (f ∘ y)) = fun o => f.toIntAlgHom (o.elim x y) := by
    funext o
    cases o <;> rfl
  unfold bounded_dependence_with_constant has_small_degree_annihilator
  rw [h_sum_elim_eq]
  refine exists_congr fun H => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [← comp_aeval_apply]
  exact ⟨fun h => hf ((show f _ = 0 from h).trans (map_zero f).symm), fun h => by rw [h, map_zero]⟩

end Size

section Point
variable {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F)

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, hx, hy, z.A.mul_mem hx hy, dite_true]
  rw [← map_mul]
  rfl

theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations : z.val 1 = 1 := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.one_mem, dite_true]
  rw [show (⟨1, z.A.one_mem⟩ : z.A) = 1 from rfl, map_one]

theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations : z.val 0 = 0 := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.zero_mem, dite_true]
  rw [show (⟨0, z.A.zero_mem⟩ : z.A) = 0 from rfl, map_zero]

theorem rel_inv_eq_inv_val {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, inv_zero]
  · have h := valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hx'
    rw [mul_inv_cancel₀ h0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations] at h
    exact eq_inv_of_mul_eq_one_right h.symm

theorem val_ne_zero_2 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := by
  intro h
  have h1 := valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hx'
  rw [mul_inv_cancel₀ h0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations, h, zero_mul] at h1
  exact one_ne_zero h1

theorem valuation_map_div {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) : z.val (x / y) = z.val x / z.val y := by
  rw [div_eq_mul_inv, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hy', rel_inv_eq_inv_val z hy hy', div_eq_mul_inv]

end Point

section theory_with_continuous_lub

theorem p_adic_valuation_is_nonarchimedean (q : Nat.Primes) : IsNonarchimedean (abs_or_padic_absolute_value (some q)) := by
  intro x y
  have := Fact.mk q.2
  simp only [abs_or_padic_apply, weighted_norm_adelic_transcendence_setup, Option.elim]
  have h := padicNorm.nonarchimedean (p := q) (q := x) (r := y)
  rw [le_max_iff] at h ⊢
  rcases h with h | h
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr (by exact_mod_cast h)

theorem norm_one_le_scaled_power {N : ℕ} (hN : 0 < N) (w : Option Nat.Primes) : 1 ≤ (N : ℝ) * weighted_norm_adelic_transcendence_setup w N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  cases w with
  | none =>
    simp only [weighted_norm_adelic_transcendence_setup, Option.elim, Rat.cast_natCast, Nat.abs_cast]
    nlinarith
  | some q =>
    have := Fact.mk q.2
    simp only [weighted_norm_adelic_transcendence_setup, Option.elim]
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hN.ne'), padicValRat.of_nat, zpow_neg, zpow_natCast]
    have hd : (q : ℕ) ^ padicValNat q N ≤ N := Nat.le_of_dvd hN pow_padicValNat_dvd
    have hpos : (0 : ℝ) < ((q : ℕ) : ℝ) ^ padicValNat q N := by
      have : (0 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.pos
      positivity
    push_cast
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
    exact_mod_cast hd

theorem eq_one_below_prime {q : Nat.Primes} {N : ℕ} (hN : 0 < N) (hq : N < q) : weighted_norm_adelic_transcendence_setup (some q) N = 1 := by
  have := Fact.mk q.2
  simp only [weighted_norm_adelic_transcendence_setup, Option.elim]
  rw [(padicNorm.nat_eq_one_iff N).2 (fun h => absurd (Nat.le_of_dvd hN h) (not_le.2 hq)), Rat.cast_one]

end theory_with_continuous_lub

section nonvanishing_index_type_height_bound_algebraic_independence
variable {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {s : ℕ} {ξ : Fin s → K}
  {D : Fin s → Derivation ℚ K K}

theorem derivation_expansion_via_transcendence_basis_valuation_approximation_basic (ext : derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (hξ : IsTranscendenceBasis κ ξ) (hD : dual_derivations_property κ D ξ) {L : Type}
    [Field L] [CharZero L] [Algebra K L] (d : Derivation ℚ K L) (hd : ∀ x ∈ κ, d x = 0) (y : K) :
    d y = ∑ j, d (ξ j) / algebraMap K L (ξ j) * algebraMap K L (D j y) := by
  have xi_ne_zero : ∀ j, ξ j ≠ 0 := hξ.1.ne_zero
  have norm_sum_pos : ∀ j k, D j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    have h := hD.2 j k
    split_ifs at h ⊢ with hjk
    · exact (div_eq_one_iff_eq (xi_ne_zero k)).1 h
    · exact (div_eq_zero_iff.1 h).resolve_right (xi_ne_zero k)
  have h_sum_eval : ∀ (f : Fin s → Derivation ℚ K L) (y : K), (∑ j, f j) y = ∑ j, f j y := fun f y => by
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have happ : ∀ y, (d - ∑ j, (d (ξ j) / algebraMap K L (ξ j)) • (Algebra.linearMap K L).compDer (D j)) y =
      d y - ∑ j, d (ξ j) / algebraMap K L (ξ j) * algebraMap K L (D j y) := fun y => by
    rw [Derivation.sub_apply, h_sum_eval]
    rfl
  have h0 := ext K κ L (Fin s) ξ hξ
    (d - ∑ j, (d (ξ j) / algebraMap K L (ξ j)) • (Algebra.linearMap K L).compDer (D j)) ?_ ?_
  · have h1 := happ y
    rw [h0, Derivation.zero_apply] at h1
    exact sub_eq_zero.1 h1.symm
  · intro x hx
    rw [happ, hd x hx]
    simp [hD.1 _ x hx]
  · intro k
    rw [happ]
    simp only [norm_sum_pos, apply_ite, map_zero, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [div_mul_cancel₀ _ ((map_ne_zero _).2 (xi_ne_zero k)), sub_self]

theorem wronskian_determinant_expansion (ext : derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (hξ : IsTranscendenceBasis κ ξ) (hD : dual_derivations_property κ D ξ) {L : Type}
    [Field L] [CharZero L] [Algebra K L] {b : ℕ} (Δ : Fin b → Derivation ℚ K L) (hΔ : ∀ a, ∀ x ∈ κ, Δ a x = 0)
    (u : Fin b → K) :
    (Matrix.of fun a i => Δ a (u i) / algebraMap K L (u i)).det =
      ∑ B : Fin b → Fin s, (∏ a, Δ a (ξ (B a)) / algebraMap K L (ξ (B a))) *
        algebraMap K L (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B) u) := by
  let P : Matrix (Fin b) (Fin s) L := Matrix.of fun a j => Δ a (ξ j) / algebraMap K L (ξ j)
  let C : Matrix (Fin s) (Fin b) L := Matrix.of fun j i => algebraMap K L (D j (u i) / u i)
  have h_transpose_commute : P * C = Matrix.of fun a i => Δ a (u i) / algebraMap K L (u i) := by
    ext a i
    simp only [Matrix.mul_apply, Matrix.of_apply, P, C, map_div₀]
    rw [derivation_expansion_via_transcendence_basis_valuation_approximation_basic κ ext hξ hD (Δ a) (hΔ a) (u i), Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_div_assoc]
  rw [← h_transpose_commute, matrix_product_det_expansion_valuation_size_multiplicative]
  refine Finset.sum_congr rfl fun B _ => ?_
  congr 1
  simp only [wronskian_determinant_diophantine_approximation_framework_2_2]
  rw [RingHom.map_det]
  congr 1

theorem valuation_wronskian_nonzero_existence (ext : derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (hξ : IsTranscendenceBasis κ ξ) (hD : dual_derivations_property κ D ξ)
    (O : ValuationSubring (AlgebraicClosure K)) {b : ℕ} (τ : Fin b → K) (g_nonzero_tau : ∀ i, τ i ≠ 0) (S : Fin b → Prop)
    (D'' : Fin b → Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K))
    (hκ : ∀ a, ∀ x ∈ κ, D'' a (algebraMap K _ x) = 0)
    (hτ : ∀ a i, D'' a (algebraMap K _ (τ i)) = if a = i then algebraMap K _ (τ i) else 0)
    (hL : ∀ a j, valuation_condition_on_derivation O (S a) (D'' a) (algebraMap K _ (ξ j))) :
    (∃ B : Fin b → Fin s, 1 ≤ O.valuation (algebraMap K _ (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B) τ))) ∧
      ∀ a₀, S a₀ → (∀ j, O.valuation (algebraMap K _ (ξ j)) = 1) →
        ∃ B : Fin b → Fin s, 1 < O.valuation (algebraMap K _ (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B) τ)) := by
  let Δ : Fin b → Derivation ℚ K (AlgebraicClosure K) := fun a => Derivation.compAlgebraMap K (D'' a)
  have hΔ : ∀ a y, Δ a y = D'' a (algebraMap K _ y) := fun _ _ => rfl
  have hsum := wronskian_determinant_expansion κ ext hξ hD Δ (fun a x hx => by rw [hΔ]; exact hκ a x hx) τ
  have house_one_le_one_house_function_and_theta_polynomials : (Matrix.of fun a i => Δ a (τ i) / algebraMap K (AlgebraicClosure K) (τ i)) = 1 := by
    ext a i
    rw [Matrix.of_apply, hΔ, hτ, Matrix.one_apply]
    split_ifs with h
    · exact div_self ((map_ne_zero _).2 (g_nonzero_tau i))
    · exact zero_div _
  rw [house_one_le_one_house_function_and_theta_polynomials, Matrix.det_one] at hsum
  refine ⟨?_, fun a₀ ha₀ hunit => ?_⟩
  · exact valuation_sum_one_coefficient_bound O.valuation Finset.univ _ _
      (fun B => by rw [map_prod]; exact Finset.prod_le_one fun a _ => (hL a (B a)).1) hsum.symm
  · exact valuation_sum_one_strict_coefficient_bound O.valuation Finset.univ _ _ (fun B => by
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀)]
      exact (mul_le_of_le_one_right' (Finset.prod_le_one fun a _ => (hL a (B a)).1)).trans_lt
        ((hL a₀ (B a₀)).2 ha₀ (hunit _))) hsum.symm

end nonvanishing_index_type_height_bound_algebraic_independence

end pair_nonvanishing_indexed_family

end bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds.valuation_approximation
