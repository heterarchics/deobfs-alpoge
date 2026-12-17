module
public import Proofs.witt_filtration_graded

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_pole_structure.valuation_filter_properties
open MvPolynomial valuation_weight_filtration bounded_height_framework.height_bound_implications.bounded_pole_structure

theorem valuation_filter_eq_subst {S : Type} [CommRing S] (Ψ : step_function_structure_entropy_decomposition_determinant S) {a : S} {x y : ℤ} (h : a ∈ Ψ.F x) (hxy : x = y) :
    a ∈ Ψ.F y := hxy ▸ h

theorem pow_preserves_graded_component {S : Type} [CommRing S] (Ψ : step_function_structure_entropy_decomposition_determinant S) {a : S} {w : ℤ} (h : a ∈ Ψ.F w) (n : ℕ) :
    a ^ n ∈ Ψ.F (n * w) := by
  induction n with
  | zero => simpa using Ψ.one
  | succ n ih =>
    rw [pow_succ]
    exact valuation_filter_eq_subst Ψ (Ψ.mul ih h) (by push_cast; ring)

theorem valuation_filter_prod {S ι : Type} [CommRing S] (Ψ : step_function_structure_entropy_decomposition_determinant S) (t : Finset ι) (a : ι → S) (w : ι → ℤ)
    (h : ∀ i ∈ t, a i ∈ Ψ.F (w i)) : ∏ i ∈ t, a i ∈ Ψ.F (∑ i ∈ t, w i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using Ψ.one
  | cons i t hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact Ψ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem alg_valuation_pow {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H) {a : R}
    {g : ℕ} (h : a ∈ Φ.F g) (n : ℕ) : a ^ n ∈ Φ.F (n * g) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]
    exact Φ.mul ih h

theorem alg_valuation_unit_decomposition {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H)
    {M M' : R} {g : ℕ} (m_le_m_sq : M * M' = 1) (hM : M ∈ Φ.F g) (hM' : M' ∈ Φ.F g) (N d B : ℕ)
    (h₁ : N ≤ d + B) (h₂ : d ≤ N + B) : ∃ U ∈ Φ.F (g * B), M' ^ N = U * M' ^ d := by
  rcases le_total d N with h | h
  · refine ⟨M' ^ (N - d), Φ.mono ?_ (alg_valuation_pow Φ hM' (N - d)), ?_⟩
    · rw [mul_comm]; exact Nat.mul_le_mul_left g (by omega)
    · rw [← pow_add, Nat.sub_add_cancel h]
  · refine ⟨M ^ (d - N), Φ.mono ?_ (alg_valuation_pow Φ hM (d - N)), ?_⟩
    · rw [mul_comm]; exact Nat.mul_le_mul_left g (by omega)
    · have e : M' ^ d = M' ^ (d - N) * M' ^ N := by rw [← pow_add, Nat.sub_add_cancel h]
      rw [e, ← mul_assoc, ← mul_pow, m_le_m_sq, one_pow, one_mul]

theorem mv_poly_weight_const_pow {R σ τ : Type} [CommRing R] (w : σ → ℕ) (a : R) (b : σ →₀ ℕ) :
    (C (a ^ Finsupp.weight w b) : MvPolynomial τ R) = b.prod fun v e => C (a ^ w v) ^ e := by
  have h : ∀ v, (C (a ^ w v) : MvPolynomial τ R) ^ b v = C (a ^ (b v * w v)) := fun v => by
    rw [← map_pow, ← pow_mul, Nat.mul_comm]
  rw [Finsupp.prod, Finset.prod_congr rfl fun v _ => h v, ← map_prod, Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]

theorem weight_nat_to_int_cast {σ : Type} (w : σ → ℕ) (b : σ →₀ ℕ) :
    (Finsupp.weight w b : ℤ) = ∑ v ∈ b.support, (b v : ℤ) * w v := by
  simp [Finsupp.weight_apply, Finsupp.sum]

variable (p : ℕ)

theorem sum_weight_times_p_pow {s m : ℕ} (r : Fin s → ℤ) (v : Fin s × Fin m) :
    ∑ i, r i * (weight_exponent p i v : ℤ) = r v.1 * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [weight_exponent, mul_ite]

theorem weight_identity_with_powers {s m : ℕ} (α g : ℕ) (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    ∑ v ∈ b.support, (b v : ℤ) * ((α * ((v.2 : ℕ) + 1) - degree_weight_function_witt_verschiebung_filtration g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) =
      α * (Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b : ℤ) - ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (Finsupp.weight (weight_exponent p i) b : ℤ) := by
  simp only [weight_nat_to_int_cast, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [show ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * ((b v : ℤ) * (weight_exponent p i v : ℤ)) =
      (b v : ℤ) * ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (weight_exponent p i v : ℤ) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
    sum_weight_times_p_pow p (fun i => (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ)) v]
  simp only [degree_weight_witt_verschiebung_filtration]
  push_cast
  ring

variable (K : Type) [Field K]

theorem main_valuation_estimate_valuation_filter_properties (hCF : graded_filtration_existence p K) {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m → mv_poly_ring_witt_verschiebung_filtration R s m) (Q : mv_poly_ring_witt_verschiebung_filtration R s m) (m_le_m_sq : M * M' = 1)
    (hM : M ∈ Φ.F g) (hM' : M' ∈ Φ.F g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, graded_coefficient_membership p K Φ g α i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (h_approx_cond_2 : ∀ b ∈ Q.support, bounded_weight_condition_witt_verschiebung_filtration p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.F D) (α : ℕ) (hα : α ≥ 8 * g) :
    graded_coefficient_membership p K Φ g α i₀ ((D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
      ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m)) (up_succ_decomposition_operator_norm_indicator_properties i₀ η M' (l * p ^ m) Q) := by
  obtain ⟨Ψ, hmono, hiff, cf_result, maps_to_approx⟩ := hCF s H m g α R Φ i₀
  refine (hiff _ _).mp ?_
  have h_homogeneous_2 : ∀ v : Fin s × Fin m,
      C (M' ^ weight_exponent p i₀ v) * (if v.1 = i₀ then η v.2 else X v) ∈
        Ψ.F ((α * ((v.2 : ℕ) + 1) - degree_weight_function_witt_verschiebung_filtration g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
    intro v
    by_cases boolean_component_weight : v.1 = i₀
    · have e1 : weight_exponent p i₀ v = p ^ ((v.2 : ℕ) + 1) := by simp [weight_exponent, boolean_component_weight]
      have e2 : degree_weight_function_witt_verschiebung_filtration g i₀ v.1 = 4 * g := by simp         [degree_weight_function_witt_verschiebung_filtration, boolean_component_weight]
      have eval_rename_sum_inr_eq_aeval_map : (if v.1 = i₀ then η v.2 else X v) = η v.2 := by simp [boolean_component_weight]
      rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
      have h := (hiff _ _).mpr (hη α hα v.2)
      exact_mod_cast h
    · have e1 : weight_exponent p i₀ v = 0 := by simp [weight_exponent, boolean_component_weight]
      have eval_rename_sum_inr_eq_aeval_map : (if v.1 = i₀ then η v.2 else X v) = X v := by simp [boolean_component_weight]
      rw [e1, eval_rename_sum_inr_eq_aeval_map, pow_zero, map_one, one_mul]
      exact maps_to_approx v
  unfold up_succ_decomposition_operator_norm_indicator_properties
  rw [Q.as_sum, map_sum, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  obtain ⟨h_scaled_bound_10, hwt, -⟩ := h_approx_cond_2 b hb
  obtain ⟨U, hU, h_decomposition_3⟩ := alg_valuation_unit_decomposition Φ m_le_m_sq hM hM' (l * p ^ m) (Finsupp.weight (weight_exponent p i₀) b) (c * p ^ m)
    (by zify; linarith [(abs_le.mp (h_scaled_bound_10 i₀)).1]) (by zify; linarith [(abs_le.mp (h_scaled_bound_10 i₀)).2])
  have hw := mv_poly_weight_const_pow (τ := Fin s × Fin m) (weight_exponent p i₀) M' b
  have heq : C (M' ^ (l * p ^ m)) *
      aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) (monomial b (Q.coeff b)) =
      C (Q.coeff b) * C U *
        b.prod (fun v e => (C (M' ^ weight_exponent p i₀ v) * (if v.1 = i₀ then η v.2 else X v)) ^ e) := by
    simp only [aeval_monomial, algebraMap_eq, mul_pow, Finsupp.prod_mul, ← hw, h_decomposition_3, map_mul]
    ring
  have hle : (D : ℤ) + ((g * (c * p ^ m) : ℕ) : ℤ) + ∑ v ∈ b.support, (b v : ℤ) *
      ((α * ((v.2 : ℕ) + 1) - degree_weight_function_witt_verschiebung_filtration g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) ≤
      (D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
        ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) := by
    rw [weight_identity_with_powers p α g i₀ b]
    have h1 : (α : ℤ) * (Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b : ℤ) ≤ α * w₀ :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hwt) (by positivity)
    have h2 : ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) ≤
        ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (Finsupp.weight (weight_exponent p i) b : ℤ) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (h_scaled_bound_10 i)).1]) (by positivity)
    push_cast
    linarith
  rw [heq]
  exact hmono hle (Ψ.mul (Ψ.mul (cf_result D _ (hD b)) (cf_result _ U hU))
    (valuation_filter_prod Ψ b.support
      (fun v => (C (M' ^ weight_exponent p i₀ v) * (if v.1 = i₀ then η v.2 else X v)) ^ b v)
      (fun v => (b v : ℤ) * ((α * ((v.2 : ℕ) + 1) - degree_weight_function_witt_verschiebung_filtration g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
      fun v _ => pow_preserves_graded_component Ψ (h_homogeneous_2 v) (b v)))

end bounded_height_framework.height_bound_implications.bounded_pole_structure.valuation_filter_properties

open MvPolynomial valuation_weight_filtration bounded_height_framework.height_bound_implications.bounded_pole_structure in
theorem bounded_height_framework.height_bound_implications.bounded_pole_structure.main_theorem_char_p_2 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    bounded_height_framework.height_bound_implications.bounded_pole_structure.main_implication_prop_witt_verschiebung_filtration p K := by
  intro p _ K _ _ hCF s H m g l c w₀ D R _ _ Φ i₀ M M' η Q m_le_m_sq hM hM' hη h_approx_cond_2 hD
  have key := bounded_height_framework.height_bound_implications.bounded_pole_structure.valuation_filter_properties.main_valuation_estimate_valuation_filter_properties p K hCF Φ i₀ η Q m_le_m_sq hM hM' hη h_approx_cond_2 hD
  refine ⟨fun b hb => ?_, fun y hy b hb => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z : ℤ, Z = (D : ℤ) + g * (c * (p : ℤ) ^ m) -
        ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
        ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (Finsupp.weight (weight_exponent p i) b : ℤ) := ⟨_, rfl⟩
    have hα : 8 * g + Z.toNat + 1 ≥ 8 * g := by omega
    refine (MvPolynomial.mem_support_iff.mp hb) ((key _ hα b).1 ?_)
    have h_le_to_nat : Z ≤ (Z.toNat : ℤ) := Int.self_le_toNat Z
    have hw : (w₀ : ℤ) + 1 ≤ (Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b : ℤ) := by omega
    have H_product_rule : ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * ((w₀ : ℤ) + 1) ≤
        ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * (Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b : ℤ) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    simp only [filtration_graded_exponent]
    push_cast at H_product_rule ⊢
    linarith [Nat.cast_nonneg (α := ℤ) g]
  · refine Φ.mono (Int.toNat_le.mpr ?_) (key (8 * g) le_rfl b).2
    obtain ⟨h_scaled_bound_10, -, exists_lift_with_decomposition⟩ := hb
    have hs : (1 : ℤ) ≤ s := by have := Fin.pos i₀; omega
    have hP : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
    have hg : (0 : ℤ) ≤ g := by positivity
    have hy0 : (0 : ℤ) ≤ y := by positivity
    have h_smul_eq_2 : (c : ℤ) ≤ y := by exact_mod_cast hy
    have hsum : ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (Finsupp.weight (weight_exponent p i) b : ℤ) ≤
        ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
      have hc : ∑ _i : Fin s, (8 * g * ((y + c) * (p : ℤ) ^ m) : ℤ) = s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
        simp
      rw [← hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr0 : (0 : ℤ) ≤ degree_weight_function_witt_verschiebung_filtration g i₀ i := by positivity
      have hr : (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) ≤ 8 * g := by
        unfold degree_weight_function_witt_verschiebung_filtration; split_ifs <;> push_cast <;> linarith
      have hd := (abs_le.mp (h_scaled_bound_10 i)).2
      have h1 := mul_le_mul_of_nonneg_left (show (Finsupp.weight (weight_exponent p i) b : ℤ) - ((l : ℤ) - c) * (p : ℤ) ^ m ≤
        (y + c) * (p : ℤ) ^ m by linarith) hr0
      have h2 := mul_le_mul_of_nonneg_right hr (show (0 : ℤ) ≤ (y + c) * (p : ℤ) ^ m by positivity)
      linarith
    have hW : (w₀ : ℤ) ≤ Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b + y * (p : ℤ) ^ m := by exact_mod_cast exists_lift_with_decomposition
    have e1 := mul_le_mul_of_nonneg_left (show (w₀ : ℤ) - Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ y * (p : ℤ) ^ m by linarith)
      (show (0 : ℤ) ≤ 8 * g by positivity)
    have e2 : (g : ℤ) * (c * (p : ℤ) ^ m) ≤ g * (y * (p : ℤ) ^ m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_smul_eq_2 hP) hg
    have eval_rename_sum_inr_eq_aeval_map : (s : ℤ) * (8 * g * ((y + c) * (p : ℤ) ^ m)) ≤ s * (8 * g * ((y + y) * (p : ℤ) ^ m)) := by
      gcongr
    have bounded_rational_projection_from_linear_map : (g : ℤ) * (y * (p : ℤ) ^ m) * 9 ≤ g * (y * (p : ℤ) ^ m) * 9 * s := by
      have : (0 : ℤ) ≤ g * (y * (p : ℤ) ^ m) * 9 := by positivity
      nlinarith
    simp only [filtration_graded_exponent]
    push_cast at hsum ⊢
    linarith
