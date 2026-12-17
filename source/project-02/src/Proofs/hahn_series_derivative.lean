import Proofs.hahn_series_algebra_map
import Proofs.laurent_pole_approximation

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace main_theorem_56
open HahnSeries (single)

theorem hahn_derivative_coeff_formula_derivative_map_closure (x : ℂ⸨X⸩) (n : ℤ) : (shift_deriv x).coeff n = ((n : ℂ) + 1) * x.coeff (n + 1) := by
  simp [shift_deriv, LaurentSeries.hasseDeriv_coeff, zsmul_eq_mul]

theorem of_power_series_coeff (p : PowerSeries ℂ) (n : ℤ) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff n =
      if 0 ≤ n then PowerSeries.coeff n.toNat p else 0 := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp [HahnSeries.ofPowerSeries_apply_coeff]
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨m, hm⟩
    simp at hm
    omega

theorem derivative_commutes_with_embedding (p : PowerSeries ℂ) :
    shift_deriv (HahnSeries.ofPowerSeries ℤ ℂ p) =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (R := ℂ) p) := by
  ext n
  rw [hahn_derivative_coeff_formula_derivative_map_closure, of_power_series_coeff, of_power_series_coeff]
  by_cases h : 0 ≤ n
  · rw [ite_eq_left (by omega), ite_eq_left h, PowerSeries.coeff_derivative]
    have : (n + 1).toNat = n.toNat + 1 := by omega
    rw [this, mul_comm]
    congr 1
    have h2 : ((n.toNat : ℤ) : ℂ) = (n : ℂ) := by rw [Int.toNat_of_nonneg h]
    rw [← h2]
    push_cast
    ring
  · rw [ite_eq_right h]
    by_cases h' : n = -1
    · subst h'
      simp
    · rw [ite_eq_right (by omega), mul_zero]

theorem derivative_single_mul (a : ℤ) (x : ℂ⸨X⸩) :
    shift_deriv (single a (1 : ℂ) * x) = single (a - 1) (a : ℂ) * x + single a (1 : ℂ) * shift_deriv x := by
  ext n
  rw [HahnSeries.coeff_add, hahn_derivative_coeff_formula_derivative_map_closure, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    HahnSeries.coeff_single_mul, hahn_derivative_coeff_formula_derivative_map_closure]
  have h1 : n - (a - 1) = n + 1 - a := by ring
  have h2 : n - a + 1 = n + 1 - a := by ring
  rw [h1, h2, show n + 1 - a = n + 1 - a from rfl]
  push_cast
  ring

theorem single_one_pow_eq_single (m : ℤ) : (single m (1 : ℂ) : ℂ⸨X⸩) = (single 1 (1 : ℂ) : ℂ⸨X⸩) ^ m := by
  rcases m with j | j
  · simp [HahnSeries.single_pow]
  · rw [zpow_negSucc, HahnSeries.single_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [HahnSeries.single_mul_single]
    simp only [one_pow, mul_one, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [Int.negSucc_eq]
    simp

theorem single_one_ne_zero : (single 1 (1 : ℂ) : ℂ⸨X⸩) ≠ 0 := by
  simp

theorem mv_poly_decompose_const_and_var0 (x : ℂ⸨X⸩) : x = single x.order (1 : ℂ) *
    HahnSeries.ofPowerSeries ℤ ℂ x.powerSeriesPart := by
  rw [LaurentSeries.ofPowerSeries_powerSeriesPart, ← mul_assoc, HahnSeries.single_mul_single]
  simp

theorem antiderivative_mul (x y : ℂ⸨X⸩) : shift_deriv (x * y) = x * shift_deriv y + y * shift_deriv x := by
  obtain ⟨a, P, hx⟩ : ∃ a P, x = single a (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ P :=
    ⟨_, _, mv_poly_decompose_const_and_var0 x⟩
  obtain ⟨b, Q, hy⟩ : ∃ b Q, y = single b (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ Q :=
    ⟨_, _, mv_poly_decompose_const_and_var0 y⟩
  subst hx hy
  have hPQ : shift_deriv (HahnSeries.ofPowerSeries ℤ ℂ (P * Q)) = HahnSeries.ofPowerSeries ℤ ℂ P *
      shift_deriv (HahnSeries.ofPowerSeries ℤ ℂ Q) + HahnSeries.ofPowerSeries ℤ ℂ Q *
      shift_deriv (HahnSeries.ofPowerSeries ℤ ℂ P) := by
    rw [derivative_commutes_with_embedding, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, derivative_commutes_with_embedding,
      derivative_commutes_with_embedding]
  have hs : (single (a + b) (1 : ℂ) : ℂ⸨X⸩) = single a 1 * single b 1 := by
    rw [HahnSeries.single_mul_single, mul_one]
  have hxy : single a (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ P *
      (single b (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ Q) =
      single (a + b) (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ (P * Q) := by
    rw [hs, map_mul]; ring
  rw [hxy, derivative_single_mul, hPQ, derivative_single_mul, derivative_single_mul]
  have e1 : ∀ (m : ℤ) (c : ℂ), (single m c : ℂ⸨X⸩) = HahnSeries.C c * single m (1 : ℂ) := by
    intro m c
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  rw [e1 (a + b - 1), e1 (a - 1), e1 (b - 1)]
  rw [single_one_pow_eq_single (a + b - 1), single_one_pow_eq_single (a - 1), single_one_pow_eq_single (b - 1),
    single_one_pow_eq_single (a + b), single_one_pow_eq_single a, single_one_pow_eq_single b]
  set t : ℂ⸨X⸩ := single 1 (1 : ℂ)
  have ht : t ≠ 0 := single_one_ne_zero
  have idempotent_commutes_with_a : t ^ a = t * t ^ (a - 1) := by rw [← zpow_one_add₀ ht]; ring_nf
  have matrix_dim : t ^ b = t * t ^ (b - 1) := by rw [← zpow_one_add₀ ht]; ring_nf
  have h_valuation_roth : t ^ (a + b - 1) = t * t ^ (a - 1) * t ^ (b - 1) := by
    rw [mul_assoc, ← zpow_add₀ ht, ← zpow_one_add₀ ht]; ring_nf
  have pow_sum_split : t ^ (a + b) = t * t * t ^ (a - 1) * t ^ (b - 1) := by
    rw [mul_assoc, mul_assoc, ← zpow_add₀ ht, ← zpow_one_add₀ ht, ← zpow_one_add₀ ht]; ring_nf
  rw [h_valuation_roth, pow_sum_split, idempotent_commutes_with_a, matrix_dim]
  push_cast
  simp only [map_add]
  ring

def hahn_series_derivative_derivation : Derivation ℂ ℂ⸨X⸩ ℂ⸨X⸩ where
  toFun := shift_deriv
  map_add' x y := map_add (LaurentSeries.derivative ℂ) x y
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [Algebra.smul_def, integral_covering_and_lifting.smul_eq_algebraMap_mul c (shift_deriv x), integral_covering_and_lifting.hahn_algebra_map_single_zero]
    ext n
    rw [hahn_derivative_coeff_formula_derivative_map_closure, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, hahn_derivative_coeff_formula_derivative_map_closure]
    simp only [sub_zero]
    ring
  map_one_eq_zero' := by
    ext n
    show (shift_deriv 1).coeff n = (0 : ℂ⸨X⸩).coeff n
    rw [hahn_derivative_coeff_formula_derivative_map_closure, HahnSeries.coeff_one, HahnSeries.coeff_zero]
    by_cases h : n = -1
    · subst h; simp
    · rw [ite_eq_right (by omega)]; simp
  leibniz' x y := by
    show shift_deriv (x * y) = x • shift_deriv y + y • shift_deriv x
    rw [smul_eq_mul, smul_eq_mul]; exact antiderivative_mul x y

theorem derivation_eq_derivative (x : ℂ⸨X⸩) : hahn_series_derivative_derivation x = shift_deriv x := rfl

end main_theorem_56

namespace main_theorem_56
open HahnSeries (single)

def nonneg_hahn_series (u : ℂ⸨X⸩) : Prop := ∀ m < 0, u.coeff m = 0

theorem nonneg_order_nonneg {u : ℂ⸨X⸩} (h : nonneg_hahn_series u) (hu : u ≠ 0) : 0 ≤ u.order := by
  by_contra h'
  have h2 := HahnSeries.leadingCoeff_ne_zero.mpr hu
  rw [HahnSeries.leadingCoeff_eq] at h2
  exact h2 (h _ (by omega))

theorem nonneg_mul_closed {u v : ℂ⸨X⸩} (hu : nonneg_hahn_series u) (frame_derivative_formula : nonneg_hahn_series v) : nonneg_hahn_series (u * v) := by
  intro m hm
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases cons_le_sum_pairs : v = 0
  · simp [cons_le_sum_pairs]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul hu0 cons_le_sum_pairs]
  have := nonneg_order_nonneg hu hu0
  have := nonneg_order_nonneg frame_derivative_formula cons_le_sum_pairs
  omega

theorem one_is_nonneg : nonneg_hahn_series 1 := by
  intro m hm
  rw [HahnSeries.coeff_one, ite_eq_right (by omega)]

theorem integral_power_hahn_derivative_leibniz {u : ℂ⸨X⸩} (hu : nonneg_hahn_series u) (n : ℕ) : nonneg_hahn_series (u ^ n) := by
  induction n with
  | zero => simpa using one_is_nonneg
  | succ n ih => rw [pow_succ]; exact nonneg_mul_closed ih hu

theorem integral_inverse {u : ℂ⸨X⸩} (hu : nonneg_hahn_series u) : nonneg_hahn_series (shift_deriv u) := by
  intro m hm
  rw [hahn_derivative_coeff_formula_derivative_map_closure]
  by_cases h : m = -1
  · subst h; simp
  · rw [hu _ (by omega), mul_zero]

theorem inverse_coeff_neg_one_zero (u : ℂ⸨X⸩) : (shift_deriv u).coeff (-1) = 0 := by
  rw [hahn_derivative_coeff_formula_derivative_map_closure]; simp

theorem coeff_smul_mul (c : ℂ) (u : ℂ⸨X⸩) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ c * u).coeff n = c * u.coeff n := by
  rw [integral_covering_and_lifting.hahn_algebra_map_single_zero, HahnSeries.coeff_single_mul, sub_zero]

theorem coeff_neg_one_tau_power_mul_inverse {τ : ℂ⸨X⸩} (h0 : ∀ n < 1, τ.coeff n = 0) (h1 : τ.coeff 1 = 1) (m : ℤ) :
    (τ ^ m * shift_deriv τ).coeff (-1) = if m = -1 then 1 else 0 := by
  have hτ : τ ≠ 0 := by
    intro h; rw [h] at h1; simp at h1
  split_ifs with hm
  · subst hm
    set w : ℂ⸨X⸩ := single (-1) (1 : ℂ) * τ with hw
    have h_w_lt_tau : τ = single 1 (1 : ℂ) * w := by
      rw [hw, ← mul_assoc, HahnSeries.single_mul_single]; simp
    have hwn : nonneg_hahn_series w := by
      intro m hm
      rw [hw, HahnSeries.coeff_single_mul]
      rw [one_mul]; exact h0 (m - -1) (by omega)
    have hw0 : w.coeff 0 = 1 := by
      rw [hw, HahnSeries.coeff_single_mul]; simpa using h1
    have w_ne_zero : w ≠ 0 := by
      intro h; rw [h] at hw0; simp at hw0
    have hwo : w.order = 0 := by
      have := HahnSeries.order_le_of_coeff_ne_zero (x := w) (g := 0)
        (by rw [hw0]; exact one_ne_zero)
      have := nonneg_order_nonneg hwn w_ne_zero
      omega
    have hwi : nonneg_hahn_series w⁻¹ := by
      have h_weight_eq_one : w⁻¹ ≠ 0 := inv_ne_zero w_ne_zero
      have ho := HahnSeries.order_mul h_weight_eq_one w_ne_zero
      rw [inv_mul_cancel₀ w_ne_zero, HahnSeries.order_one, hwo] at ho
      intro m hm
      apply HahnSeries.coeff_eq_zero_of_lt_order
      omega
    have hd : shift_deriv τ = w + single 1 (1 : ℂ) * shift_deriv w := by
      rw [h_w_lt_tau, derivative_single_mul]; simp
    have ht : (single 1 (1 : ℂ) : ℂ⸨X⸩) ≠ 0 := single_one_ne_zero
    have key : τ ^ (-1 : ℤ) * shift_deriv τ = single (-1) (1 : ℂ) + w⁻¹ * shift_deriv w := by
      rw [hd, zpow_neg_one, h_w_lt_tau, mul_inv, mul_add]
      have e : (single (-1) (1 : ℂ) : ℂ⸨X⸩) = (single 1 (1 : ℂ))⁻¹ := by
        rw [single_one_pow_eq_single (-1), zpow_neg_one]
      rw [e]
      field_simp
    rw [key, HahnSeries.coeff_add, nonneg_mul_closed hwi (integral_inverse hwn) _ (by omega)]
    simp
  · have hD := Derivation.leibniz_zpow hahn_series_derivative_derivation τ (m + 1)
    rw [derivation_eq_derivative, derivation_eq_derivative, add_sub_cancel_right] at hD
    have e : shift_deriv (τ ^ (m + 1)) = algebraMap ℂ ℂ⸨X⸩ ((m : ℂ) + 1) * (τ ^ m * shift_deriv τ) := by
      rw [hD, zsmul_eq_mul, smul_eq_mul]
      have : ((m + 1 : ℤ) : ℂ⸨X⸩) = algebraMap ℂ ℂ⸨X⸩ ((m : ℂ) + 1) := by
        rw [map_add, map_one, map_intCast]; push_cast; ring
      rw [this]
    have := inverse_coeff_neg_one_zero (τ ^ (m + 1))
    rw [e, coeff_smul_mul] at this
    have hm1 : (m : ℂ) + 1 ≠ 0 := by
      intro h
      apply hm
      have : ((m + 1 : ℤ) : ℂ) = 0 := by push_cast; exact h
      have := Int.cast_eq_zero.mp this
      omega
    exact (mul_eq_zero.mp this).resolve_left hm1

end main_theorem_56

namespace main_theorem_56
open HahnSeries (single)

theorem single_eq_c_mul_x_pow (j : ℤ) (c : ℂ) :
    (single j c : ℂ⸨X⸩) = algebraMap ℂ ℂ⸨X⸩ c * (single 1 (1 : ℂ) : ℂ⸨X⸩) ^ j := by
  rw [← single_one_pow_eq_single, integral_covering_and_lifting.hahn_algebra_map_single_zero, HahnSeries.single_mul_single, zero_add, mul_one]

theorem alg_equiv_coeff_neg_one_shift (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (hΨ : graded_automorphism 1 Ψ) (d : ℂ⸨X⸩) (e : ℤ) :
    (Ψ d * Ψ (single 1 (1 : ℂ)) ^ e * shift_deriv (Ψ (single 1 (1 : ℂ)))).coeff (-1) =
      d.coeff (-1 - e) := by
  set τ := Ψ (single 1 (1 : ℂ)) with tau_def_proof
  have hs0 : ∀ m < (1 : ℤ), (single 1 (1 : ℂ) : ℂ⸨X⸩).coeff m = 0 := by
    intro m hm; rw [HahnSeries.coeff_single_of_ne (by omega)]
  have g_nonzero_tau : ∀ m < (1 : ℤ), τ.coeff m = 0 := (hΨ 1 _ hs0).1
  have hτ1 : τ.coeff 1 = 1 := by
    rw [(hΨ 1 _ hs0).2]; simp
  have hτ : τ ≠ 0 := by
    intro h; rw [h] at hτ1; simp at hτ1
  have h_inductive_result : nonneg_hahn_series τ := fun m hm => g_nonzero_tau m (by omega)
  have cont_diff_eventually : ∀ (j : ℤ) (c : ℂ), Ψ (single j c) = algebraMap ℂ ℂ⸨X⸩ c * τ ^ j := by
    intro j c
    rw [single_eq_c_mul_x_pow, map_mul, AlgEquiv.commutes, map_zpow₀]
  set N : ℕ := (-e).toNat with hN
  set L : ℤ := min d.order (-1 - e) with hL
  set p : ℂ⸨X⸩ := ∑ j ∈ Finset.Ico L (N : ℤ), single j (d.coeff j) with hp
  have hpc : ∀ m, p.coeff m = if m ∈ Finset.Ico L (N : ℤ) then d.coeff m else 0 := by
    intro m
    rw [hp, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_single]
    by_cases opaque_X_property_from_group_data : m ∈ Finset.Ico L (N : ℤ)
    · rw [if_pos opaque_X_property_from_group_data, Finset.sum_eq_single m]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd opaque_X_property_from_group_data h
    · rw [if_neg opaque_X_property_from_group_data]
      apply Finset.sum_eq_zero
      intro j hj
      have : m ≠ j := fun h => opaque_X_property_from_group_data (h ▸ hj)
      simp [this]
  set r : ℂ⸨X⸩ := single (-(N : ℤ)) (1 : ℂ) * (d - p) with hr
  have hdr : d = p + single (N : ℤ) (1 : ℂ) * r := by
    rw [hr, ← mul_assoc, HahnSeries.single_mul_single]
    simp
  have hrn : nonneg_hahn_series r := by
    intro m hm
    rw [hr, HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_sub, hpc]
    by_cases opaque_X_property_from_group_data : m - -(N : ℤ) ∈ Finset.Ico L (N : ℤ)
    · rw [if_pos opaque_X_property_from_group_data, sub_self]
    · rw [if_neg opaque_X_property_from_group_data, sub_zero]
      apply HahnSeries.coeff_eq_zero_of_lt_order
      simp only [Finset.mem_Ico, not_and, not_lt] at opaque_X_property_from_group_data
      have : m - -(N : ℤ) < N := by omega
      by_contra hc
      push_neg at hc
      have h1 : L ≤ m - -(N : ℤ) := le_trans (min_le_left _ _) hc
      exact absurd (opaque_X_property_from_group_data h1) (by omega)
  have h_topologically_gen : nonneg_hahn_series (Ψ r) := fun m hm => (hΨ 0 r (fun m hm => hrn m hm)).1 m hm
  have h_total_degree_bound : Ψ d = ∑ j ∈ Finset.Ico L (N : ℤ), algebraMap ℂ ℂ⸨X⸩ (d.coeff j) * τ ^ j +
      τ ^ (N : ℤ) * Ψ r := by
    conv_lhs => rw [hdr]
    rw [map_add, map_mul, hp, map_sum, cont_diff_eventually, map_one, one_mul]
    simp only [cont_diff_eventually]
  have hNe : 0 ≤ (N : ℤ) + e := by omega
  have eq : Ψ d * τ ^ e * shift_deriv τ = ∑ j ∈ Finset.Ico L (N : ℤ), algebraMap ℂ ℂ⸨X⸩ (d.coeff j) *
      (τ ^ (j + e) * shift_deriv τ) + τ ^ (((N : ℤ) + e).toNat) * (Ψ r * shift_deriv τ) := by
    rw [h_total_degree_bound, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [zpow_add₀ hτ]; ring
    · rw [← zpow_natCast, Int.toNat_of_nonneg hNe, zpow_add₀ hτ]; ring
  rw [eq, HahnSeries.coeff_add, nonneg_mul_closed (integral_power_hahn_derivative_leibniz h_inductive_result _) (nonneg_mul_closed h_topologically_gen (integral_inverse h_inductive_result)) _ (by omega),
    add_zero, HahnSeries.coeff_sum]
  simp only [coeff_smul_mul, coeff_neg_one_tau_power_mul_inverse g_nonzero_tau hτ1]
  have h_nilpotent_3 : ∀ j : ℤ, (j + e = -1) ↔ (j = -1 - e) := fun j => by omega
  simp only [h_nilpotent_3, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  rw [if_pos]
  simp only [Finset.mem_Ico]
  constructor
  · exact min_le_right _ _
  · omega

end main_theorem_56

namespace main_theorem_56

theorem trace_equals_aeval {K : Type} [Field K] [Algebra ℂ K] {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} (φ : A)
    (b : Fin k → A) (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) (M : Fin k → Fin k → ℂ[X]) (y : A)
    (hM : ∀ a, y * b a = ∑ a', aeval φ (M a a') * b a') (h : Fin k → (A →ₐ[ℂ] K))
    (hinj : Function.Injective h) (t : K) (ht : ∀ j, h j φ = t) :
    aeval t (∑ a, M a a) = ∑ j, h j y := by
  classical
  set V : Matrix (Fin k) (Fin k) K := Matrix.of fun a j => h j (b a) with hV
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ j (P : ℂ[X]), h j (aeval φ P) = aeval t P := by
    intro j P; rw [← Polynomial.aeval_algHom_apply, ht]
  have det_bound_divisibility : V.det ≠ 0 := by
    intro h0
    obtain ⟨v, cons_le_sum_pairs, frame_derivative_formula⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply cons_le_sum_pairs
    have hg : Function.Injective (fun j => (h j : A →* K)) := by
      intro i j hij
      apply hinj
      ext z
      exact congrArg (fun f : A →* K => f z) hij
    have hli := (linearIndependent_monoidHom A K).comp _ hg
    have hsum : ∑ j, v j • ((fun f : A →* K => (f : A → K)) ∘ (fun j => (h j : A →* K))) j
        = 0 := by
      funext z
      obtain ⟨q, hq, -⟩ := hb z
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
        Pi.zero_apply, MonoidHom.coe_coe]
      rw [hq]
      simp only [map_sum, map_mul, homogeneous_form_eval_diophantine_approximation_main_2, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro a _
      have ha := congrFun frame_derivative_formula a
      simp only [Matrix.mulVec, dotProduct, hV, Matrix.of_apply, Pi.zero_apply] at ha
      calc ∑ j, v j * (aeval t (q a) * h j (b a))
          = aeval t (q a) * ∑ j, h j (b a) * v j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by rw [ha, mul_zero]
    exact funext (Fintype.linearIndependent_iff.mp hli v hsum)
  set M' : Matrix (Fin k) (Fin k) K := Matrix.of fun a a' => aeval t (M a a') with hM'
  have h_diag_result : M' * V = V * Matrix.diagonal (fun j => h j y) := by
    ext a j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [hM', hV, Matrix.of_apply]
    have := congrArg (h j) (hM a)
    simp only [map_mul, map_sum, homogeneous_form_eval_diophantine_approximation_main_2] at this
    rw [← this, mul_comm]
  have hinv : IsUnit V.det := isUnit_iff_ne_zero.mpr det_bound_divisibility
  have m_prime_diagonal : M' = V * Matrix.diagonal (fun j => h j y) * V⁻¹ := by
    rw [← h_diag_result, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hinv, Matrix.mul_one]
  have pred_trace : M'.trace = ∑ j, h j y := by
    rw [m_prime_diagonal, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hinv,
      Matrix.one_mul, Matrix.trace_diagonal]
  rw [map_sum, ← pred_trace]
  simp [Matrix.trace, hM']

theorem sum_roots_eval_trace {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} (φ : A) (b : Fin k → A) (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b)
    (M : Fin k → Fin k → ℂ[X]) (y : A) (hM : ∀ a, y * b a = ∑ a', aeval φ (M a a') * b a')
    (T : ℂ) (hT : (adjoin_element_of_sequence φ T).ncard = k) : ∑ᶠ x ∈ adjoin_element_of_sequence φ T, x y = (∑ a, M a a).eval T := by
  classical
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exfalso
      obtain ⟨q, hq, -⟩ := hb 1
      simp at hq
    · exact hk
  have hfin : (adjoin_element_of_sequence φ T).Finite := Set.finite_of_ncard_pos (by omega)
  set s := hfin.toFinset with hs
  have hcard : s.card = k := by rw [Set.ncard_eq_toFinset_card _ hfin] at hT; exact hT
  let e : Fin k ≃ s := (s.equivFin.trans (finCongr hcard)).symm
  have hmem : ∀ j, (e j).1 ∈ adjoin_element_of_sequence φ T := fun j => hfin.mem_toFinset.mp (e j).2
  have hinj : Function.Injective (fun j => (e j).1) := fun i j hij =>
    e.injective (Subtype.ext hij)
  have := trace_equals_aeval (K := ℂ) φ b hb M y hM (fun j => (e j).1) hinj T (fun j => hmem j)
  rw [Polynomial.coe_aeval_eq_eval] at this
  rw [this, finsum_mem_eq_finite_toFinset_sum _ hfin, ← hs, ← Finset.sum_coe_sort s]
  exact (Equiv.sum_comp e (fun x : s => x.1 y)).symm

end main_theorem_56

namespace main_theorem_56
open HahnSeries (single)

theorem int_mul_cancel (k : ℕ) (hk : 0 < k) (n : ℤ) (j : ℕ) (h : (k : ℤ) * n = (j : ℤ) * k) :
    (j : ℤ) = n := by
  have h2 : (k : ℤ) * (n - j) = 0 := by rw [mul_sub, h]; ring
  rcases mul_eq_zero.mp h2 with h3 | h3 <;> omega

theorem aeval_neg_single_coeff (k : ℕ) (hk : 0 < k) (Q : ℂ[X]) (n : ℤ) :
    (aeval (single (-(k : ℤ)) (1 : ℂ) : ℂ⸨X⸩) Q).coeff (-((k : ℤ) * n)) =
      if 0 ≤ n then Q.coeff n.toNat else 0 := by
  rw [aeval_eq_sum_range, HahnSeries.coeff_sum]
  simp only [HahnSeries.single_pow, one_pow, Algebra.smul_def, coeff_smul_mul,
    HahnSeries.coeff_single]
  have hc : ∀ i : ℕ, (-((k : ℤ) * n) = i • (-(k : ℤ))) ↔ (i : ℤ) = n := by
    intro i
    rw [nsmul_eq_mul]
    constructor
    · intro h
      have h2 : (k : ℤ) * (n - i) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · omega
      · omega
    · intro h; rw [← h]; ring
  simp only [hc, mul_ite, mul_one, mul_zero]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    simp only [Nat.cast_inj, Int.toNat_natCast]
    by_cases hm : m ∈ Finset.range (Q.natDegree + 1)
    · rw [Finset.sum_eq_single m]
      · simp [mul_comm]
      · intro j _ hj
        simp [hj]
        intro h
        exact absurd (by exact_mod_cast int_mul_cancel k hk _ _ h) hj
      · intro h; exact absurd hm h
    · rw [Finset.sum_eq_zero]
      · rw [Finset.mem_range, not_lt] at hm
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      · intro j hj
        have : j ≠ m := fun h => hm (h ▸ hj)
        simp [this]
        intro h
        exact absurd (by exact_mod_cast int_mul_cancel k hk _ _ h) this
  · apply Finset.sum_eq_zero
    intro j _
    have : (j : ℤ) ≠ n := by omega
    simp [this]
    intro h
    exact absurd (int_mul_cancel k hk n j h) this

theorem existence_of_frame_element (bounded_integral_power_and_root : integral_covering_and_lifting.eval_polynomial_at_z) (hch : integral_covering_and_lifting.chart_compatibility_under_jacobian) {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ}
    (hk : 0 < k) (φ f : A) (hφ : leading_term_at_k k φ.1) (hf : leading_term_at_k (k + 1) f.1) (b : Fin k → A)
    (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) (M : Fin k → Fin k → ℂ[X]) (y : A)
    (hM : ∀ a, y * b a = ∑ a', aeval φ (M a a') * b a') (n : ℤ) :
    (y.1 * shift_deriv φ.1 * φ.1 ^ (-n - 1)).coeff (-1) =
      if 0 ≤ n then -(∑ a, M a a).coeff n.toNat else 0 := by
  have hku : IsUnit (k : ℂ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hk.ne')
  obtain ⟨Φ, ⟨hΦ, h_phi_bound_2⟩, -⟩ := bounded_integral_power_and_root ℂ k φ.1 hk hku hφ
  have hΨ : graded_automorphism 1 Φ.symm := by
    have := (((hch ℂ).2 1).2 Φ hΦ).1
    rwa [inv_one] at this
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / k) with h_omega_def
  have hω : IsPrimitiveRoot ω k := Complex.isPrimitiveRoot_exp k hk.ne'
  have h_orthogonal_nilpotent : ∀ j : ℕ, ω ^ j ≠ 0 := fun j => pow_ne_zero _ (hω.ne_zero hk.ne')
  have hR : ∀ j : Fin k, ∃ R : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩, ∀ z m,
      (R z).coeff m = (ω ^ (j : ℕ)) ^ m * z.coeff m := by
    intro j
    obtain ⟨R, -, hR⟩ := ((hch ℂ).2 (Units.mk0 (ω ^ (j : ℕ)) (h_orthogonal_nilpotent j))).1
    exact ⟨R, fun z m => by rw [hR, Units.val_zpow_eq_zpow_val, Units.val_mk0]⟩
  choose R hR using hR
  let h : Fin k → (A →ₐ[ℂ] ℂ⸨X⸩) := fun j =>
    ((R j : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩).comp (Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩)).comp A.val
  have hh : ∀ j z, h j z = R j (Φ z.1) := fun j z => rfl
  have h_omega_eq : ∀ j : ℕ, (ω ^ j) ^ k = 1 := by
    intro j; rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have h_omega_pow_eq_one : ∀ (j : ℕ) (m : ℤ), (ω ^ j) ^ ((k : ℤ) * m) = 1 := by
    intro j m; rw [zpow_mul, zpow_natCast, h_omega_eq, one_zpow]
  have ht : ∀ j, h j φ = single (-(k : ℤ)) (1 : ℂ) := by
    intro j
    rw [hh, h_phi_bound_2]
    ext m
    rw [hR, HahnSeries.coeff_single]
    split_ifs with hm
    · subst hm; rw [show -(k : ℤ) = k * (-1) by ring, h_omega_pow_eq_one, one_mul]
    · rw [mul_zero]
  have h_factor_four : (Φ f.1).coeff (-((k : ℤ) + 1)) = 1 := by
    have h1 := (hΦ (-((k : ℤ) + 1)) f.1 (fun m hm => hf.2 m (by push_cast; omega))).2
    rw [h1]
    have h2 := hf.1
    push_cast at h2
    rw [h2]
    simp
  have key : ∀ j : ℕ, (ω ^ j) ^ (-((k : ℤ) + 1)) = (ω ^ j)⁻¹ := by
    intro j
    rw [zpow_neg, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_succ, h_omega_eq, one_mul]
  have hinj : Function.Injective h := by
    intro i i' hii
    have e1 := congrArg (fun g : A →ₐ[ℂ] ℂ⸨X⸩ => (g f).coeff (-((k : ℤ) + 1))) hii
    simp only [hh, hR, h_factor_four, mul_one, key, inv_inj] at e1
    exact Fin.ext (hω.pow_inj i.2 i'.2 e1)
  have pred_trace := trace_equals_aeval φ b hb M y hM h hinj _ ht
  set d := Φ y.1 with hd
  have h_deg : (k : ℂ) * d.coeff (-((k : ℤ) * n)) =
      if 0 ≤ n then (∑ a, M a a).coeff n.toNat else 0 := by
    have e2 := congrArg (fun z : ℂ⸨X⸩ => z.coeff (-((k : ℤ) * n))) pred_trace
    rw [aeval_neg_single_coeff k hk, HahnSeries.coeff_sum] at e2
    rw [e2]
    have eval_one_neg_three_sum_twelve : ∀ j : Fin k, (h j y).coeff (-((k : ℤ) * n)) = d.coeff (-((k : ℤ) * n)) := by
      intro j
      rw [hh, hR, show -((k : ℤ) * n) = (k : ℤ) * (-n) by ring, h_omega_pow_eq_one, one_mul]
    rw [Finset.sum_congr rfl (fun j _ => eval_one_neg_three_sum_twelve j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  set τ := Φ.symm (single 1 (1 : ℂ)) with tau_def_proof
  have hτ : τ ≠ 0 := fun h0 => single_one_ne_zero (Φ.symm.injective (h0.trans (map_zero _).symm))
  have h_phi_eq_tau_pow : φ.1 = τ ^ (-(k : ℤ)) := by
    rw [tau_def_proof, ← map_zpow₀, ← single_one_pow_eq_single, ← h_phi_bound_2, AlgEquiv.symm_apply_apply]
  have h_directed : y.1 = Φ.symm d := (AlgEquiv.symm_apply_apply Φ y.1).symm
  have homogeneous_poly_deriv_at_zero : shift_deriv (τ ^ (-(k : ℤ))) =
      algebraMap ℂ ℂ⸨X⸩ (-(k : ℂ)) * (τ ^ (-(k : ℤ) - 1) * shift_deriv τ) := by
    have eval_one_plus_three_sum_twelve := Derivation.leibniz_zpow hahn_series_derivative_derivation τ (-(k : ℤ))
    rw [derivation_eq_derivative, derivation_eq_derivative] at eval_one_plus_three_sum_twelve
    rw [eval_one_plus_three_sum_twelve, zsmul_eq_mul, smul_eq_mul, map_neg, map_natCast]
    push_cast
    ring
  have hexpr : y.1 * shift_deriv φ.1 * φ.1 ^ (-n - 1) =
      algebraMap ℂ ℂ⸨X⸩ (-(k : ℂ)) * (Φ.symm d * τ ^ ((k : ℤ) * n - 1) * shift_deriv τ) := by
    rw [h_phi_eq_tau_pow, homogeneous_poly_deriv_at_zero, h_directed, ← zpow_mul,
      show (k : ℤ) * n - 1 = (-(k : ℤ) - 1) + (-(k : ℤ) * (-n - 1)) by ring, zpow_add₀ hτ]
    ring
  rw [hexpr, coeff_smul_mul, tau_def_proof, alg_equiv_coeff_neg_one_shift _ hΨ,
    show -1 - ((k : ℤ) * n - 1) = -((k : ℤ) * n) by ring, neg_mul, h_deg]
  split_ifs <;> simp

end main_theorem_56

theorem main_theorem_56 : corollary_statement := by
  intro E A γ k φ f y hA hk hφ hf
  obtain ⟨⟨b, hb⟩, -⟩ := E.disc_and_sep A γ k φ f hA hk hφ hf
  have h_b_spanned_by_polys : ∀ a, ∃ q : Fin k → ℂ[X], y * b a = ∑ a', aeval φ (q a') * b a' :=
    fun a => (hb (y * b a)).exists
  choose M hM using h_b_spanned_by_polys
  exact ⟨∑ a, M a a, fun T hT => main_theorem_56.sum_roots_eval_trace φ b hb M y hM T hT,
    fun n => main_theorem_56.existence_of_frame_element E.root E.jacobian_groupoid_props hk φ f hφ hf b hb M y hM n⟩

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
