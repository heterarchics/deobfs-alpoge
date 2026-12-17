module
public import Proofs.modular_form_fourier
public import Proofs.modular_construction_holds
public import Proofs.modular_property_conjunction

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix Real Filter Topology Polynomial
open scoped MatrixGroups Classical

namespace modular_forms_core.A
noncomputable section
variable {O : ValuationSubring ℂ} {N : ℕ}

theorem monic_poly_root_in_ring_of_integers {q : ℂ[X]} (m : q.Monic) (h : ∀ i, q.coeff i ∈ O) {z : ℂ} (e : q.eval z = 0) : z ∈ O := by
  obtain ⟨r, r1, -, real_inequality_convexity⟩ := lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap O ℂ) q).2 fun i => ⟨⟨_, h i⟩, rfl⟩) m
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨r, real_inequality_convexity, by rwa [← eval_map, r1]⟩ : IsIntegral O z)
  exact y.2
theorem root_of_power_in_ring_of_integers {z : ℂ} {n : ℕ} (hn : n ≠ 0) (h : z ^ n ∈ O) : z ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_pow, pow_le_one_iff hn] at h

theorem denominator_nonzero_modular_units_actions (P : dual_pair_separation) : P.u ≠ 0 := fun h => discriminant_nonzero_valuation_height_bounds_5_3 P.τ (by rw [← P.abbrev_polynomial_in_X, h]; simp)
theorem j_invariant_cubed_equals_c4 (P : dual_pair_separation) : modular_j_invariant_ratio P.τ = P.c₄ ^ 3 := by
  rw [← j_invariant_six_properties_conjunction.2.2.2.1, j_invariant_ratio, ← P.abbrev_polynomial_in_X, dual_pair_separation.c₄]; ring
theorem j_invariant_shifted_equals_c6_sq (P : dual_pair_separation) : modular_j_invariant_ratio P.τ - 1728 = P.c₆ ^ 2 := by
  have h := P.abbrev_polynomial_in_X
  have := denominator_nonzero_modular_units_actions P
  rw [discriminant_j_invariant] at h
  rw [j_invariant_cubed_equals_c4, dual_pair_separation.c₄, dual_pair_separation.c₆]
  field_simp
  linear_combination (-1728) * h
theorem every_tau_is_a_period_point (τ : ℍ) : ∃ P : dual_pair_separation, P.τ = τ :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (discriminant_j_invariant τ) (by norm_num : 0 < 6); ⟨⟨τ, u, h⟩, rfl⟩
def base_tag_true (g : SL(2, ℤ)) (P : dual_pair_separation) : dual_pair_separation := ⟨g • P.τ, iterate_bound_arithmetic.sigma_denominator g P.τ ^ 2 * P.u, by
  rw [(iterate_bound_arithmetic.eisenstein_series_transformation g P.τ).2.2, ← P.abbrev_polynomial_in_X]; ring⟩
theorem automorphy_factor_nonzero (g : SL(2, ℤ)) (P : dual_pair_separation) : iterate_bound_arithmetic.sigma_denominator g P.τ ≠ 0 := fun h => denominator_nonzero_modular_units_actions (base_tag_true g P) (by simp [base_tag_true, h])
theorem sl2z_action_preserves_c4 (g : SL(2, ℤ)) (P : dual_pair_separation) : (base_tag_true g P).c₄ = P.c₄ := by
  have := automorphy_factor_nonzero g P
  simp only [base_tag_true, dual_pair_separation.c₄, (iterate_bound_arithmetic.eisenstein_series_transformation g P.τ).1]; field_simp
theorem sl2z_action_preserves_c6 (g : SL(2, ℤ)) (P : dual_pair_separation) : (base_tag_true g P).c₆ = P.c₆ := by
  have := automorphy_factor_nonzero g P
  simp only [base_tag_true, dual_pair_separation.c₆, (iterate_bound_arithmetic.eisenstein_series_transformation g P.τ).2.1]; field_simp
def modular_action_on_zmodn_vectors (g : SL(2, ℤ)) (a : Fin 2 → ZMod N) : Fin 2 → ZMod N := subgroup_map N (g⁻¹).1 *ᵥ a
theorem cast_zmod_mul (X Y : int_matrix_2x2) : subgroup_map N (X * Y) = subgroup_map N X * subgroup_map N Y := Matrix.map_mul (f := Int.castRingHom (ZMod N))
theorem modular_action_identity (a : Fin 2 → ZMod N) : modular_action_on_zmodn_vectors 1 a = a := by simp [modular_action_on_zmodn_vectors, subgroup_map]
theorem modular_action_composition (g h : SL(2, ℤ)) (a : Fin 2 → ZMod N) : modular_action_on_zmodn_vectors (g * h) a = modular_action_on_zmodn_vectors h (modular_action_on_zmodn_vectors g a) := by
  rw [modular_action_on_zmodn_vectors, _root_.mul_inv_rev]
  exact (congrArg (· *ᵥ a) (cast_zmod_mul (h⁻¹).1 (g⁻¹).1)).trans (mulVec_mulVec ..).symm
theorem modular_action_injective (g : SL(2, ℤ)) : Function.Injective (modular_action_on_zmodn_vectors (N := N) g) := fun a b e => by
  simpa only [← modular_action_composition, mul_inv_cancel, modular_action_identity] using congrArg (modular_action_on_zmodn_vectors g⁻¹) e
theorem modular_action_preserves_nonzero (g : SL(2, ℤ)) {a : Fin 2 → ZMod N} (h : a ≠ 0) : modular_action_on_zmodn_vectors g a ≠ 0 :=
  fun e => h (modular_action_injective g (e.trans (mulVec_zero _).symm))
theorem sl2z_action_compatible_with_x_evaluation [Fact (1 < N)] (g : SL(2, ℤ)) (P : dual_pair_separation) (a : Fin 2 → ZMod N) : (base_tag_true g P).x N a = P.x N (modular_action_on_zmodn_vectors g a) := by
  have := automorphy_factor_nonzero g P
  have e := iterate_bound_arithmetic.theta_weight_transformation N g (modular_action_on_zmodn_vectors g a) P.τ
  rw [show g.1.map ((↑) : ℤ → ZMod N) *ᵥ modular_action_on_zmodn_vectors g a = modular_action_on_zmodn_vectors g⁻¹ (modular_action_on_zmodn_vectors g a) by rw [modular_action_on_zmodn_vectors.eq_1 g⁻¹, inv_inv], ← modular_action_composition,
    mul_inv_cancel, modular_action_identity] at e
  simp only [base_tag_true, dual_pair_separation.x, e]; field_simp

variable (O N) in
def is_adic_power_series_pair [Fact (1 < N)] : Subring (dual_pair_separation → ℂ) where
  carrier := {F | ∃ (f : ℍ → ℂ) (A : ℕ) (φ : PowerSeries O), has_sum_qparam_condition N A f (φ.map O.subtype) ∧ ∀ P, F P = f P.τ}
  mul_mem' := fun ⟨f, A, φ, a, b⟩ ⟨g, B, ψ, c, d⟩ => ⟨fun τ => f τ * g τ, A + B, φ * ψ, by
    rw [map_mul]; exact a.mul (zero_lt_one.trans Fact.out) c, fun P => by rw [Pi.mul_apply, b, d]⟩
  add_mem' := fun ⟨f, A, φ, a, b⟩ ⟨g, B, ψ, c, d⟩ => ⟨fun τ => f τ + g τ, A + B, .X ^ B * φ + .X ^ A * ψ, by
    simp only [map_add, map_mul, map_pow, PowerSeries.map_X]
    exact (a.qexpansion_shift_valuation_height_bounds_5 B).add (add_comm B A ▸ c.qexpansion_shift_valuation_height_bounds_5 A), fun P => by rw [Pi.add_apply, b, d]⟩
  neg_mem' := fun ⟨f, A, φ, a, b⟩ => ⟨fun τ => -1 * f τ, A, -φ, by simpa using a.qexpansion_smul (-1), fun P => by simp [b]⟩
  zero_mem' := ⟨0, 0, 0, fun τ => by simp, fun _ => rfl⟩
  one_mem' := ⟨1, 0, 1, fun τ => by
    simpa [PowerSeries.coeff_one] using hasSum_single (f := fun n : ℕ =>
      if n = 0 then Function.Periodic.qParam N τ ^ n else 0) 0 fun n h => if_neg h, fun _ => rfl⟩
variable [Fact (1 < N)]
theorem integral_q_expansion_gives_modular_function {f : ℍ → ℂ} {A : ℕ} {φ : PowerSeries ℂ} (h : has_sum_qparam_condition N A f φ) (c : ∀ n, φ.coeff n ∈ O) :
    (fun P : dual_pair_separation => f P.τ) ∈ is_adic_power_series_pair O N :=
  ⟨f, A, .mk fun n => ⟨_, c n⟩, by convert h; ext n; simp, fun _ => rfl⟩
theorem modular_form_composition {f : ℍ → ℂ} {A : ℕ} {β : ℕ → ℂ} (h : qparam_expansion_property N A f β) (c : ∀ n, β n ∈ O) :
    (fun P : dual_pair_separation => f P.τ) ∈ is_adic_power_series_pair O N := integral_q_expansion_gives_modular_function (φ := .mk β) (fun τ => by simpa using h.2 τ) (by simpa using c)
theorem constant_modular_form {c : ℂ} (h : c ∈ O) : (fun _ : dual_pair_separation => c) ∈ is_adic_power_series_pair O N := by
  obtain ⟨f, A, φ, a, b⟩ := (is_adic_power_series_pair O N).one_mem
  exact ⟨fun τ => c * f τ, A, .C ⟨c, h⟩ * φ, by simpa using a.qexpansion_smul c, fun P => by simp [← b]⟩
theorem modular_form_is_polynomial_in_j {F : dual_pair_separation → ℂ} (h : F ∈ is_adic_power_series_pair O N) (inv : ∀ g P, F (base_tag_true g P) = F P) :
    ∃ H : O[X], ∀ P, F P = aeval (modular_j_invariant_ratio P.τ) H := by
  obtain ⟨f, A, φ, a, b⟩ := h
  obtain ⟨H, -, -, e⟩ := single_function_q_expansion_conjecture_valuation_height_bounds_5_2 O ⊤ N A (fun n => φ.coeff n) f (zero_lt_one.trans Fact.out)
    (fun g τ => by obtain ⟨P, rfl⟩ := every_tau_is_a_period_point τ; rw [← b, ← inv g, b]; rfl) (fun _ => trivial) fun τ => by simpa using a τ
  exact ⟨H, fun P => (b P).trans (e _)⟩
def q_factor (P : dual_pair_separation) : ℂ := (2 * π) ^ 2 / P.u
variable (O N) in
def Hom (k : ℕ) (F : dual_pair_separation → ℂ) : Prop := ∃ φ ∈ is_adic_power_series_pair O N, F = φ * q_factor ^ k
theorem Hom.mul {k l : ℕ} {F G : dual_pair_separation → ℂ} (a : Hom O N k F) (b : Hom O N l G) : Hom O N (k + l) (F * G) := by
  obtain ⟨φ, a, rfl⟩ := a
  obtain ⟨ψ, b, rfl⟩ := b
  exact ⟨_, mul_mem a b, by ring⟩
theorem Hom.pow {k : ℕ} {F : dual_pair_separation → ℂ} (a : Hom O N k F) (n : ℕ) : Hom O N (k * n) (F ^ n) := by
  obtain ⟨φ, a, rfl⟩ := a
  exact ⟨_, pow_mem a n, by ring⟩
theorem Hom.eval_finset_sum_valuation_height_bounds_5 {ι : Type} {k : ℕ} {s : Finset ι} {F : ι → dual_pair_separation → ℂ} (h : ∀ i ∈ s, Hom O N k (F i)) :
    Hom O N k (∑ i ∈ s, F i) := by
  choose! φ a b using h
  exact ⟨_, sum_mem a, by rw [Finset.sum_mul]; exact Finset.sum_congr rfl b⟩
theorem Hom.coeff {ι : Type} {k : ℕ} {s : Finset ι} {F : ι → dual_pair_separation → ℂ} (h : ∀ i ∈ s, Hom O N k (F i)) (n : ℕ) :
    Hom O N (k * (s.card - n)) ((∏ i ∈ s, (X + C (F i))).coeff n) := by
  by_cases l : n ≤ s.card
  · rw [Finset.prod_X_add_C_coeff _ _ l]
    refine Hom.eval_finset_sum_valuation_height_bounds_5 fun t ht => ?_
    obtain ⟨t1, t2⟩ := Finset.mem_powersetCard.1 ht
    choose! φ a b using h
    refine ⟨_, prod_mem fun i hi => a i (t1 hi), ?_⟩
    rw [Finset.prod_congr rfl fun i hi => b i (t1 hi), Finset.prod_mul_distrib, Finset.prod_const, t2, pow_mul]
  · refine ⟨0, zero_mem _, (coeff_eq_zero_of_natDegree_lt ((natDegree_prod_le _ _).trans_lt ?_)).trans (by simp)⟩
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_lt (by simpa using l)
    compute_degree
theorem Hom.eval_exponential_tensor {k : ℕ} {F : dual_pair_separation → ℂ} (a : Hom O N (6 * k) F) : F ∈ is_adic_power_series_pair O N := by
  obtain ⟨φ, a, rfl⟩ := a
  obtain ⟨d, -, h⟩ := exists_integral_power_series_for_discriminant_inverse N (zero_lt_one.trans Fact.out)
  rw [pow_mul]
  refine mul_mem a (pow_mem ?_ k)
  convert integral_q_expansion_gives_modular_function (O := O) h (by simp) using 1
  funext P
  have : (π : ℂ) ≠ 0 := by simp
  rw [Pi.pow_apply, q_factor, div_pow, P.abbrev_polynomial_in_X, equals_pi12_discriminant]; field_simp
theorem c4_is_hom_weight_2 : Hom O N 2 dual_pair_separation.c₄ := by
  obtain ⟨d, h⟩ := e4_has_integer_power_series N (zero_lt_one.trans Fact.out)
  exact ⟨_, integral_q_expansion_gives_modular_function h (by simp), funext fun P => by simp only [dual_pair_separation.c₄, equals_pi4_E4, Pi.mul_apply, Pi.pow_apply, q_factor]; ring⟩
theorem c6_is_hom_weight_3 : Hom O N 3 dual_pair_separation.c₆ := by
  obtain ⟨d, h⟩ := e6_has_integer_power_series N (zero_lt_one.trans Fact.out)
  exact ⟨_, integral_q_expansion_gives_modular_function h (by simp), funext fun P => by simp only [dual_pair_separation.c₆, equals_pi6_E6, Pi.mul_apply, Pi.pow_apply, q_factor]; ring⟩
end
end modular_forms_core.A
