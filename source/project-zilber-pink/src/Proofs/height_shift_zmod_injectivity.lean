import Proofs.sieve_height_bounds
import Proofs.q_power_monotonicity_3

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system

private theorem height_shift_by_integer_bound (hF : height_log_max_one_inequalities) {F : Type} [Field F] [NumberField F]
    (s : 𝓞 F) {N : ℤ} {H : ℕ} (hN : |N| ≤ H) : log_house (s - (N : 𝓞 F)) ≤ log_house s + H + 1 := by
  obtain ⟨-, -, -, -, hneg, -, hint, -⟩ := hF (N : 𝓞 F) s
  obtain ⟨-, -, -, bound_add_diophantine_approximation_bounds_7, -⟩ := hF s (-(N : 𝓞 F))
  have h_reduction_bound : |(N : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hN
  have exp_nilpotent_intertiner : (H : ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp (H : ℝ)]
  have hN' := hint N H (Nat.cast_nonneg H) (h_reduction_bound.trans exp_nilpotent_intertiner)
  rw [sub_eq_add_neg]
  linarith

private theorem zmod_lift_injective_sieve_bilinear_intersection_axioms {p H : ℕ} {a b : ℤ} (hp : 2 * H < p) (ha : |a| ≤ H)
    (hb : |b| ≤ H) (e : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := abs_le.1 hb
  have hlt : |b - a| < (p : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm

theorem prop_chain_c_instance : prop_chain_c_sieve_bilinear_intersection_axioms := by
  intro hM hF A n S k R H N z C s X T hs hH hX hT
  have L := hM S
  obtain ⟨f, g, hfg, hg, h_main_bound_2⟩ := S.f_prime_additive.base_structure_exists.red C
  have h_k_le_d : (0 : ℝ) ≤ 2 * (k * R) := by positivity
  have hg' : is_admissible_log_weight g (2 * (k * R) * X) :=
    ⟨hg.1, fun t => (hg.2 t).trans (mul_le_mul_of_nonneg_left hX h_k_le_d)⟩
  have m1 := L.ae_bound hfg hg' S.h_eta_pos_3
  have nonvanishing_log_representation : ∀ v, local_height_weight (s - (N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) ≤ T := fun v =>
    (hF (s - (N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) 0).2.1.trans ((height_shift_by_integer_bound hF s (C.le v)).trans hT)
  have double_poly_map := L.all Finset.univ (2 * T) (fun v P => IsUnit (P.2 (s - (N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2))))
    fun v _ => L.unit _ T (sub_ne_zero.2 (hs v)) (nonvanishing_log_representation v)
  have ad_J_is_idempotent_cubed : S.weight_exception_sum_bound 0 fun P : A.e7_structure => Function.Injective fun v => (N v : ZMod P.1) :=
    L.of_forall fun P hP v w e =>
      C.inj (zmod_lift_injective_sieve_bilinear_intersection_axioms (hH.trans_le (S.hP P hP).1) (C.le v) (C.le w) e)
  refine L.mono (L.and (L.and ad_J_is_idempotent_cubed double_poly_map) m1) ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)
  · rintro P hP ⟨⟨hinj, hunit⟩, hfP⟩
    have hu : ∀ v, IsUnit (P.2 s - (N v : witt_vector_over_Zp P.1)) := fun v => by
      simpa only [map_sub, map_intCast] using hunit v (Finset.mem_univ v)
    refine ⟨hinj, hu, Real.le_sqrt_of_sq_le ?_⟩
    calc _ ≤ 4 * (k * R) * f P := h_main_bound_2 P s (hH.trans_le (S.hP P hP).1) hu
      _ ≤ 4 * (k * R) * S.η := mul_le_mul_of_nonneg_left hfP (by positivity)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
