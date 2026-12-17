module
public import Proofs.graded_finite_sum_closure
public import Proofs.residue_integral_transform

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

def automorphism_data_structure.gamma_to_reduced_data {M : ℕ} (Γ : automorphism_data_structure g M) : Equiv.Perm (derivation_rank_kernel_structure g M) ×
    (derivation_rank_kernel_structure g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) × ZMod (8 * M ^ 2) :=
  (Γ.perm, fun a => (Γ.exponent a : ZMod (8 * M ^ 2)), (Γ.degree_3 : ZMod (8 * M ^ 2)),
    (Γ.n_degree : ZMod (8 * M ^ 2)))

private theorem root_of_unity_nonzero_gaussian_theta_transformations (M : ℕ) : root_of_unity_exponential M ≠ 0 := exp_ne_zero _

private theorem root_of_unity_order_gaussian_theta_transformations {M : ℕ} (hM : 0 < M) : root_of_unity_exponential M ^ (8 * M ^ 2) = 1 := by
  have hN : ((8 * M ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 8 * M ^ 2 ≠ 0)
  rw [root_of_unity_exponential, ← Complex.exp_nat_mul]
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private theorem root_of_unity_power_mod_gaussian_theta_transformations_3 {M : ℕ} (hM : 0 < M) {n m : ℕ}
    (h : (n : ZMod (8 * M ^ 2)) = m) : root_of_unity_exponential M ^ n = root_of_unity_exponential M ^ m := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [← Nat.div_add_mod n (8 * M ^ 2), ← Nat.div_add_mod m (8 * M ^ 2), pow_add, pow_add,
    pow_mul (root_of_unity_exponential M) (8 * M ^ 2), pow_mul (root_of_unity_exponential M) (8 * M ^ 2), root_of_unity_order_gaussian_theta_transformations hM, one_pow, one_pow, h]

private theorem scalar_action_cancellation {M n : ℕ} {F G : localized_ring_gaussian_theta_transformations g}
    (h : root_of_unity_exponential M ^ n • F = root_of_unity_exponential M ^ n • G) : F = G := by
  have hc : root_of_unity_exponential M ^ n ≠ 0 := pow_ne_zero n (root_of_unity_nonzero_gaussian_theta_transformations M)
  have h' := congrArg (fun H : localized_ring_gaussian_theta_transformations g => (root_of_unity_exponential M ^ n)⁻¹ • H) h
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h'

private theorem gamma_action_agrees_on_basis {M : ℕ} (hM : 0 < M) {Γ Γ' : automorphism_data_structure g M}
    (h : Γ.gamma_to_reduced_data = Γ'.gamma_to_reduced_data) (b : derivation_rank_kernel_structure g M) :
    Γ.comap_alg_hom (theta_series_with_characteristic M b) = Γ'.comap_alg_hom (theta_series_with_characteristic M b) := by
  have dg_deg_bot_eq : Γ.perm = Γ'.perm := congrArg Prod.fst h
  have exp_nilpotent_intertiner : ∀ a, (Γ.exponent a : ZMod (8 * M ^ 2)) = Γ'.exponent a := fun a =>
    congrFun (congrArg (fun k => k.2.1) h) a
  set a := Γ.perm.symm b
  have h1 := Γ.eisenstein_series_perm_formula a
  have h2 := Γ'.eisenstein_series_perm_formula a
  have hb : Γ.perm a = b := Γ.perm.apply_symm_apply b
  have hb' : Γ'.perm a = b := dg_deg_bot_eq ▸ hb
  rw [hb] at h1
  rw [hb', ← root_of_unity_power_mod_gaussian_theta_transformations_3 hM (exp_nilpotent_intertiner a)] at h2
  exact scalar_action_cancellation (h1.symm.trans h2)

private theorem gamma_action_agrees_on_tuple {M : ℕ} (hM : 0 < M) {Γ Γ' : automorphism_data_structure g M}
    (h : Γ.gamma_to_reduced_data = Γ'.gamma_to_reduced_data) (E : Fin g → derivation_rank_kernel_structure g M) :
    Γ.comap_alg_hom (frame_determinant_element M E) = Γ'.comap_alg_hom (frame_determinant_element M E) := by
  have dg_deg_bot_eq : Γ.perm = Γ'.perm := congrArg Prod.fst h
  have exp_nilpotent_intertiner : ∀ a, (Γ.exponent a : ZMod (8 * M ^ 2)) = Γ'.exponent a := fun a =>
    congrFun (congrArg (fun k => k.2.1) h) a
  have log_height_eq_2 : (Γ.degree_3 : ZMod (8 * M ^ 2)) = Γ'.degree_3 := congrArg (fun k => k.2.2.1) h
  set E' := Γ.perm.symm ∘ E
  have h1 := Γ.multi_eisenstein_perm_formula E'
  have h2 := Γ'.multi_eisenstein_perm_formula E'
  have hb : Γ.perm ∘ E' = E := funext fun j => Γ.perm.apply_symm_apply (E j)
  have hb' : Γ'.perm ∘ E' = E := dg_deg_bot_eq ▸ hb
  have hsum : ((Γ.degree_3 + ∑ i, Γ.exponent (E' i) : ℕ) : ZMod (8 * M ^ 2)) =
      ((Γ'.degree_3 + ∑ i, Γ'.exponent (E' i) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rw [log_height_eq_2]
    simp only [exp_nilpotent_intertiner]
  rw [hb] at h1
  rw [hb', ← root_of_unity_power_mod_gaussian_theta_transformations_3 hM hsum] at h2
  exact scalar_action_cancellation (h1.symm.trans h2)

theorem automorphism_data_structure.gamma_action_agrees_on_module {M : ℕ} (hM : 0 < M) {Γ Γ' : automorphism_data_structure g M}
    (h : Γ.gamma_to_reduced_data = Γ'.gamma_to_reduced_data) {F : localized_ring_gaussian_theta_transformations g} (hF : F ∈ generated_subalgebra_closure g M) : Γ.comap_alg_hom F = Γ'.comap_alg_hom F := by
  have hvol : (Γ.n_degree : ZMod (8 * M ^ 2)) = Γ'.n_degree := congrArg (fun k => k.2.2.2) h
  refine closure_under_algebraic_operations (p := fun F => Γ.comap_alg_hom F = Γ'.comap_alg_hom F) ?_ ?_ ?_ ?_ ?_ ?_ ?_ F hF
  · rw [AlgHom.commutes, AlgHom.commutes]
  · intro q
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (localized_ring_gaussian_theta_transformations g), AlgHom.commutes, AlgHom.commutes]
  · exact gamma_action_agrees_on_basis hM h
  · exact gamma_action_agrees_on_tuple hM h
  · intro F G _ _ hF hG
    simp only [map_add, hF, hG]
  · intro F G _ _ hF hG
    simp only [map_mul, hF, hG]
  · intro F _ hF f i
    set v := Function.update (fun s => theta_series_with_characteristic M (f s)) i F
    have ratio_le_sum_cross : (fun s => Γ.comap_alg_hom (v s)) = fun s => Γ'.comap_alg_hom (v s) := by
      funext s
      rcases eq_or_ne s i with rfl | hs
      · simp only [v, Function.update_self, hF]
      · simp only [v, Function.update_of_ne hs]
        exact gamma_action_agrees_on_basis hM h (f s)
    have h1 := Γ.residue_slash_commute v
    have h2 := Γ'.residue_slash_commute v
    rw [ratio_le_sum_cross, h2, root_of_unity_power_mod_gaussian_theta_transformations_3 hM hvol] at h1
    exact scalar_action_cancellation h1.symm

end bounded_height_framework_2.gaussian_theta_transformations
