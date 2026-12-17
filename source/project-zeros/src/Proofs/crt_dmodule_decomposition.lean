module

public import Proofs.measure_approximation_bound
public import Proofs.crt_zmod_gauss_sum
public import Proofs.geometric_sum_crt_factorization

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace spectral_character_approximation.crt_dmodule_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

def chinese_remainder_decomposition_equiv (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    vec_mod_q D ((G.q₀ : ℕ) ^ G.n) × vec_mod_q D M' ≃ vec_mod_q D (G.M 0) :=
  crt_zmod_equivalence.finprod_crt_equiv _ _ _ hM.symm

def q0_component_projection (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    product_finite_type → vec_mod_q D ((G.q₀ : ℕ) ^ G.n) :=
  fun ω => ((chinese_remainder_decomposition_equiv G M' hM).symm (basis_representation_round_trip.top G 0 ω)).1

def prime_component_projection (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) :
    product_finite_type → vec_mod_q D M' :=
  fun ω => ((chinese_remainder_decomposition_equiv G M' hM).symm (basis_representation_round_trip.top G j ω)).2

namespace crt_polynomial_factorization

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

theorem top_decomposition_formula (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : product_finite_type) :
    basis_representation_round_trip.top G j ω = chinese_remainder_decomposition_equiv G M' hM (mod_qn_lift G (fun k => G.X k ω),
      mod_Mprime_lift G M' (fun k => G.X k ω) + mod_Mprime_combined G M' (G.sign_order_encard_bounds j ω) (G.polynomial_closure j ω)) := by
  funext d
  rw [top_formula G hπ, chinese_remainder_decomposition_equiv, crt_zmod_equivalence.finprod_crt_equiv_apply]
  simp only [mod_qn_lift, mod_Mprime_lift, mod_Mprime_combined, Pi.add_apply, ← Nat.cast_add, ZMod.val_natCast]
  obtain ⟨w, h_w_def_2⟩ : ∃ w, w = weighted_sum_def_crt_polynomial_factorization G (fun k => G.X k ω) d / (G.q₀ : ℕ) ^ G.n +
      (geometric_sum_def G * (G.sign_order_encard_bounds j ω d).val + (G.q₀ : ℕ) ^ log_sq_ceiling G * (G.polynomial_closure j ω d).val) := ⟨_, rfl⟩
  rw [← h_w_def_2]
  have hL := Nat.mod_add_div (weighted_sum_def_crt_polynomial_factorization G (fun k => G.X k ω) d) ((G.q₀ : ℕ) ^ G.n)
  have hw := Nat.mod_add_div w M'
  have key : weighted_sum_def_crt_polynomial_factorization G (fun k => G.X k ω) d + (G.q₀ : ℕ) ^ G.n * geometric_sum_def G * (G.sign_order_encard_bounds j ω d).val + G.S * (G.polynomial_closure j ω d).val =
      weighted_sum_def_crt_polynomial_factorization G (fun k => G.X k ω) d % (G.q₀ : ℕ) ^ G.n + (G.q₀ : ℕ) ^ G.n * (w % M') + G.M 0 * (w / M') := by
    rw [hM, S_formula]
    zify at hL hw h_w_def_2 ⊢
    linear_combination -hL - ((G.q₀ : ℕ) : ℤ) ^ G.n * hw - ((G.q₀ : ℕ) : ℤ) ^ G.n * h_w_def_2
  rw [key, Nat.cast_add _ (G.M 0 * (w / M')), Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

theorem main_identity_pi_factorization (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (ω : product_finite_type) : q0_component_projection G M' hM ω = mod_qn_lift G (fun k => G.X k ω) := by
  unfold q0_component_projection
  rw [top_decomposition_formula G hπ M' hM 0 ω, Equiv.symm_apply_apply]

theorem decomposition_crt_polynomial_factorization (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : product_finite_type) :
    prime_component_projection G M' hM j ω = mod_Mprime_lift G M' (fun k => G.X k ω) + mod_Mprime_combined G M' (G.sign_order_encard_bounds j ω) (G.polynomial_closure j ω) := by
  unfold prime_component_projection
  rw [top_decomposition_formula G hπ M' hM j ω, Equiv.symm_apply_apply]

end crt_polynomial_factorization

theorem satisfies_crt_lift_independence_preservation (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hN : G.N = 2) (hn : 0 < G.n)
    (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    uniform_random_variable (fun ω => (q0_component_projection G M' hM ω, prime_component_projection G M' hM 0 ω, prime_component_projection G M' hM 1 ω,
      fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) := by
  classical
  have hM' := crt_polynomial_factorization.M_zero_uniqueness G hM
  have h1 := (indep_pair_iff_probabilistic_independence_bounds_3 (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun i : Fin G.N => (G.sign_order_encard_bounds i ω, G.polynomial_closure i ω)))).mp G.unit_interval_measure
  have h2 := (indep_pair_iff_probabilistic_independence_bounds_3 (E := G.Z)
    (E' := fun ω => (G.R ω, fun i : Fin G.N => (G.sign_order_encard_bounds i ω, G.polynomial_closure i ω)))).mp h1.2.1
  have h3 := (indep_pair_iff_probabilistic_independence_bounds_3 (E := G.R) (E' := fun ω (i : Fin G.N) => (G.sign_order_encard_bounds i ω, G.polynomial_closure i ω))).mp h2.2.1
  have valuation_bound_submodule_2 : 0 < G.N := by omega
  have hN1 : 1 < G.N := by omega
  let snd_block_projection_continuous : (Fin G.N → vec_mod_q D G.field_R_bound × vec_mod_q D G.B₀) → (vec_mod_q D G.field_R_bound × vec_mod_q D G.B₀) × (vec_mod_q D G.field_R_bound × vec_mod_q D G.B₀) :=
    fun f => (f ⟨0, valuation_bound_submodule_2⟩, f ⟨1, hN1⟩)
  have hbij : Function.Bijective snd_block_projection_continuous := by
    constructor
    · intro f g hfg
      funext i
      obtain ⟨v, boolean_component_weight⟩ := i
      have hv' : v = 0 ∨ v = 1 := by omega
      rcases hv' with rfl | rfl
      · exact congrArg Prod.fst hfg
      · exact congrArg Prod.snd hfg
    · intro q
      refine ⟨fun i => if i.1 = 0 then q.1 else q.2, ?_⟩
      simp [snd_block_projection_continuous]
  have hcp : uniform_random_variable (shifted_pair (fun ω => (G.sign_order_encard_bounds 0 ω, G.polynomial_closure 0 ω)) (fun ω => (G.sign_order_encard_bounds 1 ω, G.polynomial_closure 1 ω))) :=
    independent_family_measure.indep_equiv_map h3.2.1 (Equiv.ofBijective snd_block_projection_continuous hbij)
  obtain ⟨hc0, hc1, h_witness_29⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hcp
  have hV0 := crt_polynomial_factorization.lifted_function_preserves_property G hn hM'.symm (R := G.sign_order_encard_bounds 0) (Z := G.polynomial_closure 0) hc0
  have hV1 := crt_polynomial_factorization.lifted_function_preserves_property G hn hM'.symm (R := G.sign_order_encard_bounds 1) (Z := G.polynomial_closure 1) hc1
  have h_indep_crt_factorization : Indep (fun ω => crt_polynomial_factorization.mod_Mprime_combined G M' (G.sign_order_encard_bounds 0 ω) (G.polynomial_closure 0 ω))
      (fun ω => crt_polynomial_factorization.mod_Mprime_combined G M' (G.sign_order_encard_bounds 1 ω) (G.polynomial_closure 1 ω)) :=
    h_witness_29.mono (fun ω ω' e => by obtain ⟨idempotent_commutes_with_a, matrix_dim⟩ := Prod.mk.inj e; simp only [idempotent_commutes_with_a, matrix_dim])
      (fun ω ω' e => by obtain ⟨idempotent_commutes_with_a, matrix_dim⟩ := Prod.mk.inj e; simp only [idempotent_commutes_with_a, matrix_dim])
  have h_exp_v_ge_one := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hV0, hV1, h_indep_crt_factorization⟩
  have h_sieve_params : Indep (fun ω (k : Fin G.n) => G.X k ω) (shifted_pair (fun ω => crt_polynomial_factorization.mod_Mprime_combined G M' (G.sign_order_encard_bounds 0 ω) (G.polynomial_closure 0 ω))
      (fun ω => crt_polynomial_factorization.mod_Mprime_combined G M' (G.sign_order_encard_bounds 1 ω) (G.polynomial_closure 1 ω))) :=
    h1.2.2.mono (independent_family_measure.indep_self _) (fun ω ω' e => by
      have eval_rename_sum_inr_eq_aeval_map := congrArg (fun p => p.2.2) e
      have idempotent_commutes_with_a := congrFun eval_rename_sum_inr_eq_aeval_map ⟨0, valuation_bound_submodule_2⟩
      have matrix_dim := congrFun eval_rename_sum_inr_eq_aeval_map ⟨1, hN1⟩
      obtain ⟨h_smooth_eq, h_snd_eq⟩ := Prod.mk.inj idempotent_commutes_with_a
      obtain ⟨intertwining_data_trivial, h_b_eq_2⟩ := Prod.mk.inj matrix_dim
      simp only at h_smooth_eq h_snd_eq intertwining_data_trivial h_b_eq_2
      simp only [shifted_pair, h_smooth_eq, h_snd_eq, intertwining_data_trivial, h_b_eq_2])
  let cF : (∀ k : Fin G.n, vec_mod_q D (G.modulus_exponent_shifted k)) → vec_mod_q D M' :=
    fun x d => ((crt_polynomial_factorization.weighted_sum_eval_crt_polynomial_factorization G x d / (G.q₀ : ℕ) ^ G.n : ℕ) : ZMod M')
  have h_approx_cond_14 := Indep.rel_update h_exp_v_ge_one h_sieve_params.symm fun x => Equiv.addRight (cF x, cF x)
  have aeval_gen_zero : uniform_random_variable (fun ω => crt_polynomial_factorization.crt_decomposition_hom G (fun k : Fin G.n => G.X k ω)) :=
    h1.1.comp (surjective_add_hom_is_measurable _ (crt_polynomial_factorization.crt_decomposition_surjective G hn))
  have hind := h_approx_cond_14.2.symm.mono (Y := fun ω => crt_polynomial_factorization.crt_decomposition_hom G (fun k : Fin G.n => G.X k ω))
    (fun ω ω' e => congrArg (crt_polynomial_factorization.crt_decomposition_hom G) e) (independent_family_measure.indep_self _)
  have hP := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨aeval_gen_zero, h_approx_cond_14.1, hind⟩
  let matrix_pair : (vec_mod_q D ((G.q₀ : ℕ) ^ G.n) × (∀ k : {k : Fin G.n // 1 ≤ k.1}, vec_mod_q D (G.modulus_exponent_shifted k.1))) ×
      (vec_mod_q D M' × vec_mod_q D M') ≃ vec_mod_q D ((G.q₀ : ℕ) ^ G.n) × vec_mod_q D M' × vec_mod_q D M' ×
        (∀ k : {k : Fin G.n // 1 ≤ k.1}, vec_mod_q D (G.modulus_exponent_shifted k.1)) :=
    { toFun := fun q => (q.1.1, q.2.1, q.2.2, q.1.2)
      invFun := fun q => ((q.1, q.2.2.2), (q.2.1, q.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hU := independent_family_measure.indep_equiv_map hP matrix_pair
  have heq : (fun ω => (q0_component_projection G M' hM ω, prime_component_projection G M' hM 0 ω, prime_component_projection G M' hM 1 ω,
      fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) = fun ω => matrix_pair (shifted_pair
        (fun ω => crt_polynomial_factorization.crt_decomposition_hom G (fun k : Fin G.n => G.X k ω))
        (fun ω => (Equiv.addRight (cF fun k : Fin G.n => G.X k ω, cF fun k : Fin G.n => G.X k ω))
          ((shifted_pair (fun ω => crt_polynomial_factorization.mod_Mprime_combined G M' (G.sign_order_encard_bounds 0 ω) (G.polynomial_closure 0 ω))
            (fun ω => crt_polynomial_factorization.mod_Mprime_combined G M' (G.sign_order_encard_bounds 1 ω) (G.polynomial_closure 1 ω))) ω)) ω) := by
    funext ω
    have hc : crt_polynomial_factorization.mod_Mprime_lift G M' (fun k => G.X k ω) = cF fun k : Fin G.n => G.X k ω := by
      funext d
      simp only [crt_polynomial_factorization.mod_Mprime_lift, cF, crt_polynomial_factorization.X_eval_equals_weighted_sum]
    have he : crt_polynomial_factorization.mod_qn_lift G (fun k => G.X k ω) = (crt_polynomial_factorization.crt_decomposition_hom G fun k : Fin G.n => G.X k ω).1 := by
      funext d
      simp only [crt_polynomial_factorization.mod_qn_lift, crt_polynomial_factorization.X_eval_equals_weighted_sum]
      rfl
    rw [crt_polynomial_factorization.main_identity_pi_factorization G hπ M' hM, crt_polynomial_factorization.decomposition_crt_polynomial_factorization G hπ M' hM, crt_polynomial_factorization.decomposition_crt_polynomial_factorization G hπ M' hM, hc, he]
    simp only [matrix_pair, Equiv.coe_fn_mk, shifted_pair, Equiv.coe_addRight, Prod.mk_add_mk, add_comm]
    rfl
  rw [heq]
  exact hU

end spectral_character_approximation.crt_dmodule_decomposition
