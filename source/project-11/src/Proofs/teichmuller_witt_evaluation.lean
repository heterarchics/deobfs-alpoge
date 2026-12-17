import Proofs.finsupp_weighted_map
import Proofs.frobenius_height_bounds

noncomputable section

namespace multivariate_polynomial_homogeneous.adelic_transcendence_setup

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

theorem teichmuller_coeff_power_formula [CharP K p] (n : ℕ) (F : MvPolynomial ι ℤ) :
    map_stab p (fun _ : ι => n) K (map (Int.castRingHom K) F) =
      (aeval (teichm_ller_lift p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) := by
  have : CharP (computable_with_exp_bound K fun _ : ι => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (computable_with_exp_bound K fun _ : ι => n) p := ExpChar.prime Fact.out
  have h : (map_stab p (fun _ : ι => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (computable_with_exp_bound K fun _ : ι => n) p (n - 1)).comp
        (WittVector.constantCoeff.comp (aeval (teichm_ller_lift p (fun _ : ι => n) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by simp [iterateFrobenius_def, map_stab]
  exact RingHom.congr_fun h F

private def witt_index_single (m : ℕ) (l : ι) : tree_node_tree_pullback_submodule fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem teichmuller_const_coeff_is_X (m : ℕ) (l : ι) :
    (teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff 0 = X (witt_index_single m l) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private theorem teichmuller_of_X_power (m : ℕ) (l : ι) :
    map_stab p (fun _ : ι => m + 1) K (X l) = X (witt_index_single m l) ^ p ^ m := by
  rw [map_stab, aeval_X, teichmuller_const_coeff_is_X, Nat.add_sub_cancel]

private theorem weight_scaling_identity_teichmuller_witt_evaluation (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * monomial_weight p (witt_index_single m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [monomial_weight, witt_index_single, Nat.cast_pow, zero_add, pow_succ]
  field_simp

theorem const_coeff_power_in_ideal (m : ℕ) {κ : Type} (r : witt_vector_family p κ (computable_with_exp_bound K fun _ : ι => m + 1)) (k : ℕ)
    (i : κ) (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ bounded_height_framework.evaluation_submodule_bounded_height_framework p K (m + 1) k r := by
  have hd : field_extension_degree p (1 : κ → ℝ) (Finsupp.single (witt_index_single m i) (p ^ m)) = 1 := by
    rw [field_extension_degree, Finsupp.weight_single, nsmul_eq_mul]
    exact weight_scaling_identity_teichmuller_witt_evaluation m 1 i
  have hs : ∀ a ∈ (X (witt_index_single m i) ^ p ^ m : computable_with_exp_bound K fun _ : κ => m + 1).support,
      a = Finsupp.single (witt_index_single m i) (p ^ m) := fun a ha => by
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (witt_index_single m i) ^ p ^ m,
    Submodule.mem_inf.2 ⟨mem_closed_superlevel_iff.2 fun a ha => ?_, mem_closed_sublevel_iff.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (witt_index_single m i) ^ p ^ m) = _
    rw [map_pow, ev, aeval_X]
    rfl

theorem bounded_eval_membership (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀) (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    map_stab p (fun _ : ι => m + 1) K F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := weighted_degree_support.support_of_image_bounded (f := witt_index_single m)
    (e := fun _ => p ^ m) (fun l => teichmuller_of_X_power m l) hb
  have hw : field_extension_degree p τ (weighted_degree_support.up (witt_index_single m) (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    weighted_degree_support.finsupp_weight_map_up (fun l => weight_scaling_identity_teichmuller_witt_evaluation m τ l) a
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by exact_mod_cast le_totalDegree ha
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, t₀ * a l :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (hτ l ((mem_vars_iff_mem_support l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ ≤ t₀ * F.totalDegree := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hle ht

theorem ev_eq_eval_char_p [CharP K p] (m : ℕ) (F : MvPolynomial ι K) (z : ι → ℤ) :
    ev K (fun _ : ι => m + 1) (int_to_witt_vector p K z) (map_stab p (fun _ : ι => m + 1) K F) =
      eval (fun l => (z l : K)) F := by
  have : ExpChar K p := ExpChar.prime Fact.out
  rw [← AlgHom.comp_apply, map_stab, comp_aeval]
  refine (congrArg (fun x => aeval x F) (funext fun l => ?_)).trans rfl
  rw [teichmuller_const_coeff_is_X, Nat.add_sub_cancel, map_pow, ev, aeval_X]
  change WittVector.constantCoeff (z l : WittVector p K) ^ p ^ m = (z l : K)
  rw [map_intCast, ← iterateFrobenius_def, map_intCast]

theorem frobenius_eval_properties_placeholder : number_field_height_closure.frobenius_and_eval_properties := by
  intro p hp K hK hc ι hι n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨fun F => teichmuller_coeff_power_formula (m + 1) F, fun κ r k i hk => ?_,
    fun F τ t₀ ht hτ => bounded_eval_membership m F τ t₀ ht hτ, fun F z => ev_eq_eval_char_p m F z⟩
  rw [Nat.add_sub_cancel]
  exact const_coeff_power_in_ideal m r k i hk

end multivariate_polynomial_homogeneous.adelic_transcendence_setup
