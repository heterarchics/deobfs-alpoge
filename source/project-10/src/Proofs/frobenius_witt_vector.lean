module
public import Proofs.diophantine_approximation_2
public import Proofs.finsupp_weighted_map

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.shift_invariance_bounds

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

theorem frobenius_coeff_zero_pow_filtered_submodule_main_theorem [CharP K p] (n : ℕ) (F : MvPolynomial ι ℤ) :
    map_stab p (fun _ : ι => n) K (map (Int.castRingHom K) F) =
      (aeval (teichm_ller_lift p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (computable_with_exp_bound K fun _ : ι => n) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (computable_with_exp_bound K fun _ : ι => n) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (map_stab p (fun _ : ι => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (computable_with_exp_bound K fun _ : ι => n) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (teichm_ller_lift p (fun _ : ι => n) K)).toRingHom) := by
    have ext : ∀ f g : MvPolynomial ι ℤ →+* computable_with_exp_bound K (fun _ : ι => n), (∀ l, f (X l) = g (X l)) → f = g :=
      fun f g hfg => MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) a) hfg
    refine ext _ _ fun l => ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, map_stab]
      rfl
  have := RingHom.congr_fun h F
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this

def embed_index_with_zero_witness (m : ℕ) (l : ι) : tree_node_tree_pullback_submodule fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem coeff_zero_equals_X (m : ℕ) (l : ι) :
    (teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff 0 = X (embed_index_with_zero_witness m l) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl

theorem teichmuller_X_pow (m : ℕ) (l : ι) :
    map_stab p (fun _ : ι => m + 1) K (X l) = X (embed_index_with_zero_witness m l) ^ p ^ m := by
  rw [map_stab, aeval_X, coeff_zero_equals_X, Nat.add_sub_cancel]

theorem norm_coeff_times_frobenius_eq_one (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * monomial_weight p (embed_index_with_zero_witness m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [monomial_weight, embed_index_with_zero_witness, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem coeff_zero_pow_p_mem_witt_vector (m : ℕ) {κ : Type} (r : tree_truncation_data p κ (computable_with_exp_bound K fun _ : ι => m + 1)) (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ evaluation_submodule_bounded_height_framework p K (m + 1) k r := by
  have hd : dual_vector_sum_formula p (1 : κ → ℝ)
      (Finsupp.single (embed_index_with_zero_witness m i) (p ^ m)) = 1 := by
    rw [dual_vector_sum_formula, Finsupp.weight_single, nsmul_eq_mul]
    exact norm_coeff_times_frobenius_eq_one m 1 i
  have hs : ∀ a ∈ (X (embed_index_with_zero_witness m i) ^ p ^ m :
      computable_with_exp_bound K fun _ : κ => m + 1).support, a = Finsupp.single (embed_index_with_zero_witness m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (embed_index_with_zero_witness m i) ^ p ^ m, Submodule.mem_inf.2 ⟨mem_closed_superlevel_iff.2 fun a ha => ?_,
    mem_closed_sublevel_iff.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · show ev K (fun _ : κ => m + 1) r (X (embed_index_with_zero_witness m i) ^ p ^ m) = _
    rw [map_pow, ev, aeval_X]
    rfl

theorem frobenius_twist_valuation_bound (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    map_stab p (fun _ : ι => m + 1) K F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := weighted_degree_support.support_of_image_bounded
    (f := embed_index_with_zero_witness m) (e := fun _ => p ^ m)
    (fun l => teichmuller_X_pow m l) hb
  have hw : dual_vector_sum_formula p τ (weighted_degree_support.up (embed_index_with_zero_witness m)
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    weighted_degree_support.finsupp_weight_up (fun l => norm_coeff_times_frobenius_eq_one m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht

theorem eval_frobenius_power [CharP K p] (m : ℕ) (F : MvPolynomial ι K) (z : ι → ℤ) :
    ev K (fun _ : ι => m + 1) (int_to_witt_vector p K z) (map_stab p (fun _ : ι => m + 1) K F) = eval (fun l => (z l : K)) F := by
  haveI : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  rw [← AlgHom.comp_apply, map_stab, comp_aeval]
  refine (congrArg (fun x => aeval x F) (funext fun l => ?_)).trans rfl
  rw [coeff_zero_equals_X, Nat.add_sub_cancel, map_pow, ev, aeval_X]
  show (WittVector.constantCoeff ((z l : WittVector p K))) ^ p ^ m = (z l : K)
  rw [map_intCast, ← iterateFrobenius_def, map_intCast]

end

theorem frobenius_coefficient_properties_main : frobenius_coefficient_properties := by
  intro p hp K hK hc ι hι n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨fun F => frobenius_coeff_zero_pow_filtered_submodule_main_theorem (m + 1) F, fun κ r k i hk => ?_,
    fun F τ t₀ ht hτ => frobenius_twist_valuation_bound m F τ t₀ ht hτ, fun F z => eval_frobenius_power m F z⟩
  rw [Nat.add_sub_cancel]
  exact coeff_zero_pow_p_mem_witt_vector m r k i hk

end bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
