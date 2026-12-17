module
public import Proofs.derivation_span_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.weight_below_after_subtracting_monomial

variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)

theorem iterated_derivation_succ {m : ℕ} (u : Fin (m + 1) → Derivation ℚ K K) :
    product_eval u = (u 0 : K →ₗ[ℚ] K) ∘ₗ product_eval fun j => u j.succ := by
  simp only [product_eval, List.ofFn_succ, List.prod_cons]
  rfl

theorem iterated_derivation_zero_wronskian_derivation_construction (u : Fin 0 → Derivation ℚ K K) : product_eval u = LinearMap.id := by
  simp only [product_eval, List.ofFn_zero, List.prod_nil]
  rfl

theorem multi_derivation_in_span {m j : ℕ} (h : j < m) (a : Fin j → Fin r) : product_eval (v ∘ a) ∈ span_of_composed_derivations v m :=
  Submodule.subset_span ⟨j, h, a, rfl⟩

theorem span_monotone_in_order {m n : ℕ} (h : m ≤ n) : span_of_composed_derivations v m ≤ span_of_composed_derivations v n :=
  Submodule.span_mono fun _ ⟨j, hj, a, ha⟩ => ⟨j, hj.trans_le h, a, ha⟩

theorem derivation_comp_smul_levniz_rule (D : Derivation ℚ K K) (k : K) (φ : K →ₗ[ℚ] K) :
    (D : K →ₗ[ℚ] K) ∘ₗ (k • φ) = D k • φ + k • ((D : K →ₗ[ℚ] K) ∘ₗ φ) := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, Derivation.coeFn_coe,
    Derivation.leibniz, smul_eq_mul]
  ring

theorem compose_derivation_increases_order (b : Fin r) {m : ℕ} {φ : K →ₗ[ℚ] K} (hφ : φ ∈ span_of_composed_derivations v m) :
    (v b : K →ₗ[ℚ] K) ∘ₗ φ ∈ span_of_composed_derivations v (m + 1) := by
  unfold span_of_composed_derivations at hφ
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, a, rfl⟩ := hx
    have h : product_eval (v ∘ (Fin.cons b a : Fin (j + 1) → Fin r)) = (v b : K →ₗ[ℚ] K) ∘ₗ product_eval (v ∘ a) := by
      rw [iterated_derivation_succ]
      simp [Function.comp_def]
    rw [← h]
    exact multi_derivation_in_span v (Nat.succ_lt_succ hj) _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [LinearMap.comp_add]
    exact add_mem hx hy
  | smul k x hx ihx =>
    rw [derivation_comp_smul_levniz_rule]
    exact add_mem (Submodule.smul_mem _ _ (span_monotone_in_order v m.le_succ hx)) (Submodule.smul_mem _ _ ihx)

theorem sum_comp_distribute_right {ι : Type} (s : Finset ι) (f : ι → K →ₗ[ℚ] K) (φ : K →ₗ[ℚ] K) :
    (∑ i ∈ s, f i) ∘ₗ φ = ∑ i ∈ s, f i ∘ₗ φ := by
  ext x
  simp [LinearMap.sum_apply]

theorem sum_comp_distribute_left {ι : Type} (s : Finset ι) (φ : K →ₗ[ℚ] K) (f : ι → K →ₗ[ℚ] K) :
    φ ∘ₗ ∑ i ∈ s, f i = ∑ i ∈ s, φ ∘ₗ f i := by
  ext x
  simp [LinearMap.sum_apply, map_sum]

theorem derivation_combo_comp_increases_order (c : Fin r → K) {m : ℕ} {φ : K →ₗ[ℚ] K} (hφ : φ ∈ span_of_composed_derivations v m) :
    ((∑ b, c b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ φ ∈ span_of_composed_derivations v (m + 1) := by
  rw [Derivation.coe_sum_linearMap, sum_comp_distribute_right]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [Derivation.coe_smul_linearMap, LinearMap.smul_comp]
  exact Submodule.smul_mem _ _ (compose_derivation_increases_order v b hφ)

def weighted_multi_derivation {m : ℕ} (c : Fin m → Fin r → K) : K →ₗ[ℚ] K :=
  ∑ a : Fin m → Fin r, (∏ j, c j (a j)) • (product_eval (v ∘ a) : K →ₗ[ℚ] K)

theorem weighted_multi_derivation_succ_decompose {m : ℕ} (c : Fin (m + 1) → Fin r → K) :
    weighted_multi_derivation v c = ∑ b, ∑ a : Fin m → Fin r,
      (c 0 b * ∏ j, c j.succ (a j)) • ((v b : K →ₗ[ℚ] K) ∘ₗ product_eval (v ∘ a)) := by
  rw [weighted_multi_derivation, ← (Fin.consEquiv fun _ => Fin r).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.prod_univ_succ, iterated_derivation_succ]
  simp [Function.comp_def]

theorem derivation_comp_weighted_multi_derivation {m : ℕ} (c : Fin (m + 1) → Fin r → K) (g : K) :
    ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ (g • weighted_multi_derivation v fun j => c j.succ) =
      (∑ b, ∑ a : Fin m → Fin r, (c 0 b * v b (g * ∏ j, c j.succ (a j))) • (product_eval (v ∘ a) : K →ₗ[ℚ] K)) +
        g • weighted_multi_derivation v c := by
  rw [weighted_multi_derivation_succ_decompose, weighted_multi_derivation, Derivation.coe_sum_linearMap, sum_comp_distribute_right]
  simp only [Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_comp_distribute_left, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Derivation.coe_smul_linearMap, LinearMap.smul_comp, smul_smul, derivation_comp_smul_levniz_rule]
  module

end bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.weight_below_after_subtracting_monomial

namespace bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.weight_below_after_subtracting_monomial

variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)

theorem mul_left_minus_weighted_in_span (m : ℕ) (c : Fin m → Fin r → K) (g : K) :
    (product_eval fun j => ∑ a, c j a • v a) ∘ₗ LinearMap.mulLeft ℚ g - g • weighted_multi_derivation v c ∈ span_of_composed_derivations v m := by
  induction m with
  | zero =>
    convert (span_of_composed_derivations v 0).zero_mem
    ext x
    simp [weighted_multi_derivation, iterated_derivation_zero_wronskian_derivation_construction]
  | succ m ih =>
    have h := add_mem (derivation_combo_comp_increases_order v (c 0) (ih (fun j => c j.succ)))
      (Submodule.sum_mem (span_of_composed_derivations v (m + 1)) fun b (_ : b ∈ Finset.univ) =>
        Submodule.sum_mem _ fun (a : Fin m → Fin r) (_ : a ∈ Finset.univ) =>
        Submodule.smul_mem _ (c 0 b * v b (g * ∏ j, c j.succ (a j))) (multi_derivation_in_span v m.lt_succ_self a))
    beta_reduce at h
    rw [LinearMap.comp_sub, derivation_comp_weighted_multi_derivation] at h
    have hw : (product_eval fun j : Fin (m + 1) => ∑ a, c j a • v a) =
        ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ product_eval fun j : Fin m => ∑ a, c j.succ a • v a :=
      iterated_derivation_succ _
    rw [hw, LinearMap.comp_assoc]
    convert h using 1
    abel

end bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.weight_below_after_subtracting_monomial

namespace bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance

theorem leibniz_compatibility_main : leibniz_compatibility := fun _ _ _ _ m v c g => weight_below_after_subtracting_monomial.mul_left_minus_weighted_in_span v m c g

end bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance
