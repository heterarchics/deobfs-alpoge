module
public import Proofs.commuting_derivations_height
import Proofs.iterated_derivation_span
import Proofs.valuation_ring_hom_properties_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
open bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance (product_eval)
open bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.composed_derivation_span (iterated_derivation_succ iterated_derivation_zero_wronskian_derivation_construction derivation_comp_smul_levniz_rule weighted_multi_derivation
  derivation_comp_weighted_multi_derivation sum_comp_distribute_right)
open bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity (add_preserves_val valuation_preserves_multiplication_valuation_ring_hom_and_derivations val_sum_on_A val_finprod valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations val_neg_on_sub)

section Expansion
variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K) (F : Set K)

private def generated_set_level_k (k : ℕ) : Set K :=
  {y | ∃ n ≤ k, ∃ a : Fin n → Fin r, ∃ f ∈ F, y = product_eval (v ∘ a) f}

private def generated_subring_level_k (k : ℕ) : Subring K := Subring.closure (generated_set_level_k v F k)

private def linear_map_module_level_m (m : ℕ) : AddSubgroup (K →ₗ[ℚ] K) :=
  AddSubgroup.closure
    {φ | ∃ n < m, ∃ a : Fin n → Fin r, ∃ κ ∈ generated_subring_level_k v F (m - n), φ = κ • product_eval (v ∘ a)}

private theorem iterated_derivation_cons_decomposition (b : Fin r) {n : ℕ} (a : Fin n → Fin r) :
    product_eval (v ∘ (Fin.cons b a : Fin (n + 1) → Fin r)) = (v b : K →ₗ[ℚ] K) ∘ₗ product_eval (v ∘ a) := by
  rw [iterated_derivation_succ]
  simp [Function.comp_def]

private theorem subring_monotone {k l : ℕ} (h : k ≤ l) : generated_subring_level_k v F k ≤ generated_subring_level_k v F l :=
  Subring.closure_mono fun _ ⟨n, hn, a, f, hf, hy⟩ => ⟨n, hn.trans h, a, f, hf, hy⟩

private theorem F_in_subring_zero {f : K} (hf : f ∈ F) : f ∈ generated_subring_level_k v F 0 :=
  Subring.subset_closure ⟨0, le_rfl, Fin.elim0, f, hf, by rw [iterated_derivation_zero_wronskian_derivation_construction]; rfl⟩

private theorem v_b_maps_subring_up (b : Fin r) {k : ℕ} {y : K} (hy : y ∈ generated_subring_level_k v F k) :
    v b y ∈ generated_subring_level_k v F (k + 1) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn, a, f, hf, rfl⟩ := hx
    refine Subring.subset_closure ⟨n + 1, by omega, Fin.cons b a, f, hf, ?_⟩
    rw [iterated_derivation_cons_decomposition]
    rfl
  | zero => simp
  | one => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | neg x _ hx =>
    rw [map_neg]
    exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (subring_monotone v F k.le_succ hx') hy)
      (mul_mem (subring_monotone v F k.le_succ hy') hx)

private theorem derivation_composition_raises_level (c : Fin r → K) (hc : ∀ b, c b ∈ generated_subring_level_k v F 0) {m : ℕ}
    {φ : K →ₗ[ℚ] K} (hφ : φ ∈ linear_map_module_level_m v F m) :
    ((∑ b, c b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ φ ∈ linear_map_module_level_m v F (m + 1) := by
  induction hφ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn, a, κ, hκ, rfl⟩ := hx
    rw [Derivation.coe_sum_linearMap, sum_comp_distribute_right]
    refine AddSubgroup.sum_mem _ fun b _ => ?_
    rw [Derivation.coe_smul_linearMap, LinearMap.smul_comp, derivation_comp_smul_levniz_rule, smul_add,
      smul_smul, smul_smul, ← iterated_derivation_cons_decomposition]
    refine add_mem (AddSubgroup.subset_closure ⟨n, by omega, a, _, ?_, rfl⟩)
      (AddSubgroup.subset_closure ⟨n + 1, by omega, Fin.cons b a, _, ?_, rfl⟩)
    · refine mul_mem (subring_monotone v F (Nat.zero_le _) (hc b)) ?_
      rw [show m + 1 - n = m - n + 1 by omega]
      exact v_b_maps_subring_up v F b hκ
    · refine mul_mem (subring_monotone v F (Nat.zero_le _) (hc b)) ?_
      rwa [show m + 1 - (n + 1) = m - n by omega]
  | zero =>
    rw [LinearMap.comp_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [LinearMap.comp_add]
    exact add_mem hx hy
  | neg x _ hx =>
    rw [LinearMap.comp_neg]
    exact neg_mem hx

private theorem mul_left_minus_expansion_in_module {h : K} (hh : h ∈ F) : ∀ (m : ℕ) (c : Fin m → Fin r → K),
    (∀ j b, c j b ∈ F) →
    (product_eval fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h - h • weighted_multi_derivation v c ∈
      linear_map_module_level_m v F m
  | 0, c, _ => by
    convert (linear_map_module_level_m v F 0).zero_mem
    ext x
    simp [weighted_multi_derivation, iterated_derivation_zero_wronskian_derivation_construction]
  | m + 1, c, hc => by
    have h1 := derivation_composition_raises_level v F (c 0) (fun b => F_in_subring_zero v F (hc 0 b))
      (mul_left_minus_expansion_in_module hh m (fun j => c j.succ) fun j b => hc _ _)
    rw [LinearMap.comp_sub, derivation_comp_weighted_multi_derivation] at h1
    have h2 : (∑ b, ∑ a : Fin m → Fin r,
        (c 0 b * v b (h * ∏ j, c j.succ (a j))) • (product_eval (v ∘ a) : K →ₗ[ℚ] K)) ∈
          linear_map_module_level_m v F (m + 1) := by
      refine AddSubgroup.sum_mem _ fun b _ => AddSubgroup.sum_mem _ fun a _ =>
        AddSubgroup.subset_closure ⟨m, m.lt_succ_self, a, _, ?_, rfl⟩
      rw [show m + 1 - m = 0 + 1 by omega]
      refine mul_mem (subring_monotone v F (Nat.zero_le _) (F_in_subring_zero v F (hc 0 b)))
        (v_b_maps_subring_up v F b (mul_mem (F_in_subring_zero v F hh) ?_))
      exact prod_mem fun j _ => F_in_subring_zero v F (hc _ _)
    have hw : (product_eval fun j : Fin (m + 1) => ∑ b, c j b • v b) =
        ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ
          product_eval fun j : Fin m => ∑ b, c j.succ b • v b :=
      iterated_derivation_succ _
    rw [hw, LinearMap.comp_assoc]
    convert add_mem h1 h2 using 1
    abel

private theorem expansion_formula_derivation_lift_properties {m : ℕ} (c : Fin m → Fin r → K) (x : K) :
    weighted_multi_derivation v c x = ∑ a : Fin m → Fin r, (∏ j, c j (a j)) * product_eval (v ∘ a) x := by
  rw [weighted_multi_derivation, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul]

private theorem valuation_preservation_under_module {τ : Type} [Fintype τ] (z : valuation_data_diophantine_approximation_framework_2 K ℚ) {m : ℕ} (x : τ → K)
    (y : τ → ℚ)
    (hS : generated_subring_level_k v F m ≤ z.A) (hx : ∀ n < m, ∀ (a : Fin n → Fin r) l, product_eval (v ∘ a) (x l) ∈ z.A)
    (hy : ∀ n < m, ∀ a : Fin n → Fin r, ∑ l, y l * z.val (product_eval (v ∘ a) (x l)) = 0)
    {φ : K →ₗ[ℚ] K} (hφ : φ ∈ linear_map_module_level_m v F m) :
    (∀ l, φ (x l) ∈ z.A) ∧ ∑ l, y l * z.val (φ (x l)) = 0 := by
  induction hφ using AddSubgroup.closure_induction with
  | mem φ hφ =>
    obtain ⟨n, hn, a, κ, hκ, rfl⟩ := hφ
    have hκ' : κ ∈ z.A := hS (subring_monotone v F (Nat.sub_le m n) hκ)
    simp only [LinearMap.smul_apply, smul_eq_mul]
    refine ⟨fun l => mul_mem hκ' (hx n hn a l), ?_⟩
    simp_rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hκ' (hx n hn a _)]
    rw [show ∑ l, y l * (z.val κ * z.val (product_eval (v ∘ a) (x l))) =
        z.val κ * ∑ l, y l * z.val (product_eval (v ∘ a) (x l)) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring, hy n hn a, mul_zero]
  | zero => simp [valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
  | add φ ψ _ _ hφ hψ =>
    simp only [LinearMap.add_apply]
    refine ⟨fun l => add_mem (hφ.1 l) (hψ.1 l), ?_⟩
    simp_rw [add_preserves_val z (hφ.1 _) (hψ.1 _), mul_add]
    rw [Finset.sum_add_distrib, hφ.2, hψ.2, add_zero]
  | neg φ _ hφ =>
    simp only [LinearMap.neg_apply]
    refine ⟨fun l => neg_mem (hφ.1 l), ?_⟩
    simp_rw [val_neg_on_sub z (hφ.1 _), mul_neg]
    rw [Finset.sum_neg_distrib, hφ.2, neg_zero]

end Expansion

theorem derivation_product_expansion_identity_result : derivation_product_expansion_identity_derivation_lift_properties := by
  intro K τ _ _ _ z r m v c h x y hA hy
  classical
  set F : Set K := insert h (Set.range fun p : Fin m × Fin r => c p.1 p.2)
  have hF : ∀ f ∈ F, ∀ n ≤ m, ∀ a : Fin n → Fin r, product_eval (v ∘ a) f ∈ z.A := by
    rintro f (rfl | ⟨⟨j, b⟩, rfl⟩) n hn a
    · exact (hA n hn a).1
    · exact (hA n hn a).2.1 j b
  have hS : generated_subring_level_k v F m ≤ z.A := by
    refine (Subring.closure_le).2 ?_
    rintro _ ⟨n, hn, a, f, hf, rfl⟩
    exact hF f hf n hn a
  have all_f_in_z_a : ∀ f ∈ F, f ∈ z.A := fun f hf => by
    simpa [iterated_derivation_zero_wronskian_derivation_construction] using hF f hf 0 (Nat.zero_le m) Fin.elim0
  have hxA : ∀ n ≤ m, ∀ (a : Fin n → Fin r) l, product_eval (v ∘ a) (x l) ∈ z.A :=
    fun n hn a => (hA n hn a).2.2
  have ideal_restriction_norm_bound := valuation_preservation_under_module v F z x y hS (fun n hn => hxA n hn.le) hy
    (mul_left_minus_expansion_in_module v F (Set.mem_insert h _) m c fun j b => Or.inr ⟨(j, b), rfl⟩)
  have x_minus_base : h ∈ z.A := all_f_in_z_a h (Set.mem_insert h _)
  have hermitian_matrix_eq : ∀ j b, c j b ∈ z.A := fun j b => all_f_in_z_a _ (Or.inr ⟨(j, b), rfl⟩)
  have shift_span_pair_third : ∀ a : Fin m → Fin r, ∏ j, c j (a j) ∈ z.A := fun a => prod_mem fun j _ => hermitian_matrix_eq _ _
  have h_witness_29 : ∀ l, weighted_multi_derivation v c (x l) ∈ z.A := fun l => by
    rw [expansion_formula_derivation_lift_properties]
    exact sum_mem fun a _ => mul_mem (shift_span_pair_third a) (hxA m le_rfl a l)
  have h_final : ∀ l, z.val (weighted_multi_derivation v c (x l)) =
      ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) * z.val (product_eval (v ∘ a) (x l)) := fun l => by
    rw [expansion_formula_derivation_lift_properties]
    rw [val_sum_on_A z _ _ fun a _ => mul_mem (shift_span_pair_third a) (hxA m le_rfl a l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (shift_span_pair_third a) (hxA m le_rfl a l), val_finprod z _ _ fun j _ => hermitian_matrix_eq _ _]
  have hsplit : ∀ l, (product_eval fun j => ∑ b, c j b • v b) (h * x l) =
      ((product_eval fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h - h • weighted_multi_derivation v c) (x l) +
        h * weighted_multi_derivation v c (x l) := fun l => by
    simp
  calc ∑ l, y l * z.val ((product_eval fun j => ∑ b, c j b • v b) (h * x l))
      = ∑ l, y l * z.val (((product_eval fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h -
          h • weighted_multi_derivation v c) (x l)) + ∑ l, y l * (z.val h * z.val (weighted_multi_derivation v c (x l))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hsplit l, add_preserves_val z (ideal_restriction_norm_bound.1 l) (mul_mem x_minus_base (h_witness_29 l)), valuation_preserves_multiplication_valuation_ring_hom_and_derivations z x_minus_base (h_witness_29 l), mul_add]
    _ = z.val h * ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) *
          ∑ l, y l * z.val (product_eval (v ∘ a) (x l)) := by
        rw [ideal_restriction_norm_bound.2, zero_add]
        simp_rw [h_final, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
        ring

end bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
