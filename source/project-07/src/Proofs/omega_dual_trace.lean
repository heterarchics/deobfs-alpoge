module

public import Proofs.dual_basis_integrality
public import Proofs.transcendental_adjoin_integrality
public import Proofs.ramification_kahler_derivations

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
namespace omega_dual_trace

open Polynomial IntermediateField Module

section Dual

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K)

theorem aeval_commutes_with_algebra_map_omega_dual_trace (q : k[X]) :
    aeval 𝓑.t q = algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) q) := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem trace_of_omega_dual_omega (l a j : Fin (𝓑.m + 1)) :
    (Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.dual a * 𝓑.ω j) : K) = aeval 𝓑.t (𝓑.table l j a) := by
  have h : 𝓑.ω l * 𝓑.dual a * 𝓑.ω j = ∑ b, 𝓑.dual a * (aeval 𝓑.t (𝓑.table l j b) * 𝓑.ω b) := by
    rw [← Finset.mul_sum, ← 𝓑.mul_eq]
    ring
  rw [h, map_sum, IntermediateField.coe_sum]
  simp_rw [kaehler_trace_equivalence_heights_valuations_kahler.trace_mul_aeval_commutes, mul_comm (𝓑.dual a), 𝓑.dual_basis_trace_identity]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem omega_dual_expansion (l a : Fin (𝓑.m + 1)) :
    𝓑.ω l * 𝓑.dual a = ∑ j, aeval 𝓑.t (𝓑.table l j a) * 𝓑.dual j := by
  conv_lhs => rw [← implication_to_heights_valuations_kahler_2.trace_dual_basis_sum_equals_scalar 𝓑 (𝓑.ω l * 𝓑.dual a)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, trace_of_omega_dual_omega]

theorem trace_of_omega (j : Fin (𝓑.m + 1)) :
    (Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω j) : K) = ∑ l, aeval 𝓑.t (𝓑.table l j l) := by
  rw [Algebra.trace_eq_matrix_trace 𝓑.ω, Matrix.trace, IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, mul_comm, 𝓑.mul_eq]
  simp_rw [aeval_commutes_with_algebra_map_omega_dual_trace 𝓑, ← Algebra.smul_def]
  rw [Basis.repr_sum_self, IntermediateField.algebraMap_apply]

theorem sum_omega_dual_eq_one : ∑ l, 𝓑.ω l * 𝓑.dual l = 1 := by
  rw [← implication_to_heights_valuations_kahler_2.trace_dual_basis_sum_equals_scalar 𝓑 (∑ l, 𝓑.ω l * 𝓑.dual l),
    ← implication_to_heights_valuations_kahler_2.trace_dual_basis_sum_equals_scalar 𝓑 1]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  apply Subtype.ext
  rw [one_mul, trace_of_omega, Finset.sum_mul, map_sum, IntermediateField.coe_sum]
  exact Finset.sum_congr rfl fun l _ => trace_of_omega_dual_omega 𝓑 l l j

end Dual

section greedy_basis_inductive

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K) {L A : Type} [Field L] [Algebra k L]
  [CommRing A] [Algebra k A] [Algebra L A] [IsScalarTower k L A] (φ : K →ₐ[k] A)

def lifted_linear_combination (a : Fin (𝓑.m + 1) → L[X]) : A := ∑ l, aeval (φ 𝓑.t) (a l) * φ (𝓑.ω l)

def bilinear_product_poly (a b : Fin (𝓑.m + 1) → L[X]) (c : Fin (𝓑.m + 1)) : L[X] :=
  ∑ l, ∑ l', a l * b l' * (𝓑.table l l' c).map (algebraMap k L)

theorem phi_commutes_with_aeval (q : k[X]) : φ (aeval 𝓑.t q) = aeval (φ 𝓑.t) (q.map (algebraMap k L)) := by
  rw [← aeval_algHom_apply, aeval_map_algebraMap]

omit [Algebra k L] [IsScalarTower k L A] in
theorem construction_additive (a b : Fin (𝓑.m + 1) → L[X]) : lifted_linear_combination 𝓑 φ (a + b) = lifted_linear_combination 𝓑 φ a + lifted_linear_combination 𝓑 φ b := by
  simp [lifted_linear_combination, add_mul, Finset.sum_add_distrib]

omit [Algebra k L] [IsScalarTower k L A] in
theorem lifted_combination_smul (c : L) (a : Fin (𝓑.m + 1) → L[X]) :
    lifted_linear_combination 𝓑 φ (fun l => C c * a l) = algebraMap L A c * lifted_linear_combination 𝓑 φ a := by
  simp [lifted_linear_combination, Finset.mul_sum, mul_assoc]

omit [Algebra k L] [IsScalarTower k L A] in
theorem eval_single_eq_aeval (q : L[X]) :
    lifted_linear_combination 𝓑 φ (fun l => if l = 0 then q else 0) = aeval (φ 𝓑.t) q := by
  rw [lifted_linear_combination, Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
  simp [𝓑.omega_zero_eq_one]

omit [Algebra k L] [IsScalarTower k L A] in
theorem eval_single_const_eq_algebraMap (c : L) :
    lifted_linear_combination 𝓑 φ (fun l => if l = 0 then C c else 0) = algebraMap L A c := by
  rw [eval_single_eq_aeval, aeval_C]

omit [Algebra k L] [IsScalarTower k L A] in
theorem eval_single_sub (a b : Fin (𝓑.m + 1) → L[X]) : lifted_linear_combination 𝓑 φ (a - b) = lifted_linear_combination 𝓑 φ a - lifted_linear_combination 𝓑 φ b := by
  rw [eq_sub_iff_add_eq, ← construction_additive, sub_add_cancel]

theorem eval_single_mul (a b : Fin (𝓑.m + 1) → L[X]) :
    lifted_linear_combination 𝓑 φ a * lifted_linear_combination 𝓑 φ b = lifted_linear_combination 𝓑 φ (bilinear_product_poly 𝓑 a b) := by
  have h : ∀ l l', φ (𝓑.ω l) * φ (𝓑.ω l') =
      ∑ c, aeval (φ 𝓑.t) ((𝓑.table l l' c).map (algebraMap k L)) * φ (𝓑.ω c) := by
    intro l l'
    rw [← map_mul, 𝓑.mul_eq, map_sum]
    simp [aeval_algHom_apply]
  have hr : lifted_linear_combination 𝓑 φ (bilinear_product_poly 𝓑 a b) = ∑ l, ∑ l', ∑ c, aeval (φ 𝓑.t) (a l) * aeval (φ 𝓑.t) (b l') *
      aeval (φ 𝓑.t) ((𝓑.table l l' c).map (algebraMap k L)) * φ (𝓑.ω c) := by
    simp only [lifted_linear_combination, bilinear_product_poly, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
  rw [hr, lifted_linear_combination, lifted_linear_combination, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  rw [show aeval (φ 𝓑.t) (a l) * φ (𝓑.ω l) * (aeval (φ 𝓑.t) (b l') * φ (𝓑.ω l')) =
    aeval (φ 𝓑.t) (a l) * aeval (φ 𝓑.t) (b l') * (φ (𝓑.ω l) * φ (𝓑.ω l')) by ring, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

end greedy_basis_inductive

section interval_difference_bound

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} (Y : ramification_data_heights_valuations_kahler P)

omit [DecidableEq ι] in
theorem linear_independent_powers_times_omega (𝓑 : witt_polynomial_data k K) (N : ℕ) :
    LinearIndependent k (fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2) := by
  have h1 : LinearIndependent k (fun j : Fin N => AdjoinSimple.gen k 𝓑.t ^ (j : ℕ)) :=
    (implication_to_heights_valuations_kahler_2.adjoin_simple_gen_linear_independent 𝓑.transcendental).comp _ Fin.val_injective
  have h := linearIndependent_smul h1 𝓑.ω.linearIndependent
  convert h using 1
  funext q
  simp [Algebra.smul_def]

theorem eval_single_injective {a : Fin (𝓑.m + 1) → P.L[X]} (h : lifted_linear_combination 𝓑 Y.y a = 0) : a = 0 := by
  set N := Finset.univ.sup (fun l => (a l).natDegree) + 1
  have hN : ∀ l, (a l).natDegree < N := fun l => Nat.lt_succ_of_le (Finset.le_sup (f := fun l => (a l).natDegree) (Finset.mem_univ l))
  let g := fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2
  let e : Fin (N * (𝓑.m + 1)) ≃ Fin N × Fin (𝓑.m + 1) := finProdFinEquiv.symm
  have hli := Y.independent _ (g ∘ e) ((linear_independent_powers_times_omega 𝓑 N).comp e e.injective)
  have h_ring_extension : LinearIndependent P.L (Y.y ∘ g) := by
    have := hli.comp e.symm e.symm.injective
    simpa [Function.comp_def] using this
  have hsum : lifted_linear_combination 𝓑 Y.y a = ∑ q : Fin N × Fin (𝓑.m + 1), (a q.2).coeff q.1 • (Y.y ∘ g) q := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, lifted_linear_combination]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aeval_eq_sum_range' (hN l), Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [g]
  have hc := Fintype.linearIndependent_iff.1 h_ring_extension (fun q => (a q.2).coeff q.1) (by rw [← hsum, h])
  funext l
  ext j
  simp only [Pi.zero_apply, coeff_zero]
  by_cases hj : j < N
  · exact hc (⟨j, hj⟩, l)
  · exact coeff_eq_zero_of_natDegree_lt (by have := hN l; omega)

theorem eval_single_injective_eq {a b : Fin (𝓑.m + 1) → P.L[X]} (h : lifted_linear_combination 𝓑 Y.y a = lifted_linear_combination 𝓑 Y.y b) : a = b :=
  sub_eq_zero.1 (eval_single_injective Y (by rw [eval_single_sub, h, sub_self]))

theorem aeval_t_nonzero {q : P.L[X]} (hq : q ≠ 0) : aeval (Y.y 𝓑.t) q ≠ 0 := by
  intro h
  have := congrFun (eval_single_injective Y (by rw [eval_single_eq_aeval]; exact h)) 0
  simp at this
  exact hq this

def image_subalgebra : Subalgebra P.L Y.E where
  carrier := {f | ∃ a, lifted_linear_combination 𝓑 Y.y a = f}
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨bilinear_product_poly 𝓑 a b, (eval_single_mul 𝓑 Y.y a b).symm⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, construction_additive 𝓑 Y.y a b⟩
  algebraMap_mem' c := ⟨_, eval_single_const_eq_algebraMap 𝓑 Y.y c⟩

theorem mem_image_subalgebra_iff {f : Y.E} : f ∈ image_subalgebra Y ↔ ∃ a : Fin (𝓑.m + 1) → P.L[X], lifted_linear_combination 𝓑 Y.y a = f := Iff.rfl

def preimage_coeff (f : image_subalgebra Y) : Fin (𝓑.m + 1) → P.L[X] := Classical.choose f.2

theorem preimage_coeff_spec (f : image_subalgebra Y) : lifted_linear_combination 𝓑 Y.y (preimage_coeff Y f) = f := Classical.choose_spec f.2

theorem preimage_coeff_unique {f : image_subalgebra Y} {a : Fin (𝓑.m + 1) → P.L[X]} (h : lifted_linear_combination 𝓑 Y.y a = f) : preimage_coeff Y f = a :=
  eval_single_injective_eq Y ((preimage_coeff_spec Y f).trans h.symm)

theorem aeval_t_in_adjoin_t (q : P.L[X]) : aeval (Y.y 𝓑.t) q ∈ image_subalgebra Y := ⟨_, eval_single_eq_aeval 𝓑 Y.y q⟩

theorem omega_mem_image_subalgebra (l : Fin (𝓑.m + 1)) : Y.y (𝓑.ω l) ∈ image_subalgebra Y :=
  ⟨fun j => if j = l then 1 else 0, by rw [lifted_linear_combination, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp⟩

end interval_difference_bound

end omega_dual_trace
end valuation_height_bounds_4.heights_valuations_kahler
