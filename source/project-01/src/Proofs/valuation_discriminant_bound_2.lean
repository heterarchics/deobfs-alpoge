import Proofs.ideal_power_trace_norm
import Proofs.derivation_valuation_extension
import Proofs.logarithmic_derivative_laws
set_option autoImplicit false

namespace transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent
open Submodule
theorem function_pullback_morphism (k : Type) [Field k] [CharZero k] : J.TM k := fun L _ K _ _ _ _ _ _ v θ o h c hc => by
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  have e : ∀ c, Val.matrix_det_factorization (fun _ : Unit => θ) c ∈ (1 : Submodule v.valuationSubring L).comap (LinearMap.proj (φ := fun _ : Unit => L) ()) ↔
      v (θ c / c) ≤ 1 := fun c => Submodule.mem_one.trans ⟨fun ⟨y, e⟩ => (congrArg v e).ge.trans y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  exact (e c).1 (Val.quotient_property (fun m => show v _ ≤ 1 by simpa only [map_inv₀ (algebraMap k L), map_natCast] using o (m : k)⁻¹)
    (fun a => (e _).2 (h a)) hc)
theorem valuation_discriminant_bound_in_char_zero : valuation_bound_on_basis := fun _ _ _ _ _ _ O _ z _ _ f d =>
  have := f.fin
  (J.wronskian_valuation_strict_bound (function_pullback_morphism ℚ) O.valuation f.dual f.ind (fun c => (O.valuation_le_one_iff _).2 (d.1 c)) d.2.1 d.2.2 z).imp_right
    fun h m => h fun j => (O.valuation_le_one_iff _).2 (m j)
variable {ν : dimension_parameters} {k Ω Y R : Type} [Field k] [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra k Ω]
  [Algebra k Y] [Algebra k R] {S : construction_data_foundations ν Ω Y R} [CharZero k]
theorem construction_data_foundations.density_condition_good_points_density.word_map_in_power (h : S.density_condition_good_points_density k) {i n a : ℕ} {g : R} (l : ν.κ + 1 ≤ a) (m : g ∈ S.V ^ i * S.E n a) : norm_via_algebra_map Y g ∈ S.P ^ (i + a) := by
  obtain ⟨_, _, _⟩ := h.tow
  have := h.iterated_power_tower_bounded_height_finiteness
  obtain ⟨⟨D₁, f1⟩, ⟨D₀, pair_zero_eq_eq⟩, D, f, ring_int_embedding, e⟩ := h.fr
  have := f1.sep
  have := f.sep
  refine J.bound (function_pullback_morphism k) f1.dual pair_zero_eq_eq.dual h.top (z := S.z) rfl f.dual (x := S.x) (V := S.V) (P := S.P) rfl rfl h.P_leq_V h.int.1 S.φ ring_int_embedding h.map_aeval_2.1
    h.map_aeval_2.2.2.2 fun B box_power box_scalar_multiple card_le_two_pow_threshold => box_scalar_multiple i a (mul_le_mul_right (?_ : S.E n a ≤ B a) _ m)
  rw [Fintype.card_fin] at box_power
  have index_three : ∀ a, ν.κ + 1 ≤ a → S.V ^ (a - (ν.κ + 1)) ≤ B a := fun a l g m => by
    have := box_scalar_multiple _ _ (mul_mem_mul m box_power)
    rwa [mul_one, Nat.sub_add_cancel l] at this
  clear m
  induction n generalizing a with
  | zero => exact index_three a l
  | succ n ih =>
    refine sup_le (index_three a l) (map_le_iff_le_comap.2 fun g m => ?_)
    show S.τ (S.lam⁻¹ ^ a * g) ∈ B a
    rw [e]
    exact card_le_two_pow_threshold a g (ih (l.trans (Nat.le_mul_of_pos_right _ (two_pos.trans_le h.two))) m)
theorem construction_data_foundations.density_condition_good_points_density.den (h : S.density_condition_good_points_density k) : ∃ e, ∃ Δ ∈ S.V ^ e, Δ ≠ 0 ∧
    ∀ n a, ν.κ + 1 ≤ a → ∀ g ∈ S.E n a, Δ * g ∈ S.V ^ (e + a - (ν.κ + 1)) := by
  obtain ⟨N, p, q, r⟩ := h.approximation_from_matrix_structure_homogeneous_approximation_4 (i := 0) (ρ := 1) (Submodule.one_le.1 (pow_zero S.V).ge) one_ne_zero
  refine ⟨_, N, h.mono (Nat.le_add_right _ (ν.κ + 1)) (pow_le_pow_left' h.P_leq_V _ p), q, fun n a l g m => ?_⟩
  obtain ⟨θ, s, t⟩ := r g a fun j => by
    rw [add_comm, mul_comm]
    exact h.word_map_in_power l (mul_mem_mul (h.bas.2.2 j) m)
  rwa [t, one_mul, Nat.add_right_comm, Nat.add_sub_cancel]
end transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent
