module
public import Proofs.power_series_lift_construction
public import Proofs.field_encoding_injectivity

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field.basis_representation_round_trip
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

theorem scale_preserves_equality {q q' : ℕ} (s : ℕ) (hq : q' = s * q) {y y' : 𝓞 L}
    (h : basis_repr_to_zmod b q y = basis_repr_to_zmod b q y') : basis_repr_to_zmod b q' ((s : 𝓞 L) * y) = basis_repr_to_zmod b q' ((s : 𝓞 L) * y') := by
  subst hq
  funext j
  have hj := congrFun h j
  simp only [basis_repr_to_zmod] at hj ⊢
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul, map_nsmul, Finsupp.smul_apply, Finsupp.smul_apply,
    nsmul_eq_mul, nsmul_eq_mul]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hj ⊢
  push_cast
  rw [← mul_sub]
  exact mul_dvd_mul_left _ hj

theorem round_trip_identity_basis_representation_round_trip {p q : ℕ} [NeZero p] (h : p = q) (x : vec_mod_q D p) :
    lift_vec_to_O b (basis_repr_to_zmod b q (lift_vec_to_O b x)) = lift_vec_to_O b x := by
  subst h
  rw [coeff_reduction_divisor]

theorem g_function_round_trip (ω : product_finite_type) (m : ℕ) :
    G.recursive_lift_sequence m ω = lift_vec_to_O b (basis_repr_to_zmod b (G.M (G.n - m)) (G.recursive_lift_sequence m ω)) := by
  cases m with
  | zero => exact (round_trip_identity_basis_representation_round_trip (by simp [field_data_structure_field_valuation_galois.M]) (G.Z ω)).symm
  | succ m =>
    simp only [field_data_structure_field_valuation_galois.recursive_lift_sequence]
    rw [coeff_reduction_divisor]

theorem g_function_expansion (ω : product_finite_type) {m : ℕ} (hm : m ≤ G.n) :
    basis_repr_to_zmod b (G.M (G.n - m)) (G.recursive_lift_sequence m ω) =
      basis_repr_to_zmod b (G.M (G.n - m)) (∑ k ∈ Finset.Ico (G.n - m) G.n,
        (G.s : 𝓞 L) ^ (k - (G.n - m)) * lift_vec_to_O b (G.X k ω) + (G.s : 𝓞 L) ^ m * lift_vec_to_O b (G.Z ω)) := by
  induction m with
  | zero => simp [field_data_structure_field_valuation_galois.recursive_lift_sequence]
  | succ m ih =>
    have ih := ih (by omega)
    have hM : G.M (G.n - (m + 1)) = G.s * G.M (G.n - m) := by
      simp only [field_data_structure_field_valuation_galois.M, field_data_structure_field_valuation_galois.s]
      rw [show G.n - (G.n - (m + 1)) = G.n - (G.n - m) + 1 by omega, mul_add, mul_one, pow_add]
      ring
    have hlt : G.n - (m + 1) < G.n := by omega
    have hk : G.n - (m + 1) + 1 = G.n - m := by omega
    simp only [field_data_structure_field_valuation_galois.recursive_lift_sequence]
    rw [coeff_reduction_divisor, encode_additive, scale_preserves_equality G.s hM ih, ← encode_additive,
      Finset.sum_eq_sum_Ico_succ_bot hlt, hk]
    congr 1
    rw [Nat.sub_self, pow_zero, one_mul, mul_add, Finset.mul_sum, pow_succ' (G.s : 𝓞 L) m,
      mul_assoc (G.s : 𝓞 L), add_assoc (lift_vec_to_O b (G.X (G.n - (m + 1)) ω))]
    congr 2
    refine Finset.sum_congr rfl fun k hk' => ?_
    rw [Finset.mem_Ico] at hk'
    rw [← mul_assoc (G.s : 𝓞 L), ← pow_succ' (G.s : 𝓞 L), show k - (G.n - (m + 1)) = k - (G.n - m) + 1 by omega]

theorem g_function_zero_case (ω : product_finite_type) :
    G.lambda_at_least_100 0 ω = lift_vec_to_O b (basis_repr_to_zmod b (G.M 0) (lam G ω + (G.S : 𝓞 L) * lift_vec_to_O b (G.Z ω))) := by
  have hM : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ → ∀ t : 𝓞 L,
      lift_vec_to_O b (basis_repr_to_zmod b (G.M k₁) t) = lift_vec_to_O b (basis_repr_to_zmod b (G.M k₂) t) := by
    rintro k₁ k₂ rfl t
    rfl
  have hS : ((G.S : ℕ) : 𝓞 L) = (G.s : 𝓞 L) ^ G.n := by
    simp only [field_data_structure_field_valuation_galois.S, field_data_structure_field_valuation_galois.s]
    push_cast
    ring
  have hsum : ∑ k ∈ Finset.Ico (G.n - G.n) G.n, (G.s : 𝓞 L) ^ (k - (G.n - G.n)) * lift_vec_to_O b (G.X k ω) +
      (G.s : 𝓞 L) ^ G.n * lift_vec_to_O b (G.Z ω) = lam G ω + (G.S : 𝓞 L) * lift_vec_to_O b (G.Z ω) := by
    simp only [Nat.sub_self, Nat.sub_zero, lam, ← Finset.range_eq_Ico, hS]
  show G.recursive_lift_sequence (G.n - 0) ω = _
  rw [Nat.sub_zero, g_function_round_trip G ω G.n, g_function_expansion G ω le_rfl, hsum]
  exact hM (Nat.sub_self _) _

end additive_combinatorics_sieve.Field.basis_representation_round_trip
