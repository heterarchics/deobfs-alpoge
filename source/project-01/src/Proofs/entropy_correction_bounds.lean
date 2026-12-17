module

public import Proofs.flat_covering_card_bound
public import Proofs.uniform_bound_ultrafilter
public import Proofs.norm_entropy_fiber_nonempty
import Proofs.submodule_valuation_properties
import Proofs.ultrafilter_approximation

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

def entropy_correction_def {C : Type} (r : finite_gen_and_algebraic_trivial C Unit) (c₀ : C) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) : ℝ :=
  r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
    r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)

open submodule_valuation_approximation in
theorem entropy_correction_supermultiplicative {C C' : Type} {r : finite_gen_and_algebraic_trivial C Unit} {r' : finite_gen_and_algebraic_trivial C' Unit} {r₂ : finite_gen_and_algebraic_trivial (C × C') Unit} {c₀ : C} {c_prime : C'}
    (h₀ : r.one_2 ⟨(), 0⟩ ⟨c₀, 0⟩ = 1) (h₀' : r'.one_2 ⟨(), 0⟩ ⟨c_prime, 0⟩ = 1)
    (mul : ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C) (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r'.N (fun _ => ⟨(), 0⟩) a' v')
    {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Fintype ι'] [Fintype ρ'] [DecidableEq ρ']
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
    entropy_correction_def r c₀ a v * entropy_correction_def r' c_prime a' v' ≤ entropy_correction_def r₂ (c₀, c_prime) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) v v') := by
  obtain ⟨ω⟩ := r₂.nonempty_indexed_norm_entropy_fiber
  let e : ρ → Tag C := fun _ => ⟨c₀, 0⟩
  let e' : ρ' → Tag C' := fun _ => ⟨c_prime, 0⟩
  let k : Tag Unit := ⟨(), 0⟩
  have he : (r.N (fun _ : ρ => k) e 1 : ℝ) = Fintype.card ρ := by rw [rN_constant_fintype_card, h₀, mul_one]
  have coroot_commutes_with_other_e : (r'.N (fun _ : ρ' => k) e' 1 : ℝ) = Fintype.card ρ' := by rw [rN_constant_fintype_card, h₀', mul_one]
  have len {ι ι' : Type} [Fintype ι] [Fintype ι'] (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C')
      (v' : Matrix ρ' ι' ℚ) : submodule_rel_value ω.M.todistance_structure_entropy_decomposition_determinant (.pow (ρ × ρ') (ω.K k)) (kron_id ω k a v a' v') =
        r.N (fun _ => k) a v * r'.N (fun _ => k) a' v' := by
    rw [kron_id, submodule_join_bound_rel_value_eq_N, mul, NNReal.coe_mul]
  have fin {ι ι' : Type} [Fintype ι] [Fintype ι'] (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C')
      (v' : Matrix ρ' ι' ℚ) : ω.M.rel (kron_id ω k a v a' v') (.pow (ρ × ρ') (ω.K k)) ≠ ∞ :=
    submodule_join_bound_rel_finite ω k _ _
  have meet {ι' : Type} [Fintype ι'] (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
      submodule_rel_value ω.M.todistance_structure_entropy_decomposition_determinant (.pow (ρ × ρ') (ω.K k)) (kron_id ω k a v a' v' ⊓ kron_id ω k e 1 a' v') =
        entropy_correction_def r c₀ a v * r'.N (fun _ => k) a' v' := by
    rw [submodule_rel_value_modular (T := kron_id ω k a v a' v' ⊔ kron_id ω k e 1 a' v') (by rw [kronecker_bound_sup_left]; exact fin _ _ _ _)
      (kronecker_bound_lower_bound ..) (kronecker_bound_lower_bound ..) le_sup_left le_sup_right, kronecker_bound_sup_left, len, len, len, he, entropy_correction_def]
    ring
  have four := submodule_rel_value_submodular_ineq (kronecker_bound_lower_bound ω k a v a' v') (kronecker_bound_lower_bound ω k a v e' 1) (kronecker_bound_lower_bound ω k e 1 a' v')
    (kronecker_bound_lower_bound ω k e 1 e' 1) (by rw [kronecker_bound_sup_right, kronecker_bound_sup_right, kronecker_bound_sup_left]; exact fin _ _ _ _)
  rw [kronecker_bound_sup_right, kronecker_bound_sup_right, meet, meet, meet, coroot_commutes_with_other_e] at four
  have unit : kron_id (σ := ρ) (σ' := ρ') ω k e 1 e' 1 =
      matrix_image ω k (fun _ : ρ × ρ' => ⟨(c₀, c_prime), 0⟩) (1 : Matrix (ρ × ρ') (ρ × ρ') ℚ) := by
    simp only [kron_id, e, e', Tag.mul, add_zero, Matrix.one_kronecker_one]
  have h_len_bound_2 := len e 1 e' 1
  rw [unit, submodule_join_bound_rel_value_eq_N, he, coroot_commutes_with_other_e] at h_len_bound_2
  rw [unit, kron_id, inclusion_exclusion, h_len_bound_2] at four
  rw [entropy_correction_def.eq_1 r', entropy_correction_def.eq_1 r₂, Fintype.card_prod, Nat.cast_mul]
  linarith

section powers
variable {F : Flat} (hF : F.diophantine_approximation_main_2) {S : Type} {𝒱 : Ultrafilter S} {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
include hF h0 h1

private theorem entropy_correction_power_bound (k : ℕ) : ∀ {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {u : C → ∀ σ, weighted_family (𝒜 σ)}
    {c₀ : C} {r : finite_gen_and_algebraic_trivial C Unit}, submodule_valuation_approximation.sieve_data_bundle F 𝒱 u c₀ r → ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ), l * entropy_correction_def r c₀ a v ^ 2 ^ k ≤
      (r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v : ℝ) ^ 2 ^ k := by
  induction k with
  | zero =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    simpa only [pow_zero, pow_one, entropy_correction_def] using W.norm_lower_bound_with_scaling hF h0 h1 a v
  | succ k ih =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    obtain ⟨r₂, W₂, mul⟩ := W.lift_3 hF
    have square := ih W₂ (fun i : ι × ι => (a i.1).mul (a i.2)) (Matrix.kroneckerMap (· * ·) v v)
    have cone_subtract_constant := mul (fun i => ⟨(a i).c, l * (a i).h⟩) v (fun i => ⟨(a i).c, l * (a i).h⟩) v
    simp only [Tag.mul, ← mul_add] at cone_subtract_constant
    simp only [Tag.mul] at square
    rw [cone_subtract_constant, NNReal.coe_mul, ← sq] at square
    have val_from_cols_superadditive_inequality := entropy_correction_supermultiplicative W.exp_formula W.exp_formula mul a v a v
    rw [pow_succ' 2, pow_mul, pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) ?_ _) h0.le) square
    rwa [sq]

private theorem entropy_correction_le_norm {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {u : C → ∀ σ, weighted_family (𝒜 σ)} {c₀ : C}
    {r : finite_gen_and_algebraic_trivial C Unit} (W : submodule_valuation_approximation.sieve_data_bundle F 𝒱 u c₀ r) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    entropy_correction_def r c₀ a v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  set N : ℝ := ↑(r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v)
  have hN : 0 ≤ N := NNReal.coe_nonneg _
  refine le_of_not_gt fun hlt => ?_
  have hα := hN.trans_lt hlt
  have small : Tendsto (fun k : ℕ => (N / entropy_correction_def r c₀ a v) ^ 2 ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hN hα.le) ((div_lt_one hα).2 hlt)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine h0.not_ge (ge_of_tendsto' small fun k => ?_)
  rw [div_pow, le_div_iff₀ (pow_pos hα _)]
  exact entropy_correction_power_bound hF h0 h1 k W a v
end powers

theorem entropy_exp_formula {F : Flat} (hF : F.diophantine_approximation_main_2) {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)) {u : C → ∀ σ, weighted_family (𝒜 σ)} (hu : uniformly_bounded_family (𝒱 : Filter S) u)
    (hb : uniform_exponent_bound_indexed_norm_entropy_fiber F (𝒱 : Filter S) u fun (_ : Unit) σ => weighted_family.delta_family (𝒜 σ)) {c₀ : C}
    (h₀ : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).multivariate_polynomial_data_witt_vector_valuation_filtration_3) {r : finite_gen_and_algebraic_trivial C Unit}
    (hr : asymptotic_convergence_condition F (A := fun z : ℕ × S => 𝒜 z.2) (subexponential_growth_iterate preserved_under_map_commutation_under_algebra_map 𝒱 : Filter (ℕ × S)) 1 (indexed_family_evaluation u)
      (fun _ z => weighted_family.delta_family (𝒜 z.2)) r) (hc : ∀ c, r.rmk_monotone_in_element c c₀)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) {c : ℝ} (h0 : 0 ≤ c) :
    (r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  have W : submodule_valuation_approximation.sieve_data_bundle F 𝒱 u c₀ r := ⟨hA, hu, hb, h₀, hr⟩
  refine le_antisymm ?_ ?_
  ·
    have h := submodule_valuation_approximation.rN_subadditivity_mixed r ⟨(), 0⟩ hc a v h0
    rw [W.norm_scaling_by_exp hF _ a v c, submodule_valuation_approximation.rN_constant_fintype_card, W.exp_formula] at h
    linarith
  ·
    have bound : entropy_correction_def r c₀ (fun i => ⟨a i, c⟩) v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v := by
      have cont : Continuous fun l : ℝ => Real.exp (l * c) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v := by
        fun_prop
      have lim := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [zero_mul, Real.exp_zero, one_mul] at lim
      refine ge_of_tendsto lim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with l hl
      exact (entropy_correction_le_norm hF hl.1 hl.2 W _ v).trans_eq (W.norm_scaling_by_exp hF _ a v (l * c))
    rw [entropy_correction_def, W.norm_scaling_by_exp hF _ a v c] at bound
    linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
