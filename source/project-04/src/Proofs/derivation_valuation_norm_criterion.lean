module
public import Proofs.derivation_valuation_tower_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem derivation_log_product_rule_gaussian_theta_transformations (D : Derivation L' K K) {x z : K} (hx : x ≠ 0)
    (hz : z ≠ 0) : (x * z)⁻¹ * D (x * z) = x⁻¹ * D x + z⁻¹ * D z := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_inv]
  field_simp
  ring

private theorem derivation_log_power_rule_gaussian_theta_transformations (D : Derivation L' K K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n)⁻¹ * D (x ^ n) = n * (x⁻¹ * D x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, derivation_log_product_rule_gaussian_theta_transformations D (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

private theorem valuation_lt_one_of_inverse_not_in_subring_gaussian_theta_transformations_2 (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le] at h
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).1 h

private theorem prime_inverse_in_subring_when_not_dividing (O : ValuationSubring K) {l k : ℕ} (hl : l.Prime)
    (h_inv_not_mem : (l : K)⁻¹ ∉ O) (hk : ¬ l ∣ k) : (k : K)⁻¹ ∈ O := by
  have h_last_bound_2 : (l : K) ≠ 0 := by
    rintro h
    rw [h, inv_zero] at h_inv_not_mem
    exact h_inv_not_mem O.zero_mem
  by_contra h_valuation_le_one
  have transition_matrix_existence : (k : K) ≠ 0 := by
    rintro h
    rw [h, inv_zero] at h_valuation_le_one
    exact h_valuation_le_one O.zero_mem
  have v_eval_ratio_eq := valuation_lt_one_of_inverse_not_in_subring_gaussian_theta_transformations_2 O h_last_bound_2 h_inv_not_mem
  have h_val_lt_one_4 := valuation_lt_one_of_inverse_not_in_subring_gaussian_theta_transformations_2 O transition_matrix_existence h_valuation_le_one
  have hcop : IsCoprime (k : ℤ) (l : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hk)
  obtain ⟨a, b, hab⟩ := hcop
  have hK : (a : K) * k + (b : K) * l = 1 := by exact_mod_cast congrArg (fun z : ℤ => (z : K)) hab
  have hva : O.valuation (a : K) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O a)
  have hvb : O.valuation (b : K) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O b)
  have h1 : O.valuation ((a : K) * k) < 1 := by
    rw [map_mul]
    calc O.valuation (a : K) * O.valuation (k : K) ≤ 1 * O.valuation (k : K) :=
          mul_le_mul' hva le_rfl
      _ < 1 := by rwa [one_mul]
  have h2 : O.valuation ((b : K) * l) < 1 := by
    rw [map_mul]
    calc O.valuation (b : K) * O.valuation (l : K) ≤ 1 * O.valuation (l : K) :=
          mul_le_mul' hvb le_rfl
      _ < 1 := by rwa [one_mul]
  have h3 := Valuation.map_add_lt O.valuation h1 h2
  rw [hK, map_one] at h3
  exact lt_irrefl _ h3


def norm_membership_criterion : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] (F M : IntermediateField L' K)
    (O : ValuationSubring K) (adjoin_le_sup : F ≤ M), IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) →
    FiniteDimensional F (IntermediateField.extendScalars adjoin_le_sup) →
    ∀ z : IntermediateField.extendScalars adjoin_le_sup, (z : K) ∈ O ↔ ((Algebra.norm F z : F) : K) ∈ O

def derivation_integrality_criterion : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → ¬ l ∣ IntermediateField.relfinrank F M →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    derivation_valuation_condition_gaussian_theta_transformations O D F ((l : K) ^ c) →
    ∀ u ∈ M, u ∈ O → u⁻¹ ∈ O → (l : K) ^ c * D u ∈ O

def main_step_one : Prop := valuation_uniqueness_over_algebraic_extension → norm_membership_criterion

def main_step_two : Prop :=
  norm_membership_criterion → derivation_integrality_criterion → derivation_condition_coprime_step


private theorem exists_integral_scaling_element_gaussian_theta_transformations (hN : norm_membership_criterion) (F M : IntermediateField L' K)
    (O : ValuationSubring K) (adjoin_le_sup : F ≤ M) (h_discrete_val_ring : IsDiscreteValuationRing (O.comap (algebraMap F K)))
    (henselian_ring : HenselianLocalRing (O.comap (algebraMap F K)))
    (hfin : IntermediateField.relfinrank F M ≠ 0) {y : K} (hy : y ∈ M) (hy0 : y ≠ 0) :
    ∃ a ∈ F, a ≠ 0 ∧ y ^ IntermediateField.relfinrank F M * a⁻¹ ∈ O ∧
      a * (y ^ IntermediateField.relfinrank F M)⁻¹ ∈ O := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le adjoin_le_sup] at hfin ⊢
  have hfd : FiniteDimensional F (IntermediateField.extendScalars adjoin_le_sup) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hfin)
  set y' : IntermediateField.extendScalars adjoin_le_sup := ⟨y, (IntermediateField.mem_extendScalars adjoin_le_sup).2 hy⟩
  have h_y_ne_zero_2 : y' ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
  have : Module.Free F (IntermediateField.extendScalars adjoin_le_sup) := Module.Free.of_divisionRing _ _
  have valuation_bound_submodule_2 : Algebra.norm F y' ≠ 0 := (Algebra.norm_ne_zero_iff).2 h_y_ne_zero_2
  set n := Module.finrank F (IntermediateField.extendScalars adjoin_le_sup)
  set u' : IntermediateField.extendScalars adjoin_le_sup := y' ^ n * algebraMap F _ (Algebra.norm F y')⁻¹
  have h_nu_in_lattice : Algebra.norm F u' = 1 := by
    rw [map_mul, map_pow, Algebra.norm_algebraMap, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ valuation_bound_submodule_2)]
  have hu : (u' : K) = y ^ n * ((Algebra.norm F y' : F) : K)⁻¹ := rfl
  refine ⟨(Algebra.norm F y' : F), (Algebra.norm F y').2, ?_, ?_, ?_⟩
  · exact fun h => valuation_bound_submodule_2 (Subtype.val_injective h)
  · rw [← hu, hN L' K F M O adjoin_le_sup h_discrete_val_ring henselian_ring hfd, h_nu_in_lattice]
    exact O.one_mem
  · have hinv : ((u'⁻¹ : IntermediateField.extendScalars adjoin_le_sup) : K) =
        ((Algebra.norm F y' : F) : K) * (y ^ n)⁻¹ := by
      rw [IntermediateField.coe_inv, hu, mul_inv, inv_inv, mul_comm]
    have h_u_prime_ne_zero : u' ≠ 0 := mul_ne_zero (pow_ne_zero _ h_y_ne_zero_2) ((map_ne_zero _).2 (inv_ne_zero valuation_bound_submodule_2))
    have h_norm_inv_eq_one : Algebra.norm F u'⁻¹ = 1 := by
      calc Algebra.norm F u'⁻¹ = Algebra.norm F u'⁻¹ * Algebra.norm F u' := by rw [h_nu_in_lattice, mul_one]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ h_u_prime_ne_zero, map_one]
    rw [← hinv, hN L' K F M O adjoin_le_sup h_discrete_val_ring henselian_ring hfd, h_norm_inv_eq_one]
    exact O.one_mem


theorem main_theorem_gaussian_theta_transformations_4 : main_step_two := by
  intro hN hU L' K _ _ _ _ l c hl F M O adjoin_le_sup h_discrete_val_ring henselian_ring total_coeff_degree h_param_21 h_inv_not_mem D hDF h_mult_jacobian hF y hy hy0
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L' K).injective
  have hfin : IntermediateField.relfinrank F M ≠ 0 := fun h => total_coeff_degree (h ▸ dvd_zero l)
  obtain ⟨a, haF, ha0, hu1, hu2⟩ :=
    exists_integral_scaling_element_gaussian_theta_transformations hN F M O adjoin_le_sup h_discrete_val_ring henselian_ring hfin hy hy0
  set n := IntermediateField.relfinrank F M with hn
  set u := y ^ n * a⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero n hy0) (inv_ne_zero ha0)
  have h_u_in_m : u ∈ M := M.mul_mem (pow_mem hy n) (M.inv_mem (adjoin_le_sup haF))
  have h_inv_in_o_2 : u⁻¹ ∈ O := by rwa [hu, mul_inv, inv_inv, mul_comm]
  have h_y_pow_ne_zero : y ^ n = a * u := by rw [hu]; field_simp
  have hsum : (n : K) * (y⁻¹ * D y) = a⁻¹ * D a + u⁻¹ * D u := by
    rw [← derivation_log_power_rule_gaussian_theta_transformations D hy0, h_y_pow_ne_zero, derivation_log_product_rule_gaussian_theta_transformations D ha0 hu0]
  have h_inv_in_subring : (n : K)⁻¹ ∈ O := prime_inverse_in_subring_when_not_dividing O hl h_inv_not_mem total_coeff_degree
  have n_cast_ne_zero : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hfin
  have key : (l : K) ^ c * (y⁻¹ * D y) =
      (n : K)⁻¹ * ((l : K) ^ c * (a⁻¹ * D a) + u⁻¹ * ((l : K) ^ c * D u)) := by
    rw [mul_left_comm u⁻¹, ← mul_add, ← hsum]
    field_simp
  rw [key]
  exact O.mul_mem _ _ h_inv_in_subring (O.add_mem _ _ (hF a haF ha0) (O.mul_mem _ _ h_inv_in_o_2
    (hU L' K l c hl F M O adjoin_le_sup h_discrete_val_ring henselian_ring total_coeff_degree h_param_21 h_inv_not_mem D hDF h_mult_jacobian hF u h_u_in_m hu1 h_inv_in_o_2)))


end bounded_height_framework.gaussian_theta_transformations
