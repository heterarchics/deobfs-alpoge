import Mathlib
import Proofs.weierstrass_elliptic_functions
import Proofs.iterated_derivation_exponential

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations

open Finset elliptic_torsion_conjecture.weierstrass_period_bounds.Z

noncomputable section

variable {B : Type} [CommRing B] [Algebra ℂ B]

def pair_construction_module_map_teichmuller (D : Derivation ℂ B B) (k : ℕ) (b : B) : B :=
  ((k.factorial : ℂ)⁻¹) • (D.toLinearMap ^ k) b

theorem iterate_derivation_eq_linear_map_pow (D : Derivation ℂ B B) (k : ℕ) : (⇑D)^[k] = ⇑(D.toLinearMap ^ k) := by
  rw [Module.End.coe_pow]
  rfl

theorem divided_power_derivation_additive (D : Derivation ℂ B B) (k : ℕ) (a b : B) : pair_construction_module_map_teichmuller D k (a + b) = pair_construction_module_map_teichmuller D k a + pair_construction_module_map_teichmuller D k b := by
  simp [pair_construction_module_map_teichmuller, map_add, smul_add]

theorem iterated_derivation_sum {ι : Type} (D : Derivation ℂ B B) (k : ℕ) (s : Finset ι) (f : ι → B) :
    pair_construction_module_map_teichmuller D k (∑ i ∈ s, f i) = ∑ i ∈ s, pair_construction_module_map_teichmuller D k (f i) := by
  simp [pair_construction_module_map_teichmuller, map_sum, smul_sum]

theorem iterated_derivation_smul_iterated_derivations (D : Derivation ℂ B B) (k : ℕ) (c : ℂ) (b : B) : pair_construction_module_map_teichmuller D k (c • b) = c • pair_construction_module_map_teichmuller D k b := by
  simp [pair_construction_module_map_teichmuller, map_smul, smul_comm c]

theorem binomial_inverse_factorial_identity_iterated_derivations (i j : ℕ) :
    (((i + j).factorial : ℂ)⁻¹) * ((i + j).choose i : ℂ) =
      ((i.factorial : ℂ)⁻¹) * ((j.factorial : ℂ)⁻¹) := by
  have h := elliptic_torsion_conjecture.G.iterated_derivation_exponential.factorial_binomial_identity_iterated_derivation_exponential (O := ℂ) i j
  have hi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc : ((i + j).choose i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← h]
  field_simp

theorem iterated_derivation_product_rule (D : Derivation ℂ B B) (k : ℕ) (a b : B) :
    pair_construction_module_map_teichmuller D k (a * b) = ∑ nat_log_eval ∈ antidiagonal k, pair_construction_module_map_teichmuller D nat_log_eval.1 a * pair_construction_module_map_teichmuller D nat_log_eval.2 b := by
  unfold pair_construction_module_map_teichmuller
  rw [← iterate_derivation_eq_linear_map_pow, show (⇑D)^[k] (a * b) = (⇑(D.restrictScalars ℤ))^[k] (a * b) from rfl,
    elliptic_torsion_conjecture.G.iterated_derivation_exponential.iterated_derivation_leibniz_iterated_derivation_exponential, smul_sum]
  refine sum_congr rfl fun nat_log_eval hij => ?_
  obtain ⟨i, j⟩ := nat_log_eval
  have hk : i + j = k := HasAntidiagonal.mem_antidiagonal.1 hij
  subst hk
  rw [← iterate_derivation_eq_linear_map_pow, ← iterate_derivation_eq_linear_map_pow, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    binomial_inverse_factorial_identity_iterated_derivations]
  rfl

def normalized_multiderivation {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (b : B) : B :=
  ((∏ j, ((μ j).factorial : ℂ))⁻¹) • iterated_derivation_apply_taylor_shift_ideal_variety δ μ b

theorem multiderivation_zero_derivations (δ : Fin 0 → Derivation ℂ B B) (μ : Fin 0 →₀ ℕ) (b : B) : iterated_derivation_apply_taylor_shift_ideal_variety δ μ b = b := rfl

theorem multiderivation_succ_recursion {n : ℕ} (δ : Fin (n + 1) → Derivation ℂ B B) (μ : Fin (n + 1) →₀ ℕ) (b : B) :
    iterated_derivation_apply_taylor_shift_ideal_variety δ μ b = (⇑(δ 0))^[μ 0] (iterated_derivation_apply_taylor_shift_ideal_variety (fun j => δ j.succ) μ.tail b) := by
  unfold iterated_derivation_apply_taylor_shift_ideal_variety
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
  rfl

theorem normalized_multiderivation_succ_recursion {n : ℕ} (δ : Fin (n + 1) → Derivation ℂ B B) (μ : Fin (n + 1) →₀ ℕ) (b : B) :
    normalized_multiderivation δ μ b = pair_construction_module_map_teichmuller (δ 0) (μ 0) (normalized_multiderivation (fun j => δ j.succ) μ.tail b) := by
  unfold normalized_multiderivation pair_construction_module_map_teichmuller
  rw [multiderivation_succ_recursion, iterate_derivation_eq_linear_map_pow, map_smul, smul_smul, Fin.prod_univ_succ, mul_inv]
  simp only [Finsupp.tail_apply]

theorem normalized_multiderivation_additive {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (a b : B) :
    normalized_multiderivation δ μ (a + b) = normalized_multiderivation δ μ a + normalized_multiderivation δ μ b := by
  induction n with
  | zero => simp [normalized_multiderivation, multiderivation_zero_derivations, smul_add]
  | succ n ih => rw [normalized_multiderivation_succ_recursion, normalized_multiderivation_succ_recursion, normalized_multiderivation_succ_recursion, ih, divided_power_derivation_additive]

theorem normalized_multiderivation_smul {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (c : ℂ) (b : B) :
    normalized_multiderivation δ μ (c • b) = c • normalized_multiderivation δ μ b := by
  induction n with
  | zero => simp [normalized_multiderivation, multiderivation_zero_derivations]
  | succ n ih => rw [normalized_multiderivation_succ_recursion, normalized_multiderivation_succ_recursion, ih, iterated_derivation_smul_iterated_derivations]

theorem normalized_multiderivation_sum {ι : Type} {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ)
    (s : Finset ι) (f : ι → B) : normalized_multiderivation δ μ (∑ i ∈ s, f i) = ∑ i ∈ s, normalized_multiderivation δ μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := normalized_multiderivation_additive δ μ 0 0
    simp only [add_zero] at h
    simpa using h
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, normalized_multiderivation_additive, ih]

theorem iterated_derivation_zero_iterated_derivations (D : Derivation ℂ B B) (k : ℕ) : pair_construction_module_map_teichmuller D k (0 : B) = 0 := by
  simp [pair_construction_module_map_teichmuller]

theorem iterated_derivation_one_iterated_derivations (D : Derivation ℂ B B) (k : ℕ) : pair_construction_module_map_teichmuller D k (1 : B) = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp [pair_construction_module_map_teichmuller]
  · simp only [pair_construction_module_map_teichmuller, ← iterate_derivation_eq_linear_map_pow, Function.iterate_succ_apply, Derivation.map_one_eq_zero]
    rw [iterate_derivation_eq_linear_map_pow, map_zero, smul_zero]
    simp

theorem normalized_multiderivation_one {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) :
    normalized_multiderivation δ μ 1 = if μ = 0 then 1 else 0 := by
  induction n with
  | zero =>
    have : μ = 0 := Subsingleton.elim _ _
    simp [normalized_multiderivation, multiderivation_zero_derivations, this]
  | succ n ih =>
    rw [normalized_multiderivation_succ_recursion, ih]
    by_cases ht : μ.tail = 0
    · rw [if_pos ht, iterated_derivation_one_iterated_derivations]
      by_cases h0 : μ 0 = 0
      · have : μ = 0 := by rw [← Finsupp.cons_tail μ, ht, h0, Finsupp.cons_zero_zero]
        simp [this]
      · have : μ ≠ 0 := fun h => h0 (by rw [h]; rfl)
        simp [h0, this]
    · have : μ ≠ 0 := fun h => ht (by rw [h]; ext i; rfl)
      rw [if_neg ht, iterated_derivation_zero_iterated_derivations, if_neg this]

theorem finsupp_cons_add {n : ℕ} (i j : ℕ) (s t : Fin n →₀ ℕ) :
    Finsupp.cons i s + Finsupp.cons j t = Finsupp.cons (i + j) (s + t) := by
  ext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [Finsupp.cons_zero]
  · simp [Finsupp.cons_succ]

theorem finsupp_tail_add {n : ℕ} (s t : Fin (n + 1) →₀ ℕ) : (s + t).tail = s.tail + t.tail := by
  ext k
  simp [Finsupp.tail_apply]

theorem iterated_derivation_mul {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (a b : B) :
    normalized_multiderivation δ μ (a * b) = ∑ p ∈ antidiagonal μ, normalized_multiderivation δ p.1 a * normalized_multiderivation δ p.2 b := by
  induction n generalizing a b with
  | zero =>
    have : μ = 0 := Subsingleton.elim _ _
    subst this
    simp [normalized_multiderivation, multiderivation_zero_derivations]
  | succ n ih =>
    rw [normalized_multiderivation_succ_recursion, ih, iterated_derivation_sum]
    simp only [iterated_derivation_product_rule]
    rw [← sum_product']
    symm
    refine sum_nbij' (fun p => ((p.1.tail, p.2.tail), (p.1 0, p.2 0)))
      (fun q => (Finsupp.cons q.2.1 q.1.1, Finsupp.cons q.2.2 q.1.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p.1 + p.2 = μ := HasAntidiagonal.mem_antidiagonal.1 hp
      simp only [mem_product, HasAntidiagonal.mem_antidiagonal]
      refine ⟨?_, ?_⟩
      · rw [← finsupp_tail_add, hp']
      · rw [← hp']; rfl
    · intro q hq
      simp only [mem_product, HasAntidiagonal.mem_antidiagonal] at hq
      rw [HasAntidiagonal.mem_antidiagonal, finsupp_cons_add, hq.1, hq.2, Finsupp.cons_tail]
    · intro p _
      simp [Finsupp.cons_tail]
    · intro q _
      simp [Finsupp.tail_cons, Finsupp.cons_zero]
    · intro p _
      rw [normalized_multiderivation_succ_recursion, normalized_multiderivation_succ_recursion]

theorem ring_hom_commutes_with_scalar_inv (α : B →+* ℂ) (N : ℕ) (hN : N ≠ 0) (x : B) :
    α (((N : ℂ)⁻¹) • x) = (N : ℂ)⁻¹ * α x := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [Algebra.smul_def, map_mul]
  congr 1
  have h1 : α (algebraMap ℂ B (N : ℂ)⁻¹) * (N : ℂ) = 1 := by
    have : α (algebraMap ℂ B (N : ℂ)) = (N : ℂ) := by rw [map_natCast, map_natCast]
    calc α (algebraMap ℂ B (N : ℂ)⁻¹) * (N : ℂ)
        = α (algebraMap ℂ B (N : ℂ)⁻¹) * α (algebraMap ℂ B (N : ℂ)) := by rw [this]
      _ = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel₀ hN', map_one, map_one]
  exact eq_inv_of_mul_eq_one_left h1

theorem iterated_derivation_apply_eq_ring_hom_apply {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) (μ : Fin n →₀ ℕ) :
    taylor_coefficient_map δ α b μ = α (normalized_multiderivation δ μ b) := by
  unfold taylor_coefficient_map normalized_multiderivation
  have hP : (∏ j, (μ j).factorial) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => Nat.factorial_ne_zero _
  have := ring_hom_commutes_with_scalar_inv α _ hP (iterated_derivation_apply_taylor_shift_ideal_variety δ μ b)
  push_cast at this
  rw [this]

theorem power_series_coeff_eq_derivation_apply {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) (μ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff μ (taylor_coefficient_map δ α b) = α (normalized_multiderivation δ μ b) :=
  iterated_derivation_apply_eq_ring_hom_apply δ α b μ

def ring_hom_to_power_series {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) : B →+* MvPowerSeries (Fin n) ℂ where
  toFun := taylor_coefficient_map δ α
  map_one' := by
    ext μ
    rw [power_series_coeff_eq_derivation_apply, normalized_multiderivation_one, MvPowerSeries.coeff_one]
    split_ifs <;> simp
  map_mul' := by
    intro a b
    ext μ
    rw [power_series_coeff_eq_derivation_apply, iterated_derivation_mul, map_sum, MvPowerSeries.coeff_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [map_mul, power_series_coeff_eq_derivation_apply, power_series_coeff_eq_derivation_apply]
  map_zero' := by
    ext μ
    have h := normalized_multiderivation_additive δ μ 0 0
    simp only [add_zero, left_eq_add] at h
    rw [power_series_coeff_eq_derivation_apply, h, map_zero, map_zero]
  map_add' := by
    intro a b
    ext μ
    rw [map_add, power_series_coeff_eq_derivation_apply, power_series_coeff_eq_derivation_apply, power_series_coeff_eq_derivation_apply, normalized_multiderivation_additive, map_add]

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.Z

theorem witt_vector_height_monotonicity_main : flattening_exists := by
  intro B _ _ n δ _ α
  exact ⟨iterated_derivations.ring_hom_to_power_series δ α, fun _ => rfl⟩

end elliptic_torsion_conjecture.weierstrass_period_bounds.Z
