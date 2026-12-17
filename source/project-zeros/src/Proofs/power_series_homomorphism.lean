module

public import Proofs.projection_valuation_annihilation

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.adic_power_series_hom
open entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.peeling_divided_power_structure
open Finset hiding antidiagonal mem_antidiagonal
open Finset.HasAntidiagonal
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {σ : Type} [Fintype σ] [DecidableEq σ]

section Hom
variable {E : Type} [Ring E] [Algebra K E]

def hom (τ : σ → K) (c : MvPowerSeries σ E) (k : ℕ) : E :=
  ∑ I ∈ finsuppAntidiag univ k, (∏ j, τ j ^ I j) • MvPowerSeries.coeff I c

theorem finsupp_antidiag_degree_iff_adic_power_series_hom {I : σ →₀ ℕ} {k : ℕ} : I ∈ finsuppAntidiag univ k ↔ I.degree = k := by
  simp [Finsupp.degree_eq_sum]

theorem mv_power_series_hom_mul (τ : σ → K) (c d : MvPowerSeries σ E) (k : ℕ) :
    hom τ (c * d) k = ∑ l ∈ antidiagonal k, hom τ c l.1 * hom τ d l.2 := by
  simp_rw [hom, MvPowerSeries.coeff_mul, smul_sum, sum_mul_sum, ← sum_product', sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.2.1.degree, x.2.2.degree), x.2⟩) (fun x => ⟨x.2.1 + x.2.2, x.2⟩)
    ?_ ?_ ?_ ?_ ?_ <;> rintro ⟨I, J, J'⟩ h <;>
    simp only [mem_sigma, mem_product, finsupp_antidiag_degree_iff_adic_power_series_hom, mem_antidiagonal, coe_sigma, Set.mem_sigma_iff,
      mem_coe] at h ⊢
  · exact ⟨by rw [← map_add, h.2, h.1], by simp⟩
  · exact ⟨by rw [map_add, h.2.1, h.2.2, h.1], by simp⟩
  · rw [h.2]
  · rw [h.2.1, h.2.2]
  · rw [← h.2, smul_mul_smul_comm]
    simp only [Finsupp.coe_add, Pi.add_apply, pow_add, prod_mul_distrib]

theorem mv_power_series_hom_one (τ : σ → K) (k : ℕ) :
    hom τ (1 : MvPowerSeries σ E) k = if k = 0 then 1 else 0 := by
  simp [hom, MvPowerSeries.coeff_one, finsupp_antidiag_degree_iff_adic_power_series_hom, eq_comm]

def single_variable_power_series (j : σ) (c : ℕ → E) : MvPowerSeries σ E :=
  fun I => if I = Finsupp.single j (I j) then c (I j) else 0

omit [Fintype σ] in
theorem single_variable_coeff (j : σ) (c : ℕ → E) (I : σ →₀ ℕ) :
    MvPowerSeries.coeff I (single_variable_power_series j c) = if I = Finsupp.single j (I j) then c (I j) else 0 := rfl

theorem mv_power_series_hom_monomial (τ : σ → K) (j : σ) (c : ℕ → E) (k : ℕ) :
    hom τ (single_variable_power_series j c) k = τ j ^ k • c k := by
  rw [hom, sum_eq_single_of_mem (Finsupp.single j k) (finsupp_antidiag_degree_iff_adic_power_series_hom.2 (Finsupp.degree_single _ _))]
  · simp [single_variable_coeff, Finsupp.single_apply, pow_ite]
  · intro I hI kernel_nonzero_2
    have hk := finsupp_antidiag_degree_iff_adic_power_series_hom.1 hI
    rw [single_variable_coeff, if_neg fun h' => kernel_nonzero_2 (h'.trans (by
      rw [h', Finsupp.degree_single] at hk; rw [hk])), smul_zero]
end Hom

variable (G : orthogonal_decomposition_probabilistic_independence_bounds M) (A : Subalgebra K M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra)

structure is_adic_power_series_pair (f : (σ → K) → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (c : MvPowerSeries σ M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : Prop where
  zero : MvPowerSeries.coeff 0 c = 1
  deg : ∀ I a, G.π a * MvPowerSeries.coeff I c = MvPowerSeries.coeff I c * G.π (a + I.degree)
  up : ∀ τ a b, b < a → G.π a * f τ * G.π b = 0
  poly : ∀ τ a (k : ℕ), G.π a * f τ * G.π (a + k) = hom τ c k * G.π (a + k)
  mem : ∀ τ, f τ ∈ A
  coeff_mem : ∀ I, MvPowerSeries.coeff I c ∈ A

namespace is_adic_power_series_pair
variable {G A} {f g : (σ → K) → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {c d : MvPowerSeries σ M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}

theorem stab_one : is_adic_power_series_pair G A (1 : (σ → K) → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) 1 where
  zero := MvPowerSeries.coeff_zero_one
  deg I a := by rw [MvPowerSeries.coeff_one]; split_ifs with h <;> simp [h]
  up τ a b h := by rw [Pi.one_apply, mul_one, G.main_inequality_decay _ _ h.ne']
  poly τ a k := by
    rw [mv_power_series_hom_one, Pi.one_apply, mul_one]
    split_ifs with h
    · simp [h, G.idem]
    · rw [G.main_inequality_decay _ _ (by omega), zero_mul]
  mem _ := A.one_mem
  coeff_mem I := by rw [MvPowerSeries.coeff_one]; split_ifs; exacts [A.one_mem, A.zero_mem]

private theorem combine_cases_map (h : is_adic_power_series_pair G A f c) (h' : is_adic_power_series_pair G A g d) (τ : σ → K) {a b e : ℤ}
    (he : e < a ∨ b < e) : G.π a * f τ * G.π e * (g τ * G.π b) = 0 := by
  rcases he with he | he
  · rw [h.up τ a e he, zero_mul]
  · rw [mul_assoc, ← mul_assoc (G.π e), h'.up τ e b he, mul_zero]

theorem mul (h : is_adic_power_series_pair G A f c) (h' : is_adic_power_series_pair G A g d) : is_adic_power_series_pair G A (f * g) (c * d) where
  zero := by
    rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_zero, sum_singleton, h.zero, h'.zero, one_mul]
  deg I a := by
    rw [MvPowerSeries.coeff_mul, mul_sum, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [← mem_antidiagonal.1 hp, map_add, Nat.cast_add, ← add_assoc, ← mul_assoc, h.deg, mul_assoc,
      h'.deg, mul_assoc]
  up τ a b hb := by
    rw [Pi.mul_apply, ← mul_assoc, mul_assoc]
    exact product_zero_from_all_projections G fun e => combine_cases_map h h' τ ((lt_or_ge e a).imp_right hb.trans_le)
  poly τ a k := by
    have hS : ∀ e ∉ (antidiagonal k).image fun l => a + (l.1 : ℤ), e < a ∨ a + k < e := by
      intro e he
      by_contra! hc
      refine he (mem_image.2 ⟨((e - a).toNat, (a + k - e).toNat), ?_, ?_⟩)
      · rw [mem_antidiagonal]; omega
      · dsimp only; omega
    rw [Pi.mul_apply, ← mul_assoc, mul_assoc, finite_sum_decomposition_peeling_divided_power_structure G _ fun e he => combine_cases_map h h' τ (hS e he),
      sum_image ?_, mv_power_series_hom_mul, sum_mul]
    · refine sum_congr rfl fun l hl => ?_
      rw [h.poly, ← mem_antidiagonal.1 hl, Nat.cast_add, ← add_assoc, mul_assoc,
        ← mul_assoc (G.π _), h'.poly, mul_assoc]
    · intro l hl l' hl' e
      have := mem_antidiagonal.1 hl
      have := mem_antidiagonal.1 hl'
      dsimp only at e
      exact Prod.ext (by omega) (by omega)
  mem τ := A.mul_mem (h.mem τ) (h'.mem τ)
  coeff_mem I := by
    rw [MvPowerSeries.coeff_mul]
    exact A.sum_mem fun p _ => A.mul_mem (h.coeff_mem _) (h'.coeff_mem _)
end is_adic_power_series_pair

variable {G A}

theorem congruence_list_prod (l : List ((σ → K) → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra)) (h : ∀ f ∈ l, ∃ c, is_adic_power_series_pair G A f c) :
    ∃ c, is_adic_power_series_pair G A l.prod c :=
  List.prod_induction _ (fun _ _ ⟨_, hc⟩ ⟨_, hd⟩ => ⟨_, hc.mul hd⟩) ⟨1, is_adic_power_series_pair.stab_one⟩ h

theorem congruence_single_variable_substitution {u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {f : K → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}
    (closed : ∀ x, (∀ a b, G.π a * x * G.π b ∈ A) → x ∈ A) (hπ : ∀ a, G.π a ∈ A) (hu : u ∈ A)
    (up : ∀ a b, b < a → G.π a * u * G.π b = 0) (diag : ∀ a, G.π a * u * G.π a = G.π a)
    (hf : ∀ t a b, G.π a * f t * G.π b = t ^ (b - a).toNat • (G.π a * u * G.π b)) (j : σ) :
    ∃ c, is_adic_power_series_pair G A (fun τ : σ → K => f (τ j)) c := by
  choose U hU using fun i : ℕ => G.exists_unit_matching_right_action fun b => G.π (b - i) * u
  have h_bound_56 : U 0 = 1 := G.right_cancellation_generators fun b => by rw [hU, Nat.cast_zero, sub_zero, diag, one_mul]
  have h_cover_result : ∀ (i : ℕ) a, G.π a * U i = U i * G.π (a + i) := fun i a => G.right_cancellation_generators fun b => by
    rw [mul_assoc, hU, mul_assoc (U i), G.pi_mul_orthogonality_filtration_shift_and_stabilization_3, ← mul_assoc, ← mul_assoc, G.pi_mul_orthogonality_filtration_shift_and_stabilization_3]
    split_ifs with h1 h2 h2 <;> first | omega | (rw [← h2, hU, add_sub_cancel_right]) | simp
  have h_val_bound_6 : ∀ i, U i ∈ A := fun i => closed _ fun a b => by
    rw [mul_assoc, hU]
    exact A.mul_mem (hπ a) (A.mul_mem (A.mul_mem (hπ _) hu) (hπ b))
  refine ⟨single_variable_power_series j U, ⟨by simp [single_variable_coeff, h_bound_56], fun I a => ?_, fun τ a b hab => ?_,
    fun τ a k => ?_, fun τ => ?_, fun I => ?_⟩⟩
  · rw [single_variable_coeff]
    split_ifs with hI
    · rw [h_cover_result, hI]; simp
    · simp
  · rw [hf, up a b hab, smul_zero]
  · rw [hf, mv_power_series_hom_monomial, smul_mul_assoc, hU, add_sub_cancel_right, add_sub_cancel_left,
      Int.toNat_natCast]
  · exact closed _ fun a b => by
      rw [hf]
      exact A.smul_mem (A.mul_mem (A.mul_mem (hπ a) hu) (hπ b)) _
  · rw [single_variable_coeff]
    split_ifs
    exacts [h_val_bound_6 _, A.zero_mem]

theorem graded_shift_conjugation_identity {u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (up : ∀ a b, b < a → G.π a * u * G.π b = 0) {t : K}
    (ht : t ≠ 0) (a b : ℤ) :
    G.π a * (G.of_Over_pair (fun i => t⁻¹ ^ i) * u * G.of_Over_pair fun i => t ^ i) * G.π b =
      t ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rw [scalar_action_commutation]
  rcases lt_or_ge b a with hab | hab
  · rw [up a b hab, smul_zero, smul_zero]
  · rw [inv_zpow', ← zpow_add₀ ht, ← zpow_natCast, Int.toNat_of_nonneg (by omega), neg_add_eq_sub]

theorem graded_unit_projection_identity {u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (up : ∀ a b, b < a → G.π a * u * G.π b = 0)
    (diag : ∀ a, G.π a * u * G.π a = G.π a) (a b : ℤ) :
    G.π a * 1 * G.π b = (0 : K) ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rw [mul_one]
  rcases lt_trichotomy b a with h | rfl | h
  · rw [G.main_inequality_decay _ _ h.ne', up a b h, smul_zero]
  · rw [G.idem, sub_self, Int.toNat_zero, pow_zero, one_smul, diag]
  · rw [G.main_inequality_decay _ _ h.ne, zero_pow (by omega), zero_smul]

variable {G' : orthogonal_decomposition_probabilistic_independence_bounds M} (h : ∀ i, G'.lower_tail_sup i = G.lower_tail_sup i) (φ : ℤ → K)
include h

private theorem block_diagonal_matrix_house_bound_infrastructure {a b e : ℤ} (he : e < a ∨ b < e) :
    G.π a * G'.of_Over_pair φ * G'.π e * G.π b = 0 := by
  rw [mul_assoc (G.π a), G'.right_mul_pi_as_smul, mul_smul_comm, smul_mul_assoc]
  rcases he with he | he
  · rw [pi_mul_prime_pi_eq_zero h he, zero_mul, smul_zero]
  · rw [mul_assoc, pi_mul_prime_pi_eq_zero (fun i => (h i).symm) he, mul_zero, smul_zero]

theorem pi_phi_pi_zero_when_lt {a b : ℤ} (hab : b < a) : G.π a * G'.of_Over_pair φ * G.π b = 0 :=
  product_zero_from_all_projections G' fun e => block_diagonal_matrix_house_bound_infrastructure h φ ((lt_or_ge e a).imp_right hab.trans_le)

theorem pi_phi_pi_eq_smul (a : ℤ) : G.π a * G'.of_Over_pair φ * G.π a = φ a • G.π a := by
  rw [single_projection_isolation G' a fun d hd => block_diagonal_matrix_house_bound_infrastructure h φ (lt_or_gt_of_ne hd), mul_assoc (G.π a), G'.right_mul_pi_as_smul,
    mul_smul_comm, smul_mul_assoc, idempotent_projection_triple h]

end entropy_decomposition_determinant.module_map_teichmuller.adic_power_series_hom
