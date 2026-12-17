module

public import Proofs.pi_sandwich_valuation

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

theorem finsupp_antidiag_degree_char {I : σ →₀ ℕ} {k : ℕ} : I ∈ finsuppAntidiag univ k ↔ I.degree = k := by
  simp [mem_finsuppAntidiag, Finsupp.degree_eq_sum]

theorem hom_multiplicative_adic_power_series_hom (τ : σ → K) (c d : MvPowerSeries σ E) (k : ℕ) :
    hom τ (c * d) k = ∑ l ∈ antidiagonal k, hom τ c l.1 * hom τ d l.2 := by
  simp only [hom, MvPowerSeries.coeff_mul, smul_sum, sum_mul_sum, smul_mul_smul_comm, ← sum_product',
    sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.2.1.degree, x.2.2.degree), x.2⟩) (fun x => ⟨x.2.1 + x.2.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I, J, J'⟩ h
    simp only [mem_sigma, finsupp_antidiag_degree_char, mem_antidiagonal, mem_product, and_self, and_true] at h ⊢
    rw [← map_add, h.2, h.1]
  · rintro ⟨⟨l, l'⟩, J, J'⟩ h
    simp only [mem_sigma, finsupp_antidiag_degree_char, mem_antidiagonal, mem_product, and_true] at h ⊢
    rw [map_add, h.2.1, h.2.2, h.1]
  · rintro ⟨I, J, J'⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    rw [← h.2]
  · rintro ⟨⟨l, l'⟩, J, J'⟩ h
    simp only [mem_sigma, finsupp_antidiag_degree_char, mem_product] at h
    rw [← h.2.1, ← h.2.2]
  · rintro ⟨I, J, J'⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    simp only [← h.2, Finsupp.add_apply, pow_add, prod_mul_distrib]

theorem hom_of_one_adic_power_series_hom (τ : σ → K) (k : ℕ) : hom τ (1 : MvPowerSeries σ E) k = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hom, hk]
  · refine sum_eq_zero fun I hI => ?_
    rw [MvPowerSeries.coeff_one, ite_eq_right, smul_zero]
    rintro rfl
    exact hk (finsupp_antidiag_degree_char.1 hI).symm

def single_variable_power_series (j : σ) (c : ℕ → E) : MvPowerSeries σ E :=
  fun I => if I = Finsupp.single j (I j) then c (I j) else 0

omit [Fintype σ] in
theorem single_variable_coeff (j : σ) (c : ℕ → E) (I : σ →₀ ℕ) :
    MvPowerSeries.coeff I (single_variable_power_series j c) = if I = Finsupp.single j (I j) then c (I j) else 0 := rfl

theorem single_variable_hom (τ : σ → K) (j : σ) (c : ℕ → E) (k : ℕ) : hom τ (single_variable_power_series j c) k = τ j ^ k • c k := by
  rw [hom, sum_eq_single_of_mem (Finsupp.single j k) (finsupp_antidiag_degree_char.2 (Finsupp.degree_single _ _)) fun I hI kernel_nonzero => ?_]
  · rw [single_variable_coeff, Finsupp.single_eq_same, ite_eq_left rfl, prod_eq_single_of_mem j (mem_univ j) fun i _ hi => ?_,
      Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne hi, pow_zero]
  · rw [single_variable_coeff, ite_eq_right, smul_zero]
    intro h
    have hk := finsupp_antidiag_degree_char.1 hI
    rw [h, Finsupp.degree_single] at hk
    exact kernel_nonzero (hk ▸ h)
end Hom

variable (G : orthogonal_decomposition_probabilistic_independence_bounds M) (A : Subalgebra K M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra)

structure is_adic_power_series_pair (f : (σ → K) → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (c : MvPowerSeries σ M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : Prop where
  zero : MvPowerSeries.coeff 0 c = 1
  deg : ∀ I a, G.π a * MvPowerSeries.coeff I c = MvPowerSeries.coeff I c * G.π (a + I.degree)
  up : ∀ τ a b, b < a → G.π a * f τ * G.π b = 0
  poly : ∀ τ a (k : ℕ), G.π a * f τ * G.π (a + k) = hom τ c k * G.π (a + k)
  mem : ∀ τ, f τ ∈ A
  coeff_mem : ∀ I, MvPowerSeries.coeff I c ∈ A

namespace is_adic_power_series_pair
variable {G A} {f g : (σ → K) → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {c d : MvPowerSeries σ M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}

theorem is_adic_pair_commute (h : is_adic_power_series_pair G A f c) (τ : σ → K) (a : ℤ) (k : ℕ) : G.π a * hom τ c k = hom τ c k * G.π (a + k) := by
  rw [hom, mul_sum, sum_mul]
  exact sum_congr rfl fun I hI => by rw [mul_smul_comm, smul_mul_assoc, h.deg, finsupp_antidiag_degree_char.1 hI]

theorem multiset_nil : is_adic_power_series_pair G A (1 : (σ → K) → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) 1 where
  zero := MvPowerSeries.coeff_zero_one
  deg I a := by
    rw [MvPowerSeries.coeff_one]
    split_ifs with hI
    · simp [hI]
    · simp
  up τ a b hab := by rw [Pi.one_apply, mul_one, G.greedy_orthogonal_outside a b hab.ne']
  poly τ a k := by
    rw [Pi.one_apply, mul_one, hom_of_one_adic_power_series_hom]
    split_ifs with hk
    · simp [hk, G.idem]
    · rw [G.greedy_orthogonal_outside a _ (by omega), zero_mul]
  mem _ := A.one_mem
  coeff_mem I := by
    rw [MvPowerSeries.coeff_one]
    split_ifs
    exacts [A.one_mem, A.zero_mem]

private theorem preimage_2 (h : is_adic_power_series_pair G A f c) (h' : is_adic_power_series_pair G A g d) (τ : σ → K) {a b e : ℤ} (he : e < a ∨ b < e) :
    G.π a * f τ * G.π e * (g τ * G.π b) = 0 := by
  rcases he with he | he
  · rw [h.up τ a e he, zero_mul]
  · rw [mul_assoc, ← mul_assoc (G.π e), h'.up τ e b he, mul_zero]

theorem mul (h : is_adic_power_series_pair G A f c) (h' : is_adic_power_series_pair G A g d) : is_adic_power_series_pair G A (f * g) (c * d) where
  zero := by simp [MvPowerSeries.coeff_mul, -MvPowerSeries.coeff_zero_eq_constantCoeff, h.zero, h'.zero]
  deg I a := by
    rw [MvPowerSeries.coeff_mul, mul_sum, sum_mul]
    refine sum_congr rfl fun J left_kernel_of_one_minus_eps => ?_
    rw [← mul_assoc, h.deg, mul_assoc, h'.deg, mul_assoc, ← mem_antidiagonal.1 left_kernel_of_one_minus_eps, map_add, Nat.cast_add, add_assoc]
  up τ a b hab := by
    rw [Pi.mul_apply, ← mul_assoc, mul_assoc _ (g τ)]
    exact vanishing_product_all_components G fun e => preimage_2 h h' τ (by omega)
  poly τ a k := by
    rw [Pi.mul_apply, ← mul_assoc, mul_assoc _ (g τ), hom_multiplicative_adic_power_series_hom, sum_mul,
      product_expansion_via_structure_constants G ((antidiagonal k).image fun l => a + l.1) fun e he => preimage_2 h h' τ ?_, sum_image ?_]
    · refine sum_congr rfl fun l hl => ?_
      have second := h'.poly τ (a + l.1) l.2
      have commute := h'.is_adic_pair_commute τ (a + l.1) l.2
      rw [add_assoc, ← Nat.cast_add, mem_antidiagonal.1 hl] at second commute
      rw [h.poly, mul_assoc, ← mul_assoc (G.π _), second, mul_assoc]
    · intro l hl l' hl' e
      have := mem_antidiagonal.1 (mem_coe.1 hl)
      have := mem_antidiagonal.1 (mem_coe.1 hl')
      simp only at e
      exact Prod.ext (by omega) (by omega)
    · by_contra coroot_commutes_with_other_e
      exact he (mem_image.2 ⟨((e - a).toNat, (a + k - e).toNat), mem_antidiagonal.2 (by simp only; omega),
        by simp only; omega⟩)
  mem τ := A.mul_mem (h.mem τ) (h'.mem τ)
  coeff_mem I := by
    rw [MvPowerSeries.coeff_mul]
    exact A.sum_mem fun J _ => A.mul_mem (h.coeff_mem _) (h'.coeff_mem _)
end is_adic_power_series_pair

variable {G A}

theorem is_adic_pair_list_prod (l : List ((σ → K) → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra)) (h : ∀ f ∈ l, ∃ c, is_adic_power_series_pair G A f c) :
    ∃ c, is_adic_power_series_pair G A l.prod c :=
  List.prod_induction (fun f => ∃ c, is_adic_power_series_pair G A f c) (fun _ _ ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩) ⟨1, is_adic_power_series_pair.multiset_nil⟩ h

theorem is_adic_pair_single_var {u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {f : K → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}
    (closed : ∀ x, (∀ a b, G.π a * x * G.π b ∈ A) → x ∈ A) (hπ : ∀ a, G.π a ∈ A) (hu : u ∈ A)
    (up : ∀ a b, b < a → G.π a * u * G.π b = 0) (diag : ∀ a, G.π a * u * G.π a = G.π a)
    (hf : ∀ t a b, G.π a * f t * G.π b = t ^ (b - a).toNat • (G.π a * u * G.π b)) (j : σ) :
    ∃ c, is_adic_power_series_pair G A (fun τ : σ → K => f (τ j)) c := by
  choose U hU using fun i : ℕ => G.exists_sum_over_fintype fun b => G.π (b - i) * u
  have deg : ∀ (i : ℕ) a, G.π a * U i = U i * G.π (a + i) := fun i a => G.right_cancellation_2 fun b => by
    rw [mul_assoc, mul_assoc, hU, ← mul_assoc, ← mul_assoc]
    rcases eq_or_ne (a + i) b with rfl | hb
    · rw [G.idem (a + i), hU, add_sub_cancel_right, G.idem]
    · rw [G.greedy_orthogonal_outside _ _ hb, G.greedy_orthogonal_outside a _ (by omega), zero_mul, zero_mul, mul_zero]
  refine ⟨single_variable_power_series j U, ?_, fun I a => ?_, fun τ a b hab => ?_, fun τ a k => ?_, fun τ => closed _ fun a b => ?_,
    fun I => ?_⟩
  · rw [single_variable_coeff, ite_eq_left (by simp)]
    exact G.right_cancellation_2 fun b => by rw [hU]; simp [diag]
  · rw [single_variable_coeff]
    split_ifs with hI
    · rw [deg]
      conv_rhs => rw [hI, Finsupp.degree_single, Finsupp.single_eq_same]
    · simp
  · rw [hf, up a b hab, smul_zero]
  · rw [hf, single_variable_hom, smul_mul_assoc, hU, add_sub_cancel_left, add_sub_cancel_right, Int.toNat_natCast]
  · rw [hf]
    exact A.smul_mem (A.mul_mem (A.mul_mem (hπ a) hu) (hπ b)) _
  · rw [single_variable_coeff]
    split_ifs
    · refine closed _ fun a b => ?_
      rw [mul_assoc, hU]
      exact A.mul_mem (hπ a) (A.mul_mem (A.mul_mem (hπ _) hu) (hπ b))
    · exact A.zero_mem

theorem teichmuller_scaling_identity {u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (up : ∀ a b, b < a → G.π a * u * G.π b = 0) {t : K} (ht : t ≠ 0) (a b : ℤ) :
    G.π a * (G.over_of_apply (fun i => t⁻¹ ^ i) * u * G.over_of_apply fun i => t ^ i) * G.π b =
      t ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rw [pi_sandwich_scalar_action]
  rcases lt_or_ge b a with hb | hb
  · rw [up a b hb, smul_zero, smul_zero]
  · rw [inv_zpow', ← zpow_add₀ ht, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hb), neg_add_eq_sub]

theorem zero_scaling_identity {u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (up : ∀ a b, b < a → G.π a * u * G.π b = 0)
    (diag : ∀ a, G.π a * u * G.π a = G.π a) (a b : ℤ) :
    G.π a * 1 * G.π b = (0 : K) ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [mul_one, G.greedy_orthogonal_outside a b hab.ne, zero_pow (by omega), zero_smul]
  · simp [diag, G.idem]
  · rw [mul_one, G.greedy_orthogonal_outside a b hab.ne', up a b hab, smul_zero]

variable {G' : orthogonal_decomposition_probabilistic_independence_bounds M} (h : ∀ i, G'.lower_tail_sup i = G.lower_tail_sup i) (φ : ℤ → K)
include h

theorem phi_vanishing_below {a b : ℤ} (hab : b < a) : G.π a * G'.over_of_apply φ * G.π b = 0 := vanishing_product_all_components G' fun e => by
  rw [mul_assoc (G.π a), G'.lift_right_action, mul_smul_comm, smul_mul_assoc]
  rcases lt_or_ge e a with he | he
  · rw [pi_mul_prime_pi_eq_zero h he, zero_mul, smul_zero]
  · rw [mul_assoc, pi_mul_prime_pi_eq_zero (fun i => (h i).symm) (hab.trans_le he), mul_zero, smul_zero]

theorem phi_diagonal_component (a : ℤ) : G.π a * G'.over_of_apply φ * G.π a = φ a • G.π a := by
  rw [single_support_product G' a fun e he => ?_, mul_assoc (G.π a), G'.lift_right_action, mul_smul_comm, smul_mul_assoc, pi_idempotent_triple h]
  rw [mul_assoc (G.π a), G'.lift_right_action, mul_smul_comm, smul_mul_assoc]
  rcases lt_or_gt_of_ne he with he | he
  · rw [pi_mul_prime_pi_eq_zero h he, zero_mul, smul_zero]
  · rw [mul_assoc, pi_mul_prime_pi_eq_zero (fun i => (h i).symm) he, mul_zero, smul_zero]

end entropy_decomposition_determinant.module_map_teichmuller.adic_power_series_hom
