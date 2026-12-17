module
public import Proofs.graded_localization_wronskian
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.FiniteType

@[expose] public section

noncomputable section

namespace bounded_height_framework.graded_localization_algebra

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem ratio_in_valuation_ring_graded_localization_algebra (y : ι → K) (a c : ι) : y a / y c ∈ adjoin_subalgebra B y c := by
  exact Algebra.subset_adjoin (Set.mem_range_self a)

theorem product_in_valuation_ring_graded_localization_algebra {y : ι → K} {m n : ℕ} {s t : K} (hs : s ∈ span_power B y m) (ht : t ∈ span_power B y n) :
    s * t ∈ span_power B y (m + n) := by
  unfold span_power
  rw [pow_add]
  exact Submodule.mul_mem_mul hs ht

theorem power_in_valuation_ring (y : ι → K) (c : ι) (m : ℕ) : y c ^ m ∈ span_power B y m := by
  exact Submodule.pow_mem_pow _ (Submodule.subset_span (Set.mem_range_self c)) m

theorem element_in_first_graded_piece (y : ι → K) (a : ι) : y a ∈ span_power B y 1 := by
  unfold span_power
  rw [pow_one]
  exact Submodule.subset_span (Set.mem_range_self a)

theorem span_elem_div_mem_localization {y : ι → K} {s : K} (hs : s ∈ Submodule.span B (Set.range y)) (c : ι) :
    s / y c ∈ adjoin_subalgebra B y c := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ratio_in_valuation_ring_graded_localization_algebra y a c
  | zero => simp
  | add x z _ _ hx hz =>
    rw [add_div]
    exact add_mem hx hz
  | smul r x _ hx =>
    rw [smul_div_assoc]
    exact Subalgebra.smul_mem _ hx r

theorem graded_elem_div_pow_mem_localization {y : ι → K} {m : ℕ} {s : K} (hs : s ∈ span_power B y m) (c : ι) :
    s / y c ^ m ∈ adjoin_subalgebra B y c := by
  unfold span_power at hs
  induction hs using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [pow_zero, div_one]
    exact Subalgebra.algebraMap_mem _ r
  | add x z i _ _ hx hz =>
    rw [add_div]
    exact add_mem hx hz
  | mem_mul s hs i x _ hx =>
    show s * x / y c ^ (i + 1) ∈ _
    rw [pow_succ', mul_div_mul_comm]
    exact mul_mem (span_elem_div_mem_localization hs c) hx

theorem localization_elem_times_pow_mem_graded {y : ι → K} (hy : ∀ a, y a ≠ 0) {c : ι} {t : K} (ht : t ∈ adjoin_subalgebra B y c) :
    ∃ N : ℕ, ∀ m, N ≤ m → t * y c ^ m ∈ span_power B y m := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    refine ⟨1, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ (hy c), add_comm]
    exact product_in_valuation_ring_graded_localization_algebra (element_in_first_graded_piece y a) (power_in_valuation_ring y c k)
  | algebraMap r =>
    refine ⟨0, fun m _ => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ r (power_in_valuation_ring y c m)
  | add x z _ _ hx hz =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hz
    refine ⟨max N N', fun m hm => ?_⟩
    rw [add_mul]
    exact add_mem (hN m (le_of_max_le_left hm)) (hN' m (le_of_max_le_right hm))
  | mul x z _ _ hx hz =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hz
    refine ⟨N + N', fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N N') hm)
    have h : x * z * y c ^ (N + k) = x * y c ^ N * (z * y c ^ k) := by ring
    rw [h]
    exact product_in_valuation_ring_graded_localization_algebra (hN N le_rfl) (hN' k (by omega))

theorem localized_ideal_elem_times_pow_mem_graded_smul {y : ι → K} (hy : ∀ a, y a ≠ 0) (I : Ideal B) {c : ι} {t : K}
    (ht : t ∈ I • (adjoin_subalgebra B y c).toSubmodule) : ∃ N : ℕ, ∀ m, N ≤ m → t * y c ^ m ∈ I • span_power B y m := by
  refine Submodule.smul_induction_on ht (fun r hr s hs => ?_) (fun x z hx hz => ?_)
  · obtain ⟨N, hN⟩ := localization_elem_times_pow_mem_graded hy ((Subalgebra.mem_toSubmodule _).1 hs)
    refine ⟨N, fun m hm => ?_⟩
    rw [smul_mul_assoc]
    exact Submodule.smul_mem_smul hr (hN m hm)
  · obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hz
    refine ⟨max N N', fun m hm => ?_⟩
    rw [add_mul]
    exact add_mem (hN m (le_of_max_le_left hm)) (hN' m (le_of_max_le_right hm))

theorem graded_piece_finitely_generated [Finite ι] (y : ι → K) (m : ℕ) : (span_power B y m).FG := by
  exact Submodule.FG.pow (Submodule.fg_span (Set.finite_range y)) m

instance localization_finite_type [Finite ι] (y : ι → K) (c : ι) : Algebra.FiniteType B (adjoin_subalgebra B y c) := by
  refine ⟨(Subalgebra.fg_top _).2 ?_⟩
  exact Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩

theorem product_powers_mem_graded (y : ι → K) (e : ι → ℕ) (s : Finset ι) :
    ∏ i ∈ s, y i ^ e i ∈ span_power B y (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    unfold span_power
    rw [pow_zero]
    exact Submodule.mem_one.2 ⟨1, map_one _⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact product_in_valuation_ring_graded_localization_algebra (power_in_valuation_ring y a (e a)) ih

theorem span_elem_is_homogeneous_aeval {y : ι → K} {s : K}
    (hs : s ∈ Submodule.span B (Set.range y)) :
    ∃ H : MvPolynomial ι B, H.IsHomogeneous 1 ∧ aeval y H = s := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨X a, isHomogeneous_X _ a, aeval_X _ _⟩
  | zero => exact ⟨0, isHomogeneous_zero _ _ _, map_zero _⟩
  | add x z _ _ hx hz =>
    obtain ⟨G, hG, rfl⟩ := hx
    obtain ⟨H, hH, rfl⟩ := hz
    exact ⟨G + H, hG.add hH, map_add _ _ _⟩
  | smul r x _ hx =>
    obtain ⟨G, hG, rfl⟩ := hx
    exact ⟨C r * G, hG.C_mul r, by rw [map_mul, aeval_C, Algebra.smul_def]⟩

theorem graded_piece_iff_homogeneous_aeval {y : ι → K} {m : ℕ} {s : K} :
    s ∈ span_power B y m ↔ ∃ G : MvPolynomial ι B, G.IsHomogeneous m ∧ aeval y G = s := by
  constructor
  · intro hs
    unfold span_power at hs
    induction hs using Submodule.pow_induction_on_left' with
    | algebraMap r => exact ⟨C r, isHomogeneous_C _ r, aeval_C _ _⟩
    | add x z i _ _ hx hz =>
      obtain ⟨G, hG, rfl⟩ := hx
      obtain ⟨H, hH, rfl⟩ := hz
      exact ⟨G + H, hG.add hH, map_add _ _ _⟩
    | mem_mul s hs i x _ hx =>
      obtain ⟨G, hG, rfl⟩ := hx
      obtain ⟨H, hH, rfl⟩ := span_elem_is_homogeneous_aeval hs
      refine ⟨H * G, ?_, map_mul _ _ _⟩
      convert hH.mul hG using 1
      omega
  · rintro ⟨G, hG, rfl⟩
    classical
    rw [G.as_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    rw [aeval_monomial, ← Algebra.smul_def, hG.degree_eq_sum_deg_support hd]
    exact Submodule.smul_mem _ _ (product_powers_mem_graded y d d.support)

theorem join_localization_ratio_power_eventually {y : ι → K} (hy : ∀ a, y a ≠ 0) {c c' : ι} {t : K}
    (ht : t ∈ adjoin_subalgebra B y c ⊔ adjoin_subalgebra B y c') :
    ∃ N : ℕ, ∀ n, N ≤ n → (y c' / y c) ^ n * t ∈ adjoin_subalgebra B y c := by
  have hu : y c' / y c ∈ adjoin_subalgebra B y c := ratio_in_valuation_ring_graded_localization_algebra y c' c
  simp only [adjoin_subalgebra, ← Algebra.adjoin_union] at ht
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨0, fun n _ => mul_mem (pow_mem hu n) (ratio_in_valuation_ring_graded_localization_algebra y a c)⟩
    · refine ⟨1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h : (y c' / y c) ^ (k + 1) * (y a / y c') = (y c' / y c) ^ k * (y a / y c) := by
        rw [pow_succ, mul_assoc]
        congr 1
        field_simp [hy c, hy c']
      rw [h]
      exact mul_mem (pow_mem hu k) (ratio_in_valuation_ring_graded_localization_algebra y a c)
  | algebraMap r => exact ⟨0, fun n _ => mul_mem (pow_mem hu n) (Subalgebra.algebraMap_mem _ r)⟩
  | add x z _ _ hx hz =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hz
    refine ⟨max N N', fun n hn => ?_⟩
    rw [mul_add]
    exact add_mem (hN n (le_of_max_le_left hn)) (hN' n (le_of_max_le_right hn))
  | mul x z _ _ hx hz =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hz
    refine ⟨N + N', fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N N') hn)
    have h : (y c' / y c) ^ (N + k) * (x * z) = (y c' / y c) ^ N * x * ((y c' / y c) ^ k * z) := by
      ring
    rw [h]
    exact mul_mem (hN N le_rfl) (hN' k (by omega))

theorem join_localization_ratio_power_exists {y : ι → K} (hy : ∀ a, y a ≠ 0) {c c' : ι} {t : K}
    (ht : t ∈ adjoin_subalgebra B y c ⊔ adjoin_subalgebra B y c') : ∃ N : ℕ, (y c' / y c) ^ N * t ∈ adjoin_subalgebra B y c := by
  obtain ⟨N, hN⟩ := join_localization_ratio_power_eventually hy ht
  exact ⟨N, hN N le_rfl⟩

theorem join_ideal_localization_ratio_power_exists {y : ι → K} (hy : ∀ a, y a ≠ 0) (I : Ideal B) {c c' : ι} {t : K}
    (ht : t ∈ I • (adjoin_subalgebra B y c ⊔ adjoin_subalgebra B y c').toSubmodule) :
    ∃ N : ℕ, (y c' / y c) ^ N * t ∈ I • (adjoin_subalgebra B y c).toSubmodule := by
  suffices ∃ N : ℕ, ∀ n, N ≤ n → (y c' / y c) ^ n * t ∈ I • (adjoin_subalgebra B y c).toSubmodule by
    obtain ⟨N, hN⟩ := this
    exact ⟨N, hN N le_rfl⟩
  refine Submodule.smul_induction_on ht (fun r hr s hs => ?_) (fun x z hx hz => ?_)
  · obtain ⟨N, hN⟩ := join_localization_ratio_power_eventually hy ((Subalgebra.mem_toSubmodule _).1 hs)
    refine ⟨N, fun n hn => ?_⟩
    rw [mul_smul_comm]
    exact Submodule.smul_mem_smul hr (hN n hn)
  · obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hz
    refine ⟨max N N', fun n hn => ?_⟩
    rw [mul_add]
    exact add_mem (hN n (le_of_max_le_left hn)) (hN' n (le_of_max_le_right hn))

theorem localization_join_is_total_ring {y : ι → K} (hy : ∀ a, y a ≠ 0) (c c' : ι) :
    letI := (Subalgebra.inclusion (le_sup_left : adjoin_subalgebra B y c ≤ adjoin_subalgebra B y c ⊔ adjoin_subalgebra B y c')).toAlgebra
    IsLocalization.Away (⟨y c' / y c, ratio_in_valuation_ring_graded_localization_algebra y c' c⟩ : adjoin_subalgebra B y c) ↥(adjoin_subalgebra B y c ⊔ adjoin_subalgebra B y c') := by
  let := (Subalgebra.inclusion (le_sup_left : adjoin_subalgebra B y c ≤ adjoin_subalgebra B y c ⊔ adjoin_subalgebra B y c')).toAlgebra
  have hunit : IsUnit (algebraMap (adjoin_subalgebra B y c) ↥(adjoin_subalgebra B y c ⊔ adjoin_subalgebra B y c')
      ⟨y c' / y c, ratio_in_valuation_ring_graded_localization_algebra y c' c⟩) :=
    isUnit_iff_exists_inv.2 ⟨⟨y c / y c',
      (le_sup_right : adjoin_subalgebra B y c' ≤ adjoin_subalgebra B y c ⊔ adjoin_subalgebra B y c') (ratio_in_valuation_ring_graded_localization_algebra y c c')⟩,
      Subtype.ext (show y c' / y c * (y c / y c') = 1 by field_simp [hy c, hy c'])⟩
  refine ⟨⟨?_, fun z => ?_, fun {a b} h => ?_⟩⟩
  · rintro ⟨_, n, rfl⟩
    have h := hunit.pow n
    rw [← map_pow] at h
    exact h
  · obtain ⟨N, hN⟩ := join_localization_ratio_power_exists hy z.2
    refine ⟨(⟨_, hN⟩, ⟨_, N, rfl⟩), Subtype.ext ?_⟩
    show (z : K) * (y c' / y c) ^ N = (y c' / y c) ^ N * z
    ring
  · exact ⟨1, by rw [Subalgebra.inclusion_injective _ h]⟩

theorem ideal_smul_subalgebra_coe_iff (A : Subalgebra B K) (I : Ideal B) (t : A) :
    (t : K) ∈ I • A.toSubmodule ↔ t ∈ I.map (algebraMap B A) := by
  have h : A.toSubmodule = (⊤ : Submodule B A).map A.val.toLinearMap := by
    ext x
    simp
  rw [h, ← Submodule.map_smul'', Submodule.mem_map, Ideal.smul_top_eq_map]
  constructor
  · rintro ⟨x, hx, hxt⟩
    obtain rfl : x = t := Subtype.ext hxt
    exact hx
  · intro ht
    exact ⟨t, ht, rfl⟩

end bounded_height_framework.graded_localization_algebra
