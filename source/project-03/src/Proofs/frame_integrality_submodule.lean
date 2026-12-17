module
public import Proofs.frame_embedding_norm
public import Proofs.valuation_subring_charpoly

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

variable (F K Φ) in
structure frame_indexing_data where
  frame : Φ → Frame F K
  spectrum_to_set : HeightOneSpectrum (𝓞 F) → Set Φ
  place_to_set : InfinitePlace F → Set Φ
  indexing_nonempty : ∀ l, (spectrum_to_set l).Nonempty
  h_nonempty_4 : ∀ v, (place_to_set v).Nonempty

def Frame.frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds (η : Frame F K) (k : ℕ) {m : ℕ} (g : Fin m → K) (γ : Fin m → ℕ) (i : ℕ) (s : K) : F :=
  (η.trace_polynomial (η.triv k s * ∏ a, η.triv k (g a) ^ γ a)).coeff i

namespace frame_indexing_data

variable (S : frame_indexing_data F K Φ)

def valuation_ideal_span (E : Submodule F K) (k : ℕ) (l : HeightOneSpectrum (𝓞 F)) : Submodule (𝓞 F) K where
  carrier := {s | s ∈ E ∧ ∀ c ∈ S.spectrum_to_set l, (S.frame c).triv k s ∈ (S.frame c).padic_integral_closure l}
  zero_mem' := ⟨zero_mem _, fun c _ => by rw [map_zero]; exact zero_mem _⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun c hc => by rw [map_add]; exact add_mem (h.2 c hc) (h'.2 c hc)⟩
  smul_mem' a s h := by
    rw [← algebraMap_smul F a s]
    exact ⟨E.smul_mem _ h.1, fun c hc => by
      rw [map_smul]; exact Frame.integral_extension_smul_closed (l.valuation_le_one a) (h.2 c hc)⟩

def closure_system_sublattice (E : Submodule F K) (k : ℕ) : Submodule (𝓞 F) K := ⨅ l, S.valuation_ideal_span E k l

def norm (B k : ℕ) (v : InfinitePlace F) (s : K) : ℝ :=
  ⨆ c : S.place_to_set v, (S.frame c).matrix_max_abs_entry v B ((S.frame c).triv k s)

structure bounded_degree_condition_schneider_lakserman_estimate (E : Submodule F K) (k n D : ℕ) : Prop where
  degree_le : ∀ c, (S.frame c).intermediate_bound ≤ n
  isBounded : ∀ c, ∀ s ∈ E, (S.frame c).frame_condition_D D ((S.frame c).triv k s)

variable {S} {E E' E'' : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F} {B k j : ℕ} {s t : K}

theorem local_integrality_iff : s ∈ S.valuation_ideal_span E k l ↔
    s ∈ E ∧ ∀ c ∈ S.spectrum_to_set l, (S.frame c).triv k s ∈ (S.frame c).padic_integral_closure l := Iff.rfl

theorem mem_spectrum_iff_forall_levels : s ∈ S.closure_system_sublattice E k ↔ ∀ l, s ∈ S.valuation_ideal_span E k l := Submodule.mem_iInf _

private theorem height_one_spectrum_nonempty : Nonempty (HeightOneSpectrum (𝓞 F)) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 F)
  exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField F)⟩⟩

theorem mem_spectrum_implies_mem_E (h : s ∈ S.closure_system_sublattice E k) : s ∈ E := by
  obtain ⟨l⟩ := height_one_spectrum_nonempty (F := F)
  exact (mem_spectrum_iff_forall_levels.1 h l).1

theorem scalar_mul_preserves_level_set_schneider_lakserman_estimate {c : F} (hc : l.valuation F c ≤ 1) (h : s ∈ S.valuation_ideal_span E k l) : c • s ∈ S.valuation_ideal_span E k l :=
  ⟨E.smul_mem c h.1, fun c' hc' => by rw [map_smul]; exact Frame.integral_extension_smul_closed hc (h.2 c' hc')⟩

theorem product_mem_level_set (h : s ∈ S.valuation_ideal_span E k l) (h' : t ∈ S.valuation_ideal_span E' j l) (hE : s * t ∈ E'') :
    s * t ∈ S.valuation_ideal_span E'' (k + j) l :=
  ⟨hE, fun c hc => by rw [Frame.triv_mul_multiplicative]; exact mul_mem (h.2 c hc) (h'.2 c hc)⟩

omit [NumberField F] in
private theorem frame_triv_mul_product (η : Frame F K) (k : ℕ) {m : ℕ} (u : Fin m → K) :
    η.triv (k * m) (∏ i, u i) = ∏ i, η.triv k (u i) := by
  simp [Finset.prod_mul_distrib, pow_mul]

theorem product_mem_spectrum_mul_level {m : ℕ} {u : Fin m → K} (h : ∀ i, u i ∈ S.closure_system_sublattice E k) (hE : ∏ i, u i ∈ E') :
    ∏ i, u i ∈ S.closure_system_sublattice E' (k * m) := by
  refine mem_spectrum_iff_forall_levels.2 fun l => ⟨hE, fun c hc => ?_⟩
  rw [frame_triv_mul_product]
  exact Subring.prod_mem _ fun i _ => (mem_spectrum_iff_forall_levels.1 (h i) l).2 c hc

theorem mem_level_set_iff_frame_and_valuation_subring {c : Φ} (hc : S.spectrum_to_set l = {c}) {W : ValuationSubring K} {y : K} {G : F[X][Y]}
    (hW : (S.frame c).valuation_subring_condition_Frame l W y G) {n D : ℕ} (hE : S.bounded_degree_condition_schneider_lakserman_estimate E k n D) :
    s ∈ S.valuation_ideal_span E k l ↔ s ∈ E ∧ (S.frame c).triv k s ∈ W := by
  rw [local_integrality_iff, hc]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact and_congr_right fun hs => ⟨hW.unit_in_subring, hW.element_in_set_via_relation (hE.isBounded c s hs).1⟩

variable [Finite Φ]

omit [NumberField F] in
theorem frame_triv_valuation_le_norm {c : Φ} (hc : c ∈ S.place_to_set v) (s : K) :
    (S.frame c).matrix_max_abs_entry v B ((S.frame c).triv k s) ≤ S.norm B k v s :=
  le_ciSup (f := fun c : S.place_to_set v => (S.frame c).matrix_max_abs_entry v B ((S.frame c).triv k s))
    (Finite.bddAbove_range _) ⟨c, hc⟩

omit [NumberField F] in
theorem norm_equals_frame_triv_valuation (s : K) :
    ∃ c ∈ S.place_to_set v, S.norm B k v s = (S.frame c).matrix_max_abs_entry v B ((S.frame c).triv k s) := by
  have := (S.h_nonempty_4 v).to_subtype
  obtain ⟨c, hc⟩ := exists_eq_ciSup_of_finite
    (f := fun c : S.place_to_set v => (S.frame c).matrix_max_abs_entry v B ((S.frame c).triv k s))
  exact ⟨c.1, c.2, hc.symm⟩

theorem norm_nonneg_schneider_lakserman_estimate (s : K) : 0 ≤ S.norm B k v s := by
  obtain ⟨c, -, h⟩ := S.norm_equals_frame_triv_valuation (B := B) (k := k) (v := v) s
  rw [h]
  exact Frame.frame_sup_norm_nonneg _

theorem val_norm_add_le_max (s t : K) : S.norm B k v (s + t) ≤ S.norm B k v s + S.norm B k v t := by
  obtain ⟨c, hc, h⟩ := S.norm_equals_frame_triv_valuation (B := B) (k := k) (v := v) (s + t)
  rw [h, map_add]
  exact (Frame.frame_sup_norm_triangle _ _).trans (add_le_add (frame_triv_valuation_le_norm hc s) (frame_triv_valuation_le_norm hc t))

omit [NumberField F] [Finite Φ] in
theorem norm_scalar_mul_schneider_lakserman_estimate (c : F) (s : K) : S.norm B k v (c • s) = v c * S.norm B k v s := by
  simp only [norm, map_smul, Frame.frame_sup_norm_scalar]
  exact (Real.mul_iSup_of_nonneg (by positivity) _).symm

theorem norm_mul_inequality (s t : K) : S.norm B (k + j) v (s * t) ≤ S.norm B k v s * S.norm B j v t := by
  obtain ⟨c, hc, h⟩ := S.norm_equals_frame_triv_valuation (B := B) (k := k + j) (v := v) (s * t)
  rw [h, Frame.triv_mul_multiplicative]
  exact (Frame.valuation_submultiplicative_Frame _ _).trans
    (mul_le_mul (frame_triv_valuation_le_norm hc s) (frame_triv_valuation_le_norm hc t) (Frame.frame_sup_norm_nonneg _) (norm_nonneg_schneider_lakserman_estimate s))

theorem norm_prod_inequality {m : ℕ} (u : Fin m → K) : S.norm B (k * m) v (∏ i, u i) ≤ ∏ i, S.norm B k v (u i) := by
  induction m with
  | zero =>
    simp only [mul_zero, Fin.prod_univ_zero]
    obtain ⟨c, -, h⟩ := S.norm_equals_frame_triv_valuation (B := B) (k := 0) (v := v) 1
    have h1 := Frame.valuation_pow_eq_pow_Frame (η := S.frame c) (v := v) (B := B) 1 0
    simp only [pow_zero] at h1
    simp [h, h1]
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, show k * (m + 1) = k + k * m by ring]
    exact (norm_mul_inequality _ _).trans (mul_le_mul_of_nonneg_left (ih _) (norm_nonneg_schneider_lakserman_estimate _))

end frame_indexing_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
