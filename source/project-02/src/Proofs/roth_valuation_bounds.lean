module
public import Proofs.derivation_span_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open Matrix Height bounded_height_framework.V.adelic_transcendence_setup
open Fintype (card)

private theorem valuation_agrees_with_reference (hPL : modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem) (w : Option Nat.Primes) (x : ℚ) :
    weighted_norm_adelic_transcendence_setup w x = modular_forms_eisenstein_galois.var_selector w x :=
  (hPL.1 w x).symm

private theorem valuation_is_multiplicative_height_bound_roth_theorem (hPL : modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem) (w : Option Nat.Primes) (x y : ℚ) :
    weighted_norm_adelic_transcendence_setup w (x * y) = weighted_norm_adelic_transcendence_setup w x * weighted_norm_adelic_transcendence_setup w y := by
  simp only [valuation_agrees_with_reference hPL, map_mul]

private theorem valuation_is_nonneg (hPL : modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem) (w : Option Nat.Primes) (x : ℚ) :
    0 ≤ weighted_norm_adelic_transcendence_setup w x := by
  rw [valuation_agrees_with_reference hPL]
  exact AbsoluteValue.nonneg _ _

private theorem valuation_positive_for_nonzero (hPL : modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem) (w : Option Nat.Primes) {x : ℚ}
    (hx : x ≠ 0) : 0 < weighted_norm_adelic_transcendence_setup w x := by
  rw [valuation_agrees_with_reference hPL]
  exact AbsoluteValue.pos _ hx

private theorem valuation_sup_mul_factor (hPL : modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem) {ι : Type} (w : Option Nat.Primes)
    (c : ℚ) (x : ι → ℚ) : ⨆ a, weighted_norm_adelic_transcendence_setup w (c * x a) = weighted_norm_adelic_transcendence_setup w c * ⨆ a, weighted_norm_adelic_transcendence_setup w (x a) := by
  simp_rw [valuation_is_multiplicative_height_bound_roth_theorem hPL]
  exact (Real.mul_iSup_of_nonneg (valuation_is_nonneg hPL w c) _).symm

private theorem valuation_le_sup_height_bound_roth_theorem {ι : Type} [Finite ι] (w : Option Nat.Primes) (x : ι → ℚ)
    (a : ι) : weighted_norm_adelic_transcendence_setup w (x a) ≤ ⨆ b, weighted_norm_adelic_transcendence_setup w (x b) :=
  le_ciSup (f := fun b => weighted_norm_adelic_transcendence_setup w (x b)) (Set.finite_range fun b => weighted_norm_adelic_transcendence_setup w (x b)).bddAbove a

private theorem valuation_sup_positive_for_nonzero (hPL : modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem) {ι : Type} [Finite ι]
    (w : Option Nat.Primes) {x : ι → ℚ} (hx : x ≠ 0) : 0 < ⨆ a, weighted_norm_adelic_transcendence_setup w (x a) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  exact (valuation_positive_for_nonzero hPL w ha).trans_le (valuation_le_sup_height_bound_roth_theorem w x a)

private theorem rational_vector_integer_normalization {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → ℚ}
    (hx : x ≠ 0) :
    ∃ (c : ℚ) (y : ι → ℤ), c ≠ 0 ∧ c • x = ((↑) : ℤ → ℚ) ∘ y ∧ Finset.univ.gcd y = 1 := by
  classical
  set D : ℕ := ∏ a, (x a).den with hd_def
  have hD : (D : ℚ) ≠ 0 := by
    rw [hd_def]; push_cast
    exact Finset.prod_ne_zero_iff.mpr fun a _ => by exact_mod_cast (x a).den_nz
  have hint : ∀ a, ∃ n : ℤ, (D : ℚ) * x a = n := fun a => by
    obtain ⟨k, hk⟩ : (x a).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    refine ⟨(x a).num * k, ?_⟩
    calc (D : ℚ) * x a = (k : ℚ) * (x a * (x a).den) := by rw [hk]; push_cast; ring
      _ = (((x a).num * k : ℤ) : ℚ) := by rw [Rat.mul_den_eq_num]; push_cast; ring
  choose y₀ hy₀ using hint
  obtain ⟨y, hy, hg⟩ := Finset.extract_gcd y₀ Finset.univ_nonempty
  have hg0 : Finset.univ.gcd y₀ ≠ 0 := by
    intro h
    apply hx
    funext a
    have h1 := Finset.gcd_eq_zero_iff.mp h a (Finset.mem_univ a)
    have h2 := hy₀ a
    rw [h1, Int.cast_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hD
  refine ⟨D / ((Finset.univ.gcd y₀ : ℤ) : ℚ), y, div_ne_zero hD (by exact_mod_cast hg0), ?_, hg⟩
  funext a
  have gcd_ne_zero : ((Finset.univ.gcd y₀ : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hg0
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [div_mul_eq_mul_div, hy₀ a, hy a (Finset.mem_univ a)]
  push_cast
  field_simp

private theorem valuation_sup_eq_one_for_coprime_integers {ι : Type} [Fintype ι] [Nonempty ι]
    (q : Nat.Primes) {y : ι → ℤ} (hy : Finset.univ.gcd y = 1) :
    ⨆ a, weighted_norm_adelic_transcendence_setup (some q) (y a : ℚ) = 1 := by
  have := Fact.mk q.2
  have hle : ∀ a, weighted_norm_adelic_transcendence_setup (some q) (y a : ℚ) ≤ 1 := fun a => by
    change ((padicNorm q (y a : ℚ) : ℚ) : ℝ) ≤ 1
    exact_mod_cast padicNorm.of_int (y a)
  obtain ⟨a, ha⟩ : ∃ a, ¬ ((q : ℕ) : ℤ) ∣ y a := by
    by_contra! h
    have : ((q : ℕ) : ℤ) ∣ Finset.univ.gcd y := Finset.dvd_gcd fun a _ => h a
    rw [hy] at this
    exact q.2.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  refine le_antisymm (ciSup_le hle)
    ((le_of_eq ?_).trans (valuation_le_sup_height_bound_roth_theorem (some q) (fun b => (y b : ℚ)) a))
  change (1 : ℝ) = ((padicNorm q (y a : ℚ) : ℚ) : ℝ)
  rw [(padicNorm.int_eq_one_iff (y a)).mpr ha]
  simp

private theorem log_sup_valuation_sum_eq_log_abs_max_int {ι : Type} [Fintype ι] [Nonempty ι] {y : ι → ℤ}
    (hy : Finset.univ.gcd y = 1) : ∑ᶠ w : Option Nat.Primes, Real.log (⨆ a, weighted_norm_adelic_transcendence_setup w (y a : ℚ)) =
      Real.log ((⨆ a, |y a| : ℤ) : ℝ) := by
  rw [finsum_eq_single _ none fun w hw => ?_]
  · congr 1
    rw [Finite.map_iSup_of_monotone _ (Int.cast_mono (R := ℝ))]
    refine iSup_congr fun a => ?_
    change |((y a : ℚ) : ℝ)| = ((|y a| : ℤ) : ℝ)
    push_cast
    rfl
  · obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hw
    rw [valuation_sup_eq_one_for_coprime_integers q hy, Real.log_one]

private theorem finite_support_log_valuation_rat (hPL : modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem) {ι : Type} [Finite ι]
    {x : ι → ℚ} (hx : x ≠ 0) :
    (Function.support fun w : Option Nat.Primes => Real.log (⨆ a, weighted_norm_adelic_transcendence_setup w (x a))).Finite := by
  classical
  have := Fintype.ofFinite ι
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, h_smul_eq_2, hy⟩ := rational_vector_integer_normalization hx
  have hfin := (hPL.2.2 c hc).1
  refine (hfin.union (Set.finite_singleton (none : Option Nat.Primes))).subset fun w hw => ?_
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, Set.mem_singleton_iff, not_or, not_not] at hnot
  apply hw
  obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hnot.2
  have h1 : ⨆ a, weighted_norm_adelic_transcendence_setup (some q) (c * x a) = 1 := by
    have := valuation_sup_eq_one_for_coprime_integers q hy
    rw [← this]
    refine iSup_congr fun a => ?_
    rw [show c * x a = (c • x) a from rfl, h_smul_eq_2]
    rfl
  rw [valuation_sup_mul_factor hPL] at h1
  have hpos := valuation_positive_for_nonzero hPL (some q) hc
  have hc1 : weighted_norm_adelic_transcendence_setup (some q) c = 1 := by
    have := hnot.1
    rcases lt_trichotomy (weighted_norm_adelic_transcendence_setup (some q) c) 1 with h | h | h
    · exact absurd this (Real.log_neg hpos h).ne
    · exact h
    · exact absurd this (Real.log_pos h).ne'
  rw [hc1, one_mul] at h1
  change Real.log (⨆ a, weighted_norm_adelic_transcendence_setup (some q) (x a)) = 0
  rw [h1, Real.log_one]

private theorem valuation_sum_eq_log_height (hPL : modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem) {ι : Type} [Finite ι]
    {x : ι → ℚ} (hx : x ≠ 0) :
    ∑ᶠ w : Option Nat.Primes, Real.log (⨆ a, weighted_norm_adelic_transcendence_setup w (x a)) = logHeight x := by
  classical
  have := Fintype.ofFinite ι
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, h_smul_eq_2, hy⟩ := rational_vector_integer_normalization hx
  obtain ⟨hfin, hsum, -⟩ := hPL.2.2 c hc
  have hy' : (fun a => (y a : ℚ)) = c • x := by rw [h_smul_eq_2]; rfl
  have existence_special_eigenvector : ∀ w : Option Nat.Primes,
      Real.log (⨆ a, weighted_norm_adelic_transcendence_setup w (x a)) = Real.log (⨆ a, weighted_norm_adelic_transcendence_setup w (y a : ℚ)) - Real.log (weighted_norm_adelic_transcendence_setup w c) := by
    intro w
    have : ⨆ a, weighted_norm_adelic_transcendence_setup w (y a : ℚ) = weighted_norm_adelic_transcendence_setup w c * ⨆ a, weighted_norm_adelic_transcendence_setup w (x a) := by
      rw [← valuation_sup_mul_factor hPL]
      refine iSup_congr fun a => ?_
      rw [show (y a : ℚ) = (fun b => (y b : ℚ)) a from rfl, hy']
      rfl
    rw [this, Real.log_mul (valuation_positive_for_nonzero hPL w hc).ne' (valuation_sup_positive_for_nonzero hPL w hx).ne']
    ring
  have y_ne_zero_2 : (fun a => (y a : ℚ)) ≠ 0 := by
    rw [hy']
    exact smul_ne_zero hc hx
  simp_rw [existence_special_eigenvector]
  rw [finsum_sub_distrib (finite_support_log_valuation_rat hPL y_ne_zero_2) hfin, hsum, sub_zero,
    log_sup_valuation_sum_eq_log_abs_max_int hy, ← logHeight_smul_eq_logHeight x hc, h_smul_eq_2,
    Rat.logHeight_eq_max_abs_of_gcd_eq_one hy]

private def is_good_set_for_greedy_basis {ν τ : Type} (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) (S : Set τ) : Prop :=
  (∀ t ∈ S, n t < j) ∧
    (∀ t ∈ S, ∀ t', n t' < j → x t' ∉ Submodule.span ℚ (x '' S) → n t ≤ n t') ∧
    ∀ k, Submodule.span ℚ (x '' {t | n t < k}) ≤ Submodule.span ℚ (x '' S) →
      Submodule.span ℚ (x '' {t | n t < k}) ≤ Submodule.span ℚ (x '' {t | t ∈ S ∧ n t < k})

private theorem extend_good_set_by_one_element {ν τ : Type} (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) {m : ℕ}
    (c : Fin m → τ) (hli : LinearIndependent ℚ (x ∘ c)) (hg : is_good_set_for_greedy_basis x n j (Set.range c))
    (h : ¬ Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c)) :
    ∃ t₀ : τ, LinearIndependent ℚ (x ∘ (Fin.cons t₀ c : Fin (m + 1) → τ)) ∧
      is_good_set_for_greedy_basis x n j (Set.range (Fin.cons t₀ c : Fin (m + 1) → τ)) := by
  classical
  set P := Submodule.span ℚ (x '' Set.range c) with hP
  have hex : ∃ k, ∃ t, n t = k ∧ n t < j ∧ x t ∉ P := by
    rw [Submodule.span_le] at h
    obtain ⟨v, ⟨t, ht, rfl⟩, frame_derivative_formula⟩ := Set.not_subset.mp h
    exact ⟨n t, t, rfl, ht, frame_derivative_formula⟩
  obtain ⟨t₀, hk₀, sieve_bound, hP₀⟩ := Nat.find_spec hex
  have exists_orthogonal_nilpotent_element : ∀ t, n t < j → x t ∉ P → n t₀ ≤ n t := fun t ht frame_derivative_formula => by
    rw [hk₀]
    exact Nat.find_min' hex ⟨t, rfl, ht, frame_derivative_formula⟩
  have hrange : Set.range (Fin.cons t₀ c : Fin (m + 1) → τ) = insert t₀ (Set.range c) :=
    Fin.range_cons t₀ c
  refine ⟨t₀, ?_, ?_⟩
  · rw [Fin.comp_cons, linearIndependent_finCons]
    exact ⟨hli, by rwa [Set.range_comp]⟩
  rw [hrange]
  have h_subset_span : P ≤ Submodule.span ℚ (x '' insert t₀ (Set.range c)) :=
    Submodule.span_mono (Set.image_mono (Set.subset_insert _ _))
  refine ⟨?_, ?_, ?_⟩
  · rintro t (rfl | ht)
    · exact sieve_bound
    · exact hg.1 t ht
  · rintro t (rfl | ht) t' ht' frame_derivative_formula
    · exact exists_orthogonal_nilpotent_element t' ht' fun h => frame_derivative_formula (h_subset_span h)
    · exact hg.2.1 t ht t' ht' fun h => frame_derivative_formula (h_subset_span h)
  · intro k hk
    by_cases degree_le_2 : k ≤ n t₀
    · have ideal_restriction_norm_bound : Submodule.span ℚ (x '' {t | n t < k}) ≤ P := by
        rw [Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        by_contra frame_derivative_formula
        have := exists_orthogonal_nilpotent_element t (lt_of_lt_of_le ht (degree_le_2.trans sieve_bound.le)) frame_derivative_formula
        exact absurd (lt_of_lt_of_le ht degree_le_2) (not_lt.mpr this)
      refine (hg.2.2 k ideal_restriction_norm_bound).trans (Submodule.span_mono (Set.image_mono ?_))
      rintro t ⟨ht, main_approximation_existence_e7_padic_matrix_and_dense_action⟩
      exact ⟨Set.mem_insert_of_mem _ ht, main_approximation_existence_e7_padic_matrix_and_dense_action⟩
    · refine hk.trans (Submodule.span_mono (Set.image_mono ?_))
      intro t ht
      refine ⟨ht, ?_⟩
      rcases ht with rfl | ht
      · exact lt_of_not_ge degree_le_2
      · exact lt_of_le_of_lt (hg.2.1 t ht t₀ sieve_bound hP₀) (lt_of_not_ge degree_le_2)

private theorem good_set_spans_target_if_close_to_full_rank {ν τ : Type} [Fintype ν] (x : τ → ν → ℚ) (n : τ → ℕ)
    (j d : ℕ) : ∀ (m : ℕ) (c : Fin m → τ), card ν - m ≤ d → LinearIndependent ℚ (x ∘ c) →
      is_good_set_for_greedy_basis x n j (Set.range c) → ∃ (m' : ℕ) (c' : Fin m' → τ),
        LinearIndependent ℚ (x ∘ c') ∧ is_good_set_for_greedy_basis x n j (Set.range c') ∧
        Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c') := by
  induction d with
  | zero =>
    intro m c hd hli hg
    by_cases h : Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c)
    · exact ⟨m, c, hli, hg, h⟩
    obtain ⟨t₀, h_ring_extension, -⟩ := extend_good_set_by_one_element x n j c hli hg h
    have hcard : m + 1 ≤ card ν := by simpa using h_ring_extension.fintype_card_le_finrank
    omega
  | succ d ih =>
    intro m c hd hli hg
    by_cases h : Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c)
    · exact ⟨m, c, hli, hg, h⟩
    obtain ⟨t₀, h_ring_extension, hg'⟩ := extend_good_set_by_one_element x n j c hli hg h
    have hcard : m + 1 ≤ card ν := by simpa using h_ring_extension.fintype_card_le_finrank
    exact ih (m + 1) (Fin.cons t₀ c) (by omega) h_ring_extension hg'

private theorem exists_good_set_spanning_target {ν τ : Type} [Finite ν] (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) :
    ∃ (m : ℕ) (c : Fin m → τ), LinearIndependent ℚ (x ∘ c) ∧ is_good_set_for_greedy_basis x n j (Set.range c) ∧
      Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c) := by
  have := Fintype.ofFinite ν
  refine good_set_spans_target_if_close_to_full_rank x n j (card ν) 0 Fin.elim0 (by omega)
    linearIndependent_empty_type ⟨?_, ?_, ?_⟩
  · rintro t ⟨i, -⟩
    exact i.elim0
  · rintro t ⟨i, -⟩
    exact i.elim0
  · intro k hk
    refine hk.trans (Submodule.span_mono (Set.image_mono ?_))
    rintro t ⟨i, -⟩
    exact i.elim0

private theorem image_composition_filter_eq_image_filter {ν τ : Type} (x : τ → ν → ℚ) (n : τ → ℕ) {m : ℕ} (c : Fin m → τ)
    (k : ℕ) : (x ∘ c) '' {i | n (c i) < k} = x '' {t | t ∈ Set.range c ∧ n t < k} := by
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨i, hk, rfl⟩
    exact ⟨c i, ⟨⟨i, rfl⟩, hk⟩, rfl⟩
  · rintro ⟨t, ⟨⟨i, rfl⟩, hk⟩, rfl⟩
    exact ⟨i, hk, rfl⟩

private theorem good_set_span_lower_triangular_bound {ν τ : Type} {x : τ → ν → ℚ} {n : τ → ℕ} {j m : ℕ} {c : Fin m → τ}
    (hg : is_good_set_for_greedy_basis x n j (Set.range c))
    (homogeneous_submodule_as_span : Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c))
    (i : Fin m) : Submodule.span ℚ (x '' {t | n t < n (c i)}) ≤
      Submodule.span ℚ ((x ∘ c) '' {k | n (c k) < n (c i)}) := by
  rw [image_composition_filter_eq_image_filter]
  refine hg.2.2 _ (le_trans (Submodule.span_mono (Set.image_mono ?_)) homogeneous_submodule_as_span)
  intro t ht
  exact lt_trans ht (hg.1 _ ⟨i, rfl⟩)

private theorem det_invariant_under_lower_triangular_perturbation {ν : Type} {m : ℕ} (X Y : Fin m → ν → ℚ)
    (b : Fin m → ℕ) (h : ∀ i, Y i - X i ∈ Submodule.span ℚ (X '' {k | b k < b i})) (I : Fin m → ν) :
    ((Matrix.of Y).submatrix id I).det = ((Matrix.of X).submatrix id I).det := by
  classical
  choose a ha using fun i => (Finsupp.mem_span_image_iff_linearCombination ℚ).mp (h i)
  let N : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i k => a i k
  have hN : ∀ i k, b i ≤ b k → N i k = 0 := fun i k hik => by
    by_contra kernel_nonzero
    have := (Finsupp.mem_supported ℚ _).mp (ha i).1 (Finsupp.mem_support_iff.mpr kernel_nonzero)
    exact absurd this (not_lt.mpr hik)
  have hY : Matrix.of Y = (1 + N) * Matrix.of X := by
    ext i l
    have hl := congrFun (ha i).2 l
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hl
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, N, add_mul,
      Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    linarith
  have hT : (1 + N)ᵀ.BlockTriangular b := by
    intro i k hki
    rw [transpose_apply, Matrix.add_apply, one_apply_ne (fun h => lt_irrefl _ (h ▸ hki)),
      hN k i hki.le, zero_add]
  have det_bound_divisibility : (1 + N).det = 1 := by
    rw [← det_transpose, hT.det]
    refine Finset.prod_eq_one fun a _ => ?_
    have : (1 + N)ᵀ.toSquareBlock b a = 1 := by
      ext ⟨i, hi⟩ ⟨k, hk⟩
      rw [toSquareBlock_def, of_apply, transpose_apply, Matrix.add_apply,
        hN k i (le_of_eq (hk.trans hi.symm)), add_zero]
      by_cases hik : i = k
      · subst hik
        simp
      · rw [one_apply_ne (Ne.symm hik), one_apply_ne fun h => hik (congrArg Subtype.val h)]
    rw [this, det_one]
  have hsub : (Matrix.of Y).submatrix id I = (1 + N) * (Matrix.of X).submatrix id I := by
    rw [hY]
    rfl
  rw [hsub, det_mul, det_bound_divisibility, one_mul]

private theorem exists_nonsingular_minor {ν : Type} [Finite ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (hB : LinearIndependent ℚ B.row) : ∃ I : Fin m → ν, (B.submatrix id I).det ≠ 0 := by
  classical
  have := Fintype.ofFinite ν
  have hinj : Function.Injective Bᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v frame_derivative_formula
    have hsum : ∑ i, v i • B.row i = 0 := by
      ext l
      have := congrFun frame_derivative_formula l
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, transpose_apply,
        Pi.zero_apply] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact funext (Fintype.linearIndependent_iff.mp hB v hsum)
  have hrank : Bᵀ.rank = m := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have htop : Submodule.span ℚ (Set.range Bᵀ.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, hrank, Module.finrank_fin_fun]
  obtain ⟨κ, a, -, h_deformation, hli⟩ := exists_linearIndependent' ℚ Bᵀ.row
  have : Finite κ := hli.finite
  let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, h_deformation, htop, finrank_top,
      Module.finrank_fin_fun]
  let σ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have h_ring_extension : LinearIndependent ℚ (Bᵀ.submatrix (a ∘ σ) id).row := hli.comp σ σ.injective
  have := ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp h_ring_extension)).ne_zero
  rwa [← det_transpose, transpose_submatrix, transpose_transpose] at this

private theorem det_weight_bound (hPL : modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem) (w : Option Nat.Primes) {m : ℕ}
    (Z : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℝ) (morphism_evaluation_at_points : ∀ i l, weighted_norm_adelic_transcendence_setup w (Z i l) ≤ c i) :
    weighted_norm_adelic_transcendence_setup w Z.det ≤ w.elim (m.factorial : ℝ) (fun _ => 1) * ∏ i, c i := by
  have log_height_bound : ∀ σ : Equiv.Perm (Fin m),
      modular_forms_eisenstein_galois.var_selector w (((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i, Z (σ i) i) ≤ ∏ i, c i := by
    intro σ
    have hs : modular_forms_eisenstein_galois.var_selector w ((Equiv.Perm.sign σ : ℤ) : ℚ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [map_mul, hs, one_mul, map_prod]
    calc ∏ i, modular_forms_eisenstein_galois.var_selector w (Z (σ i) i) ≤ ∏ i, c (σ i) :=
          Finset.prod_le_prod₀ (fun i _ => AbsoluteValue.nonneg _ _) fun i _ => by
            rw [← valuation_agrees_with_reference hPL]
            exact morphism_evaluation_at_points _ _
      _ = ∏ i, c i := Equiv.prod_comp σ c
  rw [valuation_agrees_with_reference hPL, det_apply']
  rcases w with _ | q
  · refine (AbsoluteValue.sum_le _ _ _).trans ?_
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin m), ∏ i, c i := Finset.sum_le_sum fun σ _ => log_height_bound σ
      _ = (m.factorial : ℝ) * ∏ i, c i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · refine (IsNonarchimedean.apply_sum_univ_le (hPL.2.1 q)).trans ?_
    change _ ≤ 1 * ∏ i, c i
    rw [one_mul]
    exact ciSup_le log_height_bound

private theorem log_factorial_le_n_squared_height_bound_roth_theorem {m N : ℕ} (hm : m ≤ N) :
    Real.log m.factorial ≤ (N : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp only [Nat.factorial_zero, Nat.cast_one, Real.log_one]
    positivity
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc Real.log m.factorial ≤ Real.log ((m : ℝ) ^ m) :=
        Real.log_le_log (by exact_mod_cast Nat.factorial_pos m) h1
    _ = m * Real.log m := Real.log_pow _ _
    _ ≤ m * m := mul_le_mul_of_nonneg_left (Real.log_le_self hm0) hm0
    _ ≤ (N : ℝ) ^ 2 := by nlinarith

theorem implication_chain_5_height_bound_roth_theorem_2 : implication_chain_linear_independent_height := by
  intro hPL ν τ _ x n j ψ δ hψ hδ hyp
  classical
  obtain ⟨m, c, hli, hg, homogeneous_submodule_as_span⟩ := exists_good_set_spanning_target x n j
  have hle : Submodule.span ℚ (x '' Set.range c) ≤ Submodule.span ℚ (x '' {t | n t < j}) := by
    refine Submodule.span_mono (Set.image_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact hg.1 _ ⟨i, rfl⟩
  refine ⟨m, c, fun i => hg.1 _ ⟨i, rfl⟩, hli, by rw [Set.range_comp]; exact le_antisymm hle homogeneous_submodule_as_span,
    ?_⟩
  set S : ℕ := ∑ i, n (c i) with hS
  set D : (Fin m → ν) → ℚ := fun I => ((Matrix.of (x ∘ c)).submatrix id I).det with hd_def
  have hD : D ≠ 0 := by
    obtain ⟨I, hI⟩ := exists_nonsingular_minor (Matrix.of (x ∘ c)) hli
    exact fun h => hI (congrFun h I)
  have h_card_bound_10 : m ≤ card ν := by simpa using hli.fintype_card_le_finrank
  set E : ℝ := Real.log m.factorial + S * Real.log δ with hE
  have hloc : ∀ w : Option Nat.Primes, Real.log (⨆ I, weighted_norm_adelic_transcendence_setup w (D I)) ≤
      m * Real.log (⨆ l, weighted_norm_adelic_transcendence_setup w (ψ l)) + w.elim E fun _ => 0 := by
    intro w
    obtain ⟨M, hM⟩ : ∃ M, M = ⨆ l, weighted_norm_adelic_transcendence_setup w (ψ l) := ⟨_, rfl⟩
    rw [← hM]
    have m_pos_x : 0 < M := hM ▸ valuation_sup_positive_for_nonzero hPL w hψ
    have h_weighted_norm_bound : ∀ l, weighted_norm_adelic_transcendence_setup w (ψ l) ≤ M := fun l => hM ▸ valuation_le_sup_height_bound_roth_theorem w ψ l
    choose y hy1 hy2 using fun i => hyp w M h_weighted_norm_bound (c i) (hg.1 _ ⟨i, rfl⟩)
    have hbound : ∀ I, weighted_norm_adelic_transcendence_setup w (D I) ≤ w.elim (m.factorial : ℝ) (fun _ => 1) *
        (M ^ m * (w.elim δ fun _ => 1) ^ S) := by
      intro I
      have heq : D I = ((Matrix.of y).submatrix id I).det :=
        (det_invariant_under_lower_triangular_perturbation (x ∘ c) y (n ∘ c) (fun i => good_set_span_lower_triangular_bound hg homogeneous_submodule_as_span i (hy1 i)) I).symm
      rw [heq]
      have := det_weight_bound hPL w ((Matrix.of y).submatrix id I)
        (fun i => M * (w.elim δ fun _ => 1) ^ n (c i)) (fun i l => hy2 i (I l))
      rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum] at this
    have hsup : ⨆ I, weighted_norm_adelic_transcendence_setup w (D I) ≤ w.elim (m.factorial : ℝ) (fun _ => 1) *
        (M ^ m * (w.elim δ fun _ => 1) ^ S) := by
      obtain ⟨I₀, -⟩ := Function.ne_iff.mp hD
      have : Nonempty (Fin m → ν) := ⟨I₀⟩
      exact ciSup_le hbound
    have hpos : 0 < ⨆ I, weighted_norm_adelic_transcendence_setup w (D I) := valuation_sup_positive_for_nonzero hPL w hD
    refine (Real.log_le_log hpos hsup).trans (le_of_eq ?_)
    rcases w with _ | q
    · change Real.log ((m.factorial : ℝ) * (M ^ m * δ ^ S)) = (m : ℝ) * Real.log M + E
      rw [Real.log_mul (by exact_mod_cast (Nat.factorial_pos m).ne')
          (mul_pos (pow_pos m_pos_x _) (pow_pos hδ _)).ne',
        Real.log_mul (pow_pos m_pos_x _).ne' (pow_pos hδ _).ne', Real.log_pow, Real.log_pow, hE]
      ring
    · change Real.log (1 * (M ^ m * 1 ^ S)) = (m : ℝ) * Real.log M + 0
      rw [one_mul, one_pow, mul_one, Real.log_pow, add_zero]
  have h_finite_support_val := finite_support_log_valuation_rat hPL hD
  have h_finite_support_4 := finite_support_log_valuation_rat hPL hψ
  have h_claim_8 :
      (Function.support fun w : Option Nat.Primes => w.elim E fun _ => (0 : ℝ)).Finite := by
    refine (Set.finite_singleton none).subset fun w hw => ?_
    rcases w with _ | q
    · rfl
    · exact absurd rfl hw
  have h_support_2 : (Function.support fun w : Option Nat.Primes =>
      (m : ℝ) * Real.log (⨆ l, weighted_norm_adelic_transcendence_setup w (ψ l))).Finite :=
    h_finite_support_4.subset (Function.support_mul_subset_right (fun _ => (m : ℝ))
      fun w => Real.log (⨆ l, weighted_norm_adelic_transcendence_setup w (ψ l)))
  have hsum := finsum_le_finsum h_finite_support_val (h_support_2.union h_claim_8 |>.subset (Function.support_add _ _)) hloc
  rw [finsum_add_distrib h_support_2 h_claim_8, ← mul_finsum, valuation_sum_eq_log_height hPL hψ,
    finsum_eq_single (fun w : Option Nat.Primes => w.elim E fun _ => (0 : ℝ)) none
    fun w hw => ?_] at hsum
  · have h_log_factorial_bound := log_factorial_le_n_squared_height_bound_roth_theorem h_card_bound_10
    change logHeight D ≤ _
    rw [← valuation_sum_eq_log_height hPL hD]
    have hsum' : ∑ᶠ w : Option Nat.Primes, Real.log (⨆ I, weighted_norm_adelic_transcendence_setup w (D I)) ≤
        m * logHeight ψ + E := hsum
    rw [hE] at hsum'
    linarith
  · rcases w with _ | q
    · exact absurd rfl hw
    · rfl

end bounded_height_framework.V.height_bound_roth_theorem
