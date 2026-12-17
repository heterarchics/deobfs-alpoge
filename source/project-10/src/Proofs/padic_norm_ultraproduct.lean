module
public import Proofs.product_formula_assembly

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.main_assembly_and_implication_chain
open NumberField Filter main_implication_framework finite_places_bijection

namespace modular_action_structure

def abs_or_padic_absolute_value (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ where
  toFun := weighted_norm_adelic_transcendence_setup w
  map_mul' x y := by
    cases w with
    | none => simp [weighted_norm_adelic_transcendence_setup, abs_mul]
    | some q =>
      have := Fact.mk q.2
      simp [weighted_norm_adelic_transcendence_setup, padicNorm.mul]
  nonneg' x := by
    cases w with
    | none => exact abs_nonneg _
    | some q =>
      have := Fact.mk q.2
      exact Rat.cast_nonneg.2 (padicNorm.nonneg x)
  eq_zero' x := by
    cases w with
    | none => simp [weighted_norm_adelic_transcendence_setup]
    | some q =>
      have := Fact.mk q.2
      constructor
      · intro h
        have h' : ((padicNorm q x : ℚ) : ℝ) = 0 := h
        exact padicNorm.zero_of_padicNorm_eq_zero (p := q) (by exact_mod_cast h')
      · rintro rfl
        simp [weighted_norm_adelic_transcendence_setup]
  add_le' x y := by
    cases w with
    | none => simpa [weighted_norm_adelic_transcendence_setup] using abs_add_le (x : ℝ) y
    | some q =>
      have := Fact.mk q.2
      show ((padicNorm q (x + y) : ℚ) : ℝ) ≤ ((padicNorm q x : ℚ) : ℝ) + ((padicNorm q y : ℚ) : ℝ)
      exact_mod_cast padicNorm.triangle_ineq x y

@[simp] theorem abs_or_padic_apply (w : Option Nat.Primes) (x : ℚ) : abs_or_padic_absolute_value w x = weighted_norm_adelic_transcendence_setup w x := rfl

theorem norm_nonneg_padic_norm_and_ultraproduct_multiplicativity (w : Option Nat.Primes) (x : ℚ) : 0 ≤ weighted_norm_adelic_transcendence_setup w x := (abs_or_padic_absolute_value w).nonneg x

theorem norm_subadditive_padic_norm_and_ultraproduct_multiplicativity (w : Option Nat.Primes) (μ : ℝ) (hμ : 1 ≤ μ) (h2 : w = none → 2 ≤ μ) (a b : ℚ) :
    abs_or_padic_absolute_value w (a + b) ≤ μ * max (abs_or_padic_absolute_value w a) (abs_or_padic_absolute_value w b) := by
  have hm : 0 ≤ max (abs_or_padic_absolute_value w a) (abs_or_padic_absolute_value w b) := le_trans ((abs_or_padic_absolute_value w).nonneg a) (le_max_left _ _)
  cases w with
  | none =>
    have h := (abs_or_padic_absolute_value none).add_le a b
    have ha := le_max_left (abs_or_padic_absolute_value none a) (abs_or_padic_absolute_value none b)
    have hb := le_max_right (abs_or_padic_absolute_value none a) (abs_or_padic_absolute_value none b)
    have d_pow_ineq := h2 rfl
    nlinarith
  | some q =>
    have := Fact.mk q.2
    have h : abs_or_padic_absolute_value (some q) (a + b) ≤ max (abs_or_padic_absolute_value (some q) a) (abs_or_padic_absolute_value (some q) b) := by
      show ((padicNorm q (a + b) : ℚ) : ℝ) ≤ max ((padicNorm q a : ℚ) : ℝ) ((padicNorm q b : ℚ) : ℝ)
      exact_mod_cast padicNorm.nonarchimedean
    nlinarith

theorem norm_bounded_by_one_padic_norm_and_ultraproduct_multiplicativity {q : Nat.Primes} {x : ℚ} (h : ¬ (q : ℕ) ∣ x.den) : weighted_norm_adelic_transcendence_setup (some q) x ≤ 1 := by
  have := Fact.mk q.2
  have h1 : padicNorm q x ≤ 1 := by
    rw [← Rat.num_div_den x, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 h, div_one]
    exact padicNorm.of_int _
  show ((padicNorm q x : ℚ) : ℝ) ≤ 1
  exact_mod_cast h1

theorem norm_ge_prime_when_gt_one {q : Nat.Primes} {x : ℚ} (h : 1 < weighted_norm_adelic_transcendence_setup (some q) x) :
    ((q : ℕ) : ℝ) ≤ weighted_norm_adelic_transcendence_setup (some q) x := by
  have := Fact.mk q.2
  have h' : (1 : ℚ) < padicNorm q x := by
    have : (1 : ℝ) < ((padicNorm q x : ℚ) : ℝ) := h
    exact_mod_cast this
  have hx : x ≠ 0 := by
    rintro rfl
    norm_num at h'
  have hq : (1 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  rw [padicNorm.eq_zpow_of_nonzero hx] at h'
  have boolean_component_weight : 0 < -padicValRat q x := (one_lt_zpow_iff_right₀ hq).1 h'
  have h2 := zpow_le_zpow_right₀ hq.le (show (1 : ℤ) ≤ -padicValRat q x by omega)
  rw [zpow_one, ← padicNorm.eq_zpow_of_nonzero hx] at h2
  show ((q : ℕ) : ℝ) ≤ ((padicNorm q x : ℚ) : ℝ)
  exact_mod_cast h2

theorem valuation_zero_at_zero_padic_norm_and_ultraproduct_multiplicativity {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 0 = 0 := by
  unfold valuation_data_diophantine_approximation_framework_2.val
  rw [dif_pos z.A.zero_mem]
  exact z.φ.map_zero

theorem ultraproduct_mul_sq_multiplicative {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (𝔸 : ultrafilter_limit_field_structure U J F) (x y : 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i ((x * y) ^ 2) = (𝔸.val i x * 𝔸.val i y) ^ 2 := by
  filter_upwards [𝔸.val_mul (x * y) (x * y), 𝔸.val_mul x y] with i h1 h2
  rw [sq, h1, h2, sq]

theorem ultraproduct_triple_mul_sq_multiplicative {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (𝔸 : ultrafilter_limit_field_structure U J F) (x y u : 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i ((x * y * u) ^ 2) = (𝔸.val i x * 𝔸.val i y * 𝔸.val i u) ^ 2 := by
  filter_upwards [𝔸.val_mul (x * y * u) (x * y * u), 𝔸.val_mul (x * y) u, 𝔸.val_mul x y] with i h1 h2 h3
  rw [sq, h1, h2, h3, sq]

theorem X_D {𝒮 : setup_data} (X : structure_submodule_embedding_data 𝒮) : X.vertical_independent X.D := by
  refine ⟨X.vertical, ?_⟩
  rw [linearIndependent_iff']
  intro s g hg j hj
  have key : ∀ u : Finset (Fin X.s), (∑ i ∈ u, g i • X.D i) (X.T j) = ∑ i ∈ u, g i * X.D i (X.T j) := by
    intro u
    refine Finset.induction_on u (by simp) ?_
    intro a u ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]
  have h := key s
  rw [hg, Finset.sum_eq_single j] at h
  · simpa [X.dual] using h.symm
  · intro i _ hij
    rw [X.dual, if_neg hij, mul_zero]
  · intro hjs
    exact absurd hj hjs

theorem log_inequality_main {x_value w_log_var δ d c a e matrix_inverse_pair set_indicator_representation message_type : ℝ} (hd : x_value = d) (hδ : 0 < δ) (finrank_pos_2 : 0 < d)
    (hc : 0 < c) (ha : 0 ≤ a) (he : 0 ≤ e) (hR : a * e = δ * d * c) (hle : e ≤ w_log_var)
    (hloc : -Real.log c + matrix_inverse_pair ≤ set_indicator_representation + message_type) :
    Real.log x_value + Real.log δ ≤ Real.log w_log_var + (Real.log a - matrix_inverse_pair) + set_indicator_representation + message_type := by
  subst hd
  have hpos : 0 < a * e := by rw [hR]; positivity
  have ha' : 0 < a := lt_of_le_of_ne ha fun h => by rw [← h, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have coroot_commutes_with_other_e : 0 < e := lt_of_le_of_ne he fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have h1 := congrArg Real.log hR
  rw [Real.log_mul ha'.ne' coroot_commutes_with_other_e.ne', Real.log_mul (by positivity) hc.ne', Real.log_mul hδ.ne' finrank_pos_2.ne'] at h1
  have h2 := Real.log_le_log coroot_commutes_with_other_e hle
  linarith

theorem log_inequality_from_prime_data {w : Option Nat.Primes} {P : Finset (Option Nat.Primes)} {norm_quotient_bound n N : ℕ} {M μ c matrix_inverse_pair set_indicator_representation message_type : ℝ}
    (hD0 : 0 < norm_quotient_bound) (hM : 2 ≤ M) (hn : n ≤ N) (hnone : none ∈ P)
    (hP : ∀ q : Nat.Primes, some q ∈ P → (q : ℕ) ∣ norm_quotient_bound) (hc : 0 < c)
    (hypothesis_intro : w ∈ P → μ = M) (hμ1 : w ∉ P → μ = 1) (hc1 : 1 ≤ μ ^ n * c)
    (option_in_p : w ∈ P → message_type = N * Real.log M + Real.log norm_quotient_bound) (h_not_in_p : w ∉ P → message_type = 0)
    (hI0 : w = none → matrix_inverse_pair = 0) (hIq : ∀ q : Nat.Primes, w = some q → matrix_inverse_pair ≤ Real.log (q : ℕ)) (h_e_eq_zero : 0 ≤ set_indicator_representation)
    (q_exists : ∀ q : Nat.Primes, w = some q → w ∉ P → set_indicator_representation = Real.log (q : ℕ) ∨ ((q : ℕ) : ℝ) ≤ c ∨ matrix_inverse_pair = 0) :
    -Real.log c + matrix_inverse_pair ≤ set_indicator_representation + message_type := by
  have omega1_relation : 0 < M := by linarith
  have h_log_nonneg_2 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have h_log_nonneg_13 : 0 ≤ Real.log (norm_quotient_bound : ℝ) := Real.log_nonneg (by exact_mod_cast hD0)
  by_cases hw : w ∈ P
  · rw [option_in_p hw]
    rw [hypothesis_intro hw] at hc1
    have h := Real.log_le_log one_pos hc1
    rw [Real.log_one, Real.log_mul (pow_pos omega1_relation _).ne' hc.ne', Real.log_pow] at h
    have hnN : (n : ℝ) * Real.log M ≤ N * Real.log M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_log_nonneg_2
    have hI : matrix_inverse_pair ≤ Real.log norm_quotient_bound := by
      rcases w with _ | q
      · rw [hI0 rfl]
        exact h_log_nonneg_13
      · refine (hIq q rfl).trans (Real.log_le_log (by exact_mod_cast q.2.pos) ?_)
        exact_mod_cast Nat.le_of_dvd hD0 (hP q hw)
    linarith
  · rw [h_not_in_p hw]
    rw [hμ1 hw, one_pow, one_mul] at hc1
    have hlc : 0 ≤ Real.log c := Real.log_nonneg hc1
    rcases w with _ | q
    · exact absurd hnone hw
    · have h_krull_dim_le := hIq q rfl
      rcases q_exists q rfl hw with h | h | h
      · linarith
      · have := Real.log_le_log (by exact_mod_cast q.2.pos) h
        linarith
      · linarith

end modular_action_structure

open modular_action_structure

theorem main_result_main_assembly_and_implication_chain : localization_implication := by
  classical
  intro values points volume pm_map_sigma_mul_G_identity split integral_operator 𝒮 X Φ b r t D v hΦ commutator_in_r ht hD boolean_component_weight hvt
  obtain ⟨Δ, hΔ, hsplit⟩ := split 𝒮 X b r t D v commutator_in_r hD boolean_component_weight hvt
  have h_condition : ∀ index_map_x : Fin X.s → Φ, ∃ (E : Fin X.s → Derivation ℚ X.K X.K) (𝒯 : Finset (Fin b → X.K))
      (S G : Finset X.K) (n : ℕ), (∀ τ ∈ 𝒯, ∀ a, τ a ∈ adjoin_with_base X.κ t) ∧
      (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (fun k => (index_map_x k : X.K)) ≠ 0 → dual_derivations_property X.κ E (fun k => (index_map_x k : X.K)) ∧
        (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ X.K)) ∧ ∀ σ : ultrametric_data X.K, σ.tendsto_cubic_bound G S → ∃ τ ∈ 𝒯,
          ∃ B : Fin b → Fin X.s, 1 ≤ σ.μ ^ n * σ.size (wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B) τ) ∧
            (σ.μ = 1 → (∀ j, σ.size (index_map_x j : X.K) = 1) →
              1 < σ.size (wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)) := by
    intro index_map_x
    by_cases h : wronskian_determinant_diophantine_approximation_framework_2_2 X.D (fun k => (index_map_x k : X.K)) ≠ 0
    · obtain ⟨hbasis, E, hE⟩ := (pm_map_sigma_mul_G_identity 𝒮 X).1 _ h
      obtain ⟨𝒯, S, G, n, h_tower_exists, hS, hσ⟩ := integral_operator X.K X.κ X.s b _ E t hbasis hE ht
      exact ⟨E, 𝒯, S, G, n, h_tower_exists, fun _ => ⟨hE, hS, hσ⟩⟩
    · exact ⟨X.D, ∅, ∅, ∅, 0, by simp, fun h' => absurd h' h⟩
  choose E 𝒯 S G n h_tower_exists h_sequence_prop using h_condition
  have log_height_rational_bound : ∀ c : X.K, ∃ q : ℚ, c ∈ (⊥ : IntermediateField ℚ X.K) → algebraMap ℚ X.K q = c := by
    intro c
    by_cases hc : c ∈ (⊥ : IntermediateField ℚ X.K)
    · obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hc
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose ρ hρ using log_height_rational_bound
  obtain ⟨bilinear_form_nondegeneracy, h_s_exists⟩ : ∃ bilinear_form_nondegeneracy : Finset X.K, ∀ index_map_x, ∀ c ∈ S index_map_x, c ∈ bilinear_form_nondegeneracy :=
    ⟨Finset.univ.biUnion S, fun index_map_x c hc => Finset.mem_biUnion.2 ⟨index_map_x, Finset.mem_univ _, hc⟩⟩
  obtain ⟨norm_quotient_bound, hD0, h_den_dvd_bound⟩ : ∃ norm_quotient_bound : ℕ, 0 < norm_quotient_bound ∧ ∀ c ∈ bilinear_form_nondegeneracy, (ρ c).den ∣ norm_quotient_bound :=
    ⟨∏ c ∈ bilinear_form_nondegeneracy, (ρ c).den, Finset.prod_pos fun c _ => (ρ c).den_pos, fun c hc => Finset.dvd_prod_of_mem _ hc⟩
  obtain ⟨P, h_none_mem_p, hP1, hP2⟩ : ∃ P : Finset (Option Nat.Primes), none ∈ P ∧
      (∀ q : Nat.Primes, some q ∈ P → (q : ℕ) ∣ norm_quotient_bound) ∧ ∀ q : Nat.Primes, (q : ℕ) ∣ norm_quotient_bound → some q ∈ P := by
    refine ⟨insert none (norm_quotient_bound.primeFactors.attach.image fun p => some ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩),
      Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.1 hq with h | h
      · exact absurd h (Option.some_ne_none q)
      · obtain ⟨p, -, hp⟩ := Finset.mem_image.1 h
        have hpq := Option.some_injective _ hp
        subst hpq
        exact Nat.dvd_of_mem_primeFactors p.2
    · intro q hq
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.2 ⟨⟨q, Nat.mem_primeFactors.2 ⟨q.2, hq, hD0.ne'⟩⟩, Finset.mem_attach _ _, rfl⟩
  obtain ⟨M, hM, combined_geometry_hyp⟩ : ∃ M : ℝ, 2 ≤ M ∧ ∀ w ∈ P, ∀ c ∈ bilinear_form_nondegeneracy, weighted_norm_adelic_transcendence_setup w (ρ c) ≤ M := by
    refine ⟨2 + ∑ w ∈ P, ∑ c ∈ bilinear_form_nondegeneracy, weighted_norm_adelic_transcendence_setup w (ρ c), ?_, ?_⟩
    · have := Finset.sum_nonneg fun w (_ : w ∈ P) => Finset.sum_nonneg fun c (_ : c ∈ bilinear_form_nondegeneracy) => norm_nonneg_padic_norm_and_ultraproduct_multiplicativity w (ρ c)
      linarith
    · intro w hw c hc
      have h1 : weighted_norm_adelic_transcendence_setup w (ρ c) ≤ ∑ c' ∈ bilinear_form_nondegeneracy, weighted_norm_adelic_transcendence_setup w (ρ c') :=
        Finset.single_le_sum (f := fun c' => weighted_norm_adelic_transcendence_setup w (ρ c')) (fun c' _ => norm_nonneg_padic_norm_and_ultraproduct_multiplicativity w _) hc
      have h2 : ∑ c' ∈ bilinear_form_nondegeneracy, weighted_norm_adelic_transcendence_setup w (ρ c') ≤ ∑ w' ∈ P, ∑ c' ∈ bilinear_form_nondegeneracy, weighted_norm_adelic_transcendence_setup w' (ρ c') :=
        Finset.single_le_sum (f := fun w' => ∑ c' ∈ bilinear_form_nondegeneracy, weighted_norm_adelic_transcendence_setup w' (ρ c'))
          (fun w' _ => Finset.sum_nonneg fun c' _ => norm_nonneg_padic_norm_and_ultraproduct_multiplicativity w' _) hw
      linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ index_map_x, n index_map_x ≤ N :=
    ⟨∑ index_map_x, n index_map_x, fun index_map_x => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ index_map_x)⟩
  obtain ⟨finset_cover, finset_cover_2, h_cover_2⟩ : ∃ finset_cover : Finset (Fin b → X.K), (∀ index_map_x, ∀ τ ∈ 𝒯 index_map_x, τ ∈ finset_cover) ∧
      ∀ τ ∈ finset_cover, ∀ a, τ a ∈ adjoin_with_base X.κ t := by
    refine ⟨Finset.univ.biUnion 𝒯, fun index_map_x τ h => Finset.mem_biUnion.2 ⟨index_map_x, Finset.mem_univ _, h⟩, ?_⟩
    intro τ h a
    obtain ⟨index_map_x, -, h'⟩ := Finset.mem_biUnion.1 h
    exact h_tower_exists index_map_x τ h' a
  obtain ⟨gaussian_summability_and_fourier_approximation, h_diff_at_zero, h_iso, h_log_height_5, h_eval_zero_2, h_continuous_on_2⟩ : ∃ gaussian_summability_and_fourier_approximation : Finset X.K, (∀ f ∈ Φ, f ∈ gaussian_summability_and_fourier_approximation) ∧ (∀ index_map_x, ∀ g ∈ G index_map_x, g ∈ gaussian_summability_and_fourier_approximation) ∧
      (∀ index_map_x, ∀ c ∈ S index_map_x, c ∈ gaussian_summability_and_fourier_approximation) ∧ (∀ index_map_x, ∀ τ ∈ 𝒯 index_map_x, ∀ a, τ a ∈ gaussian_summability_and_fourier_approximation) ∧
      ∀ index_map_x, ∀ τ ∈ 𝒯 index_map_x, ∀ B : Fin b → Fin X.s, wronskian_determinant_diophantine_approximation_framework_2_2 (E index_map_x ∘ B) τ ∈ gaussian_summability_and_fourier_approximation :=
    ⟨Φ ∪ Finset.univ.biUnion G ∪ Finset.univ.biUnion S ∪
        Finset.univ.biUnion (fun index_map_x => (𝒯 index_map_x).biUnion fun τ => Finset.univ.image τ) ∪
        Finset.univ.biUnion (fun index_map_x => (𝒯 index_map_x).biUnion fun τ =>
          Finset.univ.image fun B : Fin b → Fin X.s => wronskian_determinant_diophantine_approximation_framework_2_2 (E index_map_x ∘ B) τ),
      fun f hf => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hf))),
      fun index_map_x g hg => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨index_map_x, Finset.mem_univ _, hg⟩)))),
      fun index_map_x c hc => Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨index_map_x, Finset.mem_univ _, hc⟩))),
      fun index_map_x τ hτ a => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨index_map_x, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨τ, hτ, Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩⟩⟩)),
      fun index_map_x τ hτ B => Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨index_map_x, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨τ, hτ, Finset.mem_image.2 ⟨B, Finset.mem_univ _, rfl⟩⟩⟩)⟩
  have hV := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨_, volume_bound_2⟩ := volume 𝒮 X Φ X.s X.D hΦ (X_D X)
  obtain ⟨_, volume_bound⟩ := volume 𝒮 X Φ r v hΦ boolean_component_weight
  have h_cone_admissibility := points 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 X.K X.ι gaussian_summability_and_fourier_approximation
  have h_scaled_variance : ∀ᶠ i in 𝒮.U, ∀ index_map_x : Fin X.s → Φ, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (fun k => (index_map_x k : X.K)) ≠ 0 → ∀ c ∈ S index_map_x,
      𝒮.𝔸.val i (X.ι c) = ρ c := by
    refine Filter.eventually_all.2 fun index_map_x => ?_
    by_cases hg : wronskian_determinant_diophantine_approximation_framework_2_2 X.D (fun k => (index_map_x k : X.K)) ≠ 0
    · have hc : ∀ᶠ i in 𝒮.U, ∀ c ∈ S index_map_x, 𝒮.𝔸.val i (X.ι c) = ρ c := by
        refine (Filter.eventually_all_finset _).2 fun c hc => ?_
        have h1 : X.ι (algebraMap ℚ X.K (ρ c)) = X.ι c := congrArg X.ι (hρ c ((h_sequence_prop index_map_x hg).2.1 c hc))
        have h2 : X.ι (algebraMap ℚ X.K (ρ c)) = ((ρ c : ℚ) : 𝒮.𝔸.L) :=
          eq_ratCast (X.ι.comp (algebraMap ℚ X.K)) (ρ c)
        filter_upwards [hV.1 (ρ c)] with i hi
        rw [← h1, h2]
        exact hi.trans (Rat.cast_id (ρ c))
      filter_upwards [hc] with i hi _ using hi
    · exact Filter.Eventually.of_forall fun i h => absurd h hg
  have h_aeval_cone_plus : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (X.ι Δ) ≠ 0 := hV.2.2.2.1 _ ((map_ne_zero X.ι).2 hΔ)
  have hmul : ∀ᶠ i in 𝒮.U, ∀ (index_map_x : Fin X.s → Φ) (B : Fin b → Fin X.s) (B' : Fin r → Fin X.s), ∀ τ ∈ 𝒯 index_map_x,
      𝒮.𝔸.val i ((X.ι (wronskian_determinant_diophantine_approximation_framework_2_2 D τ) * X.ι (wronskian_determinant_diophantine_approximation_framework_2_2 v ((fun k => (index_map_x k : X.K)) ∘ B'))) ^ 2) =
        (𝒮.𝔸.val i (X.ι (wronskian_determinant_diophantine_approximation_framework_2_2 D τ)) * 𝒮.𝔸.val i (X.ι (wronskian_determinant_diophantine_approximation_framework_2_2 v ((fun k => (index_map_x k : X.K)) ∘ B')))) ^ 2 ∧
      𝒮.𝔸.val i ((X.ι Δ * X.ι (wronskian_determinant_diophantine_approximation_framework_2_2 X.D fun k => (index_map_x k : X.K)) * X.ι (wronskian_determinant_diophantine_approximation_framework_2_2 (E index_map_x ∘ B) τ)) ^ 2) =
        (𝒮.𝔸.val i (X.ι Δ) * 𝒮.𝔸.val i (X.ι (wronskian_determinant_diophantine_approximation_framework_2_2 X.D fun k => (index_map_x k : X.K))) *
          𝒮.𝔸.val i (X.ι (wronskian_determinant_diophantine_approximation_framework_2_2 (E index_map_x ∘ B) τ))) ^ 2 :=
    Filter.eventually_all.2 fun index_map_x => Filter.eventually_all.2 fun B => Filter.eventually_all.2 fun B' =>
      (Filter.eventually_all_finset _).2 fun τ _ =>
        (ultraproduct_mul_sq_multiplicative _ _ _).and (ultraproduct_triple_mul_sq_multiplicative _ _ _ _)
  refine ⟨Δ, finset_cover, P, N * Real.log M + Real.log norm_quotient_bound, hΔ, h_cover_2, ?_⟩
  filter_upwards [volume_bound_2, volume_bound, h_cone_admissibility, h_scaled_variance, h_aeval_cone_plus, hmul] with i hi1 norm_inv_two_i_complex_le_one map_inv_three h_j_lower_bound h_positivity h_index_bound_2
  obtain ⟨z, hz⟩ := map_inv_three
  intro w
  obtain ⟨witness_f, ⟨f, hf, hfne, nat_degree_eq_d⟩, -⟩ := hi1.1 w
  obtain ⟨-, -, h_pos_zero_two⟩ := norm_inv_two_i_complex_le_one.1 w
  obtain ⟨index_map_x, rfl⟩ : ∃ index_map_x : Fin X.s → Φ, (fun k => (index_map_x k : X.K)) = f := ⟨fun k => ⟨f k, (hf k).1⟩, rfl⟩
  obtain ⟨hE, -, hσ⟩ := h_sequence_prop index_map_x hfne
  have hμ1 : (1 : ℝ) ≤ if w ∈ P then M else 1 := by
    split_ifs
    · linarith
    · exact le_rfl
  have d_pow_ineq : w = none → (2 : ℝ) ≤ if w ∈ P then M else 1 := by
    rintro rfl
    rw [if_pos h_none_mem_p]
    exact hM
  have h_witt : ultrametric_data.tendsto_cubic_bound (ultrametric_data.mk ℚ z (abs_or_padic_absolute_value w) (if w ∈ P then M else 1) hμ1 (norm_subadditive_padic_norm_and_ultraproduct_multiplicativity w _ hμ1 d_pow_ineq))
      (G index_map_x) (S index_map_x) := by
    refine ⟨fun g hg => (hz g (h_iso index_map_x g hg)).1, fun c hc => ?_⟩
    show weighted_norm_adelic_transcendence_setup w (z.val c) ≤ if w ∈ P then M else 1
    rw [(hz c (h_log_height_5 index_map_x c hc)).2, h_j_lower_bound index_map_x hfne c hc]
    split_ifs with hw
    · exact combined_geometry_hyp w hw c (h_s_exists index_map_x c hc)
    · rcases w with _ | q
      · exact absurd h_none_mem_p hw
      · exact norm_bounded_by_one_padic_norm_and_ultraproduct_multiplicativity fun hq => hw (hP2 q (Nat.dvd_trans hq (h_den_dvd_bound c (h_s_exists index_map_x c hc))))
  obtain ⟨τ, hτ, B, hc1, norm_inv_two_complex_le_one⟩ := hσ _ h_witt
  simp only [ultrametric_data.size] at hc1 norm_inv_two_complex_le_one
  have h_alg_map_in_e : wronskian_determinant_diophantine_approximation_framework_2_2 (E index_map_x ∘ B) τ ≠ 0 := by
    intro h0
    rw [h0, valuation_zero_at_zero_padic_norm_and_ultraproduct_multiplicativity, map_zero, mul_zero] at hc1
    exact absurd hc1 (by norm_num)
  rw [(hz _ (h_continuous_on_2 index_map_x τ hτ B)).2] at hc1 norm_inv_two_complex_le_one
  simp only [abs_or_padic_apply] at hc1 norm_inv_two_complex_le_one
  have hc0 : 0 < weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (X.ι (wronskian_determinant_diophantine_approximation_framework_2_2 (E index_map_x ∘ B) τ))) :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos hc1) (pow_nonneg (zero_le_one.trans hμ1) _)
  have h_mul_vec_injective : Function.Injective B := by
    intro a a' h_idempotent_3
    by_contra kernel_nonzero
    apply h_alg_map_in_e
    unfold wronskian_determinant_diophantine_approximation_framework_2_2
    exact Matrix.det_zero_of_row_eq kernel_nonzero (funext fun k => by simp only [Matrix.of_apply, Function.comp_apply, h_idempotent_3])
  obtain ⟨B', hB'⟩ := hsplit _ (E index_map_x) hE B h_mul_vec_injective
  have fiber_product_construction := hB' τ (h_tower_exists index_map_x τ hτ)
  have h_dual_deriv : wronskian_determinant_diophantine_approximation_framework_2_2 D τ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_pow two_ne_zero] at fiber_product_construction
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hΔ hfne) h_alg_map_in_e) fiber_product_construction.symm
  have h_fiber_congr := congrArg X.ι fiber_product_construction
  simp only [map_pow, map_mul] at h_fiber_congr
  have hR := congrArg (fun x => abs_or_padic_absolute_value w (𝒮.𝔸.val i x)) h_fiber_congr
  rw [(h_index_bound_2 index_map_x B B' τ hτ).1, (h_index_bound_2 index_map_x B B' τ hτ).2, AbsoluteValue.map_pow, AbsoluteValue.map_pow,
    AbsoluteValue.map_mul, AbsoluteValue.map_mul, AbsoluteValue.map_mul] at hR
  have hR' := (sq_eq_sq₀ (mul_nonneg ((abs_or_padic_absolute_value w).nonneg _) ((abs_or_padic_absolute_value w).nonneg _))
    (mul_nonneg (mul_nonneg ((abs_or_padic_absolute_value w).nonneg _) ((abs_or_padic_absolute_value w).nonneg _)) ((abs_or_padic_absolute_value w).nonneg _))).1 hR
  simp only [abs_or_padic_apply] at hR'
  refine ⟨τ, finset_cover_2 index_map_x τ hτ, h_dual_deriv, ?_⟩
  refine log_inequality_main nat_degree_eq_d (by simpa using (abs_or_padic_absolute_value w).pos h_positivity) (nat_degree_eq_d ▸ witness_f) hc0 (norm_nonneg_padic_norm_and_ultraproduct_multiplicativity _ _)
    (norm_nonneg_padic_norm_and_ultraproduct_multiplicativity _ _) hR' (h_pos_zero_two _ fun k => hf (B' k)) ?_
  refine log_inequality_from_prime_data (μ := if w ∈ P then M else 1) hD0 hM (hN index_map_x) h_none_mem_p hP1 hc0 (fun hw => if_pos hw)
    (fun hw => if_neg hw) hc1 (fun hw => if_pos hw) (fun hw => if_neg hw) ?_ ?_ ?_ ?_
  · rintro rfl
    rfl
  · rintro q rfl
    simp only [Option.elim_some]
    split_ifs
    · exact le_rfl
    · exact Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  · rcases w with _ | q
    · exact le_rfl
    · simp only [Option.elim_some]
      split_ifs
      · exact Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
      · exact le_rfl
  · rintro q rfl hw
    by_cases h_q_exists_4 : q ∈ 𝒮.E i
    · left
      simp only [Option.elim_some]
      rw [if_pos h_q_exists_4]
    · right
      have hunit : ∀ j, weighted_norm_adelic_transcendence_setup (some q) (z.val (index_map_x j : X.K)) = 1 := fun j => by
        rw [(hz _ (h_diff_at_zero _ (hf j).1)).2]
        exact (hf j).2 q rfl h_q_exists_4
      rcases norm_inv_two_complex_le_one (if_neg hw) hunit with h | h
      · left
        exact norm_ge_prime_when_gt_one h
      · right
        simp only [Option.elim_some]
        refine if_neg ?_
        push_neg
        intro k
        rw [← (hz _ (h_eval_zero_2 index_map_x τ hτ k)).2]
        exact h k

end bounded_height_framework.V.adelic_transcendence_setup.main_assembly_and_implication_chain
