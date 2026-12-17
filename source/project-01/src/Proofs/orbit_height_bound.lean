import Proofs.ultraproduct_valuation_germs
import Proofs.transcendence_degree_ideal
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

theorem graded_system.aeval_coeff_in_field {ι : Type} (K : IntermediateField ℚ dual_algebraic_closure_Q) (P : MvPolynomial ι dual_algebraic_closure_Q)
    (y : ι → dual_algebraic_closure_Q) (hP : ∀ α, P.coeff α ∈ K) (hy : ∀ i, y i ∈ K) : aeval y P ∈ K := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun d _ => mul_mem (by simpa using hP d) (prod_mem fun i _ => pow_mem (hy i) _)

theorem graded_system.exists_finite_dim_field_containing_orbit (S : graded_system dual_algebraic_closure_Q) (x : S.ι → dual_algebraic_closure_Q) : ∃ K : IntermediateField ℚ dual_algebraic_closure_Q, FiniteDimensional ℚ K ∧
    (∀ n i, S.primrec_fst_of_tuple^[n] x i ∈ K) ∧ (∀ i α, (S.F i).coeff α ∈ K) ∧
    ∃ s : Finset S.R, Ideal.span (s : Set S.R) = S.I ∧ ∀ P ∈ s, ∀ α, P.coeff α ∈ K := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian S.I : S.I.FG)
  set T : Set dual_algebraic_closure_Q := (Set.range x ∪ ⋃ i, ((S.F i).coeffs : Set dual_algebraic_closure_Q)) ∪ ⋃ P ∈ s, (P.coeffs : Set dual_algebraic_closure_Q)
  have hfin : T.Finite := ((Set.finite_range x).union (Set.finite_iUnion fun i => (S.F i).coeffs.finite_toSet)).union
    (s.finite_toSet.biUnion fun P _ => P.coeffs.finite_toSet)
  have : Finite T := hfin.to_subtype
  have hcoeff : ∀ P : S.R, (P.coeffs : Set dual_algebraic_closure_Q) ⊆ T → ∀ α, P.coeff α ∈ adjoin ℚ T := by
    intro P hP α
    by_cases h : P.coeff α = 0
    · rw [h]; exact zero_mem _
    · exact subset_adjoin ℚ T (hP (P.coeff_mem_coeffs α h))
  have hF : ∀ i α, (S.F i).coeff α ∈ adjoin ℚ T := fun i => hcoeff _ fun a ha =>
    Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, ha⟩))
  refine ⟨adjoin ℚ T, finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral,
    ?_, hF, s, hs, fun P hP => hcoeff _ fun a ha => Set.mem_union_right _ (Set.mem_biUnion hP ha)⟩
  intro n
  induction n with
  | zero => exact fun i => subset_adjoin ℚ T (Set.mem_union_left _ (Set.mem_union_left _ ⟨i, rfl⟩))
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact graded_system.aeval_coeff_in_field _ _ _ (hF i) ih
theorem graded_system.orbit_height_bounded_along_filter (S : graded_system dual_algebraic_closure_Q) (σ : ultrafilter_limit_structure_reduction_valuation_roth) (y : σ.I → S.ι → dual_algebraic_closure_Q) (h_is_pull_family_6 : ∀ i, S.is_pull_family (y i))
    (hy0 : ∀ i, y i ≠ 0) : ∃ C : ℝ, ∀ᶠ i in (σ.U : Filter σ.I), |weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple (y i)) - S.d * weighted_sum_sieve_parameters_and_approximation (y i)| ≤ C := by
  let Y : S.ι → σ.Q := fun j => ((fun i => y i j : σ.I → dual_algebraic_closure_Q) : σ.Q)
  have h_eventually_rep_eq : ∀ᶠ i in (σ.U : Filter σ.I), (fun j => σ.rep (Y j) i) = y i := by
    filter_upwards [Filter.eventually_all.2 fun j => σ.rep_of_coe_eventually_eq (fun i => y i j)] with i hi
    funext j
    exact hi j
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ a : σ.Q, (∀ᶠ i in (σ.U : Filter σ.I), σ.rep a i = 0) → a = 0 := by
    intro a ha
    obtain ⟨i, hi, h⟩ := (ha.and (σ.rep_ring_hom_properties a 0 0 0)).exists
    exact h.2.2.2.2.2.1 hi
  have h_main_implication_7 : S.is_pull_family Y := by
    intro P hP
    refine RingHom.mem_ker.2 (house_zero_eq_zero_house_function_and_theta_polynomials _ ?_)
    filter_upwards [σ.rep_aeval Y P, h_eventually_rep_eq] with i hi hi'
    rw [hi, hi']
    exact RingHom.mem_ker.1 (h_is_pull_family_6 i hP)
  have h_eventually_eq_5 : ∀ᶠ i in (σ.U : Filter σ.I), (fun j => σ.rep (S.primrec_fst_of_tuple Y j) i) = S.primrec_fst_of_tuple (y i) := by
    filter_upwards [Filter.eventually_all.2 fun j => σ.rep_aeval Y (S.F j), h_eventually_rep_eq] with i hi hi'
    funext j
    rw [show S.primrec_fst_of_tuple Y j = aeval Y (S.F j) from rfl, hi j, hi']
    rfl
  have hY : Y ≠ 0 := by
    intro h
    obtain ⟨i, hi, hi'⟩ := ((Filter.eventually_all.2 fun j => (σ.rep_ring_hom_properties (Y j) 0 0 0)).and h_eventually_rep_eq).exists
    apply hy0 i
    rw [← hi']
    funext j
    exact (hi j).2.2.2.2.2.2 (congrFun h j)
  have ratio_le_sum_cross := fun (O : ValuationSubring σ.Q) (hO : Over dual_algebraic_closure_Q O) => graded_system.max_valuation_power_and_inl S h_main_implication_7 O hO
  have hA : S.primrec_fst_of_tuple Y ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ : ∃ j, Y j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hY (funext hc)
    have hO : Over dual_algebraic_closure_Q (⊤ : ValuationSubring σ.Q) := fun _ => trivial
    have h1 : (⊤ : ValuationSubring σ.Q).valuation (Y j) ≤ value_group_of_family ⊤ Y :=
      Finset.le_sup (f := fun i => (⊤ : ValuationSubring σ.Q).valuation (Y i)) (Finset.mem_univ j)
    have h2 : value_group_of_family ⊤ (S.primrec_fst_of_tuple Y) ≤ 0 := Finset.sup_le fun i _ => by simp [h]
    rw [(ratio_le_sum_cross ⊤ hO).1] at h2
    have h3 : (⊤ : ValuationSubring σ.Q).valuation (Y j) ≠ 0 := by simpa using hj
    have h4 : value_group_of_family ⊤ Y ≠ 0 := fun h0 => h3 (le_antisymm (h0 ▸ h1) zero_le)
    exact pow_ne_zero _ h4 (le_antisymm h2 zero_le)
  obtain ⟨C₁, h₁⟩ := σ.valuation_inequality_to_logarithmic_bound (S.primrec_fst_of_tuple Y) Y hA 1 S.d one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, (ratio_le_sum_cross O hO).1]
  obtain ⟨C₂, h₂⟩ := σ.valuation_inequality_to_logarithmic_bound Y (S.primrec_fst_of_tuple Y) hY S.d 1 one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, (ratio_le_sum_cross O hO).1]
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [h₁, h₂, h_eventually_rep_eq, h_eventually_eq_5] with i h₁ h₂ hY' hA'
  rw [hY', hA'] at h₁ h₂
  push_cast at h₁ h₂
  rw [abs_le]
  constructor <;> linarith [le_max_left C₁ C₂, le_max_right C₁ C₂]

theorem graded_system.orbit_height_globally_bounded (S : graded_system dual_algebraic_closure_Q) : ∃ C : ℝ, ∀ y, S.is_pull_family y → |weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple y) - S.d * weighted_sum_sieve_parameters_and_approximation y| ≤ C := by
  set K₀ : ℝ := |weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple (0 : S.ι → dual_algebraic_closure_Q)) - S.d * weighted_sum_sieve_parameters_and_approximation (0 : S.ι → dual_algebraic_closure_Q)|
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  choose y h_is_pull_family_6 hy using fun n : ℕ => kernel_nonzero (max (n : ℝ) K₀)
  have hy0 : ∀ n, y n ≠ 0 := by
    intro n h
    have := hy n
    rw [h] at this
    exact absurd this (not_lt.2 (le_max_right _ _))
  have tendsto_coe_completion : Tendsto (fun n : ℕ => (n : ℝ)) (hyperfilter ℕ : Filter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  obtain ⟨C, hC⟩ := graded_system.orbit_height_bounded_along_filter S ⟨ℕ, hyperfilter ℕ, fun n => n, tendsto_coe_completion⟩ y h_is_pull_family_6 hy0
  obtain ⟨n, hn, hn'⟩ := (hC.and (tendsto_coe_completion.eventually_ge_atTop C)).exists
  linarith [hy n, le_max_left (n : ℝ) K₀]
theorem graded_system.map_sends_zero_to_zero (S : graded_system dual_algebraic_closure_Q) : S.primrec_fst_of_tuple (0 : S.ι → dual_algebraic_closure_Q) = 0 := by
  funext i
  have hd : S.d ≠ 0 := by have := S.two_le; omega
  change aeval (0 : S.ι → dual_algebraic_closure_Q) (S.F i) = 0
  rw [aeval_zero, constantCoeff_eq, (S.map_field_element i).coeff_eq_zero (by simpa using hd.symm),
    map_zero]

theorem graded_system.nonzero_locus_dense (S : graded_system dual_algebraic_closure_Q) {x} (hx : S.strong_nondegeneracy x) (n : ℕ) : S.primrec_fst_of_tuple^[n] x ≠ 0 := by
  intro h0
  have hX : (X (Sum.inl ⟨0, S.pos⟩) : S.R) ∉ S.I := fun h =>
    X_ne_zero (R := dual_algebraic_closure_Q) (⟨0, S.pos⟩ : Fin S.n) (S.indep _ (by simpa using h))
  obtain ⟨j, hj⟩ := hx.2 n 1 1 _ one_pos (isHomogeneous_X _ _) hX
  apply hj
  rw [one_mul, add_comm, Function.iterate_add_apply, h0,
    Function.iterate_fixed S.map_sends_zero_to_zero j, eval_X, Pi.zero_apply]
theorem graded_system.eval_homogeneous_scaling_reduction_valuation_roth {R ι : Type} [CommRing R] [Fintype ι] {P : MvPolynomial ι R} {m : ℕ}
    (hP : P.IsHomogeneous m) (c : R) (y : ι → R) : eval (c • y) P = c ^ m * eval y P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have total_coeff_degree : ∑ i, s i = m := by
    have := hP (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem graded_system.map_scales_by_degree (S : graded_system dual_algebraic_closure_Q) (c : dual_algebraic_closure_Q) (y : S.ι → dual_algebraic_closure_Q) :
    S.primrec_fst_of_tuple (c • y) = c ^ S.d • S.primrec_fst_of_tuple y := by
  funext i
  simp only [geometric_setup_reduction_valuation_roth.primrec_fst_of_tuple, Pi.smul_apply, smul_eq_mul]
  exact graded_system.eval_homogeneous_scaling_reduction_valuation_roth (S.map_field_element i) c y

theorem graded_system.iterate_scales_by_degree_pow (S : graded_system dual_algebraic_closure_Q) (c : dual_algebraic_closure_Q) (y : S.ι → dual_algebraic_closure_Q) (k : ℕ) :
    S.primrec_fst_of_tuple^[k] (c • y) = c ^ S.d ^ k • S.primrec_fst_of_tuple^[k] y := by
  induction k generalizing c y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, graded_system.map_scales_by_degree, ih, pow_succ',
      pow_mul]

theorem graded_system.iterate_mul_scalar_preserves_eigenvector (S : graded_system dual_algebraic_closure_Q) {z : S.ι → dual_algebraic_closure_Q} {p : ℕ} {t : dual_algebraic_closure_Q}
    (h : S.primrec_fst_of_tuple^[p] z = t • z) (j : ℕ) : ∃ s : dual_algebraic_closure_Q, S.primrec_fst_of_tuple^[p * j] z = s • z := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s ^ S.d ^ p * t, ?_⟩
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hs, graded_system.iterate_scales_by_degree_pow, h, smul_smul]

theorem graded_system.exists_nonzero_homogeneous_polynomial_vanishing {n : ℕ} (hn : 1 < n) (w : Fin n → dual_algebraic_closure_Q) :
    ∃ Q : MvPolynomial (Fin n) dual_algebraic_closure_Q, Q ≠ 0 ∧ Q.IsHomogeneous 1 ∧ eval w Q = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have kernel_nonzero : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  by_cases hw : w i₀ = 0
  · exact ⟨X i₀, X_ne_zero i₀, isHomogeneous_X dual_algebraic_closure_Q i₀, by simpa using hw⟩
  · refine ⟨C (w i₁) * X i₀ - C (w i₀) * X i₁, ?_, (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _),
      by simp; ring⟩
    intro hQ
    have := congrArg (eval (Pi.single i₁ 1)) hQ
    simp [kernel_nonzero] at this
    exact hw this

theorem graded_system.distinct_iterates_not_scalar_multiples (S : graded_system dual_algebraic_closure_Q) {x} (hx : S.strong_nondegeneracy x) (hn : 1 < S.n) {m n : ℕ} (h : m ≠ n) (c : dual_algebraic_closure_Q) :
    S.primrec_fst_of_tuple^[m] x ≠ c • S.primrec_fst_of_tuple^[n] x := by
  intro hmn
  obtain ⟨a, p, t, hp, hat⟩ : ∃ a p : ℕ, ∃ t : dual_algebraic_closure_Q, 0 < p ∧ S.primrec_fst_of_tuple^[p] (S.primrec_fst_of_tuple^[a] x) = t • S.primrec_fst_of_tuple^[a] x := by
    rcases lt_or_gt_of_ne h with hlt | hlt
    · have hc : c ≠ 0 := by
        rintro rfl
        exact S.nonzero_locus_dense hx m (by simpa using hmn)
      refine ⟨m, n - m, c⁻¹, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hmn, smul_smul, inv_mul_cancel₀ hc, one_smul]
    · refine ⟨n, m - n, c, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hmn]
  obtain ⟨Q, h_log_height_nonneg_2, h_q_plus_one_bound, hQz⟩ := graded_system.exists_nonzero_homogeneous_polynomial_vanishing hn fun i => S.primrec_fst_of_tuple^[a] x (.inl i)
  have hP1 : (rename Sum.inl Q : S.R).IsHomogeneous 1 := h_q_plus_one_bound.rename_isHomogeneous
  have local_hyp_2 : (rename Sum.inl Q : S.R) ∉ S.I := fun hP => h_log_height_nonneg_2 (S.indep Q hP)
  obtain ⟨j, hj⟩ := hx.2 a p 1 _ hp hP1 local_hyp_2
  obtain ⟨s, hs⟩ := S.iterate_mul_scalar_preserves_eigenvector hat j
  apply hj
  rw [add_comm, Function.iterate_add_apply, hs, graded_system.eval_homogeneous_scaling_reduction_valuation_roth hP1, eval_rename]
  simp [Function.comp_def, hQz]
theorem graded_system.iterate_preserves_nonzero (S : graded_system dual_algebraic_closure_Q) {x : S.ι → dual_algebraic_closure_Q} (hx : S.is_pull_family x) (n : ℕ) :
    S.is_pull_family (S.primrec_fst_of_tuple^[n] x) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro P hP
    change aeval (fun i => aeval (S.primrec_fst_of_tuple^[n] x) (S.F i)) P = 0
    rw [← aeval_bind₁]
    exact ih (S.maps P hP)

open Height in
theorem graded_system.bounded_sequences_have_proportional_pair {ι : Type} [Fintype ι] (K : number_field_data) (y : ℕ → ι → dual_algebraic_closure_Q)
    (hK : ∀ n i, y n i ∈ K.F) (h0 : ∀ n, y n ≠ 0) (B : ℝ) (hB : ∀ n, weighted_sum_sieve_parameters_and_approximation (y n) ≤ B) :
    ∃ m n, m ≠ n ∧ ∃ c : dual_algebraic_closure_Q, y m = c • y n := by
  set y' : ℕ → ι → K.F := fun n i => ⟨y n i, hK n i⟩ with hy'
  have hpos : (0 : ℝ) < Module.finrank ℚ K.F := by
    have := K.fin
    exact_mod_cast Module.finrank_pos
  have nonvanishing_log_representation : ∀ n, logHeight (y' n) ≤ B * Module.finrank ℚ K.F := by
    intro n
    have h := norm_compatible_with_embedding K (y' n)
    have h' : weighted_sum_sieve_parameters_and_approximation (fun i => ((y' n i : K.F) : dual_algebraic_closure_Q)) = weighted_sum_sieve_parameters_and_approximation (y n) := rfl
    have hb := hB n
    rw [← h', h, div_le_iff₀ hpos] at hb
    exact hb
  have hi : ∀ n, ∃ i, y n i ≠ 0 := fun n => Function.ne_iff.1 (h0 n)
  choose i hi using hi
  set z : ℕ → ι → K.F := fun n j => y' n j / y' n (i n) with hz
  have hzt : ∀ n, z n ∈ Set.pi Set.univ fun _ => {a : K.F | logHeight₁ a ≤ B * Module.finrank ℚ K.F} := by
    intro n j _
    change logHeight₁ (y' n j / y' n (i n)) ≤ _
    rw [logHeight₁_div_eq_logHeight]
    have hc : ![y' n j, y' n (i n)] = y' n ∘ ![j, i n] := by
      funext k
      fin_cases k <;> rfl
    rw [hc]
    exact (logHeight_comp_le _ _).trans (nonvanishing_log_representation n)
  have hfin := Set.Finite.pi (t := fun (_ : ι) => {a : K.F | logHeight₁ a ≤ B * Module.finrank ℚ K.F})
    fun _ => NumberField.finite_setOfPred_logHeight₁_le K.F _
  obtain ⟨m, n, hmn, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hzt hfin
  refine ⟨m, n, hmn.ne, y m (i m) / y n (i n), ?_⟩
  funext j
  have hj := congrArg (fun w : ι → K.F => ((w j : K.F) : dual_algebraic_closure_Q)) he
  simp only [hz, hy', IntermediateField.coe_div] at hj
  have hm := hi m
  have hn := hi n
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp at hj ⊢
  linear_combination hj

theorem graded_system.iterate_norm_exponential_growth (S : graded_system dual_algebraic_closure_Q) {x} (hx : S.strong_nondegeneracy x) (hn : 1 < S.n) : ∃ c C : ℝ, 0 < c ∧
    ∀ᶠ n in atTop, c * S.d ^ n ≤ weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[n] x) ∧ weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[n] x) ≤ C * S.d ^ n := by
  obtain ⟨C0, valuation_compat_3⟩ := S.orbit_height_globally_bounded
  have hon := S.iterate_preserves_nonzero hx.1
  set h : ℕ → ℝ := fun n => weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[n] x) with hh
  have hrec : ∀ n, |h (n + 1) - S.d * h n| ≤ C0 := by
    intro n
    simp only [hh, Function.iterate_succ_apply']
    exact valuation_compat_3 _ (hon n)
  have h_c0_nonneg_2 : 0 ≤ C0 := (abs_nonneg _).trans (hrec 0)
  have hd : (2 : ℝ) ≤ S.d := by exact_mod_cast S.two_le
  set B : ℝ := C0 / (S.d - 1) with hB
  have hB0 : 0 ≤ B := div_nonneg h_c0_nonneg_2 (by linarith)
  have h_l1_norm_height : ((S.d : ℝ) - 1) * B = C0 := by
    have moller_column_decomposition : (S.d : ℝ) - 1 ≠ 0 := by linarith
    rw [hB, mul_div_cancel₀ _ moller_column_decomposition]
  have up : ∀ n, h n + B ≤ (S.d : ℝ) ^ n * (h 0 + B) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := (abs_le.1 (hrec n)).2
      have hdn : (0 : ℝ) ≤ S.d := by linarith
      calc h (n + 1) + B ≤ S.d * (h n + B) := by nlinarith
        _ ≤ S.d * ((S.d : ℝ) ^ n * (h 0 + B)) := mul_le_mul_of_nonneg_left ih hdn
        _ = (S.d : ℝ) ^ (n + 1) * (h 0 + B) := by ring
  by_cases hN : ∃ N, B < h N
  · obtain ⟨N, hN⟩ := hN
    have term_cwfaqo : (0 : ℝ) < (S.d : ℝ) ^ N := by positivity
    refine ⟨(h N - B) / (S.d : ℝ) ^ N, h 0 + B, div_pos (by linarith) term_cwfaqo, ?_⟩
    rw [eventually_atTop]
    refine ⟨N, fun n h_n_inl => ⟨?_, ?_⟩⟩
    · have low : ∀ n, N ≤ n → (S.d : ℝ) ^ (n - N) * (h N - B) ≤ h n - B := by
        intro n h_n_inl
        induction n, h_n_inl using Nat.le_induction with
        | base => simp
        | succ n hn ih =>
          have := (abs_le.1 (hrec n)).1
          have hdn : (0 : ℝ) ≤ S.d := by linarith
          calc (S.d : ℝ) ^ (n + 1 - N) * (h N - B) = S.d * ((S.d : ℝ) ^ (n - N) * (h N - B)) := by
                rw [Nat.sub_add_comm hn, pow_succ]; ring
            _ ≤ S.d * (h n - B) := mul_le_mul_of_nonneg_left ih hdn
            _ ≤ h (n + 1) - B := by nlinarith
      have house_pow_le_pow_house : (S.d : ℝ) ^ n = (S.d : ℝ) ^ (n - N) * (S.d : ℝ) ^ N := by
        rw [← pow_add, Nat.sub_add_cancel h_n_inl]
      have := low n h_n_inl
      change (h N - B) / (S.d : ℝ) ^ N * (S.d : ℝ) ^ n ≤ h n
      have he : (h N - B) / (S.d : ℝ) ^ N * (S.d : ℝ) ^ n = (S.d : ℝ) ^ (n - N) * (h N - B) := by
        rw [house_pow_le_pow_house]; field_simp
      linarith
    · change h n ≤ (h 0 + B) * (S.d : ℝ) ^ n
      have := up n
      nlinarith
  · simp only [not_exists, not_lt] at hN
    exfalso
    obtain ⟨K, hKf, hK, -⟩ := S.exists_finite_dim_field_containing_orbit x
    obtain ⟨m, n, hmn, c, hc⟩ := graded_system.bounded_sequences_have_proportional_pair ⟨K, hKf⟩ (fun n => S.primrec_fst_of_tuple^[n] x)
      (fun n i => hK n i) (fun n => S.nonzero_locus_dense hx n) B hN
    exact S.distinct_iterates_not_scalar_multiples hx hn hmn c hc
theorem graded_system.log_height_growth_bound_homogeneous_iteration {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*}
    [Finite ι] {d : ℕ} (hd : 2 ≤ d) (F : ι → MvPolynomial ι K) (hF : ∀ i, (F i).IsHomogeneous d) :
    ∃ B : ℝ, ∀ (z : ι → K) (n : ℕ), Height.logHeight (fun o : Option ι => o.elim 1
      ((fun y i => MvPolynomial.eval y (F i))^[n] z)) ≤
        d ^ n * (Height.logHeight (fun o : Option ι => o.elim 1 z) + B) := by
  classical
  let G : Option ι → MvPolynomial (Option ι) K :=
    fun o => o.elim (MvPolynomial.X none ^ d) fun i => MvPolynomial.rename some (F i)
  have hG : ∀ o, (G o).IsHomogeneous d := by
    rintro (_ | i)
    · exact MvPolynomial.isHomogeneous_X_pow _ _
    · exact (hF i).rename_isHomogeneous
  have reduce_polynomial_identity_to_S : ∀ y : ι → K, (fun o => MvPolynomial.eval (fun o : Option ι => o.elim 1 y) (G o)) =
      fun o : Option ι => o.elim 1 fun i => MvPolynomial.eval y (F i) := by
    intro y
    funext o
    rcases o with _ | i
    · simp [G]
    · simp only [G, Option.elim_some, MvPolynomial.eval_rename]
      rfl
  set B := Real.log (max (Height.mulHeightBound G) 1) with b_def
  have hB : 0 ≤ B := Real.log_nonneg (le_max_right _ _)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨B, fun z n => ?_⟩
  have key : ∀ n : ℕ, Height.logHeight (fun o : Option ι => o.elim 1
      ((fun y i => MvPolynomial.eval y (F i))^[n] z)) + B ≤
        d ^ n * (Height.logHeight (fun o : Option ι => o.elim 1 z) + B) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := Height.logHeight_eval_le hG
        (fun o : Option ι => o.elim 1 ((fun y i => MvPolynomial.eval y (F i))^[n] z))
      rw [reduce_polynomial_identity_to_S] at h1
      rw [Function.iterate_succ_apply', pow_succ]
      have h0 := Height.logHeight_nonneg (fun o : Option ι => o.elim 1
        ((fun y i => MvPolynomial.eval y (F i))^[n] z))
      nlinarith
  linarith [key n]

theorem graded_system.iterate_component_height_bound (S : graded_system dual_algebraic_closure_Q) (x : S.ι → dual_algebraic_closure_Q) : ∃ C : ℝ, ∀ n j, weighted_sum_sieve_parameters_and_approximation ![1, S.primrec_fst_of_tuple^[n] x j] ≤ C * S.d ^ n := by
  classical
  let c : S.ι ⊕ (Σ i, (S.F i).support) → dual_algebraic_closure_Q := Sum.elim x fun p => (S.F p.1).coeff p.2
  let K := number_field_data.gen c
  have hx : ∀ i, x i ∈ K.F := fun i => number_field_data.mem_3 c (Sum.inl i)
  have hF : ∀ i, S.F i ∈ Set.range (MvPolynomial.map (algebraMap K.F dual_algebraic_closure_Q)) := by
    intro i
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp ha
    exact ⟨⟨_, number_field_data.mem_3 c (Sum.inr ⟨i, ⟨m, hm⟩⟩)⟩, rfl⟩
  choose transcendence_rank_axioms_bundle transcendence_rank_bundle using hF
  have hom : ∀ i, (transcendence_rank_axioms_bundle i).IsHomogeneous S.d := by
    intro i m hm
    apply S.map_field_element i
    rw [← transcendence_rank_bundle i, MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ (algebraMap K.F dual_algebraic_closure_Q).injective).mpr hm
  obtain ⟨B, hB⟩ := graded_system.log_height_growth_bound_homogeneous_iteration S.two_le transcendence_rank_axioms_bundle hom
  let z : S.ι → K.F := fun i => ⟨x i, hx i⟩
  have happ : ∀ y : S.ι → K.F, S.primrec_fst_of_tuple (fun i => (y i : dual_algebraic_closure_Q)) =
      fun i => ((MvPolynomial.eval y (transcendence_rank_axioms_bundle i) : K.F) : dual_algebraic_closure_Q) := by
    intro y
    funext i
    show MvPolynomial.aeval _ (S.F i) = _
    rw [← transcendence_rank_bundle i, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_def]
    exact (MvPolynomial.eval₂_comp_left (algebraMap K.F dual_algebraic_closure_Q) (RingHom.id _) y (transcendence_rank_axioms_bundle i)).symm
  have tower_growth_result : ∀ n, S.primrec_fst_of_tuple^[n] x =
      fun i => (((fun y i => MvPolynomial.eval y (transcendence_rank_axioms_bundle i))^[n] z i : K.F) : dual_algebraic_closure_Q) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, happ]
  refine ⟨(Height.logHeight (fun o : Option S.ι => o.elim 1 z) + B) / Module.finrank ℚ K.F,
    fun n j => ?_⟩
  have hw : ![(1 : dual_algebraic_closure_Q), S.primrec_fst_of_tuple^[n] x j] = fun k => ((((fun o : Option S.ι => o.elim 1
      ((fun y i => MvPolynomial.eval y (transcendence_rank_axioms_bundle i))^[n] z)) ∘ ![none, some j]) k : K.F) : dual_algebraic_closure_Q) := by
    rw [tower_growth_result]
    funext k
    fin_cases k <;> rfl
  rw [hw, norm_compatible_with_embedding]
  have hr : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.mpr Module.finrank_pos
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hr]
  calc _ ≤ _ := Height.logHeight_comp_le _ _
    _ ≤ _ := hB z n
    _ = _ := mul_comm _ _
theorem graded_system.proper_ideal_not_whole_ring (S : graded_system dual_algebraic_closure_Q) {D : Ideal S.R} (hD : S.is_good_prime D) : D ≠ S.I := by
  rintro rfl
  obtain ⟨-, -, pred_trace⟩ := hD
  let y : Fin S.n → S.R ⧸ S.I := fun i => Ideal.Quotient.mk S.I (X (Sum.inl i))
  have hy : AlgebraicIndependent dual_algebraic_closure_Q y := by
    rw [algebraicIndependent_iff_injective_aeval]
    have hcomp : (aeval y : MvPolynomial (Fin S.n) dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] S.R ⧸ S.I) =
        (Ideal.Quotient.mkₐ dual_algebraic_closure_Q S.I).comp (rename Sum.inl) := by
      ext i; simp [y]
    rw [hcomp, injective_iff_map_eq_zero]
    intro P hP
    exact S.indep P (Ideal.Quotient.eq_zero_iff_mem.mp hP)
  have hle := hy.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin] at hle
  have hfin : Algebra.trdeg dual_algebraic_closure_Q (S.R ⧸ S.I) < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add.trans pred_trace.le) Cardinal.natCast_lt_aleph0
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1 hfin
  rw [ht] at pred_trace hle
  norm_cast at pred_trace hle
  omega

theorem graded_system.ideal_contains_nonzero_homogeneous_element (S : graded_system dual_algebraic_closure_Q) {D : Ideal S.R} (hD : S.is_good_prime D) (h : S.finite_preimage_x D) :
    ∃ (m : ℕ) (g : S.R), g.IsHomogeneous m ∧ g ∉ S.I ∧ g ∈ D := by
  have hT : S.chain_and_tails_property := fun p hp hp0 => absurd (Nat.cast_eq_zero.mp hp0) hp.ne_zero
  have hH : Hom D := S.hom_of_conditions hT hD h
  obtain ⟨P, h_product_bound_4, local_hyp_2⟩ : ∃ P ∈ D, P ∉ S.I := by
    by_contra hc
    push Not at hc
    exact S.proper_ideal_not_whole_ring hD (le_antisymm (fun P hP => hc P hP) hD.2.1)
  by_contra hc
  push Not at hc
  apply local_hyp_2
  rw [← sum_homogeneousComponent P]
  refine Ideal.sum_mem _ fun m _ => ?_
  by_contra hm
  exact hc m _ (homogeneousComponent_isHomogeneous m P) hm (hH P h_product_bound_4 m)

theorem graded_system.ideal_le_vanishing_preserved_under_iteration (S : graded_system dual_algebraic_closure_Q) {x : S.ι → dual_algebraic_closure_Q} {D : Ideal S.R} (h : D ≤ witt_ideal dual_algebraic_closure_Q x) (j : ℕ) :
    S.push^[j] D ≤ witt_ideal dual_algebraic_closure_Q (S.primrec_fst_of_tuple^[j] x) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', S.commutation_of_transform_and_push]
    exact Ideal.comap_mono ih

theorem graded_system.ideal_has_nonvanishing_element (S : graded_system dual_algebraic_closure_Q) {x} (hx : S.strong_nondegeneracy x) {D} (hD : S.is_good_prime D) (h : S.finite_preimage_x D) : ∃ P ∈ D, eval x P ≠ 0 := by
  have key : ∀ (y : S.ι → dual_algebraic_closure_Q) (P : S.R), (aeval y : S.R →ₐ[dual_algebraic_closure_Q] dual_algebraic_closure_Q) P = eval y P := fun _ _ => rfl
  by_contra hc
  push Not at hc
  have hle : D ≤ witt_ideal dual_algebraic_closure_Q x := fun P hP => by
    rw [witt_ideal, RingHom.mem_ker, key]
    exact hc P hP
  obtain ⟨π, hπ, hper⟩ := (S.push_periodicity_characterization hD).1 h
  have hfix : S.push^[π] D = D := (hper D hD).2 rfl
  obtain ⟨m, g, hg, h_sum_bound_10, h_g_d_bound⟩ := S.ideal_contains_nonzero_homogeneous_element hD h
  obtain ⟨j, hj⟩ := hx.2 0 π m g hπ hg h_sum_bound_10
  rw [zero_add] at hj
  have hD' : D ≤ witt_ideal dual_algebraic_closure_Q (S.primrec_fst_of_tuple^[π * j] x) := by
    have is_match_at := S.ideal_le_vanishing_preserved_under_iteration hle (π * j)
    rwa [Function.iterate_mul, Function.iterate_fixed hfix] at is_match_at
  have house_zero_eq_zero_house_function_and_theta_polynomials := hD' h_g_d_bound
  rw [witt_ideal, RingHom.mem_ker, key] at house_zero_eq_zero_house_function_and_theta_polynomials
  exact hj house_zero_eq_zero_house_function_and_theta_polynomials

namespace ultrafilter_limit_structure_reduction_valuation_roth
variable (σ : ultrafilter_limit_structure_reduction_valuation_roth) {ι : Type} [Fintype ι]
def orbit_action (S : graded_system dual_algebraic_closure_Q) (x : S.ι → dual_algebraic_closure_Q) (n : σ.I → ℕ) : S.ι → σ.Q := fun j => ((fun i => S.primrec_fst_of_tuple^[n i] x j : σ.I → dual_algebraic_closure_Q) : σ.Q)
def ultraproduct_valuation_hierarchy (d : ℕ) (n : σ.I → ℕ) : Prop := ∃ c C : ℝ, 0 < c ∧ ∀ᶠ i in σ.U, c * d ^ n i ≤ σ.J i ∧ σ.J i ≤ C * d ^ n i
theorem nonzero_preserved_under_map_over_extension {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (S : graded_system dual_algebraic_closure_Q) {y : S.ι → Ω} (hy : S.is_pull_family y) :
    S.is_pull_family (S.primrec_fst_of_tuple y) := by
  intro P hP
  have h := hy (S.maps P hP)
  rw [witt_ideal, RingHom.mem_ker, MvPolynomial.aeval_bind₁] at h
  rw [witt_ideal, RingHom.mem_ker]
  exact h

theorem nonzero_preserved_under_iterates_over_extension {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (S : graded_system dual_algebraic_closure_Q) {y : S.ι → Ω} (hy : S.is_pull_family y)
    (m : ℕ) : S.is_pull_family (S.primrec_fst_of_tuple^[m] y) := by
  induction m with
  | zero => exact hy
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact nonzero_preserved_under_map_over_extension S ih

theorem shift_preserves_membership_ultraproduct_valuation_measure (S : graded_system dual_algebraic_closure_Q) {x} (hx : S.is_pull_family x) (n : σ.I → ℕ) : S.is_pull_family (σ.orbit_action S x n) := by
  intro P hP
  rw [witt_ideal, RingHom.mem_ker]
  let φ : (σ.I → dual_algebraic_closure_Q) →ₐ[dual_algebraic_closure_Q] σ.Q := { Germ.coeRingHom (σ.U : Filter σ.I) with commutes' := fun _ => rfl }
  have hφ : σ.orbit_action S x n = fun j => φ (fun i => S.primrec_fst_of_tuple^[n i] x j) := rfl
  have hP0 : aeval (fun j i => S.primrec_fst_of_tuple^[n i] x j) P = 0 := by
    funext i
    have h := nonzero_preserved_under_iterates_over_extension S hx (n i) hP
    rw [witt_ideal, RingHom.mem_ker] at h
    have e := MvPolynomial.comp_aeval_apply (fun j i => S.primrec_fst_of_tuple^[n i] x j) (Pi.evalAlgHom dual_algebraic_closure_Q (fun _ => dual_algebraic_closure_Q) i) P
    simpa using e.trans h
  rw [hφ, ← MvPolynomial.comp_aeval_apply, hP0, map_zero]
theorem shift_commutation (S : graded_system dual_algebraic_closure_Q) (x) (n : σ.I → ℕ) : S.primrec_fst_of_tuple (σ.orbit_action S x n) = σ.orbit_action S x fun i => n i + 1 := by
  funext j
  have key : ∀ (f : S.ι → σ.I → dual_algebraic_closure_Q) (P : MvPolynomial S.ι dual_algebraic_closure_Q),
      aeval (fun k => ((f k : σ.I → dual_algebraic_closure_Q) : σ.Q)) P = ((fun i => aeval (fun k => f k i) P : σ.I → dual_algebraic_closure_Q) : σ.Q) := by
    intro f P
    have h1 : (fun i => aeval (fun k => f k i) P) = eval₂ (Pi.constRingHom σ.I dual_algebraic_closure_Q) f P := by
      funext i
      exact (MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : σ.I => dual_algebraic_closure_Q) i)
        (Pi.constRingHom σ.I dual_algebraic_closure_Q) f P).symm
    rw [h1]
    exact (MvPolynomial.eval₂_comp_left (Germ.coeRingHom (σ.U : Filter σ.I)) (Pi.constRingHom σ.I dual_algebraic_closure_Q) f P).symm
  show aeval (fun k => ((fun i => S.primrec_fst_of_tuple^[n i] x k : σ.I → dual_algebraic_closure_Q) : σ.Q)) (S.F j) = _
  rw [key]
  congr 1
  funext i
  rw [Function.iterate_succ_apply']
  rfl
theorem ultraproduct_valuation_hierarchy.sub_2 {σ : ultrafilter_limit_structure_reduction_valuation_roth} {d : ℕ} {n : σ.I → ℕ} (h : σ.ultraproduct_valuation_hierarchy d n) (hd : 0 < d) (u : ℕ) :
    (∀ᶠ i in σ.U, u ≤ n i) ∧ σ.ultraproduct_valuation_hierarchy d fun i => n i - u := by
  obtain ⟨c, C, hc, aeval_homogeneous_scaling_independence_valuation⟩ := h
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdu : (0 : ℝ) < (d : ℝ) ^ u := pow_pos (by exact_mod_cast hd) u
  have left_kernel_of_one_minus_eps : ∀ᶠ i in σ.U, |C| * (d : ℝ) ^ u < σ.J i := σ.tendsto_coe_completion.eventually (eventually_gt_atTop _)
  have hu : ∀ᶠ i in σ.U, u ≤ n i := by
    filter_upwards [aeval_homogeneous_scaling_independence_valuation, left_kernel_of_one_minus_eps] with i hi hJi
    by_contra hlt
    rw [not_le] at hlt
    have h1 : (d : ℝ) ^ n i ≤ (d : ℝ) ^ u := pow_le_pow_right₀ moller_column_decomposition hlt.le
    have h2 : C * (d : ℝ) ^ n i ≤ |C| * (d : ℝ) ^ u :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg C))
    linarith [hi.2]
  refine ⟨hu, c * (d : ℝ) ^ u, C * (d : ℝ) ^ u, mul_pos hc hdu, ?_⟩
  filter_upwards [aeval_homogeneous_scaling_independence_valuation, hu] with i hi hui
  have e : (d : ℝ) ^ n i = (d : ℝ) ^ u * (d : ℝ) ^ (n i - u) := by
    rw [← pow_add, Nat.add_sub_cancel' hui]
  rw [e] at hi
  exact ⟨by rw [mul_assoc]; exact hi.1, by rw [mul_assoc]; exact hi.2⟩
theorem shift_valuation_property (S : graded_system dual_algebraic_closure_Q) (x) (n : σ.I → ℕ) (h : σ.ultraproduct_valuation_hierarchy S.d n) (j) : σ.choice_admissibility (σ.orbit_action S x n j) := by
  obtain ⟨K, hK, hmem, -⟩ := S.exists_finite_dim_field_containing_orbit x
  have hrep : ∀ᶠ i in σ.U, σ.rep (σ.orbit_action S x n j) i = S.primrec_fst_of_tuple^[n i] x j :=
    σ.rep_of_coe_eventually_eq fun i => S.primrec_fst_of_tuple^[n i] x j
  refine ⟨⟨Module.finrank ℚ K, hrep.mono fun i hi => ?_⟩, ?_, ?_⟩
  · rw [hi]
    have total_coeff_degree := minpoly.natDegree_le (A := ℚ) (⟨_, hmem (n i) j⟩ : K)
    rwa [IntermediateField.minpoly_eq] at total_coeff_degree
  · obtain ⟨C, hC⟩ := height_bounded_on_finite_ext K
    refine le_antisymm ?_ bot_le
    rw [abs_val, limit_of_eventually_constant]
    calc σ.ultrafilter_limsup (fun i => ENNReal.ofReal (conductor_measure (σ.rep (σ.orbit_action S x n j) i)))
        ≤ σ.ultrafilter_limsup (fun _ => ENNReal.ofReal C) := σ.ultrafilter_limsup_mono (hrep.mono fun i hi => by
          rw [hi]; exact ENNReal.ofReal_le_ofReal (hC _ (hmem _ _)))
      _ = 0 := σ.upper_density_const_zero ENNReal.ofReal_ne_top
  · obtain ⟨c, _, hc, left_kernel_of_one_minus_eps⟩ := h
    obtain ⟨C, hC⟩ := S.iterate_component_height_bound x
    have house_one_le_one_house_function_and_theta_polynomials : ∀ᶠ i in σ.U, σ.rep 1 i = 1 :=
      (σ.rep_ring_hom_properties 1 1 1 0).mono fun i hi => by simpa using hi.2.2.2.2.1
    have hf : ∀ᶠ i in σ.U, (fun l => σ.rep (![1, σ.orbit_action S x n j] l) i) = ![1, S.primrec_fst_of_tuple^[n i] x j] :=
      (house_one_le_one_house_function_and_theta_polynomials.and hrep).mono fun i hi => by
        funext l; fin_cases l <;> simp [hi.1, hi.2]
    have hle : ∀ᶠ i in σ.U,
        c * weighted_sum_sieve_parameters_and_approximation (fun l => σ.rep (![1, σ.orbit_action S x n j] l) i) ≤ max C 0 * σ.J i + 0 :=
      (hf.and left_kernel_of_one_minus_eps).mono fun i hi' => by
        obtain ⟨hi, hJi, -⟩ := hi'
        rw [hi, add_zero]
        have hd : (0 : ℝ) ≤ (S.d : ℝ) ^ n i := by positivity
        calc c * weighted_sum_sieve_parameters_and_approximation ![1, S.primrec_fst_of_tuple^[n i] x j] ≤ c * (max C 0 * S.d ^ n i) := by
              gcongr; exact (hC _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
          _ = max C 0 * (c * S.d ^ n i) := by ring
          _ ≤ max C 0 * σ.J i := by gcongr
    have hlim := σ.upper_density_comparison hc.le (le_max_right C 0) hle
    rw [σ.upper_density_J_eq_one, mul_one] at hlim
    intro htop
    change σ.limsup_ratio _ = ⊤ at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at hlim
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hlim)
theorem shift_measure_decomposition (S : graded_system dual_algebraic_closure_Q) (x : S.ι → dual_algebraic_closure_Q) (n : σ.I → ℕ) :
    σ.norm_tuple (σ.orbit_action S x n) = σ.limsup_ratio fun i => weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[n i] x) := by
  have h : ∀ᶠ i in σ.U, ∀ j, σ.rep (σ.orbit_action S x n j) i = S.primrec_fst_of_tuple^[n i] x j :=
    Filter.eventually_all.2 fun j => σ.rep_of_coe_eventually_eq (fun i => S.primrec_fst_of_tuple^[n i] x j)
  unfold norm_tuple limsup_ratio
  refine Filter.limsup_congr (h.mono fun i hi => ?_)
  dsimp only
  rw [show (fun j => σ.rep (σ.orbit_action S x n j) i) = S.primrec_fst_of_tuple^[n i] x from funext hi]
theorem iterate_bounded_difference (S : graded_system dual_algebraic_closure_Q) (u : ℕ) : ∃ B : ℝ, ∀ y : S.ι → dual_algebraic_closure_Q, S.is_pull_family y →
    |weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[u] y) - (S.d : ℝ) ^ u * weighted_sum_sieve_parameters_and_approximation y| ≤ B := by
  obtain ⟨C, hC⟩ := S.orbit_height_globally_bounded
  induction u with
  | zero => exact ⟨0, fun y _ => by simp⟩
  | succ u ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨C + S.d * B, fun y hy => ?_⟩
    have hon : ∀ m : ℕ, S.is_pull_family (S.primrec_fst_of_tuple^[m] y) := by
      intro m
      induction m with
      | zero => exact hy
      | succ m hm => rw [Function.iterate_succ_apply']; exact geometric_setup_reduction_valuation_roth.is_pull_family.primrec_fst_of_tuple hm
    have h1 := hC _ (hon u)
    have h2 := hB y hy
    have hd : (0 : ℝ) ≤ S.d := Nat.cast_nonneg _
    rw [Function.iterate_succ_apply']
    calc |weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple (S.primrec_fst_of_tuple^[u] y)) - (S.d : ℝ) ^ (u + 1) * weighted_sum_sieve_parameters_and_approximation y|
        = |(weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple (S.primrec_fst_of_tuple^[u] y)) - S.d * weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[u] y)) +
            S.d * (weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[u] y) - (S.d : ℝ) ^ u * weighted_sum_sieve_parameters_and_approximation y)| := by ring_nf
      _ ≤ |weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple (S.primrec_fst_of_tuple^[u] y)) - S.d * weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[u] y)| +
            |(S.d : ℝ) * (weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[u] y) - (S.d : ℝ) ^ u * weighted_sum_sieve_parameters_and_approximation y)| := abs_add_le _ _
      _ ≤ C + S.d * B := by
        rw [abs_mul, abs_of_nonneg hd]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hd)
theorem iterate_asymptotic_bounds (S : graded_system dual_algebraic_closure_Q) {x} (hx : S.strong_nondegeneracy x) (hn : 1 < S.n) (n : σ.I → ℕ)
    (h : σ.ultraproduct_valuation_hierarchy S.d n) : ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
      ∀ᶠ i in σ.U, a * σ.J i ≤ weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[n i] x) ∧ weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[n i] x) ≤ b * σ.J i := by
  obtain ⟨c, C, hc, h_witness_99⟩ := h
  obtain ⟨c', C', hc', iterate_growth⟩ := S.iterate_norm_exponential_growth hx hn
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 iterate_growth
  have hd : 0 < S.d := lt_of_lt_of_le two_pos S.two_le
  have hnN : ∀ᶠ i in σ.U, N ≤ n i := (ultraproduct_valuation_hierarchy.sub_2 ⟨c, C, hc, h_witness_99⟩ hd N).1
  refine ⟨c' / max C 1, max (C' / c) 0, div_pos hc' (lt_of_lt_of_le one_pos (le_max_right _ _)),
    le_max_right _ _, (h_witness_99.and hnN).mono fun i ⟨⟨h1, h2⟩, h3⟩ => ?_⟩
  obtain ⟨h4, h5⟩ := hN (n i) h3
  have hp : (0 : ℝ) < (S.d : ℝ) ^ n i := pow_pos (Nat.cast_pos.2 hd) _
  have hM : (0 : ℝ) < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    calc c' * σ.J i ≤ c' * (max C 1 * (S.d : ℝ) ^ n i) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)) hc'.le
      _ = c' * (S.d : ℝ) ^ n i * max C 1 := by ring
      _ ≤ weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[n i] x) * max C 1 := mul_le_mul_of_nonneg_right h4 hM.le
  · calc weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[n i] x) ≤ C' * (S.d : ℝ) ^ n i := h5
      _ = C' / c * (c * (S.d : ℝ) ^ n i) := by field_simp
      _ ≤ max (C' / c) 0 * σ.J i := by
        apply mul_le_mul (le_max_left _ _) h1 (mul_pos hc hp).le (le_max_right _ _)
theorem shift_measure_invariance (S : graded_system dual_algebraic_closure_Q) {x} (hx : S.strong_nondegeneracy x) (hn : 1 < S.n) (n : σ.I → ℕ) (h : σ.ultraproduct_valuation_hierarchy S.d n) :
    σ.norm_tuple (σ.orbit_action S x n) ≠ 0 ∧ σ.norm_tuple (σ.orbit_action S x n) ≠ ⊤ ∧
      ∀ u : ℕ, (S.d : ℝ≥0∞) ^ u * σ.norm_tuple (σ.orbit_action S x fun i => n i - u) = σ.norm_tuple (σ.orbit_action S x n) := by
  obtain ⟨a, b, ha, hb, hab⟩ := σ.iterate_asymptotic_bounds S hx hn n h
  rw [σ.shift_measure_decomposition]
  refine ⟨?_, ?_, fun u => ?_⟩
  · intro h0
    have := σ.upper_density_comparison (f := σ.J) (g := fun i => weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[n i] x)) (C := 0) ha.le zero_le_one
      (hab.mono fun i hi => by simpa using hi.1)
    rw [h0, σ.upper_density_J_eq_one, mul_zero, mul_one] at this
    exact (ENNReal.ofReal_pos.2 ha).ne' (nonpos_iff_eq_zero.1 this)
  · have := σ.upper_density_comparison (f := fun i => weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[n i] x)) (g := σ.J) (C := 0) zero_le_one hb
      (hab.mono fun i hi => by simpa using hi.2)
    rw [σ.upper_density_J_eq_one, mul_one, ENNReal.ofReal_one, one_mul] at this
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
  · rw [σ.shift_measure_decomposition]
    obtain ⟨B, hB⟩ := iterate_bounded_difference S u
    have hd : 0 < S.d := lt_of_lt_of_le two_pos S.two_le
    have hon : ∀ m : ℕ, S.is_pull_family (S.primrec_fst_of_tuple^[m] x) := by
      intro m
      induction m with
      | zero => exact hx.1
      | succ m hm => rw [Function.iterate_succ_apply']; exact geometric_setup_reduction_valuation_roth.is_pull_family.primrec_fst_of_tuple hm
    have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ i in σ.U, |weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[n i] x) - (S.d : ℝ) ^ u * weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[n i - u] x)| ≤ B :=
      (ultraproduct_valuation_hierarchy.sub_2 h hd u).1.mono fun i hi => by
        have := hB _ (hon (n i - u))
        rwa [← Function.iterate_add_apply, Nat.add_sub_cancel' hi] at this
    have hdu : (0 : ℝ) ≤ (S.d : ℝ) ^ u := pow_nonneg (Nat.cast_nonneg _) _
    have e : ENNReal.ofReal ((S.d : ℝ) ^ u) = (S.d : ℝ≥0∞) ^ u := by
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have h1 := σ.upper_density_comparison (f := fun i => weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[n i] x)) (g := fun i => weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[n i - u] x))
      (C := B) zero_le_one hdu (aeval_homogeneous_scaling_independence_valuation.mono fun i hi => by linarith [(abs_le.1 hi).2])
    have h2 := σ.upper_density_comparison (f := fun i => weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[n i - u] x)) (g := fun i => weighted_sum_sieve_parameters_and_approximation (S.primrec_fst_of_tuple^[n i] x))
      (C := B) hdu zero_le_one (aeval_homogeneous_scaling_independence_valuation.mono fun i hi => by linarith [(abs_le.1 hi).1])
    rw [ENNReal.ofReal_one, one_mul, e] at h1 h2
    exact le_antisymm h2 h1
theorem finrank_bounded_by_minpoly_degree_ultraproduct_valuation_measure (y : ι → dual_algebraic_closure_Q) :
    Module.finrank ℚ (number_field_data.gen y).F ≤ ∏ j, (minpoly ℚ (y j)).natDegree := by
  classical
  have key : ∀ s : Finset ι, Module.finrank ℚ (IntermediateField.adjoin ℚ (y '' s)) ≤
      ∏ j ∈ s, (minpoly ℚ (y j)).natDegree := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot]
      exact le_of_eq Finset.prod_empty.symm
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.coe_insert, Set.image_insert_eq, Set.insert_eq,
        IntermediateField.adjoin_union]
      refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) ih)
      exact IntermediateField.adjoin.finrank (Algebra.IsAlgebraic.isAlgebraic (y a)).isIntegral
  have hu := key Finset.univ
  rw [Finset.coe_univ, Set.image_univ] at hu
  exact hu

theorem limit_of_sum_is_sum_of_limits (f : ι → σ.I → ℝ) (hf : ∀ j, σ.limsup_ratio (f j) = 0) :
    (σ.limsup_ratio fun i => ∑ j, f j i) = 0 := by
  classical
  have key : ∀ s : Finset ι, (σ.limsup_ratio fun i => ∑ j ∈ s, f j i) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [σ.limit_of_eventually_constant] using σ.upper_density_const_zero (c := 0) ENNReal.zero_ne_top
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact le_antisymm ((σ.upper_density_add_le _ _).trans (by rw [hf a, ih, zero_add])) (by simp)
  exact key Finset.univ

theorem measure_monotonicity_subset {ι' : Type} [Fintype ι'] {a : ι → σ.Q} {b : ι' → σ.Q} (ha : a ≠ 0)
    (h : ∀ j, ∃ k, a j = b k) : σ.norm_tuple a ≤ σ.norm_tuple b := by
  have key := σ.valuation_bound_by_minpoly_degree a b ha 1 1 one_ne_zero fun O _ => by
    rw [map_one, one_mul, pow_one, pow_one]
    unfold value_group_of_family
    refine Finset.sup_le fun j _ => ?_
    obtain ⟨k, hk⟩ := h j
    rw [hk]
    exact Finset.le_sup (f := fun k => O.valuation (b k)) (Finset.mem_univ k)
  simpa using key

theorem option_measure_finite (x : ι → σ.Q) (h : ∀ j, σ.norm_tuple ![1, x j] ≠ ⊤) :
    σ.norm_tuple (fun o : Option ι => o.elim 1 x) ≠ ⊤ := by
  classical
  have key : ∀ s : Finset ι,
      σ.norm_tuple (fun o : Option ι => o.elim 1 fun j => if j ∈ s then x j else 1) ≠ ⊤ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : (fun o : Option ι => o.elim 1 fun j => if j ∈ (∅ : Finset ι) then x j else 1) = fun _ => 1 := by
        funext o
        cases o <;> simp
      rw [h1, σ.constant_zero_ultraproduct_valuation_measure]
      exact ENNReal.zero_ne_top
    | @insert a s ha ih =>
      have hz : (fun o : Option ι => o.elim 1 fun j => if j ∈ s then x j else 1) ≠ 0 := fun h0 => by
        simpa using congrFun h0 none
      have ratio_le_sum_cross : (![1, x a] : Fin 2 → σ.Q) ≠ 0 := fun h0 => by
        simpa using congrFun h0 0
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ih, h a⟩) ?_
      rw [← σ.product_additive hz ratio_le_sum_cross]
      refine σ.measure_monotonicity_subset (fun h0 => by simpa using congrFun h0 none) ?_
      rintro (_ | j)
      · exact ⟨(none, 0), by simp⟩
      · by_cases hj : j = a
        · subst hj
          exact ⟨(none, 1), by simp⟩
        · by_cases hs : j ∈ s
          · exact ⟨(some j, 0), by simp [hj, hs]⟩
          · exact ⟨(none, 0), by simp [hj, hs]⟩
  simpa using key Finset.univ

theorem algebraic_integers_properties (x : ι → σ.Q) (h : ∀ j, σ.choice_admissibility (x j)) : (∃ d, ∀ᶠ i in σ.U,
    Module.finrank ℚ (number_field_data.gen fun j => σ.rep (x j) i).F = d) ∧ (σ.limsup_ratio fun i => ∑ j, conductor_measure (σ.rep (x j) i)) = 0 ∧
    (σ.limsup_ratio fun i => Real.log |(NumberField.discr (number_field_data.gen fun j => σ.rep (x j) i).F : ℝ)|) = 0 ∧ σ.norm_tuple x ≠ ⊤ := by
  have h_diff_det_hyp : (σ.limsup_ratio fun i => ∑ j, conductor_measure (σ.rep (x j) i)) = 0 :=
    σ.limit_of_sum_is_sum_of_limits (fun j i => conductor_measure (σ.rep (x j) i)) fun j => (h j).2.1
  obtain ⟨d, hd⟩ : ∃ d, ∀ᶠ i in σ.U, Module.finrank ℚ (number_field_data.gen fun j => σ.rep (x j) i).F = d := by
    choose D hD using fun j => (h j).1
    have hB : ∀ᶠ i in σ.U, ∃ a : Fin (∏ j, D j + 1),
        Module.finrank ℚ (number_field_data.gen fun j => σ.rep (x j) i).F = a := by
      filter_upwards [Filter.eventually_all.2 hD] with i hi
      refine ⟨⟨_, Nat.lt_succ_of_le ((finrank_bounded_by_minpoly_degree_ultraproduct_valuation_measure _).trans ?_)⟩, rfl⟩
      exact Finset.prod_le_prod fun j _ => hi j
    obtain ⟨a, ha⟩ := Ultrafilter.eventually_exists_iff.1 hB
    exact ⟨a, ha⟩
  refine ⟨⟨d, hd⟩, h_diff_det_hyp, ?_, ?_⟩
  · have key := σ.upper_density_comparison (f := fun i => Real.log |(NumberField.discr (number_field_data.gen fun j => σ.rep (x j) i).F : ℝ)|)
      (g := fun i => ∑ j, conductor_measure (σ.rep (x j) i)) (p := 1) (q := (d : ℝ) ^ 3) (C := 0) zero_le_one
      (by positivity) (by
        filter_upwards [hd] with i hi
        have hle := discriminant_bound_via_generator fun j => σ.rep (x j) i
        rw [hi] at hle
        linarith)
    rw [h_diff_det_hyp, mul_zero, ENNReal.ofReal_one, one_mul] at key
    exact le_antisymm key (by simp)
  · by_cases hx : x = 0
    · rw [hx, show (0 : ι → σ.Q) = fun _ => 0 from rfl, σ.constant_zero_ultraproduct_valuation_measure]
      exact ENNReal.zero_ne_top
    · exact ne_top_of_le_ne_top (σ.option_measure_finite x fun j => (h j).2.2)
        (σ.measure_monotonicity_subset hx fun j => ⟨some j, rfl⟩)
theorem minpoly_degree_bound_compositum {x y z : dual_algebraic_closure_Q} (hz : z ∈ ℚ⟮x⟯ ⊔ ℚ⟮y⟯) :
    (minpoly ℚ z).natDegree ≤ (minpoly ℚ x).natDegree * (minpoly ℚ y).natDegree := by
  have hx : IsIntegral ℚ x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hy : IsIntegral ℚ y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have := adjoin.finiteDimensional hx
  have := adjoin.finiteDimensional hy
  calc (minpoly ℚ z).natDegree = (minpoly ℚ (⟨z, hz⟩ : ↥(ℚ⟮x⟯ ⊔ ℚ⟮y⟯))).natDegree := by
        rw [IntermediateField.minpoly_eq]
    _ ≤ Module.finrank ℚ ↥(ℚ⟮x⟯ ⊔ ℚ⟮y⟯) := minpoly.natDegree_le _
    _ ≤ Module.finrank ℚ ℚ⟮x⟯ * Module.finrank ℚ ℚ⟮y⟯ := finrank_sup_le _ _
    _ = _ := by rw [adjoin.finrank hx, adjoin.finrank hy]

theorem max_one_product_bound {M : Type} [CommMonoid M] [LinearOrder M] [IsOrderedMonoid M]
    {x y s : M} (h1 : 1 ≤ s) (hx : x ≤ s) (hy : y ≤ s) (hxy : x * y ≤ s) : max 1 x * max 1 y ≤ s := by
  rcases le_total 1 x with h | h <;> rcases le_total 1 y with h' | h'
  · rwa [max_eq_right h, max_eq_right h']
  · rwa [max_eq_right h, max_eq_left h', mul_one]
  · rwa [max_eq_left h, max_eq_right h', one_mul]
  · rwa [max_eq_left h, max_eq_left h', one_mul]

theorem valuation_subring_measure_bound {a b c g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over dual_algebraic_closure_Q O →
      O.valuation g * max 1 (O.valuation c) ≤ max 1 (O.valuation a) * max 1 (O.valuation b)) :
    σ.norm_tuple ![1, c] ≤ σ.norm_tuple ![1, a] + σ.norm_tuple ![1, b] := by
  have kernel_nonzero : ∀ t : σ.Q, (![1, t] : Fin 2 → σ.Q) ≠ 0 := fun t ht => by
    simpa using congr_fun ht 0
  rw [← σ.product_additive (kernel_nonzero a) (kernel_nonzero b)]
  have key := σ.valuation_bound_by_minpoly_degree ![1, c] (fun p : Fin 2 × Fin 2 => ![1, a] p.1 * ![1, b] p.2) (kernel_nonzero c) 1 1 hg
    (fun O hO => by
      have ratio_le_sum_cross : ∀ t : σ.Q, value_group_of_family O ![1, t] = max 1 (O.valuation t) := fun t => by
        simp [value_group_of_family, Fin.univ_succ]
      have hle : ∀ p : Fin 2 × Fin 2, O.valuation (![1, a] p.1 * ![1, b] p.2) ≤
          value_group_of_family O fun p : Fin 2 × Fin 2 => ![1, a] p.1 * ![1, b] p.2 := fun p =>
        Finset.le_sup (f := fun p : Fin 2 × Fin 2 => O.valuation (![1, a] p.1 * ![1, b] p.2))
          (Finset.mem_univ p)
      rw [pow_one, pow_one, ratio_le_sum_cross]
      refine (h O hO).trans (max_one_product_bound ?_ ?_ ?_ ?_)
      · simpa using hle (0, 0)
      · simpa using hle (1, 0)
      · simpa using hle (0, 1)
      · simpa using hle (1, 1))
  simpa using key

theorem algebra_map_preserves_valuation (c : dual_algebraic_closure_Q) : σ.choice_admissibility (algebraMap dual_algebraic_closure_Q σ.Q c) := by
  have hrep : ∀ᶠ i in σ.U, σ.rep (algebraMap dual_algebraic_closure_Q σ.Q c) i = c :=
    (σ.rep_ring_hom_properties 0 0 c 0).mono fun i h => h.2.2.2.2.1
  refine ⟨⟨(minpoly ℚ c).natDegree, hrep.mono fun i hi => by rw [hi]⟩, ?_, ?_⟩
  · have hle := σ.upper_density_comparison (f := fun i => conductor_measure (σ.rep (algebraMap dual_algebraic_closure_Q σ.Q c) i)) (g := fun _ => 0)
      (p := 1) (q := 1) (C := conductor_measure c) zero_le_one zero_le_one (hrep.mono fun i hi => by simp [hi])
    have h0 : σ.limsup_ratio (fun _ => (0 : ℝ)) = 0 := by
      rw [limit_of_eventually_constant]; exact σ.upper_density_const_zero ENNReal.ofReal_ne_top
    simp only [ENNReal.ofReal_one, one_mul, h0] at hle
    exact le_antisymm hle zero_le
  · have key := σ.valuation_bound_by_minpoly_degree ![1, algebraMap dual_algebraic_closure_Q σ.Q c] (fun _ : Fin 1 => (1 : σ.Q))
      (fun h => by simpa using congr_fun h 0) 1 1 one_ne_zero (fun O hO => by
        have hc : O.valuation (algebraMap dual_algebraic_closure_Q σ.Q c) ≤ 1 := O.valuation_le_one ⟨_, hO c⟩
        simp [value_group_of_family, Fin.univ_succ, hc])
    rw [σ.constant_zero_ultraproduct_valuation_measure] at key
    exact ne_top_of_le_ne_top ENNReal.zero_ne_top (by simpa using key)

theorem valuation_triangle_inequality_ultraproduct_valuation_measure {a b c : σ.Q} (ha : σ.choice_admissibility a) (hb : σ.choice_admissibility b)
    (hc : ∀ᶠ i in σ.U, ∀ E : Subfield dual_algebraic_closure_Q, σ.rep a i ∈ E → σ.rep b i ∈ E → σ.rep c i ∈ E)
    (hg : σ.norm_tuple ![1, c] ≤ σ.norm_tuple ![1, a] + σ.norm_tuple ![1, b]) : σ.choice_admissibility c := by
  obtain ⟨⟨D, hD⟩, hra, hga⟩ := ha
  obtain ⟨⟨D', hD'⟩, computable_bound_existence_established, hgb⟩ := hb
  refine ⟨⟨D * D', ?_⟩, ?_, ?_⟩
  · filter_upwards [hc, hD, hD'] with i hi h1 h2
    refine (minpoly_degree_bound_compositum ?_).trans (Nat.mul_le_mul h1 h2)
    exact hi (ℚ⟮σ.rep a i⟯ ⊔ ℚ⟮σ.rep b i⟯).toSubfield
      ((le_sup_left : ℚ⟮σ.rep a i⟯ ≤ _) (mem_adjoin_simple_self ℚ _))
      ((le_sup_right : ℚ⟮σ.rep b i⟯ ≤ _) (mem_adjoin_simple_self ℚ _))
  · have hle := σ.upper_density_comparison (f := fun i => conductor_measure (σ.rep c i)) (g := fun i => conductor_measure (σ.rep a i) + conductor_measure (σ.rep b i))
      (p := 1) (q := 1) (C := 0) zero_le_one zero_le_one (hc.mono fun i hi => by
        have := height_subfield_membership_bound ![σ.rep a i, σ.rep b i] (a := σ.rep c i) fun E hE => hi E (hE 0) (hE 1)
        simpa [Fin.sum_univ_two] using this)
    simp only [ENNReal.ofReal_one, one_mul] at hle
    have := hle.trans (σ.upper_density_add_le _ _)
    unfold abs_val at hra computable_bound_existence_established ⊢
    rw [hra, computable_bound_existence_established, add_zero] at this
    exact le_antisymm this zero_le
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hga, hgb⟩) hg

theorem exists_nnreal_scaled_below : ∃ E : IntermediateField dual_algebraic_closure_Q σ.Q, ∀ a, a ∈ E ↔ σ.choice_admissibility a := by
  refine ⟨{ carrier := {a | σ.choice_admissibility a}
            mul_mem' := fun {a b} ha hb => σ.valuation_triangle_inequality_ultraproduct_valuation_measure ha hb
              ((σ.rep_ring_hom_properties a b 0 0).mono fun i hi E h1 h2 => by rw [hi.2.1]; exact mul_mem h1 h2)
              (σ.valuation_subring_measure_bound one_ne_zero fun O _ => by
                rw [map_one, one_mul, O.valuation.map_mul]
                exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _))
                  (mul_le_mul' (le_max_right _ _) (le_max_right _ _)))
            one_mem' := by simpa using σ.algebra_map_preserves_valuation 1
            add_mem' := fun {a b} ha hb => σ.valuation_triangle_inequality_ultraproduct_valuation_measure ha hb
              ((σ.rep_ring_hom_properties a b 0 0).mono fun i hi E h1 h2 => by rw [hi.1]; exact add_mem h1 h2)
              (σ.valuation_subring_measure_bound one_ne_zero fun O _ => by
                rw [map_one, one_mul]
                refine max_le (one_le_mul (le_max_left _ _) (le_max_left _ _))
                  ((O.valuation.map_add a b).trans (max_le ?_ ?_))
                · exact le_mul_of_le_of_one_le (le_max_right _ _) (le_max_left _ _)
                · exact le_mul_of_one_le_of_le (le_max_left _ _) (le_max_right _ _))
            zero_mem' := by simpa using σ.algebra_map_preserves_valuation 0
            algebraMap_mem' := σ.algebra_map_preserves_valuation
            inv_mem' := fun a ha => by
              by_cases h0 : a = 0
              · simpa [h0] using σ.algebra_map_preserves_valuation 0
              refine σ.valuation_triangle_inequality_ultraproduct_valuation_measure (b := a) ha ha
                ((σ.rep_ring_hom_properties a a 0 0).mono fun i hi E h1 _ => by rw [hi.2.2.1]; exact inv_mem h1)
                (σ.valuation_subring_measure_bound h0 fun O _ => ?_)
              have ratio_le_sum_cross : O.valuation a ≠ 0 := by simpa using h0
              rw [mul_max, mul_one, map_inv₀, mul_inv_cancel₀ ratio_le_sum_cross, max_comm]
              exact le_mul_of_le_of_one_le (le_refl _) (le_max_left _ _) }, fun _ => Iff.rfl⟩
theorem monic_poly_gauge_bound {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {χ : Polynomial Ω}
    (hm : χ.Monic) {a : Ω} (h : χ.eval a = 0) :
    value_group_of_family O ![1, a] ≤ value_group_of_family O fun k : Fin (χ.natDegree + 1) => χ.coeff k := by
  set M := value_group_of_family O fun k : Fin (χ.natDegree + 1) => χ.coeff k
  have hc : ∀ k, k ≤ χ.natDegree → O.valuation (χ.coeff k) ≤ M := fun k hk =>
    Finset.le_sup (f := fun k : Fin (χ.natDegree + 1) => O.valuation (χ.coeff k)) (Finset.mem_univ ⟨k, by omega⟩)
  have h1 : 1 ≤ M := by simpa [hm.coeff_natDegree] using hc _ le_rfl
  have ha : O.valuation a ≤ M := by
    by_contra hlt
    push Not at hlt
    have ha0 : O.valuation a ≠ 0 := (lt_of_lt_of_le zero_lt_one (h1.trans hlt.le)).ne'
    have hn : χ.natDegree ≠ 0 := by
      intro h0
      rw [hm.natDegree_eq_zero] at h0
      simp [h0] at h
    obtain ⟨n, hn'⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    have hlead : χ.coeff (n + 1) = 1 := hn' ▸ hm.coeff_natDegree
    rw [Polynomial.eval_eq_sum_range, hn', Finset.sum_range_succ, hlead, one_mul, add_eq_zero_iff_eq_neg] at h
    have hlt' : O.valuation (∑ i ∈ Finset.range (n + 1), χ.coeff i * a ^ i) < O.valuation (a ^ (n + 1)) := by
      refine Valuation.map_sum_lt _ (by simpa using ha0) fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [map_mul, map_pow, map_pow, pow_succ]
      calc O.valuation (χ.coeff i) * O.valuation a ^ i ≤ M * O.valuation a ^ n :=
            mul_le_mul' (hc i (by omega)) (pow_le_pow_right₀ (h1.trans hlt.le) (by omega))
        _ < O.valuation a ^ n * O.valuation a := by
            rw [mul_comm]; exact mul_lt_mul_of_pos_left hlt (pow_pos (zero_lt_iff.2 ha0) n)
    rw [h, Valuation.map_neg] at hlt'
    exact lt_irrefl _ hlt'
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · simpa using h1
  · simpa using ha

theorem minpoly_degree_bound_over_intermediate_field (F : IntermediateField ℚ dual_algebraic_closure_Q) [FiniteDimensional ℚ F]
    {p : Polynomial dual_algebraic_closure_Q} (hp : p ≠ 0) (hc : ∀ k, p.coeff k ∈ F) {x : dual_algebraic_closure_Q} (hx : p.eval x = 0) :
    (minpoly ℚ x).natDegree ≤ p.natDegree * Module.finrank ℚ F := by
  obtain ⟨q, hq⟩ : p ∈ Polynomial.lifts (algebraMap F dual_algebraic_closure_Q) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hc k⟩, rfl⟩
  replace hq : q.map (algebraMap F dual_algebraic_closure_Q) = p := hq
  have zero_character_bounded_denominator : q ≠ 0 := by rintro rfl; exact hp (by simpa using hq.symm)
  have q_pair : Polynomial.aeval x q = 0 := by rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq, hx]
  have hint : IsIntegral F x := IsAlgebraic.isIntegral ⟨q, zero_character_bounded_denominator, q_pair⟩
  have total_coeff_degree : (minpoly F x).natDegree ≤ p.natDegree := by
    rw [← hq, Polynomial.natDegree_map]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd F x q_pair) zero_character_bounded_denominator
  have : FiniteDimensional F F⟮x⟯ := IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional ℚ F⟮x⟯ := FiniteDimensional.trans ℚ F F⟮x⟯
  have h1 := minpoly.natDegree_le (A := ℚ) (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : F⟮x⟯)
  rw [← Module.finrank_mul_finrank ℚ F F⟮x⟯, IntermediateField.adjoin.finrank hint] at h1
  have h2 : minpoly ℚ x = minpoly ℚ (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : F⟮x⟯) := by
    convert (minpoly.algebraMap_eq (A := ℚ) (algebraMap F⟮x⟯ dual_algebraic_closure_Q).injective
      ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩) using 2
    rfl
  rw [h2]
  calc _ ≤ _ := h1
    _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ total_coeff_degree

theorem valuation_from_adjoin (s : Set σ.Q) (hs : ∀ b ∈ s, σ.choice_admissibility b) {a : σ.Q} (ha : IsAlgebraic (adjoin dual_algebraic_closure_Q s) a)
    (h : σ.abs_val a = 0) : σ.choice_admissibility a := by
  obtain ⟨E, hE⟩ := σ.exists_nnreal_scaled_below
  have h_witness_3 : adjoin dual_algebraic_closure_Q s ≤ E := IntermediateField.adjoin_le_iff.2 fun b hb => (hE b).2 (hs b hb)
  set χ : Polynomial σ.Q := (minpoly (adjoin dual_algebraic_closure_Q s) a).map (algebraMap (adjoin dual_algebraic_closure_Q s) σ.Q) with hχ
  have hm : χ.Monic := (minpoly.monic ha.isIntegral).map _
  have bounded_integral_power_and_root : χ.eval a = 0 := by rw [hχ, Polynomial.eval_map_algebraMap, minpoly.aeval]
  have h_deg : ∀ n, χ.coeff n ∈ adjoin dual_algebraic_closure_Q s := fun n => by
    rw [hχ, Polynomial.coeff_map]
    exact SetLike.coe_mem _
  have h_j_bound_4 : ∀ k : Fin (χ.natDegree + 1), σ.choice_admissibility (χ.coeff k) := fun k => (hE _).1 (h_witness_3 (h_deg k))
  obtain ⟨⟨d, hd⟩, -, -, hfin⟩ := σ.algebraic_integers_properties (fun k : Fin (χ.natDegree + 1) => χ.coeff k) h_j_bound_4
  refine ⟨⟨χ.natDegree * d, ?_⟩, h, ?_⟩
  · obtain ⟨P, hP, hPe⟩ := σ.rep_polynomial_degree_coeff χ
    have hn : χ.natDegree ≠ 0 := by
      intro h0
      rw [hm.natDegree_eq_zero] at h0
      simp [h0] at bounded_integral_power_and_root
    filter_upwards [hP, hd, hPe a, σ.rep_ring_hom_properties 0 0 0 0] with i hPi hdi explicit_5x5_matrix h0
    have kernel_nonzero : P i ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
    have := (number_field_data.gen fun k : Fin (χ.natDegree + 1) => σ.rep (χ.coeff k) i).fin
    refine (minpoly_degree_bound_over_intermediate_field
      (number_field_data.gen fun k : Fin (χ.natDegree + 1) => σ.rep (χ.coeff k) i).F kernel_nonzero (fun k => ?_) ?_).trans
      (by rw [hPi.1, hdi])
    · rcases hPi.2 k with ⟨hk, -⟩ | ⟨hk, hk'⟩
      · rw [hk]
        exact zero_mem _
      · rw [hk']
        have := Polynomial.le_natDegree_of_mem_supp k hk
        exact number_field_data.mem_3 (fun j : Fin (χ.natDegree + 1) => σ.rep (χ.coeff j) i) ⟨k, by omega⟩
    · rw [← explicit_5x5_matrix.1, bounded_integral_power_and_root]
      exact h0.2.2.2.2.2.2 rfl
  · have := σ.valuation_bound_by_minpoly_degree ![1, a] (fun k : Fin (χ.natDegree + 1) => χ.coeff k) (by simp) 1 1 one_ne_zero
      fun O _ => by simpa using monic_poly_gauge_bound O hm bounded_integral_power_and_root
    simp only [Nat.cast_one, one_mul] at this
    exact ne_top_of_le_ne_top hfin this
theorem minpoly_degree_bound_from_polynomial {D : ℕ} (K : IntermediateField ℚ dual_algebraic_closure_Q) [FiniteDimensional ℚ K]
    (c : ℕ → dual_algebraic_closure_Q) (hc : ∀ n ≤ D, c n ∈ K) (h0 : ∃ n ≤ D, c n ≠ 0) {x : dual_algebraic_closure_Q}
    (hx : ∑ n ∈ Finset.range (D + 1), c n * x ^ n = 0) :
    (minpoly ℚ x).natDegree ≤ D * Module.finrank ℚ K := by
  classical
  set c' : ℕ → K := fun n => if h : n ≤ D then ⟨c n, hc n h⟩ else 0 with hc'
  set q : Polynomial K := ∑ n ∈ Finset.range (D + 1), Polynomial.C (c' n) * Polynomial.X ^ n with hq
  have hcoeff : ∀ m, q.coeff m = if m ∈ Finset.range (D + 1) then c' m else 0 := by
    intro m
    simp only [hq, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  obtain ⟨n₀, hn₀, h0_witness⟩ := h0
  have zero_character_bounded_denominator : q ≠ 0 := by
    intro h
    have := hcoeff n₀
    rw [h, Polynomial.coeff_zero] at this
    have h' := congrArg (fun y : K => (y : dual_algebraic_closure_Q)) this
    exact h0_witness (by simpa [hc', hn₀, Nat.lt_succ_of_le hn₀] using h'.symm)
  have q_pair : Polynomial.aeval x q = 0 := by
    rw [← hx, hq, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have h_n_le_d : n ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    simp [hc', h_n_le_d]
  have hq_remaining : q.natDegree ≤ D :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have hint : IsIntegral K x := (show IsAlgebraic K x from ⟨q, zero_character_bounded_denominator, q_pair⟩).isIntegral
  have hK : (minpoly K x).natDegree ≤ D := by
    have := minpoly.degree_le_of_ne_zero K x zero_character_bounded_denominator q_pair
    exact (Polynomial.natDegree_le_natDegree this).trans hq_remaining
  set L : IntermediateField ℚ dual_algebraic_closure_Q := (IntermediateField.adjoin K {x}).restrictScalars ℚ
  have hxL : x ∈ L := (IntermediateField.mem_restrictScalars ℚ).2 (IntermediateField.mem_adjoin_simple_self K x)
  have hL : Module.finrank ℚ L = Module.finrank ℚ K * Module.finrank K (IntermediateField.adjoin K {x}) :=
    (Module.finrank_mul_finrank ℚ K (IntermediateField.adjoin K {x})).symm
  have finite_dim_q : FiniteDimensional ℚ L := by
    refine Module.finite_of_finrank_pos ?_
    rw [hL, IntermediateField.adjoin.finrank hint]
    exact Nat.mul_pos Module.finrank_pos (minpoly.natDegree_pos hint)
  have exists_orthogonal_nilpotent_element := minpoly.natDegree_le (A := ℚ) (⟨x, hxL⟩ : L)
  rw [IntermediateField.minpoly_eq] at exists_orthogonal_nilpotent_element
  calc (minpoly ℚ x).natDegree ≤ Module.finrank ℚ L := exists_orthogonal_nilpotent_element
    _ = Module.finrank ℚ K * (minpoly K x).natDegree := by rw [hL, IntermediateField.adjoin.finrank hint]
    _ ≤ Module.finrank ℚ K * D := Nat.mul_le_mul_left _ hK
    _ = D * Module.finrank ℚ K := Nat.mul_comm _ _
theorem valuation_degree_bound_ultraproduct_valuation_measure {D : ℕ} (K : IntermediateField ℚ dual_algebraic_closure_Q) [FiniteDimensional ℚ K] (χ : Polynomial σ.Q) (h0 : χ ≠ 0)
    (hc : ∀ n, ∀ᶠ i in σ.U, σ.rep (χ.coeff n) i ∈ K) (hD : χ.natDegree ≤ D) {a : σ.Q} (h : χ.eval a = 0) :
    σ.bounded_degree_ultraproduct_valuation_measure a (D * Module.finrank ℚ K) := by
  classical
  have hrep : ∀ b : σ.Q, ((σ.rep b : σ.I → dual_algebraic_closure_Q) : σ.Q) = b := fun b => Quotient.out_eq b
  have hK : ∀ᶠ i in σ.U, ∀ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) i ∈ K :=
    (Filter.eventually_all_finset _).2 fun n _ => hc n
  have hlead : ∀ᶠ i in σ.U, σ.rep (χ.coeff χ.natDegree) i ≠ 0 := by
    refine Ultrafilter.eventually_not.2 fun hz => ?_
    apply Polynomial.leadingCoeff_ne_zero.2 h0
    rw [Polynomial.leadingCoeff, ← hrep (χ.coeff χ.natDegree)]
    exact Filter.Germ.coe_eq.2 hz
  have hsum : ((fun i => ∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) i * σ.rep a i ^ n :
      σ.I → dual_algebraic_closure_Q) : σ.Q) = ((0 : σ.I → dual_algebraic_closure_Q) : σ.Q) := by
    have e : (fun i => ∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) i * σ.rep a i ^ n) =
        ∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) * σ.rep a ^ n := by
      ext i
      simp [Finset.sum_apply]
    have h2 : ((∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) * σ.rep a ^ n : σ.I → dual_algebraic_closure_Q) : σ.Q) =
        ∑ n ∈ Finset.range (D + 1), ((σ.rep (χ.coeff n) * σ.rep a ^ n : σ.I → dual_algebraic_closure_Q) : σ.Q) :=
      map_sum (Filter.Germ.coeRingHom (σ.U : Filter σ.I)) _ _
    rw [e, h2]
    simp only [Filter.Germ.coe_mul, Filter.Germ.coe_pow, hrep]
    rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hD), h]
    rfl
  filter_upwards [hK, hlead, Filter.Germ.coe_eq.1 hsum] with i mem_range_fn hli explicit_5x5_matrix
  refine minpoly_degree_bound_from_polynomial K (fun n => σ.rep (χ.coeff n) i)
    (fun n hn => mem_range_fn n (Finset.mem_range.2 (Nat.lt_succ_of_le hn))) ⟨_, hD, hli⟩ explicit_5x5_matrix

end ultrafilter_limit_structure_reduction_valuation_roth

end
end reduction_valuation_roth
