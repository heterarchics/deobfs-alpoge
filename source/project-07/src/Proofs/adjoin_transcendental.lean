module
public import Proofs.witt_kahler_derivation
public import Proofs.valuation_integral_closure
public import Mathlib.RingTheory.Polynomial.Content

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open Module Polynomial IntermediateField

namespace integral_basis_kaehler_conjunction
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aeval_t_in_adjoin_t (t : K) (p : k[X]) : aeval t p ∈ k⟮t⟯ :=
  algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)

theorem adjoin_inv_eq_adjoin_kaehler_differential_adjoin (t : K) : k⟮t⁻¹⟯ = k⟮t⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self k t)
  · rw [adjoin_simple_le_iff]; simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)

theorem aeval_inv_in_adjoin (t : K) (p : k[X]) : aeval t⁻¹ p ∈ k⟮t⟯ := by
  rw [← adjoin_inv_eq_adjoin_kaehler_differential_adjoin]; exact aeval_t_in_adjoin_t _ _

theorem transcendental_inv_rational_function_field_basics {t : K} (ht : Transcendental k t) : Transcendental k t⁻¹ := fun h =>
  ht (by simpa using h.inv)

theorem transcendental_ne_zero_rational_function_field_basics {t : K} (ht : Transcendental k t) : t ≠ 0 := fun h =>
  ht (h ▸ isAlgebraic_zero)

theorem reflect_eval_inverse {t : K} (ht : t ≠ 0) {p : k[X]} {N : ℕ} (h : p.natDegree ≤ N) :
    aeval t⁻¹ (reflect N p) * t ^ N = aeval t p := by
  let _ := invertibleOfNonzero ht
  rw [aeval_def, aeval_def, ← invOf_eq_inv]
  exact eval₂_reflect_mul_pow _ _ _ _ h

theorem trace_dual_basis_product (𝓑 : witt_polynomial_data k K) (r : k⟮𝓑.t⟯) (a : Fin (𝓑.m + 1) → k⟮𝓑.t⟯) (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K
      (algebraMap k⟮𝓑.t⟯ K r * 𝓑.dual l * ∑ b, algebraMap k⟮𝓑.t⟯ K (a b) * 𝓑.ω b) = r * a l := by
  have h : ∀ b, algebraMap k⟮𝓑.t⟯ K r * 𝓑.dual l * (algebraMap k⟮𝓑.t⟯ K (a b) * 𝓑.ω b) =
      (r * a b) • (𝓑.ω b * 𝓑.dual l) := fun b => by rw [Algebra.smul_def, map_mul]; ring
  simp_rw [Finset.mul_sum, h, map_sum, LinearMap.map_smul, 𝓑.dual_basis_trace_identity, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem proj_eq_equiv_apply (𝓑 : witt_polynomial_data k K) {c c' : Fin (𝓑.m + 1) → K} (hc : ∀ b, c b ∈ k⟮𝓑.t⟯)
    (hc' : ∀ b, c' b ∈ k⟮𝓑.t⟯) (h : ∑ b, c b * 𝓑.ω b = ∑ b, c' b * 𝓑.ω b) (l : Fin (𝓑.m + 1)) : c l = c' l := by
  have h1 := trace_dual_basis_product 𝓑 1 (fun b => ⟨c b, hc b⟩) l
  have h2 := trace_dual_basis_product 𝓑 1 (fun b => ⟨c' b, hc' b⟩) l
  simp only [map_one, one_mul, IntermediateField.algebraMap_apply] at h1 h2
  rw [h] at h1
  exact congrArg Subtype.val (h1.symm.trans h2)


theorem integral_basis_decomposition_rational_function_field_basics [CharZero k] (rank_bound_inequality : kaehler_trace_equivalence_heights_valuations_kahler) (𝓑 : witt_polynomial_data k K)
    (hfin : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (hinf : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) : 𝓑.basis_twist_valuation_condition := by
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have height_of_finite_family_nonneg := transcendental_ne_zero_rational_function_field_basics 𝓑.transcendental
  rintro ⟨l, j⟩
  have hj : (j : ℕ) + 2 ≤ 𝓑.d l := by have := j.2; omega
  unfold kaehler_differential_condition_heights_valuations_kahler kaehler_differential_submodule_heights_valuations_kahler
  simp only [Submodule.mem_iInf]
  intro O hO
  rcases O.mem_or_inv_mem 𝓑.t with ht | ht
  · refine (rank_bound_inequality k K 𝓑.t _ 𝓑.transcendental inferInstance).2 ?_ O hO ht
    intro f hf
    obtain ⟨c, rfl⟩ := hfin f hf
    have key := trace_dual_basis_product 𝓑 ⟨𝓑.t ^ (j : ℕ), pow_mem (mem_adjoin_simple_self k _) _⟩
      (fun b => ⟨aeval 𝓑.t (c b), aeval_t_in_adjoin_t _ _⟩) l
    simp only [IntermediateField.algebraMap_apply] at key
    rw [witt_polynomial_data.s, key]
    simp only [MulMemClass.coe_mul]
    rw [← aeval_X_pow (R := k), ← map_mul]
    exact aeval_mem_adjoin_singleton k _
  · have opaque_proposition_forwarding := rank_bound_inequality k K 𝓑.t⁻¹ (-𝓑.t ^ 2 * 𝓑.s ⟨l, j⟩) (transcendental_inv_rational_function_field_basics 𝓑.transcendental)
    rw [adjoin_inv_eq_adjoin_kaehler_differential_adjoin] at opaque_proposition_forwarding
    have group_convolution_form : (-𝓑.t ^ 2 * 𝓑.s ⟨l, j⟩) • KaehlerDifferential.D k K 𝓑.t⁻¹ =
        𝓑.s ⟨l, j⟩ • KaehlerDifferential.D k K 𝓑.t := by
      rw [Derivation.leibniz_inv, smul_smul]
      congr 1
      field_simp
    rw [← group_convolution_form]
    refine (opaque_proposition_forwarding inferInstance).2 ?_ O hO ht
    intro f hf
    obtain ⟨c, rfl⟩ := hinf f hf
    have key := trace_dual_basis_product 𝓑 ⟨-𝓑.t ^ ((j : ℕ) + 2), neg_mem (pow_mem (mem_adjoin_simple_self k _) _)⟩
      (fun b => ⟨aeval 𝓑.t⁻¹ (c b) / 𝓑.t ^ 𝓑.d b,
        div_mem (aeval_inv_in_adjoin _ _) (pow_mem (mem_adjoin_simple_self k _) _)⟩) l
    simp only [IntermediateField.algebraMap_apply] at key
    have hsum : ∑ b, aeval 𝓑.t⁻¹ (c b) * (𝓑.ω b / 𝓑.t ^ 𝓑.d b) =
        ∑ b, aeval 𝓑.t⁻¹ (c b) / 𝓑.t ^ 𝓑.d b * 𝓑.ω b :=
      Finset.sum_congr rfl fun b _ => by ring
    have hs : -𝓑.t ^ 2 * 𝓑.s ⟨l, j⟩ = -𝓑.t ^ ((j : ℕ) + 2) * 𝓑.dual l := by
      rw [witt_polynomial_data.s]; ring
    rw [hsum, hs, key]
    obtain ⟨e, he⟩ : ∃ e, 𝓑.d l = e + ((j : ℕ) + 2) := ⟨_, (Nat.sub_add_cancel hj).symm⟩
    have complex_sign_to_zmod2 : ((⟨-𝓑.t ^ ((j : ℕ) + 2), neg_mem (pow_mem (mem_adjoin_simple_self k _) _)⟩ : k⟮𝓑.t⟯) *
        ⟨aeval 𝓑.t⁻¹ (c l) / 𝓑.t ^ 𝓑.d l,
          div_mem (aeval_inv_in_adjoin _ _) (pow_mem (mem_adjoin_simple_self k _) _)⟩ : k⟮𝓑.t⟯) =
        (aeval 𝓑.t⁻¹ (-c l * X ^ e) : K) := by
      simp only [MulMemClass.coe_mul, map_mul, map_neg, aeval_X_pow, he, pow_add, inv_pow]
      field_simp
    rw [complex_sign_to_zmod2]
    exact aeval_mem_adjoin_singleton k _

theorem different_exponent_formula [CharZero k] (rank_bound_inequality : kaehler_trace_equivalence_heights_valuations_kahler) (formally_smooth : basis_properties_conjecture) (𝓑 : witt_polynomial_data k K)
    (hfin : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (hinf : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) :
    kaehler_differential_rank k K = ∑ l, (𝓑.d l - 1) := by
  rw [(formally_smooth k K 𝓑).2.2.2.1 (integral_basis_decomposition_rational_function_field_basics rank_bound_inequality 𝓑 hfin hinf)]
  simp [witt_polynomial_data.witt_polynomial_data_index_type, Fintype.card_sigma]

theorem integral_linear_combination_rational_function_field_basics (u : K) {m : ℕ} (b : Fin (m + 1) → K) (h0 : b 0 = 1)
    (hmul : ∀ l l', ∃ c : Fin (m + 1) → k[X], b l * b l' = ∑ a, aeval u (c a) * b a) (c : Fin (m + 1) → k[X]) :
    IsIntegral (Algebra.adjoin k {u}) (∑ l, aeval u (c l) * b l) := by
  let N : Submodule (Algebra.adjoin k {u}) K := Submodule.span _ (Set.range b)
  have hmem : ∀ c : Fin (m + 1) → k[X], ∑ l, aeval u (c l) * b l ∈ N := fun c =>
    Submodule.sum_mem _ fun l _ => by
      have := N.smul_mem (⟨aeval u (c l), aeval_mem_adjoin_singleton k u⟩ : Algebra.adjoin k {u})
        (Submodule.subset_span ⟨l, rfl⟩)
      simpa [Subalgebra.smul_def] using this
  have hle : N * N ≤ N := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨l, rfl⟩, _, ⟨l', rfl⟩, rfl⟩
    obtain ⟨c, hc⟩ := hmul l l'
    show b l * b l' ∈ N
    rw [hc]
    exact hmem c
  have h1 : (1 : K) ∈ N := h0 ▸ Submodule.subset_span ⟨0, rfl⟩
  exact IsIntegral.of_mem_of_fg (N.toSubalgebra h1 fun x y hx hy => hle (Submodule.mul_mem_mul hx hy))
    (by rw [Submodule.toSubalgebra_toSubmodule]; exact Submodule.fg_span (Set.finite_range b)) _ (hmem c)

theorem scaled_basis_product_closed (𝓑 : witt_polynomial_data k K) (l l' : Fin (𝓑.m + 1)) : ∃ c : Fin (𝓑.m + 1) → k[X],
    𝓑.ω l / 𝓑.t ^ 𝓑.d l * (𝓑.ω l' / 𝓑.t ^ 𝓑.d l') = ∑ a, aeval 𝓑.t⁻¹ (c a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := by
  have height_of_finite_family_nonneg := transcendental_ne_zero_rational_function_field_basics 𝓑.transcendental
  refine ⟨fun a => reflect (𝓑.d l + 𝓑.d l' - 𝓑.d a) (𝓑.table l l' a), ?_⟩
  rw [div_mul_div_comm, 𝓑.mul_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : 𝓑.table l l' a = 0
  · simp [h]
  have hle := 𝓑.hermite_degree_bound l l' a h
  dsimp only
  rw [← reflect_eval_inverse height_of_finite_family_nonneg (N := 𝓑.d l + 𝓑.d l' - 𝓑.d a) (by omega)]
  have house_pow_le_pow_house : 𝓑.t ^ 𝓑.d l * 𝓑.t ^ 𝓑.d l' = 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) * 𝓑.t ^ 𝓑.d a := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [house_pow_le_pow_house]
  field_simp

theorem integral_closure_char_t (𝓑 : witt_polynomial_data k K)
    (hfin : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) (x : K) :
    x ∈ bounded_height_framework.valuation_transcendence_main.elements_in_all_valuation_rings_containing_t k K 𝓑.t ↔ ∃ c : Fin (𝓑.m + 1) → k[X], x = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l := by
  rw [bounded_height_framework.valuation_transcendence_main.holds_valuation_transcendence_main k K]
  refine ⟨hfin x, ?_⟩
  rintro ⟨c, rfl⟩
  exact integral_linear_combination_rational_function_field_basics _ _ 𝓑.omega_zero_eq_one (fun l l' => ⟨𝓑.table l l', 𝓑.mul_eq l l'⟩) c

theorem integral_closure_char_inv_t (𝓑 : witt_polynomial_data k K)
    (hinf : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) (x : K) :
    x ∈ bounded_height_framework.valuation_transcendence_main.elements_in_all_valuation_rings_containing_t k K 𝓑.t⁻¹ ↔
      ∃ c : Fin (𝓑.m + 1) → k[X], x = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) := by
  rw [bounded_height_framework.valuation_transcendence_main.holds_valuation_transcendence_main k K]
  refine ⟨hinf x, ?_⟩
  rintro ⟨c, rfl⟩
  exact integral_linear_combination_rational_function_field_basics _ _ (by simp [𝓑.omega_zero_eq_one, 𝓑.d_zero]) (scaled_basis_product_closed 𝓑) c

theorem transcendental_aeval_degree_bound {t : K} (ht : Transcendental k t) {p q : k[X]} {n d : ℕ}
    (h : aeval t p = t ^ n * aeval t⁻¹ q / t ^ d) : p.natDegree ≤ n - d := by
  have height_of_finite_family_nonneg := transcendental_ne_zero_rational_function_field_basics ht
  have hE : (reflect q.natDegree q).natDegree ≤ q.natDegree := natDegree_reflect_le.trans (by simp)
  have hq : aeval t⁻¹ q * t ^ q.natDegree = aeval t (reflect q.natDegree q) := by
    have := reflect_eval_inverse height_of_finite_family_nonneg hE
    rwa [reflect_reflect] at this
  have coefficients_realizable_as_mvpolynomials : p * X ^ (d + q.natDegree) = reflect q.natDegree q * X ^ n := by
    apply transcendental_iff_injective.1 ht
    simp only [map_mul, map_pow, aeval_X, ← hq, h, pow_add]
    field_simp
  by_cases hp : p = 0
  · simp [hp]
  have h1 := congrArg natDegree coefficients_realizable_as_mvpolynomials
  have h2 := natDegree_mul_le (p := reflect q.natDegree q) (q := X ^ n)
  rw [natDegree_mul_X_pow _ hp] at h1
  simp only [natDegree_X_pow] at h2
  omega

theorem opaque_main_result_one (hRE : integral_basis_existence_heights_valuations_kahler_3) (rank_bound_inequality : kaehler_trace_equivalence_heights_valuations_kahler) (formally_smooth : basis_properties_conjecture) : valuation_submodule_rank_formula_heights_valuations_kahler := by
  intro k K _ _ _ _ hC t ht
  obtain ⟨𝓑, rfl, hfin, hinf⟩ := hRE k K hC t ht
  have height_of_finite_family_nonneg := transcendental_ne_zero_rational_function_field_basics 𝓑.transcendental
  refine ⟨∑ l, 𝓑.d l, fun n hn V hV => ?_⟩
  have hdn : ∀ l, 𝓑.d l ≤ n := fun l =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hn
  have hV' : ∀ f, f ∈ V ↔ (∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) ∧
      ∃ c : Fin (𝓑.m + 1) → k[X], f / 𝓑.t ^ n = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) := by
    intro f
    rw [hV, ← integral_closure_char_t 𝓑 hfin, ← integral_closure_char_inv_t 𝓑 hinf]
    constructor
    · intro h
      refine ⟨fun O hO ht => (h O hO).resolve_right fun h' => h'.1 ht, fun O hO ht => ?_⟩
      rcases h O hO with h' | h'
      · rw [div_eq_mul_inv, ← inv_pow]; exact mul_mem h' (pow_mem ht _)
      · exact h'.2
    · rintro ⟨h1, h2⟩ O hO
      by_cases ht : 𝓑.t ∈ O
      · exact Or.inl (h1 O hO ht)
      · exact Or.inr ⟨ht, h2 O hO ((O.mem_or_inv_mem _).resolve_left ht)⟩
  have hfd : ∀ N, FiniteDimensional k (degreeLT k N) := fun N =>
    LinearEquiv.finiteDimensional (degreeLTEquiv k N).symm
  let Φ : (∀ l : Fin (𝓑.m + 1), degreeLT k (n + 1 - 𝓑.d l)) →ₗ[k] K :=
    { toFun := fun c => ∑ l, aeval 𝓑.t (c l : k[X]) * 𝓑.ω l
      map_add' := fun c c' => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    funext l
    have := proj_eq_equiv_apply 𝓑 (c := fun b => aeval 𝓑.t (c b : k[X])) (c' := fun _ => 0) (fun b => aeval_t_in_adjoin_t _ _)
      (fun _ => zero_mem _) (by simp only [zero_mul, Finset.sum_const_zero]; exact hc) l
    apply Subtype.ext
    exact transcendental_iff_injective.1 𝓑.transcendental (by simpa using this)
  have hrange : V = LinearMap.range Φ := by
    ext f
    rw [hV', LinearMap.mem_range]
    constructor
    · rintro ⟨⟨c, rfl⟩, e, he⟩
      refine ⟨fun l => ⟨c l, ?_⟩, rfl⟩
      have co_intertwining := proj_eq_equiv_apply 𝓑 (c := fun b => aeval 𝓑.t (c b))
        (c' := fun b => 𝓑.t ^ n * aeval 𝓑.t⁻¹ (e b) / 𝓑.t ^ 𝓑.d b) (fun b => aeval_t_in_adjoin_t _ _)
        (fun b => div_mem (mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (aeval_inv_in_adjoin _ _))
          (pow_mem (mem_adjoin_simple_self k _) _)) ?_ l
      · have total_coeff_degree := transcendental_aeval_degree_bound 𝓑.transcendental co_intertwining
        have := hdn l
        rw [mem_degreeLT]
        exact degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : (c l).natDegree < n + 1 - 𝓑.d l))
      · have : ∑ b, aeval 𝓑.t (c b) * 𝓑.ω b = 𝓑.t ^ n * ((∑ b, aeval 𝓑.t (c b) * 𝓑.ω b) / 𝓑.t ^ n) := by
          field_simp
        rw [this, he, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    · rintro ⟨c, rfl⟩
      refine ⟨⟨fun l => c l, rfl⟩, fun l => reflect (n - 𝓑.d l) (c l), ?_⟩
      show (∑ l, aeval 𝓑.t (c l : k[X]) * 𝓑.ω l) / 𝓑.t ^ n = _
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hc := (c l).2
      rw [mem_degreeLT] at hc
      have total_coeff_degree : (c l : k[X]).natDegree ≤ n - 𝓑.d l := by
        by_cases h0 : (c l : k[X]) = 0
        · simp [h0]
        · rw [degree_eq_natDegree h0] at hc
          have : (c l : k[X]).natDegree < n + 1 - 𝓑.d l := by exact_mod_cast hc
          omega
      rw [← reflect_eval_inverse height_of_finite_family_nonneg total_coeff_degree]
      have hp : 𝓑.t ^ n = 𝓑.t ^ (n - 𝓑.d l) * 𝓑.t ^ 𝓑.d l := by rw [← pow_add, Nat.sub_add_cancel (hdn l)]
      rw [hp]
      field_simp
  have hdim : ∀ N, finrank k (degreeLT k N) = N := fun N => by
    rw [(degreeLTEquiv k N).finrank_eq, Module.finrank_fin_fun]
  have hm : finrank k⟮𝓑.t⟯ K = 𝓑.m + 1 := by rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  rw [different_exponent_formula rank_bound_inequality formally_smooth 𝓑 hfin hinf, hm, hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype]
  simp only [hdim]
  rw [← Finset.sum_add_distrib, Fin.sum_univ_succ, 𝓑.d_zero]
  have h1 : ∀ i : Fin 𝓑.m, n + 1 - 𝓑.d i.succ + (𝓑.d i.succ - 1) = n := fun i => by
    have := 𝓑.d_pos i.succ (Fin.succ_ne_zero _)
    have := hdn i.succ
    omega
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, tsub_zero]
  ring

theorem alg_closed_ring_hom_surjective_on_algebraic {t z : K} (ht : Transcendental k t) (hz : z ∈ k⟮t⟯) (ha : IsAlgebraic k z) :
    ∃ c : k, algebraMap k K c = z := by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff k _).1 hz
  by_cases hQ : aeval t Q = 0
  · exact ⟨0, by simp [hQ]⟩
  have h_log_height_nonneg : Q ≠ 0 := by rintro rfl; simp at hQ
  have : FiniteDimensional k k⟮aeval t P / aeval t Q⟯ := adjoin.finiteDimensional ha.isIntegral
  let H : (k⟮aeval t P / aeval t Q⟯)[X] := P.map (algebraMap k _) -
    C (AdjoinSimple.gen k (aeval t P / aeval t Q)) * Q.map (algebraMap k _)
  have hH : aeval t H = 0 := by
    simp only [H, map_sub, map_mul, aeval_map_algebraMap, aeval_C, AdjoinSimple.algebraMap_gen]
    field_simp
    ring
  by_cases h_alg_indep_apply : H = 0
  · obtain ⟨i, hi⟩ : ∃ i, Q.coeff i ≠ 0 := by
      by_contra! h
      exact h_log_height_nonneg (Polynomial.ext fun i => by simp [h i])
    have := congrArg (fun p => algebraMap _ K (p.coeff i)) h_alg_indep_apply
    simp only [H, coeff_sub, coeff_C_mul, coeff_map, map_sub, map_mul, AdjoinSimple.algebraMap_gen,
      coeff_zero, map_zero] at this
    refine ⟨P.coeff i / Q.coeff i, ?_⟩
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
    have hi' : algebraMap k K (Q.coeff i) ≠ 0 := by simpa using hi
    rw [map_div₀, sub_eq_zero.1 this, mul_div_cancel_right₀ _ hi']
  · exact absurd (IsAlgebraic.restrictScalars k (⟨H, h_alg_indep_apply, hH⟩ : IsAlgebraic _ t)) ht

theorem squarefree_poly_ratio_implies_zero {f P Q : k[X]} {γ : k} (hf : Squarefree f) (total_coeff_degree : 0 < f.natDegree)
    (h : P ^ 2 * f = C γ * Q ^ 2) : P = 0 := by
  classical
  by_contra hP
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by rintro rfl; simp at total_coeff_degree
  have hQ : Q ≠ 0 := by rintro rfl; simp [hP, rational_in_zmultiples_implies_zero] at h
  have hg : gcd P Q ≠ 0 := fun h0 => hQ ((gcd_eq_zero_iff P Q).1 h0).2
  have hcop := isCoprime_div_gcd_div_gcd (p := P) hQ
  have h_deg_le_2 := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left P Q)
  have h_mem_univ_2 := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right P Q)
  set P' := P / gcd P Q
  set Q' := Q / gcd P Q
  have h' : P' ^ 2 * f = C γ * Q' ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    have h2 : (gcd P Q * P') ^ 2 * f = C γ * (gcd P Q * Q') ^ 2 := by rw [h_deg_le_2, h_mem_univ_2]; exact h
    linear_combination h2
  have hdvd : Q' ^ 2 ∣ f * P' ^ 2 := ⟨C γ, by rw [mul_comm f, h']; ring⟩
  have hunit := hf Q' (by rw [← sq]; exact hcop.symm.pow.dvd_of_dvd_mul_right hdvd)
  have hP' : P' ≠ 0 := by rintro hz; rw [hz, mul_zero] at h_deg_le_2; exact hP h_deg_le_2.symm
  have h1 := congrArg natDegree h'
  rw [natDegree_mul (pow_ne_zero 2 hP') rational_in_zmultiples_implies_zero, natDegree_pow] at h1
  have h2 : (C γ * Q' ^ 2).natDegree = 0 :=
    natDegree_eq_zero_of_isUnit ((isUnit_C.2 (Ne.isUnit fun hγ => by simp [hγ, hP', rational_in_zmultiples_implies_zero] at h')).mul (hunit.pow 2))
  omega

theorem opaque_main_result_two (hRE : integral_basis_existence_heights_valuations_kahler_3) (rank_bound_inequality : kaehler_trace_equivalence_heights_valuations_kahler) (formally_smooth : basis_properties_conjecture) : quadratic_extension_genus_formula := by
  intro k K _ _ _ _ f t y approximation_bound_transfer total_coeff_degree hM
  have ht := hM.transcendental
  have height_of_finite_family_nonneg := transcendental_ne_zero_rational_function_field_basics ht
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by rintro rfl; simp at total_coeff_degree
  have h2K : (2 : K) ≠ 0 := by
    have := (algebraMap k K).injective.ne (two_ne_zero (α := k))
    rwa [map_ofNat, map_zero] at this
  have bounded_integral_power_and_root : y ^ 2 = aeval t f := by
    have := hM.root
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
    exact sub_eq_zero.1 this
  have h2 : finrank k⟮t⟯ K = 2 := by rw [← hM.natDegree_eq, natDegree_X_pow_sub_C]
  have : FiniteDimensional k⟮t⟯ K := Module.finite_of_finrank_pos (by omega)
  have hy : y ∉ k⟮t⟯ := by
    intro hyL
    have hle : k⟮t, y⟯ ≤ k⟮t⟯ := by
      rw [adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact mem_adjoin_simple_self k z
      · exact hyL
    rw [hM.adjoin_eq, top_le_iff] at hle
    have := IntermediateField.finrank_eq_one_iff_eq_top.2 hle
    omega
  have hind : ∀ a b : K, a ∈ k⟮t⟯ → b ∈ k⟮t⟯ → a + b * y = 0 → a = 0 ∧ b = 0 := by
    intro a b ha hb h
    by_cases corollary_Q : b = 0
    · subst corollary_Q
      simpa using h
    refine absurd ?_ hy
    rw [show y = -a / b by field_simp; linear_combination h]
    exact div_mem (neg_mem ha) hb
  let normalized_j_derivative_factor : Basis (Fin 2) k⟮t⟯ K := basisOfLinearIndependentOfCardEqFinrank (b := ![1, y])
    (LinearIndependent.pair_iff.2 fun s u h => by
      have := hind s u s.2 u.2 (by simpa [Algebra.smul_def] using h)
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩) (by simp [h2])
  have corollary_Q : normalized_j_derivative_factor 0 = 1 := by simp [normalized_j_derivative_factor]
  have hb1 : normalized_j_derivative_factor 1 = y := by simp [normalized_j_derivative_factor]
  have element_decomposition : ∀ x : K, ∃ a ∈ k⟮t⟯, ∃ b ∈ k⟮t⟯, x = a + b * y := by
    intro x
    refine ⟨_, (normalized_j_derivative_factor.repr x 0).2, _, (normalized_j_derivative_factor.repr x 1).2, ?_⟩
    conv_lhs => rw [← normalized_j_derivative_factor.sum_repr x]
    simp [Fin.sum_univ_two, corollary_Q, hb1, Algebra.smul_def]
  have h_trace_zero_2 : Algebra.trace k⟮t⟯ K y = 0 := by
    rw [Algebra.trace_eq_matrix_trace normalized_j_derivative_factor, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, corollary_Q, hb1, mul_one]
    have e1 : y * y = (⟨aeval t f, aeval_t_in_adjoin_t t f⟩ : k⟮t⟯) • normalized_j_derivative_factor 0 := by
      rw [corollary_Q, ← sq, bounded_integral_power_and_root, Algebra.smul_def, mul_one]
      rfl
    rw [e1, ← hb1, normalized_j_derivative_factor.repr_self, LinearEquiv.map_smul, normalized_j_derivative_factor.repr_self]
    simp
  have htrace : ∀ a b : K, a ∈ k⟮t⟯ → b ∈ k⟮t⟯ → (Algebra.trace k⟮t⟯ K (a + b * y) : K) = 2 * a := by
    intro a b ha hb
    have e : a + b * y = algebraMap k⟮t⟯ K ⟨a, ha⟩ + (⟨b, hb⟩ : k⟮t⟯) • y := by
      rw [Algebra.smul_def]
      rfl
    rw [e, map_add, LinearMap.map_smul, h_trace_zero_2, smul_zero, add_zero, Algebra.trace_algebraMap, h2]
    simp
  have hclosed : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := element_decomposition x
    have pred_trace : IsIntegral k (2 * a) := by
      rw [← htrace a b ha hb]
      exact (Algebra.isIntegral_trace (L := k⟮t⟯) hx.isIntegral).algebraMap
    have ha' : IsIntegral k a := by
      have := pred_trace.mul (isIntegral_algebraMap (x := (2⁻¹ : k)) (A := K))
      rwa [map_inv₀, map_ofNat, mul_comm, ← mul_assoc, inv_mul_cancel₀ h2K, one_mul] at this
    obtain ⟨α, rfl⟩ := alg_closed_ring_hom_surjective_on_algebraic ht ha ha'.isAlgebraic
    have hby : IsIntegral k (b * y) := by
      have := hx.isIntegral.sub (isIntegral_algebraMap (x := α) (A := K))
      rwa [add_sub_cancel_left] at this
    have hsq : IsIntegral k (b ^ 2 * aeval t f) := by
      have := hby.pow 2
      rwa [mul_pow, bounded_integral_power_and_root] at this
    obtain ⟨γ, hγ⟩ := alg_closed_ring_hom_surjective_on_algebraic ht (mul_mem (pow_mem hb 2) (aeval_t_in_adjoin_t t f)) hsq.isAlgebraic
    obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff k _).1 hb
    by_cases hQ : aeval t Q = 0
    · exact ⟨α, by simp [hQ]⟩
    have hP : P = 0 := by
      refine squarefree_poly_ratio_implies_zero approximation_bound_transfer total_coeff_degree (γ := γ) (Q := Q) (transcendental_iff_injective.1 ht ?_)
      simp only [map_mul, map_pow, aeval_C]
      rw [hγ]
      field_simp
    exact ⟨α, by simp [hP]⟩
  have hC : transcendental_extension_with_trivial_residues_heights_valuations_kahler k K := ⟨⟨t, ht, inferInstance⟩, hclosed⟩
  refine ⟨hC, ?_⟩
  obtain ⟨𝓑, h_cover_5, hfin, hinf⟩ := hRE k K hC t ht
  subst h_cover_5
  rw [different_exponent_formula rank_bound_inequality formally_smooth 𝓑 hfin hinf]
  have hm : 𝓑.m + 1 = 2 := by rw [← h2, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  let choice_I2_lower_bound : Fin (𝓑.m + 1) := ⟨1, by omega⟩
  have hi1 : choice_I2_lower_bound ≠ 0 := by simp [choice_I2_lower_bound, Fin.ext_iff]
  have cubic_diophantine_bound_for_helper_fn : ∀ l : Fin (𝓑.m + 1), l ≠ 0 ∧ l ≠ choice_I2_lower_bound → False := fun l ⟨h0, h1⟩ => by
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero, choice_I2_lower_bound] at h0 h1
    omega
  have hsum : ∀ F : Fin (𝓑.m + 1) → K, ∑ l, F l = F 0 + F choice_I2_lower_bound := fun F =>
    Fintype.sum_eq_add 0 choice_I2_lower_bound hi1.symm fun l hl => (cubic_diophantine_bound_for_helper_fn l hl).elim
  rw [Fintype.sum_eq_add 0 choice_I2_lower_bound hi1.symm fun l hl => (cubic_diophantine_bound_for_helper_fn l hl).elim, 𝓑.d_zero]
  obtain ⟨α, hα, c, hc, hω⟩ := element_decomposition (𝓑.ω choice_I2_lower_bound)
  have hα0 : α = 0 := by
    have := htrace α c hα hc
    rw [← hω, 𝓑.trace_eq_aeval_minpoly choice_I2_lower_bound hi1] at this
    simp at this
    exact this.resolve_left h2K
  rw [hα0, zero_add] at hω
  have h_decomp_2 : IsIntegral (Algebra.adjoin k {𝓑.t}) y := IsIntegral.of_pow two_pos (by
    rw [bounded_integral_power_and_root]
    exact isIntegral_algebraMap (x := (⟨aeval 𝓑.t f, aeval_mem_adjoin_singleton k _⟩ : Algebra.adjoin k {𝓑.t})))
  obtain ⟨p, hp⟩ := hfin y h_decomp_2
  rw [hsum, 𝓑.omega_zero_eq_one, hω] at hp
  have eval_mul_c_eq_one : aeval 𝓑.t (p choice_I2_lower_bound) * c = 1 := sub_eq_zero.1 (hind (aeval 𝓑.t (p 0)) (aeval 𝓑.t (p choice_I2_lower_bound) * c - 1)
    (aeval_t_in_adjoin_t _ _) (sub_mem (mul_mem (aeval_t_in_adjoin_t _ _) hc) (one_mem _)) (by linear_combination -hp)).2
  have h_log_height_2 := 𝓑.mul_eq choice_I2_lower_bound choice_I2_lower_bound
  rw [hsum, 𝓑.omega_zero_eq_one, hω] at h_log_height_2
  have valuation_subring_integral_2 : aeval 𝓑.t (𝓑.table choice_I2_lower_bound choice_I2_lower_bound 0) = c ^ 2 * aeval 𝓑.t f := (sub_eq_zero.1 (hind
    (aeval 𝓑.t (𝓑.table choice_I2_lower_bound choice_I2_lower_bound 0) - c ^ 2 * aeval 𝓑.t f) (aeval 𝓑.t (𝓑.table choice_I2_lower_bound choice_I2_lower_bound choice_I2_lower_bound) * c)
    (sub_mem (aeval_t_in_adjoin_t _ _) (mul_mem (pow_mem hc 2) (aeval_t_in_adjoin_t _ _))) (mul_mem (aeval_t_in_adjoin_t _ _) hc)
    (by linear_combination -h_log_height_2 + c ^ 2 * bounded_integral_power_and_root)).1)
  have coefficients_realizable_as_mvpolynomials : 𝓑.table choice_I2_lower_bound choice_I2_lower_bound 0 * p choice_I2_lower_bound ^ 2 = f := by
    apply transcendental_iff_injective.1 𝓑.transcendental
    simp only [map_mul, map_pow]
    rw [valuation_subring_integral_2]
    linear_combination aeval 𝓑.t f * (aeval 𝓑.t (p choice_I2_lower_bound) * c + 1) * eval_mul_c_eq_one
  have hunit : IsUnit (p choice_I2_lower_bound) := approximation_bound_transfer _ ⟨𝓑.table choice_I2_lower_bound choice_I2_lower_bound 0, by rw [← coefficients_realizable_as_mvpolynomials]; ring⟩
  have h_nat_degree_zero : (p choice_I2_lower_bound).natDegree = 0 := natDegree_eq_zero_of_isUnit hunit
  have h_t0_ne_zero_2 : 𝓑.table choice_I2_lower_bound choice_I2_lower_bound 0 ≠ 0 := by
    rintro h
    rw [h, zero_mul] at coefficients_realizable_as_mvpolynomials
    exact rational_in_zmultiples_implies_zero coefficients_realizable_as_mvpolynomials.symm
  have h_nat_degree_6 : (𝓑.table choice_I2_lower_bound choice_I2_lower_bound 0).natDegree = f.natDegree := by
    rw [← coefficients_realizable_as_mvpolynomials, natDegree_mul h_t0_ne_zero_2 (pow_ne_zero _ hunit.ne_zero), natDegree_pow, h_nat_degree_zero]
    simp
  have ideal_restriction_norm_bound : f.natDegree ≤ 𝓑.d choice_I2_lower_bound + 𝓑.d choice_I2_lower_bound := by
    have := 𝓑.hermite_degree_bound choice_I2_lower_bound choice_I2_lower_bound 0 h_t0_ne_zero_2
    rw [𝓑.d_zero] at this
    omega
  obtain ⟨κ, hκ⟩ : ∃ κ, p choice_I2_lower_bound = C κ := ⟨_, eq_C_of_natDegree_eq_zero h_nat_degree_zero⟩
  rw [hκ, aeval_C] at eval_mul_c_eq_one
  have h_nonneg_expression : κ ≠ 0 := by rintro rfl; simp [hκ] at hunit
  set e := (f.natDegree + 1) / 2 with he
  have hz : (y / 𝓑.t ^ e) ^ 2 = aeval 𝓑.t⁻¹ (reflect (2 * e) f) := by
    rw [div_pow, bounded_integral_power_and_root, ← reflect_eval_inverse height_of_finite_family_nonneg (show f.natDegree ≤ 2 * e by omega), ← pow_mul, mul_comm e 2,
      mul_div_cancel_right₀ _ (pow_ne_zero _ height_of_finite_family_nonneg)]
  have hzint : IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) (y / 𝓑.t ^ e) := IsIntegral.of_pow two_pos (by
    rw [hz]
    exact isIntegral_algebraMap
      (x := (⟨aeval 𝓑.t⁻¹ (reflect (2 * e) f), aeval_mem_adjoin_singleton k _⟩ : Algebra.adjoin k {𝓑.t⁻¹})))
  obtain ⟨q, hq⟩ := hinf _ hzint
  rw [hsum, 𝓑.omega_zero_eq_one, 𝓑.d_zero, hω] at hq
  have hrel := sub_eq_zero.1 (hind (-aeval 𝓑.t⁻¹ (q 0))
    ((𝓑.t ^ e)⁻¹ - aeval 𝓑.t⁻¹ (q choice_I2_lower_bound) * c / 𝓑.t ^ 𝓑.d choice_I2_lower_bound)
    (neg_mem (aeval_inv_in_adjoin _ _)) (sub_mem (inv_mem (pow_mem (mem_adjoin_simple_self k _) _))
      (div_mem (mul_mem (aeval_inv_in_adjoin _ _) hc) (pow_mem (mem_adjoin_simple_self k _) _)))
    (by linear_combination hq)).2
  rw [eq_div_iff (pow_ne_zero _ height_of_finite_family_nonneg), inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ height_of_finite_family_nonneg)] at hrel
  have bound_monotone_exponent := transcendental_aeval_degree_bound (p := C κ * X ^ 𝓑.d choice_I2_lower_bound) (q := q choice_I2_lower_bound) (n := e) (d := 0) 𝓑.transcendental (by
    simp only [map_mul, aeval_C, map_pow, aeval_X, pow_zero, div_one]
    linear_combination algebraMap k K κ * hrel + 𝓑.t ^ e * aeval 𝓑.t⁻¹ (q choice_I2_lower_bound) * eval_mul_c_eq_one)
  rw [natDegree_C_mul_X_pow _ _ h_nonneg_expression] at bound_monotone_exponent
  omega

end integral_basis_kaehler_conjunction

open integral_basis_kaehler_conjunction in
theorem opaque_namespace_conjunction_result : integral_basis_kaehler_conjunction := fun hRE rank_bound_inequality formally_smooth =>
  ⟨opaque_main_result_two hRE rank_bound_inequality formally_smooth, opaque_main_result_one hRE rank_bound_inequality formally_smooth⟩
end valuation_height_bounds_4.heights_valuations_kahler
