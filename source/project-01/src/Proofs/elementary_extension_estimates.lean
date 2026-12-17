import Proofs.derivation_valuation_bound_2

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.transcendence_degree_vanishing
open Submodule Set
open Fintype (card)
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {y : σ → K} {D : σ → Derivation k K K} (differential_ideal_condition_holds_algebraic_independence_transfer_4 : def_differential_ideal_condition) (fin_rank_congruence : tangent_space_structure y D)
  {μ : ValuationSubring K → ℕ} {m m' : ℕ} {g g' : K}
include differential_ideal_condition_holds_algebraic_independence_transfer_4 fin_rank_congruence
theorem divided_power_add_mul (a : type_g D μ m (fun _ => 1) g) (b : type_g D μ m' (fun _ => 1) g') : type_g D μ (m + m') (fun _ => 1) (g * g') := by
  simpa only [mul_one] using ((differential_ideal_condition_holds_algebraic_independence_transfer_4 k K fin_rank_congruence.fg σ y D fin_rank_congruence μ m _).2.2 g a).1 m' _ g' b
theorem monotone_in_n_predicate {n n' : ℕ} (a : type_g D (fun _ => max n 1) m (fun _ => 1) g) (h : n ≤ n') : type_g D (fun _ => max n' 1) m (fun _ => 1) g :=
  ((differential_ideal_condition_holds_algebraic_independence_transfer_4 k K fin_rank_congruence.fg σ y D fin_rank_congruence _ m _).2.2 g a).2.1 _ _ fun _ => ⟨le_rfl, .inr ⟨by omega, by omega⟩⟩
theorem up (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) (h : ∀ β ∈ insert 1 (range y), type_g D μ m (fun _ => 1) (g * β ^ (2 * card σ))) : type_g D μ (m + 1) (fun _ => 1) g := by
  have h1 : type_g D μ m (fun O => (ht y O ^ (2 * card σ))⁻¹) g := fun O o π u => by
    obtain ⟨β, b, index_three, e⟩ := height_attained (b := y) (O := O)
    have := (h β b O o π u).smul (g' := (β ^ (2 * card σ))⁻¹) (γ' := (ht y O ^ (2 * card σ))⁻¹) (by rw [map_inv₀, map_pow, e, mul_one])
    rwa [mul_comm g, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ index_three)] at this
  have h2 := ((differential_ideal_condition_holds_algebraic_independence_transfer_4 k K fin_rank_congruence.fg σ y D fin_rank_congruence μ m _).2.2 g h1).1 1 _ 1 ((differential_ideal_condition_holds_algebraic_independence_transfer_4 k K fin_rank_congruence.fg σ y D fin_rank_congruence μ 1 _).2.1 1 fun O o => (height_function_diameter_properties_from_analyticity k K fin_rank_congruence.fg σ y D fin_rank_congruence O o).1)
  rw [mul_one] at h2
  exact fun O o π u => (h2 O o π u).mono (inv_mul_cancel₀ (pow_ne_zero _ (height_pos_derivation_approximation_framework y O).ne')).le
theorem scale_factor (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) (m0 : 0 < m) {n M c : ℕ} {s : Fin n → K} {x : Fin M → K} {θ : K} (hs : ∀ i, type_g D μ m (fun _ => 1) (s i) ∧ uniform_derivation_bound D m (s i)) (hx : ∀ i, θ * x i ∈ card_product_bound_T k s ^ c)
    (yx : insert 1 (range y) ⊆ range x) : (∀ a, ∀ g ∈ span k {θ ^ a} * card_product_bound_T k s * card_product_bound_T k x ^ a, type_g D μ (m * (c * a + 1)) (fun _ => 1) g ∧ uniform_derivation_bound D (m * (c * a + 1)) g) ∧
      ∀ l c' j w, 2 * card σ * j + c' ≤ l → w = c * m * l + j → 0 < w → ∀ g ∈ span k {θ ^ l} * card_product_bound_T k x ^ c', type_g D μ w (fun _ => 1) g ∧ uniform_derivation_bound D w g := by
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Submodule k K, ∀ w g, g ∈ U w ↔ type_g D μ w (fun _ => 1) g ∧ type_g D (fun _ => max w 1) w (fun _ => 1) g := by
    choose A hA using fun μ w => (differential_ideal_condition_holds_algebraic_independence_transfer_4 k K fin_rank_congruence.fg σ y D fin_rank_congruence μ w fun _ => 1).1
    exact ⟨fun w => A μ w ⊓ A (fun _ => max w 1) w, fun w g => mem_inf.trans (and_congr (hA _ _ _) (hA _ _ _))⟩
  have kl : ∀ w > 0, ∀ g, g ∈ U w ↔ type_g D μ w (fun _ => 1) g ∧ uniform_derivation_bound D w g := fun w h g => by rw [hU, max_eq_left (show 1 ≤ w from h), uniform_derivation_bound]
  have term_mul : ∀ {A B : Submodule k K} {w w'}, A ≤ U w → B ≤ U w' → A * B ≤ U (w + w') := fun p q => mul_le.2 fun a ha b hb =>
    (hU _ _).2 ⟨divided_power_add_mul differential_ideal_condition_holds_algebraic_independence_transfer_4 fin_rank_congruence ((hU _ _).1 (p ha)).1 ((hU _ _).1 (q hb)).1,
      divided_power_add_mul differential_ideal_condition_holds_algebraic_independence_transfer_4 fin_rank_congruence (monotone_in_n_predicate differential_ideal_condition_holds_algebraic_independence_transfer_4 fin_rank_congruence ((hU _ _).1 (p ha)).2 (Nat.le_add_right _ _)) (monotone_in_n_predicate differential_ideal_condition_holds_algebraic_independence_transfer_4 fin_rank_congruence ((hU _ _).1 (q hb)).2 (Nat.le_add_left _ _))⟩
  have power_sum_product_bound : ∀ {A : Submodule k K} {w}, A ≤ U w → ∀ e, A ^ e ≤ U (e * w) := fun p e => by
    induction e with
    | zero =>
      have : ∀ μ, type_g D μ 0 (fun _ => 1) 1 := fun μ => (differential_ideal_condition_holds_algebraic_independence_transfer_4 k K fin_rank_congruence.fg σ y D fin_rank_congruence μ 0 _).2.1 1 fun O _ => pred_zero_iff.2 (map_one _).le
      rw [pow_zero, zero_mul]
      exact one_le.2 ((hU _ _).2 ⟨this _, this _⟩)
    | succ e ih => rw [pow_succ, Nat.succ_mul]; exact term_mul ih p
  have s1 : card_product_bound_T k s ≤ U m := span_le.2 (range_subset_iff.2 fun i => (kl m m0 _).2 (hs i))
  have x0 : ∀ β ∈ range x, θ * β ∈ U (c * m) := forall_mem_range.2 fun i => power_sum_product_bound s1 c (hx i)
  have x1 : span k {θ} * card_product_bound_T k x ≤ U (c * m) := by
    rw [card_product_bound_T, span_mul_span]
    exact span_le.2 (by rintro _ ⟨_, rfl, β, b, rfl⟩; exact x0 β b)
  have t1 : span k {θ} ≤ U (c * m) := (span_singleton_le_iff_mem _ _).2 (mul_one θ ▸ x0 1 (yx (.inl rfl)))
  have derivation_expansion : ∀ e, span k {θ ^ e} = span k {θ} ^ e := fun e => by rw [span_pow, singleton_pow]
  have t2 : span k {θ} ^ (2 * card σ) ≤ U (2 * card σ * (c * m) + 1) := by
    have : ∀ β ∈ insert 1 (range y), θ ^ (2 * card σ) * β ^ (2 * card σ) ∈ U (2 * card σ * (c * m)) := fun β b => by
      rw [← mul_pow]
      exact power_sum_product_bound le_rfl _ (pow_mem_pow _ (x0 β (yx b)) _)
    rw [← derivation_expansion, span_singleton_le_iff_mem, hU]
    exact ⟨up differential_ideal_condition_holds_algebraic_independence_transfer_4 fin_rank_congruence height_function_diameter_properties_from_analyticity fun β b => ((hU _ _).1 (this β b)).1, up differential_ideal_condition_holds_algebraic_independence_transfer_4 fin_rank_congruence height_function_diameter_properties_from_analyticity fun β b => monotone_in_n_predicate differential_ideal_condition_holds_algebraic_independence_transfer_4 fin_rank_congruence ((hU _ _).1 (this β b)).2 (Nat.le_succ _)⟩
  refine ⟨fun a g h => (kl _ (Nat.mul_pos m0 (Nat.succ_pos _)) g).1 ?_, fun l c' j w hl e kronecker_delta_index g h => (kl w kronecker_delta_index g).1 ?_⟩
  · rw [derivation_expansion, show span k {θ} ^ a * card_product_bound_T k s * card_product_bound_T k x ^ a = card_product_bound_T k s * (span k {θ} * card_product_bound_T k x) ^ a by ring] at h
    exact (show m + a * (c * m) = m * (c * a + 1) by ring) ▸ term_mul s1 (power_sum_product_bound x1 a) h
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [derivation_expansion, show span k {θ} ^ (2 * card σ * j + c' + r) * card_product_bound_T k x ^ c' = span k {θ} ^ r * (span k {θ} ^ (2 * card σ)) ^ j * (span k {θ} * card_product_bound_T k x) ^ c' by ring] at h
    exact (show r * (c * m) + j * (2 * card σ * (c * m) + 1) + c' * (c * m) = w by rw [e]; ring) ▸ term_mul (term_mul (power_sum_product_bound t1 r) (power_sum_product_bound t2 j)) (power_sum_product_bound x1 c') h
theorem rational_point_extension (h : abelian_module_periodicity_structure D μ) : ∃ m > 0, ∃ (n : ℕ) (s : Fin n → K), s ≠ 0 ∧ (∀ i, type_g D μ m (fun _ => 1) (s i) ∧ uniform_derivation_bound D m (s i)) ∧ quotients_generate_top k (range s) := by
  obtain ⟨S, hS⟩ := fin_rank_congruence.fg
  obtain ⟨n, x, -, hx⟩ := (S.finite_toSet.insert 1).fin_param
  obtain ⟨m, m0, g, g_at_base, h⟩ := h n x
  obtain ⟨o, ho⟩ : 1 ∈ range x := hx.ge (.inl rfl)
  refine ⟨m, m0, n, fun i => g * x i, fun e => g_at_base (by simpa [ho] using congrFun e o), fun i => h _ (.inr ⟨i, rfl⟩), top_unique (hS.ge.trans (IntermediateField.adjoin.mono _ _ _ fun a p => ?_))⟩
  obtain ⟨i, rfl⟩ : a ∈ range x := hx.ge (.inr p)
  exact ⟨_, ⟨i, rfl⟩, _, ⟨o, rfl⟩, by simp only [ho, mul_one, mul_div_cancel_left₀ _ g_at_base]⟩
theorem finite_gen_submodule_characterization (fin : exists_torsion_bound) {n : ℕ} {x : Fin n → K} (hx : ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → (∀ i, x i ∈ O) → μ O = 1) (m : ℕ) : ∃ V : Submodule k K, V.FG ∧ ∀ g, g ∈ V ↔ type_g D μ m (fun _ => 1) g := by
  obtain ⟨V, hV⟩ := (differential_ideal_condition_holds_algebraic_independence_transfer_4 k K fin_rank_congruence.fg σ y D fin_rank_congruence μ m fun _ => 1).1
  obtain ⟨δ, d0, c, n, ν, h⟩ := fin k K fin_rank_congruence.fg σ y D fin_rank_congruence _ x
  exact ⟨V, ((((fg_span ((finite_range y).insert 1)).pow (c * (m + m + 1))).mul (finite_index_family_fg ν)).map (LinearMap.mulLeft k (δ ^ (m + m + 1))⁻¹)).of_le fun g p =>
    ⟨_, h m m g (by simpa only [one_mul] using ((differential_ideal_condition_holds_algebraic_independence_transfer_4 k K fin_rank_congruence.fg σ y D fin_rank_congruence μ m _).2.2 g ((hV g).1 p)).2.2 _ x hx), inv_mul_cancel_left₀ (pow_ne_zero _ d0) g⟩, hV⟩
omit fin_rank_congruence
variable {Ω R κ τ I : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] {ν : valuation_function_type Ω R} {t : τ → Ω} {z : κ → R}
  [Algebra Ω K] [Fintype I] [DecidableEq I] {ι : I → R →ₐ[Ω] K} {c c' l l' : ℕ} {b : Fin l → Ω} {b' : Fin l' → Ω}
theorem span_closure_x {S : Set K} (h : ∀ f ∈ S, derivation_compatibility_condition_derivation_approximation_framework k ν t z ι m c b f) (p : g ∈ span k S) : derivation_compatibility_condition_derivation_approximation_framework k ν t z ι m c b g := fun D a => by
  obtain ⟨U, hU⟩ := (differential_ideal_condition_holds_algebraic_independence_transfer_4 k K a.fg _ _ D a (ν I K ι) m fun O => ht (algebraMap Ω K ∘ b) O ^ c).1
  exact (hU g).1 (span_le.2 (fun f q => (hU f).2 (h f q D a)) p)
omit differential_ideal_condition_holds_algebraic_independence_transfer_4 [CharZero k] in
theorem monotone_params_transcendence_degree_vanishing (h : derivation_compatibility_condition_derivation_approximation_framework k ν t z ι m c b g) (p : c ≤ c') (q : range b ⊆ range b') : derivation_compatibility_condition_derivation_approximation_framework k ν t z ι m c' b' g := fun D a O o π u =>
  (h D a O o π u).mono ((pow_le_pow_left' (log_height_monomial_bound (by rw [range_comp, range_comp]; exact image_mono q)) _).trans (pow_le_pow_right₀ (height_one_le_derivation_approximation_framework _ _) p))
end derivation_approximation_framework.transcendence_degree_vanishing
