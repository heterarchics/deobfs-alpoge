module

public import Proofs.fintype_predicate_counting

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure filter_family_structure where
  W : Type
  [i_two_ge_one : Fintype W] [inv_gamma_mul_eq_one : Zero W]
  shift_le_x : ℕ → ∀ Λ : Type, ((Λ → W) → p_adic_condition) → Prop
  project_all : ∀ {i Λ Λ' f}, shift_le_x i Λ f → ∀ r : Λ → Option Λ', shift_le_x i Λ' fun a => f fun j => (r j).elim 0 a
  eq : ∀ {i Λ} (j k : Λ), shift_le_x i Λ fun a => lift_equiv (a j = a k)
  ring_hom_agreement_on_vanishing_elements : ∀ {i Λ} (c : p_adic_condition), c = 0 ∨ c = 1 → shift_le_x i Λ fun _ => c
  mono : ∀ {i i' Λ f}, i ≤ i' → shift_le_x i Λ f → shift_le_x i' Λ f
  D : ℕ
  monomial_to_poly : ℕ
  lw : ℕ
  term_soudpy : ∀ {i Λ f}, shift_le_x i Λ f → ∀ a, central_idempotent_structure 0 i (f a)
  p_adic_norm_formula : ∀ {i Λ f}, shift_le_x i Λ f → ∀ a, p_adic_norm_formula D (f a) ≤ 2 ^ monomial_to_poly
  card : card W ≤ 2 ^ lw
attribute [instance] filter_family_structure.i_two_ge_one filter_family_structure.inv_gamma_mul_eq_one
abbrev filter_family_structure.at (𝓕 : filter_family_structure) (i : ℕ) : gate_structure := ⟨𝓕.W, 𝓕.shift_le_x i, 𝓕.project_all, 𝓕.eq, 𝓕.ring_hom_agreement_on_vanishing_elements⟩

structure augmented_filter_structure where
  𝓕 : filter_family_structure
  auxiliary_structure_hypotheses_transcendence_flatness_framework : Type
  [fin : Fintype auxiliary_structure_hypotheses_transcendence_flatness_framework]
  z : ℕ
  [hz : Fact (2 ≤ z)]
  Γ : growth_data_sorting_network_permutation_bounds (Fin z) z
  P : approx_params
  p : parameter_tuple_circuit_complexity_encoding
  k : ℕ
  km : ℕ
  σ₁ : ℕ
  nb : ℕ
  f : (auxiliary_structure_hypotheses_transcendence_flatness_framework → 𝓕.W) → p_adic_condition
attribute [instance] augmented_filter_structure.hz augmented_filter_structure.fin
abbrev augmented_filter_structure.augmented_at_level (𝒜 : augmented_filter_structure) : gate_structure := 𝒜.𝓕.at (𝒜.P.i₀ + 𝒜.k)
abbrev augmented_filter_structure.W (𝒜 : augmented_filter_structure) := 𝒜.𝓕.W
abbrev augmented_filter_structure.shift_le_x (𝒜 : augmented_filter_structure) := 𝒜.𝓕.shift_le_x (𝒜.P.i₀ + 𝒜.k)
abbrev augmented_filter_structure.up (𝒜 : augmented_filter_structure) (c : ℕ) : augmented_filter_structure := { 𝒜 with Γ := 𝒜.Γ.up c }
abbrev augmented_filter_structure.next (𝒜 : augmented_filter_structure) (e : ℕ) : augmented_filter_structure := { 𝒜 with k := 𝒜.k + e }
def augmented_filter_structure.base_change_data (𝒜 : augmented_filter_structure) : Prop := 𝒜.𝓕.D = 𝒜.P.period_domain_seminorm_axiom_bundle.D ∧ 𝒜.P.period_domain_seminorm_axiom_bundle.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.km) 𝒜.P.h ∧
  𝒜.P.c + 𝒜.P.Q * 𝒜.nb * (𝒜.𝓕.lw + 𝒜.𝓕.monomial_to_poly + 𝒜.p.m + 3) + 𝒜.P.period_domain_seminorm_axiom_bundle.s ≤ 𝒜.P.h ∧ 𝒜.p.parameter_constraints_modular_lift_approximations 𝒜.P.h (𝒜.P.Q *
      𝒜.nb) 𝒜.P.σ
def good_function_structure_probabilistic_independence_bounds {R : Type} [Fintype R] (σ₁ : ℕ) (scaled_ker_projection : R → Option (ℕ × Bool)) (κ : R → F) : Prop := ∀ j,
    finsupp_of_tuple scaled_ker_projection κ j ≤ σ₁

variable {𝒜 : augmented_filter_structure} {X X' R R' Λ : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype
    Λ]
  {c c' N N' : ℕ}

def good_tuple_structure_polynomial_representation_and_determinant_solvers (𝒜 : augmented_filter_structure) (c N : ℕ) (hypothesis_structure_nonzero_weights : (R → F) → Prop) (V : (R → F) → (𝒜.auxiliary_structure_hypotheses_transcendence_flatness_framework → 𝒜.W) → p_adic_condition)
    (germ_data_structure : (R → F) → (X → Λ → 𝒜.W) → p_adic_condition) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (st : X → Λ → (R → F) → Option (Option 𝒜.auxiliary_structure_hypotheses_transcendence_flatness_framework))
    (op : X → C → (R → F) → (Λ → 𝒜.W) → p_adic_condition), card Λ ≤ 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c ∧ card C ≤ 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c ∧
    (∀ v i, is_O_at_point 𝒜.Γ c (st v i)) ∧ (∀ v j, is_O_at_point 𝒜.Γ c (op v j)) ∧ (∀ v j κ, 𝒜.shift_le_x _ (op v j κ)) ∧
    (∀ κ, hypothesis_structure_nonzero_weights κ → ∑ v, (count_in_set (st v · κ ≠ none) + count_in_set (op v · κ ≠ 1)) ≤ N) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some o)) ∧
    ∀ κ x, V κ x = ∑ a : X → Λ → 𝒜.W,
      (∏ v, lift_equiv (∀ i, truncation_cone_approximation x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * germ_data_structure κ a

variable {germ_data_structure : (R → F) → (X → Λ → 𝒜.W) → p_adic_condition} {hypothesis_structure_nonzero_weights : (R → F) → Prop} {V : (R → F) → (𝒜.auxiliary_structure_hypotheses_transcendence_flatness_framework → 𝒜.W) → p_adic_condition}
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.mono (h : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 c N hypothesis_structure_nonzero_weights V germ_data_structure) (hc : c ≤ c') (hN : N ≤ N') : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 c' N' hypothesis_structure_nonzero_weights V germ_data_structure := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := h
  exact ⟨C, _, st, op, h1.trans (gamma_monotone_bounded_approximation_arrays hc), h2.trans (gamma_monotone_bounded_approximation_arrays hc), fun v i => (h3 v i).mono hc,
    fun v j => (h4 v j).mono hc, h5, fun κ hκ => (reduction_coordinate_height_dichotomy κ hκ).trans hN, h7⟩
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.up (h : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 c N hypothesis_structure_nonzero_weights V germ_data_structure) : good_tuple_structure_polynomial_representation_and_determinant_solvers (𝒜.up c) 0 N hypothesis_structure_nonzero_weights V germ_data_structure := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5⟩ := h
  exact ⟨C, _, st, op, h1.trans (by simp [growth_data_sorting_network_permutation_bounds.up, growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms]), h2.trans (by simp [growth_data_sorting_network_permutation_bounds.up, growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms]),
      fun v i => (h3 v i).up, fun v j => (h4 v j).up, h5⟩
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.congr (h : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 c N hypothesis_structure_nonzero_weights V germ_data_structure) {dual_eval_map_2} (e : ∀ ω a, dual_eval_map_2 ω a = germ_data_structure ω a) : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 c N hypothesis_structure_nonzero_weights V dual_eval_map_2 := by
  exact funext₂ e ▸ h
lemma good_function_structure_probabilistic_independence_bounds.zero_left_pair {σ₁ : ℕ} {scaled_ker_projection : R → Option (ℕ × Bool)} {option_extension : R' → Option (ℕ × Bool)} {ω : R ⊕ R' →
    F}
    (h : good_function_structure_probabilistic_independence_bounds σ₁ (Sum.elim scaled_ker_projection option_extension) ω) : good_function_structure_probabilistic_independence_bounds σ₁ scaled_ker_projection fun r => ω (.inl r) := by
  exact fun j => le_trans (by
    unfold finsupp_of_tuple; exact card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr)
        Sum.inl_injective.injOn) (h j)
lemma good_function_structure_probabilistic_independence_bounds.integrable_zero_2 (σ₁ : ℕ) (scaled_ker_projection : R → Option (ℕ × Bool)) : good_function_structure_probabilistic_independence_bounds σ₁ scaled_ker_projection 0 := by
  intro j; simp [finsupp_of_tuple]

private lemma product_bound_by_exponential_bounded_approximation_arrays {𝓕 : filter_family_structure} {i : ℕ} {C : Type} [Fintype C] (t : X → Prop) (q : Prop)
    (op : X → C → (Λ → 𝓕.W) → p_adic_condition) (h : ∀ v j, 𝓕.shift_le_x i _ (op v j)) (a : X → Λ → 𝓕.W) :
    p_adic_norm_formula 𝓕.D ((∏ v, lift_equiv (t v) * ∏ j, op v j (a v)) * lift_equiv q) ≤ 2 ^ (card X * card C * 𝓕.monomial_to_poly) := by
  have hp : ∀ {ι : Type} [Fintype ι] (f : ι → p_adic_condition) (b : ℝ), (∀ i, p_adic_norm_formula 𝓕.D (f i) ≤ b) →
      p_adic_norm_formula 𝓕.D (∏ i, f i) ≤ b ^ card ι := fun f b h =>
    (norm_finset_prod_le_circuit_complexity_encoding _ _).trans ((prod_le_prod₀ (fun i _ => norm_nonneg_normed_cone_structure_3 _ _) fun i _ => h i).trans_eq
        (by simp))
  rw [pow_mul', pow_mul']
  refine norm_mul_le_circuit_complexity_encoding.trans ((mul_le_of_le_one_right (norm_nonneg_normed_cone_structure_3 _ _) (unit_norm_leq_one q)).trans ?_)
  exact hp _ _ fun v => norm_mul_le_circuit_complexity_encoding.trans ((mul_le_of_le_one_left (norm_nonneg_normed_cone_structure_3 _ _) (unit_norm_leq_one
      _)).trans
    (hp _ _ fun j => 𝓕.p_adic_norm_formula (h v j) (a v)))

private lemma card_product_exponential_bound (𝓕 : filter_family_structure) :
    card (R → F) * card (X → Λ → 𝓕.W) ≤ 2 ^ (card R + card X * card Λ * 𝓕.lw) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, pow_add]
  refine Nat.mul_le_mul (by simp) ?_
  calc (card 𝓕.W ^ card Λ) ^ card X ≤ ((2 ^ 𝓕.lw) ^ card Λ) ^ card X := by gcongr; exact 𝓕.card
    _ = _ := by rw [← pow_mul, ← pow_mul]; ring

theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.approximate_function {U B : Type} [Fintype U] [Fintype B] {scaled_ker_projection : R → Option (ℕ × Bool)} (ok : 𝒜.base_change_data) (hk
    : 𝒜.k < 𝒜.km)
    (hR : main_data_structure_sieve_bilinear_intersection_axioms_2 𝒜.P 𝒜.k 𝒜.f scaled_ker_projection V) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (I : (R → F) → (X → Λ → 𝒜.W)
        → U → Prop)
    (g : (R → F) → (X → Λ → 𝒜.W) → U → optional_bool → p_adic_condition) (g' : (R → F) → (X → Λ → 𝒜.W) → U → (Bool ⊕ B → F)
        → p_adic_condition)
    (hg : ∀ κ a u, principal_element_conditions 𝒜.P.period_domain_seminorm_axiom_bundle.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (I κ a u) (g κ a u))
    (hg' : ∀ κ a u s, g κ a u s = ∑ b : Bool ⊕ B → F, lift_equiv (∀ c, b (.inl c) = lift_equiv (s = some c)) * g'
        κ a u b)
    (hz : ∀ κ a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ a u b = 0)
    (h1 : card R ≤ 𝒜.nb) (h2 : card X * 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c ≤ 𝒜.nb) (h3 : card U ≤ 𝒜.nb)
    (h : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 c N (good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ scaled_ker_projection) V fun κ a => lift_equiv (q κ a) * ∏ u, lift_equiv (I κ a u)) :
    ∃ V', main_data_structure_sieve_bilinear_intersection_axioms_2 𝒜.P (𝒜.k + 1) (R := R ⊕ U × (Bool ⊕ B)) 𝒜.f
        (Sum.elim scaled_ker_projection fun r => r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none) V' ∧
      good_tuple_structure_polynomial_representation_and_determinant_solvers (𝒜.next 1) c N (good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ (Sum.elim scaled_ker_projection fun r : U × (Bool ⊕ B) =>
        r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none)) V'
        fun ω a => lift_equiv (q (fun r => ω (.inl r)) a) * ∏ u, g' (fun r => ω (.inl r)) a u fun b => ω
            (.inr (u, b)) := by
  obtain ⟨C, _, st, op, h_coeff_eq_15, h2', h_g3_fixed, h_a4_ne_zero, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := h
  refine ⟨_, hR.approximate_function (m := 𝒜.nb * (1 + 𝒜.𝓕.lw + 𝒜.𝓕.monomial_to_poly)) (ok.2.1.sub_2 le_rfl (by omega) (by omega))
    (fun κ x a => (∏ v, lift_equiv (∀ i, truncation_cone_approximation x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * lift_equiv (q κ a))
    (fun κ _ => I κ) (fun κ _ => g κ) (fun κ _ => g' κ)
    (fun κ x => by simp only [z_sub_x_ne_zero, mul_assoc])
    (fun κ x a => (central_idempotent_structure.height_prod_le fun v _ => (is_sign_type_value.lift_equiv _).term_soudpy.mul (central_idempotent_structure.height_prod_le fun j _ => 𝒜.𝓕.term_soudpy (h5 v j κ) (a
        v))).mul
      (is_sign_type_value.lift_equiv _).term_soudpy) (fun x => ?_) (fun κ _ => hg κ) (fun κ _ => hg' κ) (fun κ _ => hz κ) h3
    (le_of_eq_of_le (by ring) ok.2.2.1) ok.2.2.2, C, _, fun v i ω => st v i fun r => ω (.inl r),
    fun v j ω => op v j fun r => ω (.inl r), h_coeff_eq_15, h2', fun v i => main_hypotheses_bundle_automorphic_transfer_framework_2.comp (h_g3_fixed v i) Sum.inl,
    fun v j => main_hypotheses_bundle_automorphic_transfer_framework_2.comp (h_a4_ne_zero v j) Sum.inl, fun v j κ => 𝒜.𝓕.mono (Nat.le_succ _) (h5 v j _),
    fun κ hκ => reduction_coordinate_height_dichotomy _ hκ.zero_left_pair, fun κ o => h7 _ o, fun ω x => by simp only [mul_assoc]⟩
  rw [← ok.1]
  refine (sum_le_sum fun κ _ => sum_le_sum fun a _ =>
    product_bound_by_exponential_bounded_approximation_arrays _ _ (fun v j => op v j κ) (fun v j => h5 v j κ) a).trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (c := (2 : ℝ) ^ (card R + card X * card Λ * 𝒜.𝓕.lw))
    (by exact_mod_cast card_product_exponential_bound 𝒜.𝓕) (by positivity)).trans ?_
  rw [← pow_add]
  refine pow_le_pow_right₀ one_le_two ?_
  have := Nat.add_le_add (Nat.add_le_add h1 (Nat.mul_le_mul_right 𝒜.𝓕.lw ((Nat.mul_le_mul_left _
      h_coeff_eq_15).trans h2)))
    (Nat.mul_le_mul_right 𝒜.𝓕.monomial_to_poly ((Nat.mul_le_mul_left _ h2').trans h2))
  linarith

lemma count_product_decomposition {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) : count_in_set p = ∑ a, count_in_set fun b => p
    (a, b) := by
  simp only [card_eq_sum_indicator, Fintype.sum_prod_type]
lemma count_sum_decomposition {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) :
    count_in_set p = count_in_set (fun a => p (.inl a)) + count_in_set fun b => p (.inr b) := by
  simp only [card_eq_sum_indicator, Fintype.sum_sum_type]
lemma count_monotonicity {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) : count_in_set p ≤ count_in_set q := by
  exact le_k_sq id fun a ha => ⟨a, h a ha, rfl⟩

lemma index_to_variable {Y S U : Type} [Fintype Y] [Fintype S] [Fintype U] {W : Type} [Fintype W] [Inhabited W]
    (d : W)
    (pl : Y → X × S) (hi : pl.Injective) (T : Y → (U → W) → p_adic_condition) (T' : X × S → (U → W) → p_adic_condition)
    (h1 : ∀ y, T' (pl y) = T y) (h2 : ∀ s, (¬ ∃ y, pl y = s) → ∀ w, T' s w = lift_equiv (∀ u, w u = d))
    (G : (Y → U → W) → p_adic_condition) : ∑ a : Y → U → W, (∏ y, T y (a y)) * G a = ∑ a : X → S × U → W,
      (∏ x, ∏ s, T' (x, s) fun u => a x (s, u)) * G fun y u => a (pl y).1 ((pl y).2, u) := by
  conv_rhs => rw [sum_curry_pair]
  rw [← sum_extend_by_default (fun _ => d) pl hi]
  refine Fintype.sum_congr _ _ fun b => ?_
  show _ = (∏ x, ∏ s, T' (x, s) (b (x, s))) * G fun y => b (pl y)
  rw [← Fintype.prod_prod_type', Fintype.prod_of_injective pl hi (fun y => T y (b (pl y)))
    (fun p => if ∃ y, pl y = p then T' p (b p) else 1) (fun p hp => if_neg hp)
    fun y => by rw [if_pos ⟨y, rfl⟩, h1], ← indicator_prod_eq_forall, ← mul_assoc, ← prod_mul_distrib]
  congr 1
  refine Fintype.prod_congr _ _ fun p => ?_
  by_cases hp : ∃ y, pl y = p
  · simp [hp]
  · simp [hp, h2 p hp, funext_iff]
lemma valuation_sum_bound_valuation_height_approximation {Y S : Type} [Fintype Y] [Fintype S] (pl : Y → X × S) (hi : pl.Injective) (m : Y → ℕ)
    (m' : X → S → ℕ) (h1 : ∀ y, m' (pl y).1 (pl y).2 ≤ m y) (h2 : ∀ x s, (¬ ∃ y, pl y = (x, s)) →
        m' x s = 0) :
    ∑ x, ∑ s, m' x s ≤ ∑ y, m y := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective pl hi (fun y => m' (pl y).1 (pl y).2) (fun p => m' p.1 p.2)
    (fun p hp => h2 _ _ fun ⟨y, e⟩ => hp ⟨y, e⟩) fun _ => rfl).symm.trans_le ?_
  exact sum_le_sum fun y _ => h1 y

lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.valuation_subring_from_prime_ideal_valuation_galois_descent {S : Type} [Fintype S] (h : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 c N hypothesis_structure_nonzero_weights V germ_data_structure) (pl : (R → F) → X → X' × S)
    (cand : X' × S → X) (hc : ∀ ω x, cand (pl ω x) = x) (ho : ∀ y, with_gamma_bound 𝒜.Γ c' fun ω => pl ω (cand y)
        = y) :
    good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 (card S + c + 2 * c' + 414) N hypothesis_structure_nonzero_weights V fun ω (a : X' → S × Λ → 𝒜.W) =>
      germ_data_structure ω fun x l => a (pl ω x).1 ((pl ω x).2, l) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := h
  have hi : ∀ ω, (pl ω).Injective := fun ω a b e => by rw [← hc ω a, e, hc]
  haveI : Inhabited 𝒜.W := ⟨0⟩
  refine ⟨S × C, inferInstance, fun v p ω => @ite _ (pl ω (cand (v, p.1)) = (v, p.1))
      (Classical.propDecidable _)
      (st (cand (v, p.1)) p.2 ω) none,
    fun v p ω => @ite _ (pl ω (cand (v, p.1)) = (v, p.1)) (Classical.propDecidable _)
      (fun b : S × Λ → 𝒜.W => op (cand (v, p.1)) p.2 ω fun l => b (p.1, l)) fun _ => 1, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_⟩
  · exact (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul_left _ h1).trans ((gamma_mul_le _).trans (gamma_monotone_bounded_approximation_arrays
      (by omega))))
  · exact (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul_left _ h2).trans ((gamma_mul_le _).trans (gamma_monotone_bounded_approximation_arrays
      (by omega))))
  · exact fun v p => ((h3 (cand (v, p.1)) p.2).ite_bound (ho (v, p.1)) id none).mono (by omega)
  · exact fun v p => ((h4 (cand (v, p.1)) p.2).ite_bound (ho (v, p.1))
      (fun f (b : S × Λ → 𝒜.W) => f fun l => b (p.1, l)) fun _ => 1).mono (by omega)
  · intro v p κ; dsimp only; split_ifs
    exacts [𝒜.𝓕.project_all (h5 (cand (v, p.1)) p.2 κ) fun l => some (p.1, l), 𝒜.𝓕.ring_hom_agreement_on_vanishing_elements 1 (Or.inr rfl)]
  · intro κ hκ
    simp only [count_product_decomposition, ← sum_add_distrib]
    refine (valuation_sum_bound_valuation_height_approximation (pl κ) (hi κ) (fun y => count_in_set (st y · κ ≠ none) + count_in_set (op y · κ ≠ 1)) _ (fun y =>
        ?_)
      fun x s hn => ?_).trans (reduction_coordinate_height_dichotomy κ hκ)
    · simp only [Prod.mk.eta, hc, if_true]
      exact Nat.add_le_add le_rfl (count_monotonicity fun j hj e => hj (by rw [e]; rfl))
    · simp [show ¬ pl κ (cand (x, s)) = (x, s) from fun e => hn ⟨_, e⟩, funext_iff]
  · intro κ o
    obtain ⟨⟨x, l⟩, e, u⟩ := h7 κ o
    refine ⟨((pl κ x).1, (pl κ x).2, l), by simp [hc, e], fun ⟨x', s, l'⟩ e' => ?_⟩
    by_cases hx : pl κ (cand (x', s)) = (x', s)
    · cases u (cand (x', s), l') (by simpa [hx] using e'); rw [hx]
    · simp [hx] at e'
  · intro κ x
    refine (z_sub_x_ne_zero κ x).trans ((index_to_variable (0 : 𝒜.W) (pl κ) (hi κ)
      (fun v w => lift_equiv (∀ i, truncation_cone_approximation x (st v i κ) (w i)) * ∏ j, op v j κ w)
      (fun p w => if pl κ (cand p) = p then lift_equiv (∀ i, truncation_cone_approximation x (st (cand p) i κ) (w i)) * ∏ j, op
          (cand p) j κ w
        else lift_equiv (∀ u, w u = 0)) (fun y => by simp [hc]) (fun p hp w => if_neg fun e => hp ⟨_, e⟩)
      (germ_data_structure κ)).trans ?_)
    refine Fintype.sum_congr _ _ fun a => congrArg (· * _) (Fintype.prod_congr _ _ fun v => ?_)
    simp only [Prod.forall, Fintype.prod_prod_type]
    conv_rhs => rw [← indicator_prod_eq_forall, ← prod_mul_distrib]
    refine Fintype.prod_congr _ _ fun s => ?_
    by_cases hs : pl κ (cand (v, s)) = (v, s) <;> simp [hs, truncation_cone_approximation]

variable {Q valuation_subring_def_valuation_subring_approximation_5 filtration_index_type P : Type} [Fintype Q] [Fintype valuation_subring_def_valuation_subring_approximation_5] [Fintype filtration_index_type] [Fintype P] {en : P → Bool → filtration_index_type}
    {c₁ c₂ : ℕ}
def weighted_sum_decomposition_def {𝓦 : gate_structure} {Λ U C : Type} [Fintype U] [Fintype C] (N : ℕ) (g : (filtration_index_type → Λ → 𝓦.W) → p_adic_condition)
    (g' : (filtration_index_type → Λ ⊕ U → 𝓦.W) → Prop) (lv : filtration_index_type → U → Prop) (op : filtration_index_type → C → (Λ ⊕ U → 𝓦.W) → p_adic_condition) : Prop
        :=
  (∀ v c, 𝓦.shift_le_x _ (op v c)) ∧ ∑ v, (count_in_set (lv v) + count_in_set (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : filtration_index_type → U → 𝓦.W, (∏ v, lift_equiv (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * lift_equiv (g' fun v => Sum.elim (x v) (y v))
lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.congruence_with_auxiliary_decomposition {U C' : Type} [Fintype U] [Fintype C'] (hU : theta_function_properties_trace_identities_and_valuation_bounds 𝒜.z c₂ U) (hC : theta_function_properties_trace_identities_and_valuation_bounds 𝒜.z c₂ C')
    (witt_vector_iterated_verschiebung : Q → filtration_index_type → valuation_subring_def_valuation_subring_approximation_5 → X) (boolean_component_weight : ∀ q v, (witt_vector_iterated_verschiebung q v).Injective)
    {g : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → (filtration_index_type → Λ → 𝒜.W) → p_adic_condition} {g' : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → (filtration_index_type → Λ ⊕ U → 𝒜.W) → Prop}
    {m : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → ℕ}
    {lv : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → filtration_index_type → U → Prop} {op' : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → filtration_index_type → C' → (Λ ⊕ U → 𝒜.W) → p_adic_condition}
    (one_le_I_one : ∀ q o v u, with_gamma_bound 𝒜.Γ c₁ (lv q o · v u)) (one_le_two_pow_nat : ∀ q o v u, with_gamma_bound 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, weighted_sum_decomposition_def (𝓦 := 𝒜.augmented_at_level) (m q o ω) (g q o ω) (g' q o ω) (lv q o ω) (op' q o ω))
    (hm : ∀ ω, hypothesis_structure_nonzero_weights ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 c N hypothesis_structure_nonzero_weights V fun ω a => germ_data_structure ω a * ∏ q, ∏ o, g q o ω fun v => a (witt_vector_iterated_verschiebung q v o)) :
    good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 (c + card (Q × filtration_index_type) + c₁ + c₂ + 2) (N + N') hypothesis_structure_nonzero_weights V
      fun ω (a : X → Λ ⊕ (Q × filtration_index_type) × U → 𝒜.W) => germ_data_structure ω (fun x l => a x (.inl l)) *
        lift_equiv (∀ q o, g' q o ω fun v l => a (witt_vector_iterated_verschiebung q v o) (l.map id ((q, v), ·))) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := h
  obtain ⟨pl, hp⟩ : ∃ pl : (Q × valuation_subring_def_valuation_subring_approximation_5) × filtration_index_type → X × (Q × filtration_index_type), ∀ y, pl y = (witt_vector_iterated_verschiebung y.1.1 y.2 y.1.2, y.1.1,
      y.2) :=
    ⟨_, fun _ => rfl⟩
  have hi : pl.Injective := by
    rintro ⟨⟨q, o⟩, v⟩ ⟨⟨q', o'⟩, v'⟩ e
    simp only [hp, Prod.mk.injEq] at e
    obtain ⟨e1, rfl, rfl⟩ := e
    rw [boolean_component_weight q v e1]
  let extended_function := Function.extend pl (fun y u ω => lv y.1.1 y.1.2 ω y.2 u) fun _ _ _ => False
  let iterated_derivation_apply_derivation_chain_rule_and_partial_derivatives := Function.extend pl (fun y j ω => op' y.1.1 y.1.2 ω y.2 j) fun _ _ _ _ => 1
  have hL : ∀ p, (∀ u, with_gamma_bound 𝒜.Γ c₁ (extended_function p u)) ∧ (∀ j, with_gamma_bound 𝒜.Γ c₁ (iterated_derivation_apply_derivation_chain_rule_and_partial_derivatives p j)) ∧ ∀ j ω, 𝒜.shift_le_x _ (iterated_derivation_apply_derivation_chain_rule_and_partial_derivatives p j
      ω) := by
    intro p; by_cases hp' : ∃ y, pl y = p
    · obtain ⟨y, rfl⟩ := hp'; simp only [extended_function, iterated_derivation_apply_derivation_chain_rule_and_partial_derivatives, hi.extend_apply]
      exact ⟨one_le_I_one _ _ _, one_le_two_pow_nat _ _ _, fun j ω => (hg _ _ ω).1 _ j⟩
    · simp only [extended_function, iterated_derivation_apply_derivation_chain_rule_and_partial_derivatives, Function.extend_apply' _ _ _ hp']
      exact ⟨fun _ => with_gamma_bound.const _, fun _ => with_gamma_bound.const _, fun _ _ => 𝒜.𝓕.ring_hom_agreement_on_vanishing_elements 1 (Or.inr rfl)⟩
  have hc1 : ∀ (A B : Type) [Fintype A] [Fintype B], card A ≤ 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c → theta_function_properties_trace_identities_and_valuation_bounds 𝒜.z c₂ B →
      card (A ⊕ (Q × filtration_index_type) × B) ≤ 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms (c + card (Q × filtration_index_type) + c₁ + c₂ + 2) := fun A B _ _ hA hB =>
    Fintype.card_sum.trans_le ((gamma_add_le hA (le_trans ((theta_function_properties_trace_identities_and_valuation_bounds.ring_hom_agreement_on_vanishing_elements (Q × filtration_index_type)).height_prod_le hB) gamma_weight_function_power_bound)).trans (gamma_monotone_bounded_approximation_arrays (by
        omega)))
  refine ⟨C ⊕ (Q × filtration_index_type) × C', inferInstance,
    fun x => Sum.elim (st x) fun p ω => if extended_function (x, p.1) p.2 ω then some none else none,
    fun x => Sum.elim (fun j ω b => op x j ω fun l => b (.inl l))
      fun p ω b => iterated_derivation_apply_derivation_chain_rule_and_partial_derivatives (x, p.1) p.2 ω fun l => b (l.map id (p.1, ·)),
    hc1 _ _ h1 hU, hc1 _ _ h2 hC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x (l | p)
    · exact (h3 x l).mono (by omega)
    · exact (((hL _).1 p.2).map fun b => if b then some none else none).gamma_bound_to_self_bound.mono
        (by omega)
  · rintro x (j | p)
    · exact is_O_at_point.mono (main_hypotheses_bundle_automorphic_transfer_framework_2.map (h4 x j) fun f (b : Λ ⊕ (Q × filtration_index_type) × U → 𝒜.W) => f fun l => b (.inl l))
        (by omega)
    · exact (((hL _).2.1 p.2).map fun f (b : Λ ⊕ (Q × filtration_index_type) × U → 𝒜.W) =>
        f fun l => b (l.map id (p.1, ·))).gamma_bound_to_self_bound.mono (by omega)
  · rintro x (j | p) κ
    · exact 𝒜.𝓕.project_all (h5 x j κ) fun l => some (Sum.inl l)
    · exact 𝒜.𝓕.project_all ((hL _).2.2 p.2 κ) fun l => some (l.map id (p.1, ·))
  · intro κ hκ
    refine (sum_le_sum fun x _ => (?_ : _ ≤ (count_in_set (st x · κ ≠ none) + count_in_set (op x · κ ≠ 1)) +
      ∑ option_elim_nat, (count_in_set (extended_function (x, option_elim_nat) · κ) + count_in_set (iterated_derivation_apply_derivation_chain_rule_and_partial_derivatives (x, option_elim_nat) · κ ≠ 1)))).trans ?_
    · simp only [count_sum_decomposition, count_product_decomposition, Sum.elim_inl, Sum.elim_inr, ne_eq, ite_eq_right_iff,
        reduceCtorEq, imp_false,
        not_not, sum_add_distrib]
      rw [add_add_add_comm]
      gcongr <;> exact count_monotonicity fun j hj e => hj (by rw [e]; rfl)
    · refine sum_add_distrib.le.trans (Nat.add_le_add (reduction_coordinate_height_dichotomy κ hκ) ((valuation_sum_bound_valuation_height_approximation pl hi
        (fun y => count_in_set (lv y.1.1 y.1.2 κ y.2) + count_in_set (op' y.1.1 y.1.2 κ y.2 · ≠ 1)) _ (fun y => ?_)
        fun x s hs => ?_).trans ?_))
      · simp only [Prod.mk.eta, extended_function, iterated_derivation_apply_derivation_chain_rule_and_partial_derivatives, hi.extend_apply, le_refl]
      · simp [extended_function, iterated_derivation_apply_derivation_chain_rule_and_partial_derivatives, Function.extend_apply' _ _ _ hs, funext_iff]
      · simp only [Fintype.sum_prod_type]
        exact (sum_le_sum fun q _ => sum_le_sum fun o _ => (hg q o κ).2.1).trans (hm κ hκ)
  · intro κ o
    obtain ⟨⟨x, l⟩, e, u⟩ := h7 κ o
    refine ⟨(x, .inl l), e, ?_⟩
    rintro ⟨x', l' | p⟩ e'
    · cases u (x', l') e'; rfl
    · by_cases hc : extended_function (x', p.1) p.2 κ <;> simp [hc] at e'
  · intro κ x
    have hS : ∀ P (w : 𝒜.W), truncation_cone_approximation x (if P then some none else none) w = (¬ P → w = 0) := fun P w =>
        by
      by_cases hP : P <;> simp [truncation_cone_approximation, hP]
    have hsplit : ∀ bracket_structure : (X → Λ ⊕ (Q × filtration_index_type) × U → 𝒜.W) → p_adic_condition, ∑ a', bracket_structure a' =
        ∑ a : X → _, ∑ b : X → _, bracket_structure fun x => Sum.elim (a x) (b x) := fun bracket_structure => by
      rw [← Fintype.sum_prod_type']
      exact (((Equiv.piCongrRight fun _ => Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)).symm.sum_comp bracket_structure).symm
    haveI : Inhabited 𝒜.W := ⟨0⟩
    rw [z_sub_x_ne_zero κ x, hsplit]
    refine Fintype.sum_congr _ _ fun a => ?_
    beta_reduce
    rw [← Fintype.prod_prod_type' (f := fun q o => g q o κ fun v => a (witt_vector_iterated_verschiebung q v o))]
    simp only [(hg _ _ κ).2.2]
    rw [← sum_prod_distrib_finite, ← sum_curry_pair_type (A := Q × valuation_subring_def_valuation_subring_approximation_5) (B := filtration_index_type), mul_sum, mul_sum]
    refine (Fintype.sum_congr _ _ fun Z => ?_).trans ((index_to_variable 0 pl hi
      (fun y w => lift_equiv (∀ u, ¬ lv y.1.1 y.1.2 κ y.2 u → w u = 0) *
        ∏ j, op' y.1.1 y.1.2 κ y.2 j (Sum.elim (a (witt_vector_iterated_verschiebung y.1.1 y.2 y.1.2)) w))
      (fun p w => lift_equiv (∀ u, ¬ extended_function p u κ → w u = 0) * ∏ j, iterated_derivation_apply_derivation_chain_rule_and_partial_derivatives p j κ (Sum.elim (a p.1) w))
      (fun y => funext fun w => by simp only [extended_function, iterated_derivation_apply_derivation_chain_rule_and_partial_derivatives, hi.extend_apply]; simp only [hp])
      (fun p hp' w => by simp [extended_function, iterated_derivation_apply_derivation_chain_rule_and_partial_derivatives, Function.extend_apply' _ _ _ hp'])
      fun Z => (∏ v, lift_equiv (∀ i, truncation_cone_approximation x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * (germ_data_structure κ a *
        ∏ select_dimension : Q × valuation_subring_def_valuation_subring_approximation_5, lift_equiv (g' select_dimension.1 select_dimension.2 κ fun v => Sum.elim (a (witt_vector_iterated_verschiebung select_dimension.1 v select_dimension.2)) (Z (select_dimension,
            v))))).trans
      (Fintype.sum_congr _ _ fun b => ?_))
    · simp only [Fintype.prod_prod_type, prod_mul_distrib]; ring
    · simp only [hp, hS, Fintype.prod_sum_type, Fintype.prod_prod_type, Sum.forall, Prod.forall,
        Sum.elim_inl, Sum.elim_inr, Sum.elim_map, Function.comp_def, id_eq, ← prop_to_field_indicator_mul, ← indicator_prod_eq_forall,
        prod_mul_distrib]
      ring

lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.rho_of_Dw {U C' : Type} [Fintype U] [Fintype C'] (hU : theta_function_properties_trace_identities_and_valuation_bounds 𝒜.z c₂ U) (hC : theta_function_properties_trace_identities_and_valuation_bounds 𝒜.z c₂ C')
    (witt_vector_iterated_verschiebung : Q → filtration_index_type → valuation_subring_def_valuation_subring_approximation_5 → X) (boolean_component_weight : ∀ q v, (witt_vector_iterated_verschiebung q v).Injective) (cl : P × Fin 𝒜.z → U)
    {g : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → (filtration_index_type → Λ → 𝒜.W) → p_adic_condition} {ld : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → P → ℕ} {m : Q → valuation_subring_def_valuation_subring_approximation_5 → (R →
        F) → ℕ}
    {lv : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → filtration_index_type → U → Prop} {op' : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → filtration_index_type → C' → (Λ ⊕ U → 𝒜.W) → p_adic_condition}
    (one_le_I_one : ∀ q o v u, with_gamma_bound 𝒜.Γ c₁ (lv q o · v u)) (one_le_two_pow_nat : ∀ q o v u, with_gamma_bound 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, decomposition_bounded_approximation_arrays (𝓦 := 𝒜.augmented_at_level) (m q o ω) en (ld q o ω) (g q o ω) cl (lv q o ω) (op' q o ω))
    (hm : ∀ ω, hypothesis_structure_nonzero_weights ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 c N hypothesis_structure_nonzero_weights V fun ω a => germ_data_structure ω a * ∏ q, ∏ o, g q o ω fun v => a (witt_vector_iterated_verschiebung q v o)) :
    good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 (c + card (Q × filtration_index_type) + c₁ + c₂ + 2) (N + N') hypothesis_structure_nonzero_weights V
      fun ω (a : X → Λ ⊕ (Q × filtration_index_type) × U → 𝒜.W) => germ_data_structure ω (fun x l => a x (.inl l)) *
        lift_equiv (∀ q o, fast_growing_structure en (ld q o ω) fun v s => a (witt_vector_iterated_verschiebung q v o) (.inr ((q, v), cl s))) := by
  exact good_tuple_structure_polynomial_representation_and_determinant_solvers.congruence_with_auxiliary_decomposition (g' := fun q o ω y => fast_growing_structure en (ld q o ω) fun v s => y v (.inr (cl s))) hU hC witt_vector_iterated_verschiebung boolean_component_weight one_le_I_one
      one_le_two_pow_nat hg hm h

lemma good_tuple_structure_polynomial_representation_and_determinant_solvers.rw {T : Type} (witt_vector_iterated_verschiebung : Q → filtration_index_type → valuation_subring_def_valuation_subring_approximation_5 → X) (boolean_component_weight : ∀ q v, (witt_vector_iterated_verschiebung q v).Injective)
    {ν : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → T} (hν : ∀ q o, with_gamma_bound 𝒜.Γ c₁ (ν q o))
    (g : Q → T → (filtration_index_type → Λ → 𝒜.W) → p_adic_condition) (ld : Q → T → P → ℕ) (m : Q → T → ℕ)
    (hg : ∀ q o ω, (∀ p, ld q (ν q o ω) p ≤ 𝒜.z) ∧ m q (ν q o ω) ≤ 𝒜.z ∧
      lie_algebra_data (𝓦 := 𝒜.augmented_at_level) (m q (ν q o ω)) en (ld q (ν q o ω)) (g q (ν q o ω)))
    (hm : ∀ ω, hypothesis_structure_nonzero_weights ω → ∑ q, ∑ o, m q (ν q o ω) ≤ N')
    (h : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 c N hypothesis_structure_nonzero_weights V fun ω a => germ_data_structure ω a * ∏ q, ∏ o, g q (ν q o ω) fun v => a (witt_vector_iterated_verschiebung q v o)) :
    good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 (c + card (Q × filtration_index_type) + c₁ + card P + 5) (N + card filtration_index_type * N') hypothesis_structure_nonzero_weights V
      fun ω (a : X → Λ ⊕ (Q × filtration_index_type) × (P × Fin 𝒜.z ⊕ Fin 𝒜.z) → 𝒜.W) => germ_data_structure ω (fun x l => a x (.inl
          l)) *
        lift_equiv (∀ q o, fast_growing_structure en (ld q (ν q o ω)) fun v s => a (witt_vector_iterated_verschiebung q v o) (.inr ((q, v), .inl s))) := by
  have key : ∀ q t, ∃ lv op, (∃ o ω, ν q o ω = t) → decomposition_bounded_approximation_arrays (𝓦 := 𝒜.augmented_at_level) (C := Fin 𝒜.z) (card filtration_index_type * m q
      t) en
      (ld q t) (g q t) (Sum.inl (β := Fin 𝒜.z)) lv op := fun q t => by
    by_cases hex : ∃ o ω, ν q o ω = t
    · obtain ⟨o, ω, rfl⟩ := hex
      exact (lie_algebra_data.bound_witness (hg q o ω).2.2 (hg q o ω).1 (hg q o ω).2.1).imp fun _ => .imp fun _ h _ => h
    · exact ⟨fun _ _ => False, fun _ _ _ => 1, fun h => (hex h).elim⟩
  choose theta_abelian_variety_heights h_o_le_p effective_transfer_hyp using key
  refine (good_tuple_structure_polynomial_representation_and_determinant_solvers.rho_of_Dw (((theta_function_properties_trace_identities_and_valuation_bounds.ring_hom_agreement_on_vanishing_elements P).height_prod_le theta_function_properties_trace_identities_and_valuation_bounds.fin).height_sum_le_bounded_arithmetic_instances_3 theta_function_properties_trace_identities_and_valuation_bounds.fin) (theta_function_properties_trace_identities_and_valuation_bounds.fin.mono (by omega)) witt_vector_iterated_verschiebung boolean_component_weight Sum.inl
    (fun q o v u => (hν q o).map fun t => theta_abelian_variety_heights q t v u) (fun q o v u => (hν q o).map fun t => h_o_le_p q t
        v u)
    (fun q o ω => effective_transfer_hyp q _ ⟨o, ω, rfl⟩) (fun ω hω => ?_) h).mono (by omega) le_rfl
  simp only [← mul_sum]; exact Nat.mul_le_mul_left _ (hm ω hω)
end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
