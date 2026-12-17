module

public import Proofs.predicate_counting_lemmas

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure filter_family_structure where
  W : Type
  [choice_I2_lower_bound : Fintype W] [choice_alpha_exponential_bound : Zero W]
  tale_point_data : ℕ → ∀ Λ : Type, ((Λ → W) → weight_data) → Prop
  multi_poly_index_map : ∀ {i Λ Λ' f}, tale_point_data i Λ f → ∀ r : Λ → Option Λ', tale_point_data i Λ' fun a => f fun j => (r j).elim 0 a
  eq : ∀ {i Λ} (j k : Λ), tale_point_data i Λ fun a => is_unit_of_is_unit_submodule (a j = a k)
  const_nat_is_pred : ∀ {i Λ} (c : weight_data), c = 0 ∨ c = 1 → tale_point_data i Λ fun _ => c
  mono : ∀ {i i' Λ f}, i ≤ i' → tale_point_data i Λ f → tale_point_data i' Λ f
  D : ℕ
  equiv_fin_to_finsupp : ℕ
  lw : ℕ
  poly_range_in_domain : ∀ {i Λ f}, tale_point_data i Λ f → ∀ a, support_in_range 0 i (f a)
  hermitian_norm : ∀ {i Λ f}, tale_point_data i Λ f → ∀ a, hermitian_norm D (f a) ≤ 2 ^ equiv_fin_to_finsupp
  card : card W ≤ 2 ^ lw
attribute [instance] filter_family_structure.choice_I2_lower_bound filter_family_structure.choice_alpha_exponential_bound
abbrev filter_family_structure.at (𝓕 : filter_family_structure) (i : ℕ) : gate_structure := ⟨𝓕.W, 𝓕.tale_point_data i, 𝓕.multi_poly_index_map, 𝓕.eq, 𝓕.const_nat_is_pred⟩

structure augmented_filter_structure where
  𝓕 : filter_family_structure
  delta_integrality_condition : Type
  [fin : Fintype delta_integrality_condition]
  z : ℕ
  [hz : Fact (2 ≤ z)]
  Γ : growth_data_sorting_network_permutation_bounds (Fin z) z
  P : approx_params
  p : parameter_tuple_circuit_complexity_encoding
  k : ℕ
  km : ℕ
  σ₁ : ℕ
  nb : ℕ
  f : (delta_integrality_condition → 𝓕.W) → weight_data
attribute [instance] augmented_filter_structure.hz augmented_filter_structure.fin
abbrev augmented_filter_structure.augmented_at_level (𝒜 : augmented_filter_structure) : gate_structure := 𝒜.𝓕.at (𝒜.P.i₀ + 𝒜.k)
abbrev augmented_filter_structure.W (𝒜 : augmented_filter_structure) := 𝒜.𝓕.W
abbrev augmented_filter_structure.tale_point_data (𝒜 : augmented_filter_structure) := 𝒜.𝓕.tale_point_data (𝒜.P.i₀ + 𝒜.k)
abbrev augmented_filter_structure.up (𝒜 : augmented_filter_structure) (c : ℕ) : augmented_filter_structure := { 𝒜 with Γ := 𝒜.Γ.up c }
abbrev augmented_filter_structure.next (𝒜 : augmented_filter_structure) (e : ℕ) : augmented_filter_structure := { 𝒜 with k := 𝒜.k + e }
def augmented_filter_structure.density_condition_good_points_density (𝒜 : augmented_filter_structure) : Prop := 𝒜.𝓕.D = 𝒜.P.dual_basis_structure_galois_valuation_descent.D ∧ 𝒜.P.dual_basis_structure_galois_valuation_descent.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.km) 𝒜.P.h ∧
  𝒜.P.c + 𝒜.P.Q * 𝒜.nb * (𝒜.𝓕.lw + 𝒜.𝓕.equiv_fin_to_finsupp + 𝒜.p.m + 3) + 𝒜.P.dual_basis_structure_galois_valuation_descent.s ≤ 𝒜.P.h ∧ 𝒜.p.tendsto_cubic_bound 𝒜.P.h (𝒜.P.Q * 𝒜.nb) 𝒜.P.σ
def good_basis_data {R : Type} [Fintype R] (σ₁ : ℕ) (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (κ : R → F) : Prop := ∀ j, homogeneous_independent_count_bound approximation_step_frobenius_approximation_convergence κ j ≤ σ₁

variable {𝒜 : augmented_filter_structure} {X X' R R' Λ : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ]
  {c c' N N' : ℕ}

def valuation_compatible_data (𝒜 : augmented_filter_structure) (c N : ℕ) (full_data_transcendence_bounded_freeness : (R → F) → Prop) (V : (R → F) → (𝒜.delta_integrality_condition → 𝒜.W) → weight_data)
    (specialization_structure_main : (R → F) → (X → Λ → 𝒜.W) → weight_data) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (st : X → Λ → (R → F) → Option (Option 𝒜.delta_integrality_condition))
    (op : X → C → (R → F) → (Λ → 𝒜.W) → weight_data), card Λ ≤ 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c ∧ card C ≤ 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c ∧
    (∀ v i, with_gamma_self_bound 𝒜.Γ c (st v i)) ∧ (∀ v j, with_gamma_self_bound 𝒜.Γ c (op v j)) ∧ (∀ v j κ, 𝒜.tale_point_data _ (op v j κ)) ∧
    (∀ κ, full_data_transcendence_bounded_freeness κ → ∑ v, (count_in_set (st v · κ ≠ none) + count_in_set (op v · κ ≠ 1)) ≤ N) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some o)) ∧
    ∀ κ x, V κ x = ∑ a : X → Λ → 𝒜.W,
      (∏ v, is_unit_of_is_unit_submodule (∀ i, truncation_cone_approximation x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * specialization_structure_main κ a

variable {specialization_structure_main : (R → F) → (X → Λ → 𝒜.W) → weight_data} {full_data_transcendence_bounded_freeness : (R → F) → Prop} {V : (R → F) → (𝒜.delta_integrality_condition → 𝒜.W) → weight_data}
lemma valuation_compatible_data.mono (h : valuation_compatible_data 𝒜 c N full_data_transcendence_bounded_freeness V specialization_structure_main) (hc : c ≤ c') (hN : N ≤ N') : valuation_compatible_data 𝒜 c' N' full_data_transcendence_bounded_freeness V specialization_structure_main := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := h
  exact ⟨C, _, st, op, h1.trans (gamma_monotone_bounded_approximation_arrays hc), h2.trans (gamma_monotone_bounded_approximation_arrays hc), fun v i => (h3 v i).mono hc,
    fun v i => (h4 v i).mono hc, h5, fun κ hκ => (reduction_coordinate_height_dichotomy κ hκ).trans hN, h7⟩
lemma valuation_compatible_data.up (h : valuation_compatible_data 𝒜 c N full_data_transcendence_bounded_freeness V specialization_structure_main) : valuation_compatible_data (𝒜.up c) 0 N full_data_transcendence_bounded_freeness V specialization_structure_main := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5⟩ := h
  exact ⟨C, _, st, op, h1.trans (by simp [growth_data_sorting_network_permutation_bounds.up, growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms]), h2.trans (by simp [growth_data_sorting_network_permutation_bounds.up, growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms]),
    fun v i => (h3 v i).up, fun v i => (h4 v i).up, h5⟩
lemma valuation_compatible_data.congr (h : valuation_compatible_data 𝒜 c N full_data_transcendence_bounded_freeness V specialization_structure_main) {dual_eval_map_2} (e : ∀ ω a, dual_eval_map_2 ω a = specialization_structure_main ω a) : valuation_compatible_data 𝒜 c N full_data_transcendence_bounded_freeness V dual_eval_map_2 := by
  rwa [funext₂ e]
lemma sum_inl_le (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (extend_indexed_option : R' → Option (ℕ × Bool)) (ω : R ⊕ R' → F) (j : ℕ × Bool) :
    homogeneous_independent_count_bound approximation_step_frobenius_approximation_convergence (fun r => ω (.inl r)) j ≤ homogeneous_independent_count_bound (Sum.elim approximation_step_frobenius_approximation_convergence extend_indexed_option) ω j :=
  card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn
lemma good_basis_data.sum_elim_inl {σ₁ : ℕ} {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)} {extend_indexed_option : R' → Option (ℕ × Bool)} {ω : R ⊕ R' → F}
    (h : good_basis_data σ₁ (Sum.elim approximation_step_frobenius_approximation_convergence extend_indexed_option) ω) : good_basis_data σ₁ approximation_step_frobenius_approximation_convergence fun r => ω (.inl r) :=
  fun j => (sum_inl_le approximation_step_frobenius_approximation_convergence extend_indexed_option ω j).trans (h j)
lemma good_basis_data.zero_2 (σ₁ : ℕ) (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) : good_basis_data σ₁ approximation_step_frobenius_approximation_convergence 0 := fun j => by simp [homogeneous_independent_count_bound]

private lemma product_bound_bounded_approximation_arrays {𝓕 : filter_family_structure} {i : ℕ} {C : Type} [Fintype C] (t : X → Prop) (q : Prop)
    (op : X → C → (Λ → 𝓕.W) → weight_data) (h : ∀ v j, 𝓕.tale_point_data i _ (op v j)) (a : X → Λ → 𝓕.W) :
    hermitian_norm 𝓕.D ((∏ v, is_unit_of_is_unit_submodule (t v) * ∏ j, op v j (a v)) * is_unit_of_is_unit_submodule q) ≤ 2 ^ (card X * card C * 𝓕.equiv_fin_to_finsupp) := by
  have node : ∀ v, hermitian_norm 𝓕.D (is_unit_of_is_unit_submodule (t v) * ∏ j, op v j (a v)) ≤ 2 ^ (card C * 𝓕.equiv_fin_to_finsupp) := fun v =>
    calc _ ≤ hermitian_norm 𝓕.D (is_unit_of_is_unit_submodule (t v)) * hermitian_norm 𝓕.D (∏ j, op v j (a v)) := sup_det_mul_bound
      _ ≤ 1 * ∏ j, hermitian_norm 𝓕.D (op v j (a v)) :=
        mul_le_mul (weight_valuation_le_one _) (weight_finset_prod_le_circuit_complexity_encoding ..) (sup_det_nonneg ..) zero_le_one
      _ ≤ 1 * ∏ _j : C, (2 : ℝ) ^ 𝓕.equiv_fin_to_finsupp :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => sup_det_nonneg ..) fun j _ => 𝓕.hermitian_norm (h v j) _) zero_le_one
      _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]
  calc _ ≤ hermitian_norm 𝓕.D (∏ v, is_unit_of_is_unit_submodule (t v) * ∏ j, op v j (a v)) * hermitian_norm 𝓕.D (is_unit_of_is_unit_submodule q) := sup_det_mul_bound
    _ ≤ (∏ v, hermitian_norm 𝓕.D (is_unit_of_is_unit_submodule (t v) * ∏ j, op v j (a v))) * 1 :=
      mul_le_mul (weight_finset_prod_le_circuit_complexity_encoding ..) (weight_valuation_le_one _) (sup_det_nonneg ..) (prod_nonneg fun _ _ => sup_det_nonneg ..)
    _ ≤ (∏ _v : X, (2 : ℝ) ^ (card C * 𝓕.equiv_fin_to_finsupp)) * 1 :=
      mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => sup_det_nonneg ..) fun v _ => node v) zero_le_one
    _ = _ := by rw [mul_one, prod_const, card_univ, ← pow_mul, mul_comm, mul_assoc]

private lemma card_function_space_bound_bounded_approximation_arrays_2 (𝓕 : filter_family_structure) :
    card (R → F) * card (X → Λ → 𝓕.W) ≤ 2 ^ (card R + card X * card Λ * 𝓕.lw) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, ZMod.card, pow_add, ← pow_mul, mul_comm _ 𝓕.lw,
    pow_mul 2 𝓕.lw, mul_comm (card X)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left 𝓕.card _)

theorem valuation_compatible_data.hensel_derivative_val_one_factorization {U B : Type} [Fintype U] [Fintype B] {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)} (ok : 𝒜.density_condition_good_points_density) (hk : 𝒜.k < 𝒜.km)
    (hR : main_data_structure_sieve_bilinear_intersection_axioms_2 𝒜.P 𝒜.k 𝒜.f approximation_step_frobenius_approximation_convergence V) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (I : (R → F) → (X → Λ → 𝒜.W) → U → Prop)
    (g : (R → F) → (X → Λ → 𝒜.W) → U → optional_bool → weight_data) (g' : (R → F) → (X → Λ → 𝒜.W) → U → (Bool ⊕ B → F) → weight_data)
    (hg : ∀ κ a u, derivation_on_polynomial_ring 𝒜.P.dual_basis_structure_galois_valuation_descent.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (I κ a u) (g κ a u))
    (hg' : ∀ κ a u s, g κ a u s = ∑ b : Bool ⊕ B → F, is_unit_of_is_unit_submodule (∀ c, b (.inl c) = is_unit_of_is_unit_submodule (s = some c)) * g' κ a u b)
    (hz : ∀ κ a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ a u b = 0)
    (h1 : card R ≤ 𝒜.nb) (h2 : card X * 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c ≤ 𝒜.nb) (h3 : card U ≤ 𝒜.nb)
    (h : valuation_compatible_data 𝒜 c N (good_basis_data 𝒜.σ₁ approximation_step_frobenius_approximation_convergence) V fun κ a => is_unit_of_is_unit_submodule (q κ a) * ∏ u, is_unit_of_is_unit_submodule (I κ a u)) :
    ∃ V', main_data_structure_sieve_bilinear_intersection_axioms_2 𝒜.P (𝒜.k + 1) (R := R ⊕ U × (Bool ⊕ B)) 𝒜.f
        (Sum.elim approximation_step_frobenius_approximation_convergence fun r => r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none) V' ∧
      valuation_compatible_data (𝒜.next 1) c N (good_basis_data 𝒜.σ₁ (Sum.elim approximation_step_frobenius_approximation_convergence fun r : U × (Bool ⊕ B) =>
        r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none)) V'
        fun ω a => is_unit_of_is_unit_submodule (q (fun r => ω (.inl r)) a) * ∏ u, g' (fun r => ω (.inl r)) a u fun b => ω (.inr (u, b)) := by
  obtain ⟨C, _, st, op, hΛ, hC, one_le_I1, one_le_two_pow_nat, h_extra_37, hN, h_v_bound_4, hV⟩ := h
  obtain ⟨hD, hF, hc, h_good_regime⟩ := ok
  let M : (R → F) → (𝒜.delta_integrality_condition → 𝒜.W) → (X → Λ → 𝒜.W) → weight_data := fun κ x a =>
    (∏ v, is_unit_of_is_unit_submodule (∀ i, truncation_cone_approximation x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * is_unit_of_is_unit_submodule (q κ a)
  have hep : ∀ κ x a, support_in_range 0 (𝒜.P.i₀ + 𝒜.k) (M κ x a) := fun κ x a =>
    (support_in_range.prod_2 fun v _ => (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul (support_in_range.prod_2 fun j _ => 𝒜.𝓕.poly_range_in_domain (h_extra_37 v j κ) _)).mul (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain
  have card_prod_le_nb : card X * card Λ ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hΛ).trans h2
  have hXC : card X * card C ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hC).trans h2
  have h_red : ∀ x, ∑ κ, ∑ a, hermitian_norm 𝒜.P.dual_basis_structure_galois_valuation_descent.D (M κ x a) ≤ 2 ^ (𝒜.nb * (1 + 𝒜.𝓕.lw + 𝒜.𝓕.equiv_fin_to_finsupp)) := fun x =>
    calc _ ≤ ∑ _κ : R → F, ∑ _a : X → Λ → 𝒜.W, (2 : ℝ) ^ (card X * card C * 𝒜.𝓕.equiv_fin_to_finsupp) :=
          sum_le_sum fun κ _ => sum_le_sum fun a _ => hD ▸ product_bound_bounded_approximation_arrays _ _ (op · · κ) (h_extra_37 · · κ) a
      _ = (card (R → F) * card (X → Λ → 𝒜.W) : ℕ) * 2 ^ (card X * card C * 𝒜.𝓕.equiv_fin_to_finsupp) := by
          simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      _ ≤ 2 ^ (card R + card X * card Λ * 𝒜.𝓕.lw) * 2 ^ (card X * card C * 𝒜.𝓕.equiv_fin_to_finsupp) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_function_space_bound_bounded_approximation_arrays_2 𝒜.𝓕) (by positivity)
      _ ≤ _ := by
          rw [← pow_add, mul_add, mul_add, mul_one]
          exact pow_le_pow_right₀ one_le_two
            (add_le_add (add_le_add h1 (Nat.mul_le_mul_right _ card_prod_le_nb)) (Nat.mul_le_mul_right _ hXC))
  have hF' : 𝒜.P.dual_basis_structure_galois_valuation_descent.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.k + 1) 𝒜.P.h := hF.sub_2 le_rfl (by omega) (by omega)
  refine ⟨_, hR.hensel_derivative_val_one_factorization hF' M (fun κ _ => I κ) (fun κ _ => g κ) (fun κ _ => g' κ)
    (fun κ x => by simp only [hV, M, mul_assoc]) hep h_red (fun κ _ => hg κ) (fun κ _ => hg' κ) (fun κ _ => hz κ) h3
    (le_of_eq_of_le (by ring) hc) h_good_regime, C, inferInstance, fun v i ω => st v i fun r => ω (.inl r),
    fun v j ω => op v j fun r => ω (.inl r), hΛ, hC, fun v i => computable_with_exp_bound.comp (one_le_I1 v i) Sum.inl,
    fun v j => computable_with_exp_bound.comp (one_le_two_pow_nat v j) Sum.inl, fun v j ω => 𝒜.𝓕.mono (Nat.le_succ _) (h_extra_37 ..),
    fun ω hω => hN _ hω.sum_elim_inl, fun ω => h_v_bound_4 _, fun ω x => ?_⟩
  simp only [M, mul_assoc]

lemma prod_decompose {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) : count_in_set p = ∑ a, count_in_set fun b => p (a, b) := by
  simp only [counting_of_eq_sum_indicator, Fintype.sum_prod_type]
lemma sum_decompose {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) :
    count_in_set p = count_in_set (fun a => p (.inl a)) + count_in_set fun b => p (.inr b) := by simp only [counting_of_eq_sum_indicator, Fintype.sum_sum_type]
lemma mono_2 {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) : count_in_set p ≤ count_in_set q :=
  le_k_sq id fun a ha => ⟨a, h a ha, rfl⟩

lemma index_to_variable {Y S U : Type} [Fintype Y] [Fintype S] [Fintype U] {W : Type} [Fintype W] [Inhabited W] (d : W)
    (pl : Y → X × S) (hi : pl.Injective) (T : Y → (U → W) → weight_data) (T' : X × S → (U → W) → weight_data)
    (h1 : ∀ y, T' (pl y) = T y) (h2 : ∀ s, (¬ ∃ y, pl y = s) → ∀ w, T' s w = is_unit_of_is_unit_submodule (∀ u, w u = d))
    (G : (Y → U → W) → weight_data) : ∑ a : Y → U → W, (∏ y, T y (a y)) * G a = ∑ a : X → S × U → W,
      (∏ x, ∏ s, T' (x, s) fun u => a x (s, u)) * G fun y u => a (pl y).1 ((pl y).2, u) := by
  rw [sum_curry_pair, ← sum_extend_by_default (fun _ => d) _ hi]
  refine sum_congr rfl fun a _ => ?_
  rw [← Fintype.prod_prod_type fun s => T' s (a s), ← mul_assoc, ← prod_ite_eq_ite_all,
    Fintype.prod_of_injective pl hi _ (fun s => if ∃ y, pl y = s then T' s (a s) else 1)
      (fun s hs => ite_eq_right hs) fun y => by rw [ite_eq_left ⟨y, rfl⟩, h1], ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun s _ => by split_ifs with h <;> simp [h, h2 s, funext_iff]
lemma sum_bound_via_injection_bounded_approximation_arrays_2 {Y S : Type} [Fintype Y] [Fintype S] (pl : Y → X × S) (hi : pl.Injective) (m : Y → ℕ)
    (m' : X → S → ℕ) (h1 : ∀ y, m' (pl y).1 (pl y).2 ≤ m y) (h2 : ∀ x s, (¬ ∃ y, pl y = (x, s)) → m' x s = 0) :
    ∑ x, ∑ s, m' x s ≤ ∑ y, m y := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_of_injective pl hi _ _ (fun s => h2 _ _) fun _ => rfl]
  exact sum_le_sum fun y _ => h1 y

lemma valuation_compatible_data.var_selector {S : Type} [Fintype S] (h : valuation_compatible_data 𝒜 c N full_data_transcendence_bounded_freeness V specialization_structure_main) (pl : (R → F) → X → X' × S)
    (cand : X' × S → X) (hc : ∀ ω x, cand (pl ω x) = x) (ho : ∀ y, with_gamma_bound 𝒜.Γ c' fun ω => pl ω (cand y) = y) :
    valuation_compatible_data 𝒜 (card S + c + 2 * c' + 414) N full_data_transcendence_bounded_freeness V fun ω (a : X' → S × Λ → 𝒜.W) =>
      specialization_structure_main ω fun x l => a (pl ω x).1 ((pl ω x).2, l) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := h
  have hi : ∀ ω, (pl ω).Injective := fun ω => Function.LeftInverse.injective (hc ω)
  have k : ∀ m, m ≤ 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c → card S * m ≤ 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms (card S + c + 2 * c' + 414) := fun m h =>
    (Nat.mul_le_mul_left _ h).trans ((gamma_mul_le _).trans (gamma_monotone_bounded_approximation_arrays (by omega)))
  refine ⟨S × C, inferInstance, _, _, by simpa using k _ h1, by simpa using k _ h2,
    fun v i => ((h3 (cand (v, i.1)) i.2).computable_if_computable_function_closure_5 (ho (v, i.1)) id none).mono (by omega),
    fun v j => ((h4 (cand (v, j.1)) j.2).computable_if_computable_function_closure_5 (ho (v, j.1))
      (fun f (a : S × Λ → _) => f fun l => a (j.1, l)) 1).mono (by omega),
    fun v j κ => ?_, fun κ hκ => le_trans ?_ (reduction_coordinate_height_dichotomy κ hκ), fun κ o => ?_, fun κ x => ?_⟩
  ·
    split_ifs
    exacts [gate_structure.comp (𝓦 := 𝒜.augmented_at_level) (h5 ..) _, 𝒜.𝓕.const_nat_is_pred 1 (.inr rfl)]
  ·
    simp only [prod_decompose, ← sum_add_distrib]
    refine sum_bound_via_injection_bounded_approximation_arrays_2 _ (hi κ) _ _ (fun y => ?_) fun x s h => ?_
    · simp only [Prod.mk.eta, hc, ite_true]
      exact add_le_add le_rfl (mono_2 fun j => mt fun e => by rw [e]; rfl)
    · simp [not_exists.1 h _]
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨((pl κ p.1).1, (pl κ p.1).2, p.2), by simpa [hc] using a, fun q hq => ?_⟩
    dsimp only at hq
    split_ifs at hq with e
    cases b (_, _) hq
    rw [e]
  ·
    have : Inhabited 𝒜.W := ⟨0⟩
    rw [z_sub_x_ne_zero, index_to_variable 0 _ (hi κ) (fun v w => is_unit_of_is_unit_submodule (∀ i, truncation_cone_approximation x (st v i κ) (w i)) * ∏ j, op v j κ w) (fun s w => is_unit_of_is_unit_submodule (∀ i,
      truncation_cone_approximation x (if pl κ (cand s) = s then st (cand s) i κ else none) (w i)) * ∏ j, if pl κ (cand s) = s then
      op (cand s) j κ w else 1) (by simp [hc]) fun s h w => by simp [not_exists.1 h _, truncation_cone_approximation]]
    simp only [prod_mul_distrib, prod_ite_eq_ite_all, Fintype.prod_prod_type, Prod.forall, id, ite_apply, Pi.one_apply]

variable {Q valuation_subring_def_valuation_subring_approximation_5 lattice_splitting_condition P : Type} [Fintype Q] [Fintype valuation_subring_def_valuation_subring_approximation_5] [Fintype lattice_splitting_condition] [Fintype P] {en : P → Bool → lattice_splitting_condition} {c₁ c₂ : ℕ}
def multilinear_decomposition_condition {𝓦 : gate_structure} {Λ U C : Type} [Fintype U] [Fintype C] (N : ℕ) (g : (lattice_splitting_condition → Λ → 𝓦.W) → weight_data)
    (g' : (lattice_splitting_condition → Λ ⊕ U → 𝓦.W) → Prop) (lv : lattice_splitting_condition → U → Prop) (op : lattice_splitting_condition → C → (Λ ⊕ U → 𝓦.W) → weight_data) : Prop :=
  (∀ v c, 𝓦.tale_point_data _ (op v c)) ∧ ∑ v, (count_in_set (lv v) + count_in_set (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : lattice_splitting_condition → U → 𝓦.W, (∏ v, is_unit_of_is_unit_submodule (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * is_unit_of_is_unit_submodule (g' fun v => Sum.elim (x v) (y v))
lemma valuation_compatible_data.complexity_bound_with_sum_type {U C' : Type} [Fintype U] [Fintype C'] (hU : cost_structure 𝒜.z c₂ U) (hC : cost_structure 𝒜.z c₂ C')
    (witt_vector_iterated_verschiebung : Q → lattice_splitting_condition → valuation_subring_def_valuation_subring_approximation_5 → X) (ratio_le_sum_cross : ∀ q v, (witt_vector_iterated_verschiebung q v).Injective)
    {g : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → (lattice_splitting_condition → Λ → 𝒜.W) → weight_data} {g' : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → (lattice_splitting_condition → Λ ⊕ U → 𝒜.W) → Prop}
    {m : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → ℕ}
    {lv : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → lattice_splitting_condition → U → Prop} {op' : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → lattice_splitting_condition → C' → (Λ ⊕ U → 𝒜.W) → weight_data}
    (one_le_I1 : ∀ q o v u, with_gamma_bound 𝒜.Γ c₁ (lv q o · v u)) (one_le_two_pow_nat : ∀ q o v u, with_gamma_bound 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, multilinear_decomposition_condition (𝓦 := 𝒜.augmented_at_level) (m q o ω) (g q o ω) (g' q o ω) (lv q o ω) (op' q o ω))
    (hm : ∀ ω, full_data_transcendence_bounded_freeness ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : valuation_compatible_data 𝒜 c N full_data_transcendence_bounded_freeness V fun ω a => specialization_structure_main ω a * ∏ q, ∏ o, g q o ω fun v => a (witt_vector_iterated_verschiebung q v o)) :
    valuation_compatible_data 𝒜 (c + card (Q × lattice_splitting_condition) + c₁ + c₂ + 2) (N + N') full_data_transcendence_bounded_freeness V
      fun ω (a : X → Λ ⊕ (Q × lattice_splitting_condition) × U → 𝒜.W) => specialization_structure_main ω (fun x l => a x (.inl l)) *
        is_unit_of_is_unit_submodule (∀ q o, g' q o ω fun v l => a (witt_vector_iterated_verschiebung q v o) (l.map id ((q, v), ·))) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := h
  let pl : (Q × valuation_subring_def_valuation_subring_approximation_5) × lattice_splitting_condition → X × Q × lattice_splitting_condition := fun s => (witt_vector_iterated_verschiebung s.1.1 s.2 s.1.2, s.1.1, s.2)
  have hi : pl.Injective := by
    rintro ⟨⟨q, o⟩, v⟩ ⟨⟨q', o'⟩, v'⟩ h
    obtain ⟨h, rfl, rfl⟩ : witt_vector_iterated_verschiebung q v o = witt_vector_iterated_verschiebung q' v' o' ∧ q = q' ∧ v = v' := by simpa [pl] using h
    rw [ratio_le_sum_cross _ _ h]
  have k : ∀ (A B : Type) [Fintype A] [Fintype B], card A ≤ 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c → cost_structure 𝒜.z c₂ B →
      card (A ⊕ (Q × lattice_splitting_condition) × B) ≤ 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms (c + card (Q × lattice_splitting_condition) + c₁ + c₂ + 2) := fun A B _ _ a b => by
    rw [Fintype.card_sum]
    exact (gamma_add_le a (le_trans ((cost_structure.const_nat_is_pred _).prod_2 b) gamma_weight_function_power_bound)).trans (gamma_monotone_bounded_approximation_arrays (by omega))
  obtain ⟨L, L1, L2⟩ : ∃ L : X × Q × lattice_splitting_condition → (R → F) → (U → Prop) × (C' → (Λ ⊕ U → 𝒜.W) → weight_data),
      (∀ s, L (pl s) = fun ω => (lv s.1.1 s.1.2 ω s.2, op' s.1.1 s.1.2 ω s.2)) ∧
      ∀ y, (¬ ∃ s, pl s = y) → L y = fun _ => (fun _ => False, fun _ => 1) :=
    ⟨Function.extend pl _ _, hi.extend_apply _ _, fun y => Function.extend_apply' _ _ _⟩
  have pade_approximation_main : ∀ y, (∀ u, with_gamma_bound 𝒜.Γ c₁ fun ω => (L y ω).1 u) ∧ (∀ u, with_gamma_bound 𝒜.Γ c₁ fun ω => (L y ω).2 u) ∧
      ∀ ω u, 𝒜.tale_point_data _ ((L y ω).2 u) := fun y => by
    by_cases e : ∃ s, pl s = y
    · obtain ⟨s, rfl⟩ := e; rw [L1]; exact ⟨one_le_I1 _ _ _, one_le_two_pow_nat _ _ _, fun ω => (hg ..).1 _⟩
    · rw [L2 y e]; exact ⟨fun _ => with_gamma_bound.const _, fun _ => with_gamma_bound.const _, fun _ _ => 𝒜.𝓕.const_nat_is_pred 1 (.inr rfl)⟩
  refine ⟨C ⊕ (Q × lattice_splitting_condition) × C', inferInstance, fun v => Sum.elim (st v) fun i ω =>
    if (L (v, i.1) ω).1 i.2 then some none else none, fun v => Sum.elim (fun j ω a => op v j ω fun l => a (.inl l))
    fun j ω a => (L (v, j.1) ω).2 j.2 fun l => a (l.map id (j.1, ·)), k _ _ h1 hU, k _ _ h2 hC, ?_, ?_, ?_,
    fun κ hκ => ?_, fun κ o => ?_, fun ω x => ?_⟩
  ·
    rintro v (i | i)
    exacts [(h3 ..).mono (by omega), (((pade_approximation_main _).1 _).map fun p => if p then some none else none).gamma_bound_to_self_bound.mono (by omega)]
  ·
    rintro v (i | i)
    exacts [with_gamma_self_bound.mono (computable_with_exp_bound.map (h4 ..) fun f (a : _ ⊕ _ → _) => f fun l => a (.inl l)) (by omega),
      (((pade_approximation_main _).2.1 _).map fun f (a : _ ⊕ _ → _) => f fun l => a (l.map id (i.1, ·))).gamma_bound_to_self_bound.mono (by omega)]
  ·
    rintro v (i | i) κ
    exacts [gate_structure.comp (𝓦 := 𝒜.augmented_at_level) (h5 ..) _, gate_structure.comp (𝓦 := 𝒜.augmented_at_level) ((pade_approximation_main _).2.2 _ _) _]
  ·
    simp only [sum_decompose, prod_decompose (α := Q × lattice_splitting_condition), Sum.elim_inl, Sum.elim_inr]
    rw [sum_congr rfl fun v _ => by rw [add_add_add_comm, ← sum_add_distrib], sum_add_distrib]
    refine add_le_add (le_trans (sum_le_sum fun v _ => add_le_add le_rfl
      (mono_2 fun j => mt fun e => by rw [e]; rfl)) (reduction_coordinate_height_dichotomy κ hκ)) (le_trans (sum_bound_via_injection_bounded_approximation_arrays_2 pl hi (fun s =>
      count_in_set (lv s.1.1 s.1.2 κ s.2) + count_in_set (op' s.1.1 s.1.2 κ s.2 · ≠ 1)) _ (fun y => ?_) fun x s h => ?_)
      (le_trans ?_ (hm κ hκ)))
    · simp only [Prod.mk.eta, L1]
      exact add_le_add (mono_2 (by simp)) (mono_2 fun j => mt fun e => by rw [e]; rfl)
    · simp [L2 _ h, funext_iff]
    · simp only [Fintype.sum_prod_type]
      exact sum_le_sum fun q _ => sum_le_sum fun o _ => (hg ..).2.1
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨(p.1, .inl p.2), a, ?_⟩
    rintro ⟨v, i | i⟩ hq
    · cases b (_, _) hq; rfl
    · simp at hq
  have e1 : ∀ G : (X → Λ ⊕ (Q × lattice_splitting_condition) × U → 𝒜.W) → weight_data,
      ∑ a, G a = ∑ a : X → Λ → 𝒜.W, ∑ y : X → _ → 𝒜.W, G fun x => Sum.elim (a x) (y x) := fun G => by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
      fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
      fun a => by congr 1; ext x (l | l) <;> rfl
  rw [z_sub_x_ne_zero, e1]
  refine sum_congr rfl fun a _ => ?_
  simp only [(hg _ _ _).2.2]
  rw [← Fintype.prod_prod_type' (fun (q : Q) (o : valuation_subring_def_valuation_subring_approximation_5) => _), ← sum_prod_distrib_finite, ← sum_curry_pair_type]
  have : Inhabited 𝒜.W := ⟨0⟩
  have := index_to_variable 0 pl hi _ (fun s w => is_unit_of_is_unit_submodule (∀ u, ¬ (L s ω).1 u → w u = 0) * ∏ j, (L s ω).2 j (Sum.elim (a s.1) w))
    (fun _ => rfl) (fun s h w => by simp [L2 s h])
    fun y => ∏ s : Q × valuation_subring_def_valuation_subring_approximation_5, is_unit_of_is_unit_submodule (g' s.1 s.2 ω fun v => Sum.elim (a (witt_vector_iterated_verschiebung s.1 v s.2)) (y (s, v)))
  simp only [L1, Fintype.prod_prod_type (α₁ := Q × valuation_subring_def_valuation_subring_approximation_5), ← prod_mul_distrib] at this
  rw [this, mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e2 : ∀ v s, (fun l => Sum.elim (a v) (y v) (Sum.map id (s, ·) l)) = Sum.elim (a v) fun u => y v (s, u) :=
    fun v s => by ext (l | l) <;> rfl
  have phi_preserves_sum_condition : ∀ (p : Prop) w, truncation_cone_approximation x (if p then some none else none) w ↔ (¬ p → w = 0) := fun p w => by
    by_cases p <;> simp [*, truncation_cone_approximation]
  simp only [Sum.forall, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, e2, phi_preserves_sum_condition, ← prop_to_field_indicator_mul, prod_mul_distrib,
    Fintype.prod_prod_type (α₁ := Q × lattice_splitting_condition), Prod.forall (α := Q × lattice_splitting_condition), ← prod_ite_eq_ite_all (X := Q × lattice_splitting_condition),
    Fintype.prod_prod_type (α₁ := Q) (α₂ := valuation_subring_def_valuation_subring_approximation_5), ← prod_ite_eq_ite_all (X := Q), ← prod_ite_eq_ite_all (X := valuation_subring_def_valuation_subring_approximation_5), pl]
  rw [prod_congr rfl fun q _ => prod_congr rfl fun o _ => congrArg (fun w => is_unit_of_is_unit_submodule (g' q o ω w))
    (funext fun v => e2 (witt_vector_iterated_verschiebung q v o) (q, v))]
  ring

lemma valuation_compatible_data.complexity_bound_with_indexed_constraint {U C' : Type} [Fintype U] [Fintype C'] (hU : cost_structure 𝒜.z c₂ U) (hC : cost_structure 𝒜.z c₂ C')
    (witt_vector_iterated_verschiebung : Q → lattice_splitting_condition → valuation_subring_def_valuation_subring_approximation_5 → X) (ratio_le_sum_cross : ∀ q v, (witt_vector_iterated_verschiebung q v).Injective) (cl : P × Fin 𝒜.z → U)
    {g : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → (lattice_splitting_condition → Λ → 𝒜.W) → weight_data} {ld : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → P → ℕ} {m : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → ℕ}
    {lv : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → lattice_splitting_condition → U → Prop} {op' : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → lattice_splitting_condition → C' → (Λ ⊕ U → 𝒜.W) → weight_data}
    (one_le_I1 : ∀ q o v u, with_gamma_bound 𝒜.Γ c₁ (lv q o · v u)) (one_le_two_pow_nat : ∀ q o v u, with_gamma_bound 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, def_bounded_approximation_arrays_3 (𝓦 := 𝒜.augmented_at_level) (m q o ω) en (ld q o ω) (g q o ω) cl (lv q o ω) (op' q o ω))
    (hm : ∀ ω, full_data_transcendence_bounded_freeness ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : valuation_compatible_data 𝒜 c N full_data_transcendence_bounded_freeness V fun ω a => specialization_structure_main ω a * ∏ q, ∏ o, g q o ω fun v => a (witt_vector_iterated_verschiebung q v o)) :
    valuation_compatible_data 𝒜 (c + card (Q × lattice_splitting_condition) + c₁ + c₂ + 2) (N + N') full_data_transcendence_bounded_freeness V
      fun ω (a : X → Λ ⊕ (Q × lattice_splitting_condition) × U → 𝒜.W) => specialization_structure_main ω (fun x l => a x (.inl l)) *
        is_unit_of_is_unit_submodule (∀ q o, graded_submodule_family en (ld q o ω) fun v s => a (witt_vector_iterated_verschiebung q v o) (.inr ((q, v), cl s))) :=
  valuation_compatible_data.complexity_bound_with_sum_type (g' := fun q o ω w => graded_submodule_family en (ld q o ω) fun v s => w v (.inr (cl s))) hU hC witt_vector_iterated_verschiebung ratio_le_sum_cross one_le_I1 one_le_two_pow_nat hg hm h

lemma valuation_compatible_data.rw {T : Type} (witt_vector_iterated_verschiebung : Q → lattice_splitting_condition → valuation_subring_def_valuation_subring_approximation_5 → X) (ratio_le_sum_cross : ∀ q v, (witt_vector_iterated_verschiebung q v).Injective)
    {ν : Q → valuation_subring_def_valuation_subring_approximation_5 → (R → F) → T} (hν : ∀ q o, with_gamma_bound 𝒜.Γ c₁ (ν q o))
    (g : Q → T → (lattice_splitting_condition → Λ → 𝒜.W) → weight_data) (ld : Q → T → P → ℕ) (m : Q → T → ℕ)
    (hg : ∀ q o ω, (∀ p, ld q (ν q o ω) p ≤ 𝒜.z) ∧ m q (ν q o ω) ≤ 𝒜.z ∧
      circuit_decomposition_def (𝓦 := 𝒜.augmented_at_level) (m q (ν q o ω)) en (ld q (ν q o ω)) (g q (ν q o ω)))
    (hm : ∀ ω, full_data_transcendence_bounded_freeness ω → ∑ q, ∑ o, m q (ν q o ω) ≤ N')
    (h : valuation_compatible_data 𝒜 c N full_data_transcendence_bounded_freeness V fun ω a => specialization_structure_main ω a * ∏ q, ∏ o, g q (ν q o ω) fun v => a (witt_vector_iterated_verschiebung q v o)) :
    valuation_compatible_data 𝒜 (c + card (Q × lattice_splitting_condition) + c₁ + card P + 5) (N + card lattice_splitting_condition * N') full_data_transcendence_bounded_freeness V
      fun ω (a : X → Λ ⊕ (Q × lattice_splitting_condition) × (P × Fin 𝒜.z ⊕ Fin 𝒜.z) → 𝒜.W) => specialization_structure_main ω (fun x l => a x (.inl l)) *
        is_unit_of_is_unit_submodule (∀ q o, graded_submodule_family en (ld q (ν q o ω)) fun v s => a (witt_vector_iterated_verschiebung q v o) (.inr ((q, v), .inl s))) := by
  choose lv op H using fun q n => show ∃ lv, ∃ op : lattice_splitting_condition → Fin 𝒜.z → _, (∃ o ω, ν q o ω = n) →
      def_bounded_approximation_arrays_3 (𝓦 := 𝒜.augmented_at_level) (U := P × Fin 𝒜.z ⊕ Fin 𝒜.z) (card lattice_splitting_condition * m q n) en (ld q n) (g q n) Sum.inl lv op by
    by_cases hn : ∃ o ω, ν q o ω = n
    · obtain ⟨o, ω, rfl⟩ := hn
      obtain ⟨lv, op, h⟩ := (hg q o ω).2.2.preimage_2 (hg q o ω).1 (hg q o ω).2.1
      exact ⟨lv, op, fun _ => h⟩
    · exact ⟨default, default, fun h => absurd h hn⟩
  exact valuation_compatible_data.complexity_bound_with_indexed_constraint (((cost_structure.const_nat_is_pred P).prod_2 cost_structure.fin).G_sum cost_structure.fin) (cost_structure.fin.mono (by omega)) witt_vector_iterated_verschiebung ratio_le_sum_cross _
    (fun q o v u => (hν q o).map (lv q · v u)) (fun q o v u => (hν q o).map (op q · v u))
    (fun q o ω => H _ _ ⟨o, ω, rfl⟩)
    (fun ω hω => by simp only [← mul_sum]; exact Nat.mul_le_mul_left _ (hm ω hω)) h
end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
