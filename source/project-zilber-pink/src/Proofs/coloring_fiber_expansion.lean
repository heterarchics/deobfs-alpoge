module

public import Proofs.product_sum_decomposition
public import Proofs.tensor_product_bound

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding.polynomial_data_structure

section good_parameters_structure_diophantine_approximation_parameters
variable {P : Type} [Fintype P] [DecidableEq P] (f : P → Fin 3 → ℚ)

theorem sum_over_colorings_product_identity (S : Finset P) :
    ∑ w : P → Fin 3, (if ({p | w p = 2} : Finset P) = S then ∏ p, f p (w p) else 0) =
      ∏ p, if p ∈ S then f p 2 else f p 0 + f p 1 := by
  have h : ∀ p, (if p ∈ S then f p 2 else f p 0 + f p 1) =
      ∑ c, if (c = 2 ↔ p ∈ S) then f p c else 0 := fun p => by
    by_cases hp : p ∈ S <;> simp [hp, Fin.sum_univ_three]
  simp_rw [h, Fintype.prod_sum, prod_ite_zero]
  exact sum_congr rfl fun w _ => by simp [Finset.ext_iff]

theorem constrained_sum_in_zmultiples (hs : ∀ p, ∃ n : ℤ, f p 0 + f p 1 + f p 2 = n)
    (h2 : ∀ p, ∃ n : ℤ, f p 2 = 2 * n) (A : ℕ) :
    ∑ w : P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) ∈
      AddSubgroup.zmultiples (2 ^ A : ℚ) := by
  choose n hn using hs
  choose m hm using h2
  rw [← sum_fiberwise univ fun w : P → Fin 3 => ({p | w p = 2} : Finset P)]
  refine sum_mem fun S _ => ?_
  simp +contextual only [sum_filter]
  by_cases h : A ≤ #S
  · simp only [if_pos h]
    rw [sum_over_colorings_product_identity]
    have e1 : ∏ p ∈ S, (if p ∈ S then f p 2 else f p 0 + f p 1) = ∏ p ∈ S, (2 * (m p : ℚ)) :=
      prod_congr rfl fun p hp => by rw [if_pos hp, hm]
    have e2 : ∏ p ∈ Sᶜ, (if p ∈ S then f p 2 else f p 0 + f p 1) =
        ∏ p ∈ Sᶜ, ((n p : ℚ) - 2 * m p) :=
      prod_congr rfl fun p hp => by rw [if_neg (mem_compl.1 hp), ← hm p, ← hn p]; ring
    refine AddSubgroup.mem_zmultiples_iff.2
      ⟨2 ^ (#S - A) * (∏ p ∈ S, m p) * ∏ p ∈ Sᶜ, (n p - 2 * m p), ?_⟩
    rw [← prod_mul_prod_compl S, e1, e2, prod_mul_distrib, prod_const, zsmul_eq_mul]
    push_cast
    rw [← pow_sub_mul_pow (2 : ℚ) h]
    ring
  · simp only [if_neg h, ite_self, sum_const_zero]; exact zero_mem _

end good_parameters_structure_diophantine_approximation_parameters

theorem exists_depth_n_exact_extension (θ : ℝ) (A : ℕ) :
    ∃ m t : ℤ, 0 ≤ (t : ℝ) / 2 ^ A ∧ (t : ℝ) / 2 ^ A ≤ 1 ∧ |θ - m - t / 2 ^ A| ≤ 1 / 2 ^ A := by
  have h2 : (0 : ℝ) < 2 ^ A := by positivity
  have h1 := Int.floor_le (Int.fract θ * 2 ^ A)
  have h3 := Int.lt_floor_add_one (Int.fract θ * 2 ^ A)
  have h4 := Int.fract_nonneg θ
  have h5 := Int.fract_lt_one θ
  refine ⟨⌊θ⌋, ⌊Int.fract θ * 2 ^ A⌋, div_nonneg (Int.cast_nonneg (Int.floor_nonneg.2
    (by positivity))) h2.le, (div_le_one h2).2 (h1.trans (mul_le_of_le_one_left h2.le h5.le)), ?_⟩
  rw [Int.self_sub_floor, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2]; linarith
  · have : (⌊Int.fract θ * 2 ^ A⌋ : ℝ) / 2 ^ A ≤ Int.fract θ := (div_le_iff₀ h2).2 h1
    have : 0 ≤ 1 / (2 : ℝ) ^ A := by positivity
    linarith

abbrev sub_module_closure_inductive (g k j : ℕ) := Fin j → dense_embedding_data g → Fin k → Fin 3

abbrev transcendence_setup_transcendence_approximation_main (g k j : ℕ) := Fin j × dense_embedding_data g × Fin k

variable {g k j : ℕ} {Q : Type}

theorem card_D_pos : Fintype.card (transcendence_setup_transcendence_approximation_main g k j) = j * k * g ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; ring

def flat : sub_module_closure_inductive g k j ≃ (transcendence_setup_transcendence_approximation_main g k j → Fin 3) where
  toFun ω p := ω p.1 p.2.1 p.2.2
  invFun w i s l := w (i, s, l)

def rational_num_bound (ω : sub_module_closure_inductive g k j) (c : Fin 3) : ℕ := #{p | flat ω p = c}

theorem color_count_decomposition (ω : sub_module_closure_inductive g k j) (c : Fin 3) : rational_num_bound ω c = ∑ i, ∑ s, #{l | ω i s l = c} := by
  simp only [rational_num_bound, card_filter, Fintype.sum_prod_type]; rfl

def fiber_count_table (ω : sub_module_closure_inductive g k j) (i : Fin j) : graph_size_condition g k := fun s c =>
  ⟨#{l | ω i s l = c}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin k))⟩

theorem membership_in_iff (ω : sub_module_closure_inductive g k j) (A A' : ℕ) :
    fiber_count_table ω ∈ phi_from_scaled g k j A A' ↔ rational_num_bound ω 2 < A ∧ rational_num_bound ω 1 < A' := by
  have h : ∀ i s, ∑ c, #{l | ω i s l = c} = k := fun i s =>
    (card_eq_sum_card_fiberwise (f := ω i s) (s := univ) (t := univ)
      fun _ _ => mem_univ _).symm.trans (by simp)
  simp [phi_from_scaled, fiber_count_table, color_count_decomposition, h]

variable [Fintype Q] [DecidableEq Q] (L : Fin 3 → (augmented_label → Q) → ℚ)

def tensor_table_evaluate (ω : sub_module_closure_inductive g k j) (x : weighted_family g → Fin j → Fin k → Q) : ℚ :=
  ∏ i, tensor_product_sum (fun s => product_eval L (ω i s)) fun e => x e i

theorem expansion_as_sum_over_colorings (h : L 0 + L 1 + L 2 = tensor_balance_indicator Q) (x : weighted_family g → Fin j → Fin k → Q) :
    nat_poly_bound_growth_bound_predicates j (tensor_balance_indicator_extended g (Fin k → Q)) x = ∑ ω : sub_module_closure_inductive g k j, tensor_table_evaluate L ω x := by
  rw [← constant_function_product_reduction, total_sum_equals_cardinality L h, sum_exchange]
  simp only [nat_poly_bound_growth_bound_predicates, Finset.sum_apply, tensor_table_evaluate]
  rw [Fintype.prod_sum]

theorem type_distribution_as_sum (τ : graph_size_condition g k) : extract_fin_option L τ = ∑ w : dense_embedding_data g → Fin k → Fin 3,
    if ∀ s c, #{l | w s l = c} = τ s c then tensor_product_sum fun s => product_eval L (w s) else 0 := by
  have h : ∀ s, tensor_product_bound_product L k (fun c => (τ s c : ℕ)) = ∑ w : Fin k → Fin 3,
      if ∀ c, #{l | w l = c} = (τ s c : ℕ) then product_eval L w else 0 := fun s => by
    funext z; simp [tensor_product_bound_product, product_eval, Finset.sum_apply, ite_apply]
  simp only [extract_fin_option, h, sum_exchange, conditional_product_evaluation]

theorem product_expansion_over_colorings (τ : Fin j → graph_size_condition g k) (x : weighted_family g → Fin j → Fin k → Q) :
    indexed_mul (X := fun _ _ => Fin k → Q) (fun i => extract_fin_option L (τ i)) x =
      ∑ ω : sub_module_closure_inductive g k j, if fiber_count_table ω = τ then tensor_table_evaluate L ω x else 0 := by
  simp only [indexed_mul, type_distribution_as_sum, Finset.sum_apply, ite_apply, Pi.zero_apply]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [prod_ite_zero]
  simp [funext_iff, Fin.ext_iff, fiber_count_table, tensor_table_evaluate]

theorem bounded_sum_expansion (A A' : ℕ) (x : weighted_family g → Fin j → Fin k → Q) :
    ∑ τ ∈ phi_from_scaled g k j A A', indexed_mul (X := fun _ _ => Fin k → Q) (fun i => extract_fin_option L (τ i)) x =
      ∑ ω : sub_module_closure_inductive g k j, if rational_num_bound ω 2 < A ∧ rational_num_bound ω 1 < A' then tensor_table_evaluate L ω x else 0 := by
  simp only [product_expansion_over_colorings]
  rw [sum_comm]
  simp only [sum_ite_eq, membership_in_iff]

theorem eq_sum_products (ω : sub_module_closure_inductive g k j) (x : weighted_family g → Fin j → Fin k → Q) :
    tensor_table_evaluate L ω x = ∑ E : Fin j → joint_entropy_with_auxiliary g → Fin k → Q, if ∀ i p, E i (contract_triple_to_pair p) = x p i then
      ∏ p : transcendence_setup_transcendence_approximation_main g k j, L (flat ω p) (fun l => E p.1 (expand_pair_to_triple p.2.1 l) p.2.2) else 0 := by
  simp only [tensor_table_evaluate, tensor_product_sum, product_eval]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun E _ => ?_
  rw [prod_ite_zero]
  simp [Fintype.prod_prod_type, flat]

variable {L} {e b : ℝ}

theorem divisibility_of_truncated_sum (h : matrix_split_data L e b) (A : ℕ) (x : weighted_family g → Fin j → Fin k → Q) :
    ∃ n : ℤ, ∑ ω : sub_module_closure_inductive g k j, (if A ≤ rational_num_bound ω 2 then tensor_table_evaluate L ω x else 0) = 2 ^ A * n := by
  have key : ∑ ω : sub_module_closure_inductive g k j, (if A ≤ rational_num_bound ω 2 then tensor_table_evaluate L ω x else 0) ∈
      AddSubgroup.zmultiples (2 ^ A : ℚ) := by
    simp only [← sum_filter, eq_sum_products]
    rw [sum_comm]
    refine sum_mem fun E _ => ?_
    have hm := constrained_sum_in_zmultiples (fun (p : transcendence_setup_transcendence_approximation_main g k j) c => L c fun l => E p.1 (expand_pair_to_triple p.2.1 l) p.2.2)
      (fun p => by
        have := congrFun h.sum fun l => E p.1 (expand_pair_to_triple p.2.1 l) p.2.2
        simp only [Pi.add_apply, tensor_balance_indicator] at this
        split_ifs at this
        exacts [⟨1, by rw [Int.cast_one]; exact this⟩, ⟨0, by rw [Int.cast_zero]; exact this⟩])
      (fun p => h.even _) A
    rw [← flat.sum_comp, ← sum_filter] at hm
    exact hm
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 key
  exact ⟨n, by rw [← hn, zsmul_eq_mul, mul_comm]⟩

theorem matrix_split_data.s_nonneg (h : matrix_split_data L e b) : 0 ≤ e := by
  exact (sum_nonneg fun _ _ => abs_nonneg _).trans h.small

theorem single_term_bound_coloring_fiber_product_expansion (h : matrix_split_data L e b) {A' : ℕ} {ω : sub_module_closure_inductive g k j} (hω : A' ≤ rational_num_bound ω 1)
    (x : weighted_family g → Fin j → Fin k → Q) : |(tensor_table_evaluate L ω x : ℝ)| ≤ e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (s := {p | flat ω p = 1}) hω
  rcases h with ⟨-, -, h1, h2, h3, h4, h5⟩
  refine le_trans (b := ∏ p : transcendence_setup_transcendence_approximation_main g k j, ∑ z, |(L (flat ω p) z : ℝ)|) ?_
    ((prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      fun p _ => (?_ : _ ≤ if p ∈ S then e else b)).trans_eq ?_)
  · simp only [tensor_table_evaluate, Rat.cast_prod, abs_prod]
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => product_triangle_inequality_bound _ _).trans_eq ?_
    simp only [abs_sum_product_factorization, Fintype.prod_prod_type]
    rfl
  · split_ifs with hp
    · rw [(mem_filter.1 (hS hp)).2]; exact h1
    · rcases (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) (flat ω p) with hc | hc | hc <;>
        rw [hc] <;> linarith
  · rw [prod_ite, prod_const, prod_const]
    simp [filter_mem_eq_inter, filter_not, card_univ_diff, hcard]
    left; ring_nf

theorem partial_sum_bound_coloring_fiber_product_expansion (h : matrix_split_data L e b) (A A' : ℕ) (x : weighted_family g → Fin j → Fin k → Q) :
    |((∑ ω : sub_module_closure_inductive g k j, if rational_num_bound ω 2 < A ∧ A' ≤ rational_num_bound ω 1 then tensor_table_evaluate L ω x else 0 : ℚ) : ℝ)| ≤
      3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  have hB : 0 ≤ e ^ A' * b ^ (j * k * g ^ 2 - A') :=
    mul_nonneg (pow_nonneg (matrix_split_data.s_nonneg h) _) (pow_nonneg (zero_le_one.trans h.one_le) _)
  have hc : Fintype.card (sub_module_closure_inductive g k j) = 3 ^ (j * k * g ^ 2) := by
    rw [Fintype.card_congr flat, Fintype.card_fun, card_D_pos, Fintype.card_fin]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_card_nsmul _ _ (e ^ A' * b ^ (j * k * g ^ 2 - A')) fun ω _ => ?_).trans ?_)
  · split_ifs with hω
    exacts [single_term_bound_coloring_fiber_product_expansion h hω.2 x, by simpa using hB]
  · rw [card_univ, hc, nsmul_eq_mul]; push_cast; exact le_of_eq (by ring)

theorem three_term_max_bound (h : matrix_split_data L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (weighted_family g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * nat_poly_bound_growth_bound_predicates j (tensor_balance_indicator_extended g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ phi_from_scaled g k j A A',
          (indexed_mul (X := fun _ _ => Fin k → Q) (fun i => extract_fin_option L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  obtain ⟨m, t, height_of_finite_family_nonneg, main_hypothesis_bundle_instance, hθ⟩ := exists_depth_n_exact_extension θ A
  choose n hn using fun x : weighted_family g → Fin j → Fin k → Q => divisibility_of_truncated_sum h A x
  obtain ⟨ι, hι⟩ : ∃ ι : _ → ℤ, ∀ x, ((nat_poly_bound_growth_bound_predicates j (tensor_balance_indicator_extended g (Fin k → Q)) x : ℚ) : ℝ) = ι x ∧
      |(ι x : ℝ)| ≤ 1 :=
    ⟨fun x => if ∀ i d l, x (d, true, l) i = x (d, false, l) i then 1 else 0,
      fun x => by beta_reduce; rw [boolean_independence_indicator]; split_ifs <;> simp⟩
  refine ⟨t / 2 ^ A, fun x => m * ι x + t * n x, fun x => ?_⟩
  have hP := (expansion_as_sum_over_colorings L h.sum x).trans (sum_congr rfl fun ω _ =>
    (by split_ifs <;> first | (simp; done) | (exfalso; omega) : tensor_table_evaluate L ω x =
      (if A ≤ rational_num_bound ω 2 then tensor_table_evaluate L ω x else 0) + (if rational_num_bound ω 2 < A ∧ rational_num_bound ω 1 < A' then tensor_table_evaluate L ω x
        else 0) + if rational_num_bound ω 2 < A ∧ A' ≤ rational_num_bound ω 1 then tensor_table_evaluate L ω x else 0))
  rw [sum_add_distrib, sum_add_distrib, hn] at hP
  have hP' := congrArg (Rat.cast : ℚ → ℝ) hP
  have hD := partial_sum_bound_coloring_fiber_product_expansion h A A' x
  rw [← Rat.cast_sum, bounded_sum_expansion]
  push_cast at hP' hD ⊢
  have h_theta_le_bound : |(t : ℝ) / 2 ^ A| ≤ 1 := abs_le.2 ⟨by linarith, main_hypothesis_bundle_instance⟩
  have h1 := mul_le_mul hθ (hι x).2 (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul h_theta_le_bound hD (abs_nonneg _) zero_le_one
  rw [← abs_mul] at h1 h2
  convert (abs_add_le _ _).trans (add_le_add h1 h2) using 2
  have hc : (t : ℝ) / 2 ^ A * 2 ^ A = t := div_mul_cancel₀ _ (by positivity)
  all_goals first | ring1 |
    linear_combination (θ - t / 2 ^ A) * (hι x).1 + t / 2 ^ A * hP' + n x * hc

end weierstrass_curve_lattice_embedding.polynomial_data_structure

end entropy_decomposition_determinant
