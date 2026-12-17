module

public import Proofs.integral_fiber_expansion
public import Proofs.symmetric_function_coloring

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding.polynomial_data_structure

section parameter_constraints_structure_lattice_approximation_construction
variable {P : Type} [Fintype P] [DecidableEq P] (f : P → Fin 3 → ℚ)

theorem sum_over_colorings_indicator (S : Finset P) :
    ∑ w : P → Fin 3, (if ({p | w p = 2} : Finset P) = S then ∏ p, f p (w p) else 0) =
      ∏ p, if p ∈ S then f p 2 else f p 0 + f p 1 := by
  have hp : ∀ p, (if p ∈ S then f p 2 else f p 0 + f p 1) = ∑ c, if (c = 2 ↔ p ∈ S) then f p c else 0 := by
    intro p
    by_cases h : p ∈ S <;> simp [h, Fin.sum_univ_three]
  simp only [hp, Fintype.prod_sum, Fintype.prod_ite_zero]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  simp [Finset.ext_iff]

theorem divisibility_of_partial_sum (hs : ∀ p, ∃ n : ℤ, f p 0 + f p 1 + f p 2 = n) (h2 : ∀ p, ∃ n : ℤ, f p 2 = 2 * n) (A : ℕ) :
    ∑ w : P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) ∈ AddSubgroup.zmultiples (2 ^ A : ℚ) := by
  choose m hm using hs
  choose n hn using h2
  have weighted_sum_eq_3 : ∑ w : P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) =
      ∑ S : Finset P, if A ≤ #S then ∏ p, (if p ∈ S then f p 2 else f p 0 + f p 1) else 0 := by
    rw [← sum_fiberwise univ fun w : P → Fin 3 => ({p | w p = 2} : Finset P)]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_over_colorings_indicator, sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2], sum_filter]
    split_ifs <;> simp
  rw [weighted_sum_eq_3]
  refine sum_mem fun S _ => ?_
  split_ifs with hS
  · refine ⟨2 ^ (#S - A) * ∏ p, if p ∈ S then n p else m p - 2 * n p, ?_⟩
    have hp : ∀ p, (if p ∈ S then f p 2 else f p 0 + f p 1) =
        (if p ∈ S then 2 else 1) * ((if p ∈ S then n p else m p - 2 * n p : ℤ) : ℚ) := by
      intro p
      split_ifs
      · exact hn p
      · push_cast; linarith [hm p, hn p]
    simp only [hp, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, zsmul_eq_mul]
    rw [← pow_sub_mul_pow (2 : ℚ) hS]
    push_cast
    ring
  · exact zero_mem _

end parameter_constraints_structure_lattice_approximation_construction

theorem extend_metric_to_depth_n (θ : ℝ) (A : ℕ) :
    ∃ m t : ℤ, 0 ≤ (t : ℝ) / 2 ^ A ∧ (t : ℝ) / 2 ^ A ≤ 1 ∧ |θ - m - t / 2 ^ A| ≤ 1 / 2 ^ A := by
  have hp : (0 : ℝ) < 2 ^ A := by positivity
  have h0 := Int.fract_nonneg θ
  have h1 := Int.fract_lt_one θ
  have h2 := Int.floor_le (Int.fract θ * 2 ^ A)
  have h3 := Int.lt_floor_add_one (Int.fract θ * 2 ^ A)
  refine ⟨⌊θ⌋, ⌊Int.fract θ * 2 ^ A⌋, by positivity, ?_, ?_⟩
  · rw [div_le_one hp]; nlinarith
  · rw [Int.self_sub_floor, sub_div' hp.ne', abs_div, abs_of_pos hp, abs_of_nonneg (by linarith)]
    gcongr
    linarith

abbrev sub_module_closure_inductive (g k j : ℕ) := Fin j → dense_embedding_data g → Fin k → Fin 3

abbrev nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 (g k j : ℕ) := Fin j × dense_embedding_data g × Fin k

variable {g k j : ℕ} {Q : Type}

theorem flat_index_cardinality : Fintype.card (nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 g k j) = j * k * g ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  ring

def flat : sub_module_closure_inductive g k j ≃ (nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 g k j → Fin 3) where
  toFun ω p := ω p.1 p.2.1 p.2.2
  invFun w i s l := w (i, s, l)

def color_count (ω : sub_module_closure_inductive g k j) (c : Fin 3) : ℕ := #{p | flat ω p = c}

theorem count_coloring_fibers (ω : sub_module_closure_inductive g k j) (c : Fin 3) : color_count ω c = ∑ i, ∑ s, #{l | ω i s l = c} := by
  simp only [color_count, card_filter, Fintype.sum_prod_type]
  rfl

def fiber_count_table (ω : sub_module_closure_inductive g k j) (i : Fin j) : graph_size_index_function g k := fun s c =>
  ⟨#{l | ω i s l = c}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin k))⟩

theorem fiber_count_table_membership (ω : sub_module_closure_inductive g k j) (A A' : ℕ) :
    fiber_count_table ω ∈ eval_with_bound g k j A A' ↔ color_count ω 2 < A ∧ color_count ω 1 < A' := by
  have h : ∀ i s, ∑ c, #{l | ω i s l = c} = k := fun i s => by
    rw [← card_eq_sum_card_fiberwise (t := univ) fun _ _ => mem_univ _, card_univ, Fintype.card_fin]
  simp [eval_with_bound, fiber_count_table, count_coloring_fibers, h]

variable [Fintype Q] [DecidableEq Q] (L : Fin 3 → (augmented_label → Q) → ℚ)

def gen_element_of_index_schanuel_main_existence (ω : sub_module_closure_inductive g k j) (x : weighted_family g → Fin j → Fin k → Q) : ℚ :=
  ∏ i, tensor_product_sum (fun s => product_eval L (ω i s)) fun e => x e i

theorem sum_over_colorings_decomposition (h : L 0 + L 1 + L 2 = tensor_balance_indicator Q) (x : weighted_family g → Fin j → Fin k → Q) :
    power_2 j (tensor_balance_indicator_extended g (Fin k → Q)) x = ∑ ω : sub_module_closure_inductive g k j, gen_element_of_index_schanuel_main_existence L ω x := by
  rw [← integral_identity_coloring_fiber_product_expansion, power_sum_expansion L h, sum_exchange]
  simp only [power_2, Finset.sum_apply, Fintype.prod_sum, gen_element_of_index_schanuel_main_existence]

theorem local_factor_expansion (τ : graph_size_index_function g k) : transport_object L τ = ∑ w : dense_embedding_data g → Fin k → Fin 3,
    if ∀ s c, #{l | w s l = c} = τ s c then tensor_product_sum fun s => product_eval L (w s) else 0 := by
  simp only [transport_object, symmetric_function_decomposition_coloring_fiber_product_expansion]
  rw [sum_exchange]
  refine sum_congr rfl fun w _ => ?_
  rw [integral_if_condition]

theorem product_expansion_by_coloring (τ : Fin j → graph_size_index_function g k) (x : weighted_family g → Fin j → Fin k → Q) :
    indexed_mul (X := fun _ _ => Fin k → Q) (fun i => transport_object L (τ i)) x =
      ∑ ω : sub_module_closure_inductive g k j, if fiber_count_table ω = τ then gen_element_of_index_schanuel_main_existence L ω x else 0 := by
  simp only [indexed_mul, local_factor_expansion, Finset.sum_apply, Fintype.prod_sum, ite_apply, Pi.zero_apply,
    Fintype.prod_ite_zero, gen_element_of_index_schanuel_main_existence]
  refine sum_congr rfl fun ω _ => ?_
  congr 1
  simp only [funext_iff, fiber_count_table, Fin.ext_iff]

theorem bounded_sum_expansion (A A' : ℕ) (x : weighted_family g → Fin j → Fin k → Q) :
    ∑ τ ∈ eval_with_bound g k j A A', indexed_mul (X := fun _ _ => Fin k → Q) (fun i => transport_object L (τ i)) x =
      ∑ ω : sub_module_closure_inductive g k j, if color_count ω 2 < A ∧ color_count ω 1 < A' then gen_element_of_index_schanuel_main_existence L ω x else 0 := by
  simp only [product_expansion_by_coloring]
  rw [sum_comm]
  simp only [sum_ite_eq, fiber_count_table_membership]

theorem coloring_product_expansion (ω : sub_module_closure_inductive g k j) (x : weighted_family g → Fin j → Fin k → Q) :
    gen_element_of_index_schanuel_main_existence L ω x = ∑ E : Fin j → joint_entropy_with_auxiliary g → Fin k → Q, if ∀ i p, E i (contract_triple_to_pair p) = x p i then
      ∏ p : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 g k j, L (flat ω p) (fun l => E p.1 (expand_pair_to_triple p.2.1 l) p.2.2) else 0 := by
  simp only [gen_element_of_index_schanuel_main_existence, tensor_product_sum, Fintype.prod_sum, Fintype.prod_ite_zero, Fintype.prod_prod_type, product_eval]
  refine sum_congr rfl fun E _ => ?_
  congr

variable {L} {e b : ℝ}

theorem divisibility_by_power_of_two (h : matrix_split_data L e b) (A : ℕ) (x : weighted_family g → Fin j → Fin k → Q) :
    ∃ n : ℤ, ∑ ω : sub_module_closure_inductive g k j, (if A ≤ color_count ω 2 then gen_element_of_index_schanuel_main_existence L ω x else 0) = 2 ^ A * n := by
  have hs : ∀ z, ∃ n : ℤ, L 0 z + L 1 z + L 2 z = n := fun z => by
    refine ⟨if ∀ i, z (i, true) = z (i, false) then 1 else 0, (congrFun h.sum z).trans ?_⟩
    rw [tensor_balance_indicator]
    split_ifs <;> simp
  suffices H : ∑ ω : sub_module_closure_inductive g k j, (if A ≤ color_count ω 2 then gen_element_of_index_schanuel_main_existence L ω x else 0) ∈ AddSubgroup.zmultiples (2 ^ A : ℚ) by
    obtain ⟨n, hn⟩ := H
    exact ⟨n, by rw [← hn, mul_comm]; exact zsmul_eq_mul ..⟩
  have hswap : ∑ ω : sub_module_closure_inductive g k j, (if A ≤ color_count ω 2 then gen_element_of_index_schanuel_main_existence L ω x else 0) =
      ∑ E : Fin j → joint_entropy_with_auxiliary g → Fin k → Q, if ∀ i p, E i (contract_triple_to_pair p) = x p i then
        ∑ w : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 g k j → Fin 3, (if A ≤ #{p | w p = 2} then
          ∏ p : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 g k j, L (w p) (fun l => E p.1 (expand_pair_to_triple p.2.1 l) p.2.2) else 0) else 0 := by
    simp only [coloring_product_expansion, ← flat.sum_comp, Finset.ite_sum_zero]
    rw [sum_comm]
    refine sum_congr rfl fun E _ => sum_congr rfl fun ω _ => ?_
    rw [color_count, ← ite_and, ← ite_and]
    exact if_congr and_comm rfl rfl
  rw [hswap]
  refine sum_mem fun E _ => ?_
  split_ifs
  · exact divisibility_of_partial_sum (fun (p : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 g k j) c => L c fun l => E p.1 (expand_pair_to_triple p.2.1 l) p.2.2) (fun _ => hs _)
      (fun _ => h.even _) A
  · exact zero_mem _

theorem matrix_split_data.nonneg_s (h : matrix_split_data L e b) : 0 ≤ e := (sum_nonneg fun _ _ => abs_nonneg _).trans h.small

theorem per_coloring_bound (h : matrix_split_data L e b) {A' : ℕ} {ω : sub_module_closure_inductive g k j} (hω : A' ≤ color_count ω 1)
    (x : weighted_family g → Fin j → Fin k → Q) : |(gen_element_of_index_schanuel_main_existence L ω x : ℝ)| ≤ e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  have he := matrix_split_data.nonneg_s h
  have hb := h.one_le
  obtain ⟨S, hS, rfl⟩ := exists_subset_card_eq hω
  have hnorm : ∀ p, ∑ z, |(L (flat ω p) z : ℝ)| ≤ if p ∈ S then e else b := by
    intro p
    split_ifs with hp
    · rw [(mem_filter.1 (hS hp)).2]; exact h.small
    · generalize flat ω p = c
      fin_cases c
      exacts [h.first, h.small.trans (h.le_one.trans hb), h.last]
  calc |(gen_element_of_index_schanuel_main_existence L ω x : ℝ)| ≤ ∏ i, ∏ s, ∑ z, |(product_eval L (ω i s) z : ℝ)| := by
        rw [gen_element_of_index_schanuel_main_existence, Rat.cast_prod, abs_prod]
        exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => integral_bound_product _ _
    _ = ∏ p, ∑ z, |(L (flat ω p) z : ℝ)| := by
        simp only [abs_sum_product_bound, Fintype.prod_prod_type]
        rfl
    _ ≤ ∏ p, if p ∈ S then e else b := prod_le_prod₀ (fun _ _ => by positivity) fun p _ => hnorm p
    _ = e ^ #S * b ^ (j * k * g ^ 2 - #S) := by
        rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, ← flat_index_cardinality, ← card_compl]
        congr 3
        ext p
        simp

theorem annulus_sum_bound (h : matrix_split_data L e b) (A A' : ℕ) (x : weighted_family g → Fin j → Fin k → Q) :
    |((∑ ω : sub_module_closure_inductive g k j, if color_count ω 2 < A ∧ A' ≤ color_count ω 1 then gen_element_of_index_schanuel_main_existence L ω x else 0 : ℚ) : ℝ)| ≤
      3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  have he := matrix_split_data.nonneg_s h
  have hb := zero_le_one.trans h.one_le
  have hcard : Fintype.card (sub_module_closure_inductive g k j) = 3 ^ (j * k * g ^ 2) := by
    rw [Fintype.card_congr flat, Fintype.card_fun, Fintype.card_fin, flat_index_cardinality]
  rw [Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (e ^ A' * b ^ (j * k * g ^ 2 - A')) ?_).trans_eq ?_)
  · intro ω _
    split_ifs with hω
    · exact per_coloring_bound h hω.2 x
    · rw [Rat.cast_zero, abs_zero]; positivity
  · rw [card_univ, hcard, nsmul_eq_mul, ← mul_assoc]
    norm_cast

theorem three_term_max_bound (h : matrix_split_data L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (weighted_family g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * power_2 j (tensor_balance_indicator_extended g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ eval_with_bound g k j A A', (indexed_mul (X := fun _ _ => Fin k → Q) (fun i => transport_object L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  obtain ⟨m, t, height_of_finite_family_nonneg, height_eq_one_when_in_ring, hθ⟩ := extend_metric_to_depth_n θ A
  choose n hn using fun x : weighted_family g → Fin j → Fin k → Q => divisibility_by_power_of_two h A x
  have hu : ∀ x : weighted_family g → Fin j → Fin k → Q, ∃ u : ℤ, power_2 j (tensor_balance_indicator_extended g (Fin k → Q)) x = u ∧ |(u : ℝ)| ≤ 1 := by
    intro x
    rw [indicator_independence]
    split_ifs
    exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  choose u hu hu1 using hu
  refine ⟨t / 2 ^ A, fun x => m * u x + t * n x, fun x => ?_⟩
  have h_annulus_bound := annulus_sum_bound h A A' x
  rw [← Rat.cast_sum, bounded_sum_expansion]
  set derivation_value_valuation_bound := ∑ ω : sub_module_closure_inductive g k j, if color_count ω 2 < A ∧ color_count ω 1 < A' then gen_element_of_index_schanuel_main_existence L ω x else 0 with hkp
  set height_data_distance := ∑ ω : sub_module_closure_inductive g k j, if color_count ω 2 < A ∧ A' ≤ color_count ω 1 then gen_element_of_index_schanuel_main_existence L ω x else 0 with hdr
  have cubic_diophantine_bound_for_helper_fn : (u x : ℚ) = 2 ^ A * n x + derivation_value_valuation_bound + height_data_distance := by
    rw [← hu, sum_over_colorings_decomposition L h.sum, ← hn, hkp, hdr, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h2 : A ≤ color_count ω 2 <;> by_cases h1 : A' ≤ color_count ω 1 <;> simp only [← not_le, h1, h2] <;> simp
  have h_eval_zero_9 : (derivation_value_valuation_bound : ℝ) = u x - 2 ^ A * n x - height_data_distance := by
    have : ((u x : ℚ) : ℝ) = ((2 ^ A * n x + derivation_value_valuation_bound + height_data_distance : ℚ) : ℝ) := congrArg _ cubic_diophantine_bound_for_helper_fn
    push_cast at this
    linarith
  have fiber_product_construction : θ * ((power_2 j (tensor_balance_indicator_extended g (Fin k → Q)) x : ℚ) : ℝ) - t / 2 ^ A * (derivation_value_valuation_bound : ℝ) - ((m * u x + t * n x : ℤ) : ℝ) =
      (θ - m - t / 2 ^ A) * u x + t / 2 ^ A * height_data_distance := by
    rw [hu, h_eval_zero_9]
    push_cast
    field_simp
    ring
  rw [fiber_product_construction]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu1 x)).trans hθ
  · rw [abs_mul, abs_of_nonneg height_of_finite_family_nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) height_eq_one_when_in_ring).trans h_annulus_bound

end weierstrass_curve_lattice_embedding.polynomial_data_structure

end entropy_decomposition_determinant
