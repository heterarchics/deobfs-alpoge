module

public import Proofs.diophantine_counting_bounds

@[expose] public section

namespace valuation_height_bounds_4

open Finset Real box_cardinality

private def bilinear_form_zmod {p : ℕ} (α β γ : ZMod p) (u t : ℤ × ℤ) : ZMod p :=
  α * (u.1 : ZMod p) * (t.1 : ZMod p) + β * ((u.1 : ZMod p) * (t.2 : ZMod p) +
    (u.2 : ZMod p) * (t.1 : ZMod p)) + γ * (u.2 : ZMod p) * (t.2 : ZMod p)

private lemma bilinear_form_symmetric_valuation_height_bounds_5_3 {p : ℕ} (α β γ : ZMod p) (u t : ℤ × ℤ) :
    bilinear_form_zmod α β γ u t = bilinear_form_zmod α β γ t u := by
  unfold bilinear_form_zmod; ring

private def mobius_map_zmod {p : ℕ} [Fact p.Prime] (α β γ y : ZMod p) : ZMod p :=
  if β + γ * y = 0 then -β / γ else -(α + β * y) / (β + γ * y)

private lemma mobius_map_injective {p : ℕ} [Fact p.Prime] {α β γ : ZMod p} (hγ : γ ≠ 0)
    (hd : α * γ - β ^ 2 ≠ 0) : Function.Injective (mobius_map_zmod α β γ) := by
  intro y y' h
  unfold mobius_map_zmod at h
  split_ifs at h with h1 h2 h2
  · have : γ * (y - y') = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd h3 hγ
    · exact sub_eq_zero.mp h3
  · exfalso; apply hd
    rw [div_eq_div_iff hγ h2] at h
    linear_combination h
  · exfalso; apply hd
    rw [div_eq_div_iff h1 hγ] at h
    linear_combination -h
  · rw [div_eq_div_iff h1 h2] at h
    have : (α * γ - β ^ 2) * (y - y') = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd h3 hd
    · exact sub_eq_zero.mp h3

private lemma bilinear_zero_implies_mobius_ratio {p : ℕ} [Fact p.Prime] {α β γ : ZMod p}
    (hd : α * γ - β ^ 2 ≠ 0) {x₁ x₂ y₁ y₂ : ZMod p} (hx : x₁ ≠ 0) (hy : y₁ ≠ 0)
    (h : α * x₁ * y₁ + β * (x₁ * y₂ + x₂ * y₁) + γ * x₂ * y₂ = 0) :
    x₂ / x₁ = mobius_map_zmod α β γ (y₂ / y₁) := by
  have hx2 : x₂ = x₂ / x₁ * x₁ := (div_mul_cancel₀ x₂ hx).symm
  have hy2 : y₂ = y₂ / y₁ * y₁ := (div_mul_cancel₀ y₂ hy).symm
  generalize x₂ / x₁ = x at hx2 ⊢
  generalize y₂ / y₁ = y at hy2 ⊢
  subst hx2 hy2
  have E : α + β * x + β * y + γ * x * y = 0 := by
    have : x₁ * y₁ * (α + β * x + β * y + γ * x * y) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (mul_ne_zero hx hy)
    · exact h'
  unfold mobius_map_zmod
  split_ifs with hb
  · exfalso; apply hd
    have h1 : α + β * y = 0 := by linear_combination E - x * hb
    linear_combination γ * h1 - β * hb
  · rw [eq_div_iff hb]; linear_combination E

private lemma zero_count_bound_valuation_height_bounds_5 (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (N M : ℕ) (hMp : 2 * M < p) :
    #{z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
      z.1.1 = 0 ∧ bilinear_form_zmod α β γ z.1 z.2 = 0} ≤ 2 * ((2 * N + 1) * (2 * M + 1)) := by
  set bounded_monomial_support := Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M
  have hb_ne_zero : #bounded_monomial_support = (2 * N + 1) * (2 * M + 1) := by
    rw [card_product, Int.card_Icc, Int.card_Icc]; congr 1 <;> omega
  have hsub : {z ∈ bounded_monomial_support ×ˢ bounded_monomial_support | z.1.1 = 0 ∧ bilinear_form_zmod α β γ z.1 z.2 = 0} ⊆
      ({((0 : ℤ), (0 : ℤ))} ×ˢ bounded_monomial_support) ∪
        ({u ∈ bounded_monomial_support | u.1 = 0} ×ˢ {t ∈ bounded_monomial_support | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0}) := by
    rintro ⟨⟨u₁, sum_problem_instance_parameters⟩, ⟨t₁, t₂⟩⟩ hz
    simp only [bounded_monomial_support, mem_filter, mem_product, mem_Icc] at hz
    obtain ⟨⟨⟨⟨hu1, unit_factorization_cond⟩, hu2, h_inv_in_o⟩, ht⟩, h1, h2⟩ := hz
    subst h1
    simp only [bounded_monomial_support, mem_union, mem_product, mem_singleton, mem_filter, mem_Icc, Prod.mk.injEq]
    by_cases hu : sum_problem_instance_parameters = 0
    · exact Or.inl ⟨by simp [hu], ht⟩
    · right
      have kernel_nonzero : (sum_problem_instance_parameters : ZMod p) ≠ 0 :=
        int_lt_p_ne_zero_in_zmod hu (by have := abs_le.mpr ⟨hu2, h_inv_in_o⟩; omega)
      simp only [bilinear_form_zmod, Int.cast_zero] at h2
      have h3 : (sum_problem_instance_parameters : ZMod p) * (β * t₁ + γ * t₂) = 0 := by linear_combination h2
      exact ⟨⟨⟨⟨hu1, unit_factorization_cond⟩, hu2, h_inv_in_o⟩, trivial⟩, ht, (mul_eq_zero.mp h3).resolve_left kernel_nonzero⟩
  have hA : #{u ∈ bounded_monomial_support | u.1 = 0} ≤ 2 * M + 1 := by
    have := card_le_card_of_injOn (s := {u ∈ bounded_monomial_support | u.1 = 0}) Prod.snd
      (t := Icc (-(M : ℤ)) M) (by
        intro u hu
        simp only [bounded_monomial_support, coe_filter, mem_product, Set.mem_ofPred_eq] at hu
        exact hu.1.2) (by
        rintro ⟨u₁, sum_problem_instance_parameters⟩ hu ⟨w₁, w₂⟩ hw (h : sum_problem_instance_parameters = w₂)
        simp only [bounded_monomial_support, coe_filter, Set.mem_ofPred_eq] at hu hw
        rw [hu.2, hw.2, h])
    rw [Int.card_Icc] at this; omega
  have hB : #{t ∈ bounded_monomial_support | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0} ≤ 2 * N + 1 := by
    have := card_le_card_of_injOn (s := {t ∈ bounded_monomial_support | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0})
      Prod.fst (t := Icc (-(N : ℤ)) N) (by
        intro u hu
        simp only [bounded_monomial_support, coe_filter, mem_product, Set.mem_ofPred_eq] at hu
        exact hu.1.1) (by
        rintro ⟨u₁, sum_problem_instance_parameters⟩ hu ⟨w₁, w₂⟩ hw (h : u₁ = w₁)
        simp only [bounded_monomial_support, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hu hw
        subst h
        by_contra kernel_nonzero
        have hne' : sum_problem_instance_parameters - w₂ ≠ 0 := fun h' => kernel_nonzero (by rw [sub_eq_zero.mp h'])
        have hc := int_lt_p_ne_zero_in_zmod (p := p) hne' (by
          have := abs_le.mpr (⟨by omega, by omega⟩ : -(2 * (M : ℤ)) ≤ sum_problem_instance_parameters - w₂ ∧ sum_problem_instance_parameters - w₂ ≤ 2 * M)
          omega)
        apply hc
        have h3 : γ * ((sum_problem_instance_parameters - w₂ : ℤ) : ZMod p) = 0 := by
          push_cast; linear_combination hu.2 - hw.2
        exact (mul_eq_zero.mp h3).resolve_left hγ)
    rw [Int.card_Icc] at this; omega
  calc #{z ∈ bounded_monomial_support ×ˢ bounded_monomial_support | z.1.1 = 0 ∧ bilinear_form_zmod α β γ z.1 z.2 = 0}
      ≤ #(({((0 : ℤ), (0 : ℤ))} ×ˢ bounded_monomial_support) ∪
        ({u ∈ bounded_monomial_support | u.1 = 0} ×ˢ {t ∈ bounded_monomial_support | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0})) :=
        card_le_card hsub
    _ ≤ #({((0 : ℤ), (0 : ℤ))} ×ˢ bounded_monomial_support) +
        #({u ∈ bounded_monomial_support | u.1 = 0} ×ˢ {t ∈ bounded_monomial_support | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0}) :=
        card_union_le _ _
    _ ≤ 2 * ((2 * N + 1) * (2 * M + 1)) := by
        rw [card_product, card_singleton, one_mul, hb_ne_zero, card_product]
        have := Nat.mul_le_mul hA hB
        nlinarith

private lemma count_zero_first_coord_bound (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (N M : ℕ) (hMp : 2 * M < p) :
    #{z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
      z.2.1 = 0 ∧ bilinear_form_zmod α β γ z.1 z.2 = 0} ≤ 2 * ((2 * N + 1) * (2 * M + 1)) := by
  refine le_trans (card_le_card_of_injOn Prod.swap ?_ ?_) (zero_count_bound_valuation_height_bounds_5 p α β γ hγ N M hMp)
  · intro z hz
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hz ⊢
    exact ⟨⟨hz.1.2, hz.1.1⟩, hz.2.1, by rw [bilinear_form_symmetric_valuation_height_bounds_5_3]; exact hz.2.2⟩
  · intro z _ w _ h
    exact Prod.swap_injective h

private lemma count_nonzero_first_coord_ratio_bound (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (hd : α * γ - β ^ 2 ≠ 0) (N M : ℕ) (h_intro_31 : N < p) :
    #{z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
      z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ bilinear_form_zmod α β γ z.1 z.2 = 0} ≤
    #{z ∈ ({a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M) ×ˢ
        ({a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M) |
        (z.1.2 : ZMod p) / (z.1.1 : ZMod p) = (z.2.2 : ZMod p) / (z.2.1 : ZMod p)} := by
  set S := {a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M
  set σ : ℤ × ℤ → ZMod p := fun u => (u.2 : ZMod p) / (u.1 : ZMod p) with hσ
  have hsub : {z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ
        (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
        z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ bilinear_form_zmod α β γ z.1 z.2 = 0} ⊆
      {z ∈ S ×ˢ S | σ z.1 = mobius_map_zmod α β γ (σ z.2)} := by
    rintro ⟨⟨u₁, sum_problem_instance_parameters⟩, ⟨t₁, t₂⟩⟩ hz
    simp only [mem_filter, mem_product, mem_Icc] at hz
    obtain ⟨⟨⟨hu1, hu2⟩, height_eq_one_when_in_ring, height_of_pair_u_one⟩, h1, h2, h3⟩ := hz
    simp only [S, mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨⟨hu1, h1⟩, hu2⟩, ⟨height_eq_one_when_in_ring, h2⟩, height_of_pair_u_one⟩, ?_⟩
    have hx : (u₁ : ZMod p) ≠ 0 :=
      int_lt_p_ne_zero_in_zmod h1 (by have := abs_le.mpr hu1; omega)
    have hy : (t₁ : ZMod p) ≠ 0 :=
      int_lt_p_ne_zero_in_zmod h2 (by have := abs_le.mpr height_eq_one_when_in_ring; omega)
    exact bilinear_zero_implies_mobius_ratio hd hx hy h3
  have h2 := matching_pairs_cauchy_schwarz_bound S S σ (fun t => mobius_map_zmod α β γ (σ t))
  have h3 : #{z ∈ S ×ˢ S | mobius_map_zmod α β γ (σ z.1) = mobius_map_zmod α β γ (σ z.2)} =
      #{z ∈ S ×ˢ S | σ z.1 = σ z.2} := by
    congr 1
    exact filter_congr fun z _ => (mobius_map_injective hγ hd).eq_iff
  have h4 := card_le_card hsub
  change _ ≤ #{z ∈ S ×ˢ S | σ z.1 = σ z.2}
  omega

private lemma combined_real_bound (a b P : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (h_poly_eval : 4 * b < P) :
    2 * ((2 * (2 * a) + 1) * (2 * (2 * b) + 1)) + 2 * ((2 * (2 * a) + 1) * (2 * (2 * b) + 1)) +
      (4 * (2 * a) * (2 * b) / P + 1) *
        (8 * (2 * a * (2 * b) * (1 + log (2 * a)) ^ 2) + (2 * (2 * a) + 1) ^ 2) ≤
      10 ^ 5 * (1 + a * b / P) * (a * b) * (1 + log a) ^ 2 := by
  have hb : 1 ≤ b := ha.trans hab
  have hP : 0 < P := by linarith
  have h_embedding_prop : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  have hale : a ≤ a * b := le_mul_of_one_le_right (by linarith) hb
  have h_deform_prop : b ≤ a * b := le_mul_of_one_le_left (by linarith) ha
  have h_idempotent_3 : a * a ≤ a * b := mul_le_mul_of_nonneg_left hab (by linarith)
  have log_a_pos : 0 ≤ log a := log_nonneg ha
  have h_log_two_nonneg : log (2 * a) = log 2 + log a := log_mul two_ne_zero (by linarith)
  have linear_le_tower : log 2 < 1 := by have := log_two_lt_d9; linarith
  have h_log_two : 0 < log 2 := log_pos one_lt_two
  have l_pos : 0 ≤ 1 + log (2 * a) := by rw [h_log_two_nonneg]; linarith
  have complexification_tensor_lift : 1 + log (2 * a) ≤ 2 * (1 + log a) := by rw [h_log_two_nonneg]; linarith
  have hL2 : (1 + log (2 * a)) ^ 2 ≤ 4 * (1 + log a) ^ 2 := by
    have := pow_le_pow_left₀ l_pos complexification_tensor_lift 2
    linarith [show (2 * (1 + log a)) ^ 2 = 4 * (1 + log a) ^ 2 by ring]
  have height_bound_3 : 1 ≤ (1 + log a) ^ 2 := one_le_pow₀ (by linarith)
  have hY : a * b ≤ a * b * (1 + log a) ^ 2 := le_mul_of_one_le_right (by linarith) height_bound_3
  have h_log_ineq : a * b * (1 + log (2 * a)) ^ 2 ≤ a * b * (4 * (1 + log a) ^ 2) :=
    mul_le_mul_of_nonneg_left hL2 (by linarith)
  have e1 : 2 * ((2 * (2 * a) + 1) * (2 * (2 * b) + 1)) = 32 * (a * b) + 8 * a + 8 * b + 2 := by
    ring
  have e2 : 8 * (2 * a * (2 * b) * (1 + log (2 * a)) ^ 2) + (2 * (2 * a) + 1) ^ 2 =
      32 * (a * b * (1 + log (2 * a)) ^ 2) + 16 * (a * a) + 8 * a + 1 := by ring
  have t2 : 8 * (2 * a * (2 * b) * (1 + log (2 * a)) ^ 2) + (2 * (2 * a) + 1) ^ 2 ≤
      153 * (a * b * (1 + log a) ^ 2) := by
    rw [e2]; nlinarith
  have hX : 0 ≤ a * b / P := by positivity
  have h_kappa_pow_bound : 4 * (2 * a) * (2 * b) / P = 16 * (a * b / P) := by ring
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := mul_le_mul_of_nonneg_left t2 (by positivity : (0 : ℝ) ≤ 16 * (a * b / P) + 1)
  have hXY : 0 ≤ a * b / P * (a * b * (1 + log a) ^ 2) := by positivity
  rw [h_kappa_pow_bound, e1]
  have eval_rename_sum_inr_eq_aeval_map : 10 ^ 5 * (1 + a * b / P) * (a * b) * (1 + log a) ^ 2 =
      10 ^ 5 * (a * b * (1 + log a) ^ 2) + 10 ^ 5 * (a * b / P * (a * b * (1 + log a) ^ 2)) := by
    ring
  have bounded_rational_projection_from_linear_map : (16 * (a * b / P) + 1) * (153 * (a * b * (1 + log a) ^ 2)) =
      2448 * (a * b / P * (a * b * (1 + log a) ^ 2)) + 153 * (a * b * (1 + log a) ^ 2) := by ring
  rw [eval_rename_sum_inr_eq_aeval_map]
  linarith

private lemma count_solutions_real_bound (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (hd : α * γ - β ^ 2 ≠ 0) (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) (d_pow_d_pos : 4 * B < p) :
    (#{z ∈ (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ))
        ×ˢ (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)) |
        bilinear_form_zmod α β γ z.1 z.2 = 0} : ℝ) ≤
      10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + log A) ^ 2 := by
  set bounded_monomial_support := Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
    Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)
  have hsplit : {z ∈ bounded_monomial_support ×ˢ bounded_monomial_support | bilinear_form_zmod α β γ z.1 z.2 = 0} ⊆
      ({z ∈ bounded_monomial_support ×ˢ bounded_monomial_support | z.1.1 = 0 ∧ bilinear_form_zmod α β γ z.1 z.2 = 0} ∪
        {z ∈ bounded_monomial_support ×ˢ bounded_monomial_support | z.2.1 = 0 ∧ bilinear_form_zmod α β γ z.1 z.2 = 0}) ∪
        {z ∈ bounded_monomial_support ×ˢ bounded_monomial_support | z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ bilinear_form_zmod α β γ z.1 z.2 = 0} := by
    intro z hz
    simp only [mem_filter, mem_union] at hz ⊢
    by_cases h1 : z.1.1 = 0
    · exact Or.inl (Or.inl ⟨hz.1, h1, hz.2⟩)
    by_cases h2 : z.2.1 = 0
    · exact Or.inl (Or.inr ⟨hz.1, h2, hz.2⟩)
    exact Or.inr ⟨hz.1, h1, h2, hz.2⟩
  have hcard := (card_le_card hsplit).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have shift_span_pair_third := zero_count_bound_valuation_height_bounds_5 p α β γ hγ (2 * A) (2 * B) (by omega)
  have theta_in_nonunits := count_zero_first_coord_bound p α β γ hγ (2 * A) (2 * B) (by omega)
  have h_transpose_commute := count_nonzero_first_coord_ratio_bound p α β γ hγ hd (2 * A) (2 * B) (by omega)
  have hE := card_bound_ratio_congruence_mod_p p (2 * A) (2 * B) (by omega)
  have combined_param : ((2 * A : ℕ) : ℝ) = 2 * (A : ℝ) := by push_cast; ring
  have tower_height_base : ((2 * B : ℕ) : ℝ) = 2 * (B : ℝ) := by push_cast; ring
  have h_card_bound_26 : (#{z ∈ bounded_monomial_support ×ˢ bounded_monomial_support | z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ bilinear_form_zmod α β γ z.1 z.2 = 0} : ℝ) ≤
      (4 * (2 * (A : ℝ)) * (2 * (B : ℝ)) / p + 1) *
        (8 * (2 * (A : ℝ) * (2 * (B : ℝ)) * (1 + log (2 * (A : ℝ))) ^ 2) +
          (2 * (2 * (A : ℝ)) + 1) ^ 2) := by
    have := (Nat.cast_le (α := ℝ)).mpr h_transpose_commute |>.trans hE
    rw [combined_param, tower_height_base] at this
    exact this
  have h_card_bound_14 : (#{z ∈ bounded_monomial_support ×ˢ bounded_monomial_support | z.1.1 = 0 ∧ bilinear_form_zmod α β γ z.1 z.2 = 0} : ℝ) ≤
      2 * ((2 * (2 * (A : ℝ)) + 1) * (2 * (2 * (B : ℝ)) + 1)) := by
    have := (Nat.cast_le (α := ℝ)).mpr shift_span_pair_third
    push_cast at this ⊢
    exact this
  have h_zero_set_card : (#{z ∈ bounded_monomial_support ×ˢ bounded_monomial_support | z.2.1 = 0 ∧ bilinear_form_zmod α β γ z.1 z.2 = 0} : ℝ) ≤
      2 * ((2 * (2 * (A : ℝ)) + 1) * (2 * (2 * (B : ℝ)) + 1)) := by
    have := (Nat.cast_le (α := ℝ)).mpr theta_in_nonunits
    push_cast at this ⊢
    exact this
  have h_card_bound_22 : (#{z ∈ bounded_monomial_support ×ˢ bounded_monomial_support | bilinear_form_zmod α β γ z.1 z.2 = 0} : ℝ) ≤
      #{z ∈ bounded_monomial_support ×ˢ bounded_monomial_support | z.1.1 = 0 ∧ bilinear_form_zmod α β γ z.1 z.2 = 0} +
      #{z ∈ bounded_monomial_support ×ˢ bounded_monomial_support | z.2.1 = 0 ∧ bilinear_form_zmod α β γ z.1 z.2 = 0} +
      #{z ∈ bounded_monomial_support ×ˢ bounded_monomial_support | z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ bilinear_form_zmod α β γ z.1 z.2 = 0} := by
    exact_mod_cast hcard
  have := combined_real_bound A B p (by exact_mod_cast hA) (by exact_mod_cast hAB) (by exact_mod_cast d_pow_d_pos)
  linarith

private lemma vec_two_as_linear_combo {p : ℕ} (x y : ZMod p) :
    (![x, y] : Fin 2 → ZMod p) = x • ![1, 0] + y • ![0, 1] := by
  ext i; fin_cases i <;> simp

private lemma quadratic_form_expansion_valuation_height_bounds_5 {p : ℕ} (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (x y : ZMod p) :
    Q ![x, y] = Q ![1, 0] * x ^ 2 + QuadraticMap.polar Q ![1, 0] ![0, 1] * x * y +
      Q ![0, 1] * y ^ 2 := by
  have bound_add_diophantine_approximation_bounds_7 : ∀ v w, Q (v + w) = Q v + Q w + QuadraticMap.polar Q v w := fun v w => by
    simp only [QuadraticMap.polar]; ring
  rw [vec_two_as_linear_combo, bound_add_diophantine_approximation_bounds_7, QuadraticMap.map_smul, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
  simp only [smul_eq_mul]; ring

private lemma polar_quadratic_form_expansion {p : ℕ} (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (x y x' y' : ZMod p) :
    QuadraticMap.polar Q ![x, y] ![x', y'] = 2 * Q ![1, 0] * x * x' +
      QuadraticMap.polar Q ![1, 0] ![0, 1] * (x * y' + y * x') + 2 * Q ![0, 1] * y * y' := by
  rw [vec_two_as_linear_combo x y, vec_two_as_linear_combo x' y']
  simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
    smul_eq_mul, nsmul_eq_mul]
  rw [QuadraticMap.polar_comm (⇑Q) ![0, 1] ![1, 0]]
  push_cast; ring

private lemma discriminant_nonzero_valuation_height_bounds_5_4 {p : ℕ} [Fact p.Prime]
    (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (hnd : ∀ v, (∀ u, QuadraticMap.polar Q v u = 0) → v = 0) (hc : Q ![0, 1] ≠ 0)
    (two_nonzero : (2 : ZMod p) ≠ 0) :
    2 * Q ![1, 0] * (2 * Q ![0, 1]) - QuadraticMap.polar Q ![1, 0] ![0, 1] ^ 2 ≠ 0 := by
  intro hdisc
  have boolean_component_weight := hnd ![2 * Q ![0, 1], -QuadraticMap.polar Q ![1, 0] ![0, 1]] (fun u => by
    rw [show u = ![u 0, u 1] by ext i; fin_cases i <;> rfl, polar_quadratic_form_expansion]
    linear_combination (u 0) * hdisc)
  have h0 := congrFun boolean_component_weight 0
  simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
  exact mul_ne_zero two_nonzero hc h0

theorem quadratic_form_counting_bound_valuation_height_bounds_5_3 : quadratic_form_counting_bound_valuation_height_bounds_5_4 := by
  intro p _ Q A B s hnd hc hA hAB d_pow_d_pos
  have two_nonzero : (2 : ZMod p) ≠ 0 := by
    have := int_lt_p_ne_zero_in_zmod (p := p) (x := 2) two_ne_zero
      (by rw [abs_two]; exact_mod_cast (by omega : 2 < p))
    simpa using this
  have hγ : 2 * Q ![0, 1] ≠ 0 := mul_ne_zero two_nonzero hc
  have hd := discriminant_nonzero_valuation_height_bounds_5_4 Q hnd hc two_nonzero
  set bounded_monomial_support := Icc (-(A : ℤ)) A ×ˢ Icc (-(B : ℤ)) B with polarization_set
  have hs : ((s : ℤ) : ZMod p) ≠ 0 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have h1 := matching_pairs_cauchy_schwarz_bound bounded_monomial_support bounded_monomial_support
    (fun v : ℤ × ℤ => Q ![(v.1 : ZMod p), (v.2 : ZMod p)])
    (fun v : ℤ × ℤ => ((s : ℤ) : ZMod p) * Q ![(v.1 : ZMod p), (v.2 : ZMod p)])
  have h_coeff_eq_4 : #{z ∈ bounded_monomial_support ×ˢ bounded_monomial_support | ((s : ℤ) : ZMod p) * Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
      ((s : ℤ) : ZMod p) * Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} =
      #{z ∈ bounded_monomial_support ×ˢ bounded_monomial_support | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
        Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} := by
    congr 1
    exact filter_congr fun z _ => mul_right_inj' hs
  have h2 : #{z ∈ bounded_monomial_support ×ˢ bounded_monomial_support | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
        Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} ≤
      #{z ∈ (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)) ×ˢ
          (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)) |
        bilinear_form_zmod (2 * Q ![1, 0]) (QuadraticMap.polar Q ![1, 0] ![0, 1]) (2 * Q ![0, 1])
          z.1 z.2 = 0} := by
    refine card_le_card_of_injOn
      (fun z => ((z.1.1 - z.2.1, z.1.2 - z.2.2), (z.1.1 + z.2.1, z.1.2 + z.2.2))) ?_ ?_
    · rintro ⟨⟨v₁, v₂⟩, ⟨w₁, w₂⟩⟩ hz
      simp only [bounded_monomial_support, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, reduction_coordinate_height_dichotomy⟩, h7, z_sub_x_ne_zero⟩, h⟩ := hz
      push_cast
      refine ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega,
        by omega⟩, ?_⟩
      rw [quadratic_form_expansion_valuation_height_bounds_5 Q (v₁ : ZMod p) v₂, quadratic_form_expansion_valuation_height_bounds_5 Q (w₁ : ZMod p) w₂] at h
      simp only [bilinear_form_zmod]
      push_cast
      linear_combination 2 * h
    · rintro ⟨⟨v₁, v₂⟩, ⟨w₁, w₂⟩⟩ _ ⟨⟨v₁', v₂'⟩, ⟨w₁', w₂'⟩⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      simp only [Prod.mk.injEq]
      omega
  have h3 := count_solutions_real_bound p _ _ _ hγ hd A B hA hAB d_pow_d_pos
  have h4 : #{z ∈ bounded_monomial_support ×ˢ bounded_monomial_support | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
      ((s : ℤ) : ZMod p) * Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} ≤
      #{z ∈ bounded_monomial_support ×ˢ bounded_monomial_support | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
        Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} := by
    rw [h_coeff_eq_4] at h1; omega
  exact (Nat.cast_le.mpr (h4.trans h2)).trans h3

end valuation_height_bounds_4
