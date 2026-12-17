module
public import Proofs.bounded_coefficient_subring
public import Proofs.valuation_height_properties

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

namespace height_and_iterate_bounds

section measure_minkowski_constructions
variable {F : Type} [Field F] [NumberField F]

private theorem log_two_le_one_height_and_iterate_bounds : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9
  norm_num at this
  linarith

private theorem height_sum_bound_height_and_iterate_bounds {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [ht_add_le_valuation_height_bounds_5 (f a) (∑ i ∈ s, f i)]

private theorem height_product_bound_height_and_iterate_bounds {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∏ i ∈ s, f i) ≤ ∑ i ∈ s, ht (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [ht_mul_le_valuation_height_bounds_5 (f a) (∏ i ∈ s, f i)]

private theorem ht_le_log_bound (n : ℕ) : ht (n : F) ≤ n := by
  have h := ht_int_eq_log_max (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((n : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg n)]
  rcases le_total (n : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

private theorem ht_matrix_det_bound {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) {h : ℝ}
    (hA : ∀ i j, ht (A i j) ≤ h) :
    ht A.det ≤ (Fintype.card ι).factorial * (Fintype.card ι * h + 1) := by
  rw [Matrix.det_apply]
  refine (height_sum_bound_height_and_iterate_bounds _ _).trans ?_
  have log_height_bound_2 : ∀ σ : Equiv.Perm ι,
      ht (Equiv.Perm.sign σ • ∏ i, A (σ i) i) + Real.log 2 ≤ Fintype.card ι * h + 1 := by
    intro σ
    have hp : ht (∏ i, A (σ i) i) ≤ Fintype.card ι * h := by
      refine (height_product_bound_height_and_iterate_bounds _ _).trans ?_
      calc ∑ i, ht (A (σ i) i) ≤ ∑ _i : ι, h := Finset.sum_le_sum fun i _ => hA _ _
        _ = Fintype.card ι * h := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs : ht (Equiv.Perm.sign σ • ∏ i, A (σ i) i) = ht (∏ i, A (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
      · rw [e, one_smul]
      · rw [e, Units.neg_smul, one_smul, ht_neg_valuation_height_bounds_5]
    rw [hs]
    linarith [log_two_le_one_height_and_iterate_bounds]
  calc _ ≤ ∑ _σ : Equiv.Perm ι, ((Fintype.card ι : ℝ) * h + 1) :=
        Finset.sum_le_sum fun σ _ => log_height_bound_2 σ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem height_polynomial_eval_bound_height_and_iterate_bounds {p : F[X]} {s : ℕ} {H : ℝ} (hH : 0 ≤ H) (hp : p.natDegree ≤ s)
    (hc : ∀ j, ht (p.coeff j) ≤ H) {c : F} (h_card_mul_le : ht c ≤ H) :
    ht (p.eval c) ≤ ((s + 1) * (s + 1) : ℕ) * (1 + H) := by
  rw [eval_eq_sum_range' (n := s + 1) (by omega)]
  refine (height_sum_bound_height_and_iterate_bounds _ _).trans ?_
  have log_height_bound_2 : ∀ i ∈ Finset.range (s + 1),
      ht (p.coeff i * c ^ i) + Real.log 2 ≤ ((s + 1 : ℕ) : ℝ) * (1 + H) := by
    intro i hi
    have hi' : (i : ℝ) ≤ s := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := ht_mul_le_valuation_height_bounds_5 (p.coeff i) (c ^ i)
    rw [ht_pow] at h1
    have h2 := hc i
    have h0 := height_nonneg_height_reduction_main_theorem c
    have h3 : (i : ℝ) * ht c ≤ s * H := by nlinarith
    have := log_two_le_one_height_and_iterate_bounds
    push_cast
    nlinarith
  calc _ ≤ ∑ i ∈ Finset.range (s + 1), (((s + 1 : ℕ) : ℝ) * (1 + H)) := Finset.sum_le_sum log_height_bound_2
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end measure_minkowski_constructions

section section_property

private theorem iterate_succ_le {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : G^[i] b ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  set Y := G^[i] b
  calc Y ≤ Y + 2 := by omega
    _ = (Y + 2) ^ 1 := (pow_one _).symm
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem iterate_le_of_le_heights_valuations_kahler {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact (ih (by omega)).trans (iterate_succ_le hG j b)
    · rw [le_antisymm h h']

private theorem iterate_bound_transitive_heights_valuations_kahler {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {x i j b : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (iterate_le_of_le_heights_valuations_kahler hG h b)

private theorem iterate_pow_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := iterate_bound_transitive_heights_valuations_kahler hG hx (le_max_left i j)
  have hy' := iterate_bound_transitive_heights_valuations_kahler hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x ^ y ≤ (Y + 2) ^ y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem iterate_mul_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := iterate_bound_transitive_heights_valuations_kahler hG hx (le_max_left i j)
  have hy' := iterate_bound_transitive_heights_valuations_kahler hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x * y ≤ (Y + 2) * (Y + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem iterate_add_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := iterate_bound_transitive_heights_valuations_kahler hG hx (le_max_left i j)
  have hy' := iterate_bound_transitive_heights_valuations_kahler hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x + y ≤ (Y + 2) * (Y + 2) := by nlinarith
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem iterate_two_le_const {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {c : ℕ} (hc : c ≤ 46656) (b : ℕ) :
    c ≤ G^[2] b := by
  have h1 : 4 ≤ G^[1] b := by
    rw [Function.iterate_one]
    refine le_trans ?_ (hG.2 b)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  calc c ≤ 6 ^ 6 := hc.trans (by norm_num)
    _ ≤ (G^[1] b + 2) ^ 6 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (G^[1] b + 2) ^ (G^[1] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem iterate_lower_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) :
    g ^ 3 * (2 * g + 1) + g * (2 * g + 3) + 2 ≤ G^[99] g ∧
      g.factorial * (g * (2 * g + 1) ^ 2 + 1) + g + 1 ≤ G^[99] g := by
  have hg0 : g ≤ G^[0] g := le_rfl
  have c1 := iterate_two_le_const hG (c := 1) (by norm_num) g
  have c2 := iterate_two_le_const hG (c := 2) (by norm_num) g
  have matrix_divisibility_implies_subspace_preservation := iterate_two_le_const hG (c := 3) (by norm_num) g
  have hA := iterate_add_bound hG (iterate_add_bound hG (iterate_mul_bound hG (iterate_pow_bound hG hg0 matrix_divisibility_implies_subspace_preservation)
    (iterate_add_bound hG (iterate_mul_bound hG c2 hg0) c1)) (iterate_mul_bound hG hg0 (iterate_add_bound hG (iterate_mul_bound hG c2 hg0) matrix_divisibility_implies_subspace_preservation))) c2
  have h_log_factorial_bound := (Nat.factorial_le_pow g).trans (iterate_pow_bound hG hg0 hg0)
  have hB := iterate_add_bound hG (iterate_add_bound hG (iterate_mul_bound hG h_log_factorial_bound (iterate_add_bound hG (iterate_mul_bound hG hg0
    (iterate_pow_bound hG (iterate_add_bound hG (iterate_mul_bound hG c2 hg0) c1) c2)) c1)) hg0) c1
  exact ⟨iterate_bound_transitive_heights_valuations_kahler hG hA (by norm_num), iterate_bound_transitive_heights_valuations_kahler hG hB (by norm_num)⟩

end section_property

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem valuation_multiplicativity_power (hV : ultrafilter_limit_field_axioms) (O : upper_range_set F K) {x d : K} (hx : x ∈ O.1)
    (hd : d ∈ O.1) (i : ℕ) : valuation_apply_x O (x ^ i * d) = valuation_apply_x O x ^ i * valuation_apply_x O d := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have hxi : x ^ i ∈ O.1 := pow_mem hx i
  rw [← hφ ⟨x ^ i * d, mul_mem hxi hd⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨d, hd⟩, ← map_pow, ← map_mul]
  rfl

end Values

end height_and_iterate_bounds

open height_and_iterate_bounds bounded_coefficient_subrings in
theorem lift_implies_bounded_height_main : lift_implies_bounded_height := by
  intro hV _ G G' hL _ F K _ _ _ _ 𝓑 P₀ y g H q hS hP hN
  classical
  have hG := hL.1
  obtain ⟨fiber_count_indexed, hfac⟩ := iterate_lower_bounds hG g
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.degree.1
    rw [hS.model.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    exact h1
  have hd : ∀ l l' a, (𝓑.table l l' a).natDegree ≤ 2 * g := by
    intro l l' a
    by_cases h : 𝓑.table l l' a = 0
    · simp [h]
    · have := 𝓑.hermite_degree_bound l l' a h
      have := hS.degree_index_bound l
      have := hS.degree_index_bound l'
      omega
  have hcard : Fintype.card 𝓑.witt_polynomial_data_index_type ≤ g := hS.card_le
  have hH : 0 ≤ H := (height_nonneg_height_reduction_main_theorem _).trans (hS.table 0 0 0 0)
  have helper_prop_in_P : ∀ j, 𝓑.t ∈ (q j).1 ∧ ht (valuation_apply_x (q j) 𝓑.t) ≤ H := fun j => (hP j).2.2 𝓑.t (Or.inl rfl)
  have h_intro_72 : ∀ j a, 𝓑.ω a ∈ (q j).1 ∧ ht (valuation_apply_x (q j) (𝓑.ω a)) ≤ H := fun j a =>
    (hP j).2.2 (𝓑.ω a) (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))
  have h_q_in_omega_set : ∀ j a, 𝓑.dual a ∈ (q j).1 ∧ ht (valuation_apply_x (q j) (𝓑.dual a)) ≤ H := fun j a =>
    (hP j).2.2 (𝓑.dual a) (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))
  set Δ : F → F := fun c => (determinant_of_matrix_form 𝓑.m 𝓑.table).eval c with hΔ
  set V : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type F := Matrix.of fun j b => valuation_apply_x (q j) (𝓑.s b) with hV'
  set S₀ : Finset F := ((Finset.univ : Finset (Fin (𝓑.m + 1) × Fin (𝓑.m + 1) × Fin (𝓑.m + 1))) ×ˢ
    Finset.range (2 * g + 1)).image fun p => (𝓑.table p.1.1 p.1.2.1 p.1.2.2).coeff p.2 with h_regulator_bound
  set S₁ : Finset F := {((𝓑.m + 1 : F))⁻¹, V.det⁻¹} with hS₁
  set S₂ : Finset F := Finset.univ.biUnion fun j =>
    ({valuation_apply_x (q j) 𝓑.t, (Δ (valuation_apply_x (q j) 𝓑.t))⁻¹} ∪ Finset.univ.image fun a => valuation_apply_x (q j) (𝓑.ω a)) ∪
      (Finset.range (Fintype.card 𝓑.witt_polynomial_data_index_type + 1)).image fun e => (((e : ℕ) : F) - valuation_apply_x (q j) 𝓑.t)⁻¹
    with hS₂
  set h_rho_inequality : ℕ := g.factorial * (g * (2 * g + 1) ^ 2 + 1) + g + 1 with h_nonneg_mul
  have h_nonneg_expr_2 : (0 : ℝ) ≤ (g.factorial : ℝ) * (g * (2 * g + 1) ^ 2 + 1) := by positivity
  have g_plus_one_le : (g : ℝ) + 1 ≤ h_rho_inequality := by rw [h_nonneg_mul]; push_cast; linarith
  have h_one_le_g_2 : (1 : ℝ) ≤ h_rho_inequality := by have : (0 : ℝ) ≤ g := by positivity
                                                       linarith
  have hfin : ∀ x : F, ht x ≤ h_rho_inequality * (1 + H) → ht x ≤ G' g * (1 + H) := fun x hx =>
    hx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hfac.trans (hL.2 g)) (by linarith))
  refine ⟨(S₀ ∪ S₁ ∪ S₂).filter (· ≠ 0), ?_, ?_, ?_⟩
  ·
    refine (Finset.card_filter_le _ _).trans (le_trans ?_ (fiber_count_indexed.trans (hL.2 g)))
    have h0 : S₀.card ≤ (𝓑.m + 1) ^ 3 * (2 * g + 1) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ, Finset.card_range]
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring_nf
      rfl
    have h1 : S₁.card ≤ 2 := Finset.card_le_two
    have h2 : S₂.card ≤ Fintype.card 𝓑.witt_polynomial_data_index_type * (2 * g + 3) := by
      have hj : ∀ j, (({valuation_apply_x (q j) 𝓑.t, (Δ (valuation_apply_x (q j) 𝓑.t))⁻¹} ∪
          Finset.univ.image fun a => valuation_apply_x (q j) (𝓑.ω a)) ∪
          (Finset.range (Fintype.card 𝓑.witt_polynomial_data_index_type + 1)).image
            (fun e => (((e : ℕ) : F) - valuation_apply_x (q j) 𝓑.t)⁻¹)).card ≤ 2 * g + 3 := by
        intro j
        refine (Finset.card_union_le _ _).trans ?_
        have ha := (Finset.card_union_le ({valuation_apply_x (q j) 𝓑.t, (Δ (valuation_apply_x (q j) 𝓑.t))⁻¹} : Finset F)
          (Finset.univ.image fun a => valuation_apply_x (q j) (𝓑.ω a))).trans
          (Nat.add_le_add Finset.card_le_two Finset.card_image_le)
        have hb := (Finset.card_image_le (s := Finset.range (Fintype.card 𝓑.witt_polynomial_data_index_type + 1))
          (f := fun e => (((e : ℕ) : F) - valuation_apply_x (q j) 𝓑.t)⁻¹))
        rw [Finset.card_range] at hb
        rw [Finset.card_univ, Fintype.card_fin] at ha
        omega
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun j _ => hj j).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h3 : (S₀ ∪ S₁ ∪ S₂).card ≤ S₀.card + S₁.card + S₂.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le S₀ S₁) _)
    have h4 : (𝓑.m + 1) ^ 3 * (2 * g + 1) ≤ g ^ 3 * (2 * g + 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 3)
    have h5 : Fintype.card 𝓑.witt_polynomial_data_index_type * (2 * g + 3) ≤ g * (2 * g + 3) := Nat.mul_le_mul_right _ hcard
    omega
  ·
    intro s hs
    obtain ⟨hs, hs0⟩ := Finset.mem_filter.1 hs
    refine ⟨hs0, hfin s ?_⟩
    rcases Finset.mem_union.1 hs with hs | hs
    · rcases Finset.mem_union.1 hs with hs | hs
      · obtain ⟨⟨⟨l, l', a⟩, j⟩, -, rfl⟩ := Finset.mem_image.1 hs
        exact (hS.table l l' a j).trans (by nlinarith)
      · rcases Finset.mem_insert.1 hs with rfl | hs
        · rw [ht_inv_valuation_height_bounds_5]
          have h1 := ht_le_log_bound (F := F) (𝓑.m + 1)
          push_cast at h1
          have h2 : ((𝓑.m : ℝ) + 1) ≤ g := by exact_mod_cast hm
          nlinarith
        · rw [Finset.mem_singleton.1 hs, ht_inv_valuation_height_bounds_5]
          have h_p_divides : ∀ j b, ht (V j b) ≤ (g + 1) * (1 + H) := by
            intro j b
            have hi : (b.2 : ℕ) ≤ g := by have := hS.degree_index_bound b.1; omega
            have e : V j b = valuation_apply_x (q j) 𝓑.t ^ (b.2 : ℕ) * valuation_apply_x (q j) (𝓑.dual b.1) :=
              valuation_multiplicativity_power hV (q j) (helper_prop_in_P j).1 (h_q_in_omega_set j b.1).1 _
            rw [e]
            have h1 := ht_mul_le_valuation_height_bounds_5 (valuation_apply_x (q j) 𝓑.t ^ (b.2 : ℕ)) (valuation_apply_x (q j) (𝓑.dual b.1))
            rw [ht_pow] at h1
            have hi' : ((b.2 : ℕ) : ℝ) ≤ g := by exact_mod_cast hi
            have h2 := (helper_prop_in_P j).2
            have h3 := (h_q_in_omega_set j b.1).2
            have h4 := height_nonneg_height_reduction_main_theorem (valuation_apply_x (q j) 𝓑.t)
            nlinarith
          refine (ht_matrix_det_bound V h_p_divides).trans ?_
          have hc : (Fintype.card 𝓑.witt_polynomial_data_index_type : ℝ) ≤ g := by exact_mod_cast hcard
          have hf : ((Fintype.card 𝓑.witt_polynomial_data_index_type).factorial : ℝ) ≤ g.factorial := by
            exact_mod_cast Nat.factorial_le hcard
          have rational_in_zmultiples_implies_zero : (0 : ℝ) < (Fintype.card 𝓑.witt_polynomial_data_index_type).factorial := by positivity
          have hg0 : (0 : ℝ) ≤ g := by positivity
          rw [h_nonneg_mul]
          push_cast
          have hA : (Fintype.card 𝓑.witt_polynomial_data_index_type : ℝ) * ((g + 1) * (1 + H)) + 1 ≤
              ((g * (2 * g + 1) ^ 2 + 1 : ℝ)) * (1 + H) := by
            have e1 : (Fintype.card 𝓑.witt_polynomial_data_index_type : ℝ) * ((g + 1) * (1 + H)) ≤ g * ((g + 1) * (1 + H)) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
            have eval_rename_sum_inr_eq_aeval_map : (g : ℝ) + 1 ≤ (2 * g + 1) ^ 2 := by nlinarith
            have e2 : (g : ℝ) * ((g + 1) * (1 + H)) ≤ g * (2 * g + 1) ^ 2 * (1 + H) := by
              have := mul_le_mul_of_nonneg_right eval_rename_sum_inr_eq_aeval_map (by positivity : (0 : ℝ) ≤ g * (1 + H))
              nlinarith
            nlinarith
          have hB : (0 : ℝ) ≤ (Fintype.card 𝓑.witt_polynomial_data_index_type : ℝ) * ((g + 1) * (1 + H)) + 1 := by positivity
          nlinarith [Nat.factorial_pos g]
    · obtain ⟨j, -, hs⟩ := Finset.mem_biUnion.1 hs
      rcases Finset.mem_union.1 hs with hs | hs
      · rcases Finset.mem_union.1 hs with hs | hs
        · rcases Finset.mem_insert.1 hs with rfl | hs
          · exact (helper_prop_in_P j).2.trans (by nlinarith)
          · rw [Finset.mem_singleton.1 hs, ht_inv_valuation_height_bounds_5, hΔ]
            simp only
            rw [determinant_of_matrix_form, ← Polynomial.coe_evalRingHom, RingHom.map_det]
            have h_p_divides : ∀ l l', ht (((Polynomial.evalRingHom (valuation_apply_x (q j) 𝓑.t)).mapMatrix
                (matrix_from_bilinear_form 𝓑.m 𝓑.table)) l l') ≤ ((2 * g + 1) * (2 * g + 1) : ℕ) * (1 + H) :=
              fun l l' => height_polynomial_eval_bound_height_and_iterate_bounds hH (hd l l' 0) (hS.table l l' 0) (helper_prop_in_P j).2
            refine (ht_matrix_det_bound _ h_p_divides).trans ?_
            rw [Fintype.card_fin]
            have hc : ((𝓑.m + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hm
            have hf : ((𝓑.m + 1).factorial : ℝ) ≤ g.factorial := by
              exact_mod_cast Nat.factorial_le hm
            have rational_in_zmultiples_implies_zero : (0 : ℝ) < (𝓑.m + 1).factorial := by positivity
            rw [h_nonneg_mul]
            push_cast at hc ⊢
            have hA : ((𝓑.m : ℝ) + 1) * ((2 * g + 1) * (2 * g + 1) * (1 + H)) + 1 ≤
                ((g * (2 * g + 1) ^ 2 + 1 : ℝ)) * (1 + H) := by
              have e1 : ((𝓑.m : ℝ) + 1) * ((2 * g + 1) * (2 * g + 1) * (1 + H)) ≤
                  g * ((2 * g + 1) * (2 * g + 1) * (1 + H)) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
              nlinarith
            have hB : (0 : ℝ) ≤ ((𝓑.m : ℝ) + 1) * ((2 * g + 1) * (2 * g + 1) * (1 + H)) + 1 := by
              positivity
            nlinarith [Nat.factorial_pos g]
        · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs
          exact (h_intro_72 j a).2.trans (by nlinarith)
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hs
        rw [ht_inv_valuation_height_bounds_5]
        have coroot_commutes_with_other_e : (e : ℝ) ≤ g := by
          have := Finset.mem_range.1 he
          exact_mod_cast (show e ≤ g by omega)
        have h1 := ht_sub_le ((e : ℕ) : F) (valuation_apply_x (q j) 𝓑.t)
        have h2 := ht_le_log_bound (F := F) e
        have h3 := (helper_prop_in_P j).2
        have h4 := log_two_le_one_height_and_iterate_bounds
        nlinarith
  ·
    intro w hw w_omega_bound
    have key : ∀ x ∈ S₀ ∪ S₁ ∪ S₂, w x ≤ 1 := fun x hx => by
      by_cases h0 : x = 0
      · rw [h0, map_zero]; exact zero_le_one
      · exact w_omega_bound x (Finset.mem_filter.2 ⟨hx, h0⟩)
    have hT : ∀ l l' a j, w ((𝓑.table l l' a).coeff j) ≤ 1 := by
      intro l l' a j
      by_cases hj : j ≤ 2 * g
      · exact key _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2
          ⟨((l, l', a), j), Finset.mem_product.2 ⟨Finset.mem_univ _,
            Finset.mem_range.2 (by omega)⟩, rfl⟩)))
      · rw [coeff_eq_zero_of_natDegree_lt (by have := hd l l' a; omega), map_zero]
        exact zero_le_one
    have hm' : w ((𝓑.m + 1 : F))⁻¹ ≤ 1 :=
      key _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
    have extended_node_to_base : ∀ j x, x ∈ ({valuation_apply_x (q j) 𝓑.t, (Δ (valuation_apply_x (q j) 𝓑.t))⁻¹} ∪
        Finset.univ.image fun a => valuation_apply_x (q j) (𝓑.ω a)) ∪
          (Finset.range (Fintype.card 𝓑.witt_polynomial_data_index_type + 1)).image
            (fun e => (((e : ℕ) : F) - valuation_apply_x (q j) 𝓑.t)⁻¹) → w x ≤ 1 := fun j x hx =>
      key x (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hx⟩))
    have h_const_apply : ∀ j, w (valuation_apply_x (q j) 𝓑.t) ≤ 1 := fun j =>
      extended_node_to_base j _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
    have h_delta_exp_bound : ∀ j, w (Δ (valuation_apply_x (q j) 𝓑.t))⁻¹ ≤ 1 := fun j =>
      extended_node_to_base j _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))))
    have h_tensor_bound_2 : ∀ j a, w (valuation_apply_x (q j) (𝓑.ω a)) ≤ 1 := fun j a =>
      extended_node_to_base j _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩)))
    refine ⟨fun j b k => (iterated_derivative_integral_bound_bounded_coefficient_subrings hV 𝓑 y H (q j) (hP j) w hw hT hm' (h_const_apply j) (h_tensor_bound_2 j)
      (h_delta_exp_bound j) b k).2, h_const_apply, fun j e he => ?_, ?_⟩
    · exact extended_node_to_base j _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨e, Finset.mem_range.2 (by omega), rfl⟩))
    · exact key _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))))

end valuation_height_bounds_4.heights_valuations_kahler
